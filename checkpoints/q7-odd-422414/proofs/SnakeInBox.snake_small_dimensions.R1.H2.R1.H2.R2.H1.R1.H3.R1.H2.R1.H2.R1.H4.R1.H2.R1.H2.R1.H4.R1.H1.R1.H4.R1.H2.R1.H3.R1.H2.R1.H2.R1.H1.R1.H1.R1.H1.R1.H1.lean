import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2537134 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3408255) (lf 155655) (lf 155655)) (lf 127005338443943) (lf 129207314800843) (lf 139104127639757)) (node (node (lf 25840603750407) (lf 1917034) (lf 25840603750407) (lf 25840603750407)) (lf 25841409253391) (lf 120410819158163) (lf 13872528070710125199448)) (node (lf 2080563207) (lf 16443187381) (lf 1008925627905638600) (lf 3178789)) (node (lf 1286173) (lf 1499295) (lf 57731273252903) (lf 3440987))) (node (node (node (lf 13355786375) (lf 100066027552796) (lf 13355786375) (lf 13355786375)) (lf 7046832169) (lf 15906480331) (lf 13577380161132188991536)) (node (node (lf 113811198697611) (lf 128657491050586) (lf 113811198697611) (lf 113811198697611)) (lf 1450033) (lf 7852499029) (lf 68727329235005)) (node (lf 118208171532423) (lf 12282388631) (lf 53332555817045) (lf 3522863)) (node (lf 18144022454295) (lf 56630687883271) (lf 66527500755017) (lf 3309923))) (node (node (node (lf 1812062219) (lf 123155906297886) (lf 1812062219) (lf 1812062219)) (lf 58827026554891) (lf 13893189774) (lf 1666395090623021106)) (node (node (lf 97316511015053) (lf 138555109113976) (lf 97316511015053) (lf 97316511015053)) (lf 63225610018867) (lf 12617996333166656897046) (lf 8658067553)) (node (lf 17044376608787) (lf 33539064487963) (lf 6510338127) (lf 3178813)) (node (lf 720663361889681550) (lf 1035945575462789254) (lf 1080992019110232232) (lf 3506539))) (node (node (node (lf 9887797121271134789642) (lf 138550679928886) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 7315234859) (lf 50033618231379) (lf 13724918087124272185396)) (node (lf 10403094675) (lf 837769598330101906) (lf 6510288983) (lf 3547567)) (node (lf 85231410240267290920763402) (lf 68723570860085) (lf 1843416) (lf 3457359)) (node (lf 368681) (lf 1663051) (lf 129758144315562) (lf 3228021)))) (node (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (lf 127005338427527) (lf 981897982156300426) (lf 139104396091565)) (node (node (lf 81605370651179753903570950) (lf 2064508) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1360112928808026126) (lf 133605092909203) (lf 136905641238745)) (node (lf 5838921751) (lf 1499191) (lf 51133398278171) (lf 3309861)) (node (lf 85837127663781805736280084) (lf 178126521466952) (lf 1612345298024710182) (lf 3178845))) (node (node (node (lf 11208417415) (lf 119857237147676) (lf 11208417415) (lf 11208417415)) (lf 15637749927) (lf 1695823) (lf 16175169768)) (node (node (lf 113811198828687) (lf 126458870415456) (lf 113811198828687) (lf 113811198828687)) (lf 11215841098488869093392) (lf 14564368595) (lf 14020102025498287898684)) (node (lf 963857191810515078) (lf 3825655861) (lf 68725718605909) (lf 3309875)) (node (lf 10551960966121102983190) (lf 118211393167559) (lf 13282160193960348811304) (lf 3424615))) (node (node (node (lf 5033385995) (lf 136350046027806) (lf 5033385995) (lf 5033385995)) (lf 10994736881380184383498) (lf 53331750412361) (lf 134156727894226)) (node (lf 720655664502898824) (lf 63225878470707) (lf 119311441748119) (lf 3162371)) (node (lf 32437539397651) (lf 1414163272303001626) (lf 6376087583) (lf 3178821)) (node (lf 2214846481) (lf 7047028807) (lf 59930565173323) (lf 3309933))) (node (node (node (lf 112710479126669) (lf 119859250413626) (lf 112710479126669) (lf 112710479126669)) (lf 11879686315) (lf 63227623530515) (lf 136905641320661)) (node (lf 14161207443) (lf 3825639475) (lf 8120901717) (lf 3211535)) (node (lf 120407194837147) (lf 11658900734476825231388) (lf 1859683) (lf 3277139)) (node (lf 1482925) (lf 50033081278475) (lf 62129722712141) (lf 3252619)))) (node (node (node (node (lf 2617368583) (lf 1179664) (lf 2617368583) (lf 2617368583)) (lf 1035923583082487942) (lf 1679437) (lf 1135039063399170220)) (node (node (lf 113809185431691) (lf 128656685744206) (lf 113809185431691) (lf 113809185431691)) (lf 11879702695) (lf 1089988771796639890) (lf 136905574121688)) (node (lf 30238650327047) (lf 1396146674501828630) (lf 12765570287955624935450) (lf 3326247)) (node (lf 103914386186389) (lf 14228750536) (lf 127558852821190) (lf 3408225))) (node (node (node (lf 1140924423) (lf 133051376877596) (lf 1140924423) (lf 1140924423)) (lf 15637881001) (lf 43435743043599) (lf 132506990739632)) (node (node (lf 7600842271574581174406) (lf 138553498501216) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 132503030849705) (lf 14564368533) (lf 16980541628)) (node (lf 3825475607) (lf 8120639541) (lf 53332555767837) (lf 3473719)) (node (lf 88521357615255) (lf 118210990497927) (lf 132506789404873) (lf 3178857))) (node (node (node (lf 13624254603) (lf 1490998) (lf 13624254603) (lf 13624254603)) (lf 129204361715851) (lf 62127843434513) (lf 2007157)) (node (lf 1543675923) (lf 11289920813158069854226) (lf 972895731106496662) (lf 3260675)) (node (lf 50031738724379) (lf 12685107371) (lf 1843297) (lf 3342661)) (node (lf 6509830173) (lf 7047159881) (lf 1630362445917274154) (lf 3457393))) (node (node (node (lf 1171471) (lf 131953878499386) (lf 1171471) (lf 1171471)) (lf 11879686285) (lf 63228026183699) (lf 139104933028053)) (node (lf 7748434236364146507923) (lf 4094107701) (lf 8120901705) (lf 3244315)) (node (lf 120407194820755) (lf 139100905971869) (lf 194621209395299) (lf 3359063)) (node (lf 56628003282983) (lf 12175328513094859710474) (lf 68727060930637) (lf 3539321)))) (node (node (node (node (lf 4765048839) (lf 126453501706256) (lf 4765048839) (lf 4765048839)) (lf 3288670247) (lf 6241787981) (lf 62129722695729)) (node (node (lf 113810124972175) (lf 123159664394326) (lf 113810124972175) (lf 113810124972175)) (lf 96218744414351) (lf 6241820755) (lf 136904768684216)) (node (lf 100615985488019) (lf 101717107957911) (lf 120410617757850) (lf 3408175)) (node (lf 846764701413228684) (lf 56630687899719) (lf 1908841) (lf 3539297))) (node (node (node (lf 109962438189190) (lf 1294366) (lf 109962438189190) (lf 109962438189190)) (lf 58827026571307) (lf 12322848423038629232654) (lf 63228563054643)) (node (node (lf 44533509398543) (lf 138553901154406) (lf 44533509398543) (lf 44533509398543)) (lf 797232803100295312) (lf 48934106587207) (lf 1056863)) (node (lf 10330573015638220111880) (lf 101717040857256) (lf 105180088500219139439820828) (lf 3391803)) (node (lf 10805829775) (lf 127008023044231) (lf 136905372803273) (lf 3359083))) (node (node (node (lf 11476885643) (lf 123157516910646) (lf 11476885643) (lf 11476885643)) (lf 1053944578930204810) (lf 62128917192777) (lf 68727329415253)) (node (lf 5570224147) (lf 133602810945683) (lf 1777753) (lf 3416479)) (node (lf 50029859659787) (lf 12550824091) (lf 106390194929471084095537232) (lf 3342667)) (node (lf 123705863954577) (lf 15638143177) (lf 129207851638955) (lf 3473779))) (node (node (node (lf 43433863553039) (lf 1753174) (lf 43433863553039) (lf 43433863553039)) (lf 15906218125) (lf 120410953392339) (lf 1117027414004367540)) (node (lf 116560313360530) (lf 12685058227) (lf 136904298930391) (lf 3440927)) (node (lf 6862900449933387776138) (lf 1532087) (lf 16242262243) (lf 3490135)) (node (lf 56628003266567) (lf 113813212455051) (lf 13429788193594314162220) (lf 3391869))))) (node (node (node (node (node (lf 141838208024582) (lf 3441023) (lf 141838208024582) (lf 141838208024582)) (lf 127005875314855) (lf 120410416439435) (lf 139104127639725)) (node (node (lf 43432789794823) (lf 1966192) (lf 43432789794823) (lf 43432789794823)) (lf 1360113478899417126) (lf 133604958691475) (lf 13872528070710125199416)) (node (lf 3691241495) (lf 12685058197) (lf 1117012018962530504) (lf 3195173)) (node (lf 33537319477275) (lf 1433759) (lf 1612345848116297798) (lf 3473755))) (node (node (node (lf 10134610055) (lf 102265050841116) (lf 10134610055) (lf 10134610055)) (lf 7046897705) (lf 13758980237) (lf 13577380161132188794928)) (node (node (lf 96217938911367) (lf 131956025983066) (lf 96217938911367) (lf 96217938911367)) (lf 62125695688749) (lf 6241820693) (lf 14020102025498824900700)) (node (lf 118209782210711) (lf 12282290327) (lf 53332555817037) (lf 3244337)) (node (lf 18144022454287) (lf 12027664488512367419398) (lf 66527500754985) (lf 3342691))) (node (node (node (lf 2885804043) (lf 126454441230366) (lf 2885804043) (lf 2885804043)) (lf 58827831861259) (lf 13893157006) (lf 134706483716307)) (node (lf 88520417992841) (lf 63225878454323) (lf 12617996333166656798742) (lf 8658034801)) (node (lf 17044376608779) (lf 33539064422427) (lf 6510338079) (lf 3309885)) (node (lf 1318945) (lf 1646665) (lf 1117020816129196200) (lf 3539307))) (node (node (node (lf 86321394720907) (lf 1523770) (lf 86321394720907) (lf 86321394720907)) (lf 4094042157) (lf 63227757764691) (lf 13724936101522781667380)) (node (lf 14161191059) (lf 1089973376620331187) (lf 8120901719) (lf 3383707)) (node (lf 85232590957988797898440714) (lf 33539064438813) (lf 15101264032) (lf 3490127)) (node (lf 160532187676712) (lf 50033081294923) (lf 129207784521898) (lf 3277173)))) (node (node (node (node (lf 9799024774) (lf 85771570872336) (lf 9799024774) (lf 9799024774)) (lf 127005875298439) (lf 1053955576194228362) (lf 132507057627309)) (node (node (lf 81605370723237347941498886) (lf 117661569302606) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 97318524510375) (lf 133605361344659) (lf 136905641238713)) (node (lf 30238650327059) (lf 31339772796967) (lf 51133398212635) (lf 3326245)) (node (lf 85837127663781805736280076) (lf 1679561) (lf 128108608643271) (lf 3244381))) (node (node (node (lf 13355901063) (lf 123155772080156) (lf 13355901063) (lf 13355901063)) (lf 12416589993) (lf 44535523139655) (lf 132506990739632)) (node (node (lf 6420178585566483398790) (lf 131956428636256) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11216124826914660876304) (lf 16443416787) (lf 139104664527037)) (node (lf 963870386419851410) (lf 66524279136309) (lf 51133398294557) (lf 3359031)) (node (lf 10551960966121102983182) (lf 127007486189767) (lf 13282196222757367775272) (lf 3457383))) (node (node (node (lf 5033517067) (lf 138549069316126) (lf 5033517067) (lf 5033517067)) (lf 129204361732267) (lf 44535523123217) (lf 134156727894194)) (node (lf 792713258540826760) (lf 63225610002451) (lf 119311441649815) (lf 3187075)) (node (lf 50029725442067) (lf 1414163272302936090) (lf 6376054863) (lf 3195205)) (node (lf 6509830175) (lf 5973352521) (lf 59930564976683) (lf 3342701))) (node (node (node (lf 774704907479523466) (lf 123157785346106) (lf 774704907479523466) (lf 774704907479523466)) (lf 12684992683) (lf 63228026216531) (lf 136905641320629)) (node (lf 12013756563) (lf 4094074931) (lf 66526963769417) (lf 3244303)) (node (lf 120407060603027) (lf 139100906021045) (lf 63229100089443) (lf 3293523)) (node (lf 12081004712) (lf 58829174300683) (lf 62129722712109) (lf 3375481)))) (node (node (node (node (lf 4764852231) (lf 113259361976336) (lf 4764852231) (lf 4764852231)) (lf 1035927981128999046) (lf 5436448843) (lf 1974385)) (node (node (lf 87420906365063) (lf 131955220676686) (lf 87420906365063) (lf 87420906365063)) (lf 97318524477583) (lf 1089990970819895442) (lf 136905574121656)) (node (lf 47830836371463) (lf 1396146674501730326) (lf 12765570287405265141786) (lf 3162411)) (node (lf 6936696433977169445004) (lf 1630279) (lf 127558852821158) (lf 3440993))) (node (node (node (lf 4899086345) (lf 138548935098396) (lf 4899086345) (lf 4899086345)) (lf 15637749897) (lf 12322848423588720623686) (lf 1990771)) (node (node (lf 1187857) (lf 128658296356966) (lf 1187857) (lf 1187857)) (lf 132503030849681) (lf 16443416725) (lf 16980476092)) (node (lf 5973155863) (lf 8120639529) (lf 68725987057741) (lf 3506487)) (node (lf 88521357615247) (lf 127008023109831) (lf 132506789404841) (lf 3211625))) (node (node (node (lf 10403045515) (lf 113261912113206) (lf 10403045515) (lf 10403045515)) (lf 129205167022219) (lf 62128917192781) (lf 68727597867123)) (node (lf 1812111379) (lf 11289920815357093109778) (lf 118761685926038) (lf 3293443)) (node (lf 32437673615379) (lf 103916399648939) (lf 53332555800657) (lf 3162439)) (node (lf 6509830161) (lf 14564270279) (lf 1630361895557480490) (lf 3482023))) (node (node (node (lf 25839664226311) (lf 136351925076026) (lf 25839664226311) (lf 25839664226311)) (lf 15906250925) (lf 12470404365078758055954) (lf 139104933028021)) (node (lf 1946329107) (lf 7852204085) (lf 123709622509781) (lf 3490077)) (node (lf 120407194820747) (lf 139100905906333) (lf 133606435250403) (lf 3408215)) (node (lf 56628540153895) (lf 12175328519691929477130) (lf 68727060930605) (lf 3187075)))) (node (node (node (node (lf 79187223900077411688054791) (lf 128652524994576) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3825541159) (lf 7315529805) (lf 70926084186193)) (node (node (lf 113811198713999) (lf 136353804124246) (lf 113811198713999) (lf 113811198713999)) (lf 11745452175) (lf 7852433491) (lf 1121530463204868280)) (node (lf 118208171532435) (lf 12416639143) (lf 14698561690) (lf 3440943)) (node (lf 846763051944411276) (lf 56630687948871) (lf 66528037642343) (lf 3162467))) (node (node (node (lf 109962438246537) (lf 113260301500446) (lf 109962438246537) (lf 109962438246537)) (lf 58827831877675) (lf 113813078204559) (lf 1666395641519816786)) (node (node (lf 44533509529617) (lf 136355146301546) (lf 44533509529617) (lf 44533509529617)) (lf 1080961229026328744) (lf 48934106587159) (lf 25636634718)) (node (lf 10330573028833030750228) (lf 136351858458792) (lf 105181121517887267174711324) (lf 3473723)) (node (lf 87421577519247) (lf 1035945575865450695) (lf 136905372803241) (lf 3391851))) (node (node (node (lf 13624369291) (lf 126456051843126) (lf 13624369291) (lf 13624369291)) (lf 1417261) (lf 53331750363153) (lf 68727329415221)) (node (lf 3422773267) (lf 133603213631667) (lf 53332287348821) (lf 3449251)) (node (lf 50031738740763) (lf 846779546229620890) (lf 106390194929471084095537184) (lf 3359055)) (node (lf 123705863938193) (lf 14564270217) (lf 129758144512202) (lf 3506547))) (node (node (node (lf 25840603750411) (lf 1785946) (lf 25840603750411) (lf 25840603750411)) (lf 1433647) (lf 133605092925651) (lf 1135041812513849524)) (node (lf 1237015) (lf 12148170901) (lf 136903762043081) (lf 3473695)) (node (lf 8043618172539944263826) (lf 1532079) (lf 1892455) (lf 3539287)) (node (lf 56628540137479) (lf 129207314784459) (lf 139104396091627) (lf 3416479))))) (node (node (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (lf 127004935774343) (lf 129206509461643) (lf 130307900154029)) (node (node (lf 43433863536647) (lf 1982578) (lf 43433863536647) (lf 43433863536647)) (lf 1360113478899417102) (lf 133605361377491) (lf 13872528070710125068344)) (node (lf 5838725143) (lf 16443220149) (lf 1117015867454554312) (lf 3227941)) (node (lf 51129237069837) (lf 102266796621982) (lf 1612345848116297766) (lf 3490139))) (node (node (node (lf 11208351879) (lf 1277980) (lf 11208351879) (lf 11208351879)) (lf 11879653543) (lf 15906480269) (lf 13577380161131920359472)) (node (node (lf 113810124955783) (lf 136354072559706) (lf 113810124955783) (lf 113810124955783)) (lf 62125695688745) (lf 7852433429) (lf 14020102025498824900668)) (node (lf 118209782145159) (lf 828762948696850582) (lf 68725987057755) (lf 3162419)) (node (lf 18144022421519) (lf 12027736546106405347334) (lf 66528037642313) (lf 3359079))) (node (node (node (lf 5033287691) (lf 128653464518686) (lf 5033287691) (lf 5033287691)) (lf 10994520702001000833034) (lf 113813011087502) (lf 134706483716275)) (node (lf 97317584773263) (lf 63225475784723) (lf 12617996332616565440534) (lf 8658034785)) (node (lf 32437673631771) (lf 32439015923739) (lf 6376087639) (lf 3350935)) (node (lf 2214846493) (lf 5436416071) (lf 1117024664621220008) (lf 3178861))) (node (node (node (lf 112709673787531) (lf 113262180548666) (lf 112709673787531) (lf 112709673787531)) (lf 7315267629) (lf 47834460741651) (lf 13724936103172250435636)) (node (lf 10403111059) (lf 1089971177462849682) (lf 66526963769429) (lf 3522823)) (node (lf 87421711769747) (lf 68723570860077) (lf 1843360) (lf 3539279)) (node (lf 1417385) (lf 58829174317131) (lf 1941613) (lf 3309941)))) (node (node (node (node (lf 1105927) (lf 86871082516496) (lf 1105927) (lf 1105927)) (lf 819750800968704134) (lf 1053962173263995018) (lf 1080994218401956012)) (node (node (lf 87420906365067) (lf 123159127523406) (lf 87420906365067) (lf 87420906365067)) (lf 11879702699) (lf 1089990970954121427) (lf 136905641107641)) (node (lf 47830836371475) (lf 30239992635415) (lf 12765570287955625001034) (lf 3211559)) (node (lf 88521223397517) (lf 1745097) (lf 128108608643239) (lf 3318163))) (node (node (node (lf 13356032135) (lf 126454307012636) (lf 13356032135) (lf 13356032135)) (lf 11879653513) (lf 44535523139599) (lf 16175169712)) (node (node (lf 7600842263877932630150) (lf 133055940280416) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 97318524526737) (lf 14295916693) (lf 16980541676)) (node (lf 963870385950048390) (lf 66524279136297) (lf 68725718605853) (lf 3408183)) (node (lf 10551960966121102950414) (lf 113812943986823) (lf 13282196226605859799080) (lf 3506535))) (node (node (node (lf 10403029131) (lf 1425454) (lf 10403029131) (lf 10403029131)) (lf 129205167038635) (lf 62128917192783) (lf 134156727763122)) (node (lf 792721505079378060) (lf 63225878437907) (lf 118211661586583) (lf 3195139)) (node (lf 32437539397643) (lf 1414162721943142426) (lf 6376054815) (lf 3227973)) (node (lf 53328528793617) (lf 7047094345) (lf 1630362445917470794) (lf 3285391))) (node (node (node (lf 918828891648401546) (lf 126456320278586) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906218155) (lf 50033618214931) (lf 139104664576213)) (node (lf 14161240211) (lf 3557187605) (lf 6510288969) (lf 3522833)) (node (lf 120407060603019) (lf 139100906021037) (lf 194620672491619) (lf 3342675)) (node (lf 1368103) (lf 58829979607051) (lf 68726792478797) (lf 3424633)))) (node (node (node (node (lf 2617434119) (lf 119856431841296) (lf 2617434119) (lf 2617434119)) (lf 1035927981531652230) (lf 6241755211) (lf 70926084186217)) (node (node (lf 96216999387271) (lf 138552290541646) (lf 96216999387271) (lf 96216999387271)) (lf 11879702671) (lf 1744981) (lf 136905573990584)) (node (lf 47832447049751) (lf 1396146124410372118) (lf 120410684874907) (lf 3309867)) (node (lf 720662262378037388) (lf 47834058006599) (lf 127558852591782) (lf 3490145))) (node (node (node (lf 92918464454791) (lf 100066161770526) (lf 92918464454791) (lf 92918464454791)) (lf 1400875) (lf 12322848423588720623630) (lf 64329148555315)) (node (node (lf 26940249612303) (lf 131956831289446) (lf 26940249612303) (lf 26940249612303)) (lf 132503030833297) (lf 1098997070630109332) (lf 139104597409980)) (node (lf 3825377289) (lf 136901614297269) (lf 68725987057693) (lf 3522871)) (node (lf 10805829787) (lf 118211393151111) (lf 136904835915977) (lf 3309929))) (node (node (node (lf 11476787339) (lf 117659958689846) (lf 11476787339) (lf 11476787339)) (lf 837765199746654346) (lf 53331750395921) (lf 66528306159701)) (node (lf 3422724115) (lf 133602945179827) (lf 118761685827734) (lf 3326211)) (node (lf 50029859659795) (lf 103916399648923) (lf 70925010313297) (lf 3342663)) (node (lf 88521357631633) (lf 15638012103) (lf 130307900334283) (lf 3391859))) (node (node (node (lf 25840603766799) (lf 138550948364346) (lf 25840603766799) (lf 25840603766799)) (lf 12684992653) (lf 12470512451469814947858) (lf 139104664330421)) (node (lf 99516339626131) (lf 7852236853) (lf 136903762043093) (lf 3359007)) (node (lf 120409073901723) (lf 851282596235411612) (lf 15705358563) (lf 3424599)) (node (lf 30239724199943) (lf 120410416455883) (lf 13429734148749316948012) (lf 3219847)))) (node (node (node (node (lf 9597689991) (lf 131951059927056) (lf 9597689991) (lf 9597689991)) (lf 7046766631) (lf 5436448781) (lf 62129454063665)) (node (node (lf 96217938911371) (lf 123159932829786) (lf 96217938911371) (lf 96217938911371)) (lf 11745419407) (lf 6241853525) (lf 2072701)) (node (lf 118209782145171) (lf 12416639127) (lf 14698496154) (lf 3457327)) (node (lf 846764701413179532) (lf 47834057990151) (lf 62129454243913) (lf 3228003))) (node (node (node (lf 1138699) (lf 117658348077086) (lf 1138699) (lf 1138699)) (lf 32438747488267) (lf 13893189830) (lf 1666395641519816754)) (node (node (lf 82208726765350394861289480) (lf 138554169589866) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1466419) (lf 48934106488855) (lf 8658067577)) (node (lf 10330573028833030750216) (lf 1531963) (lf 6510338139) (lf 3506491)) (node (lf 10671579287) (lf 963883583378350214) (lf 132506789159081) (lf 3441003))) (node (node (node (lf 13624500363) (lf 128655075131446) (lf 13624500363) (lf 13624500363)) (lf 3288703019) (lf 62128917192721) (lf 68727597867093)) (node (lf 5570256915) (lf 133602945163411) (lf 53332287348809) (lf 3482023)) (node (lf 50031738707987) (lf 1548349) (lf 106390194929471084095471648) (lf 3408207)) (node (lf 88521290514576) (lf 15638012041) (lf 129758144512170) (lf 3539315))) (node (node (node (lf 43432789794827) (lf 1835104) (lf 43432789794827) (lf 43432789794827)) (lf 26941189349391) (lf 118211795902611) (lf 1135043461982617780)) (node (lf 2080563219) (lf 16443154611) (lf 136904298930389) (lf 3490079)) (node (lf 8043618172539944263818) (lf 1532063) (lf 57731273482311) (lf 3359067)) (node (lf 10847144907794660253702) (lf 120410282221707) (lf 132507057873101) (lf 3359103))))) (node (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 129207314768011) (lf 139104396091597)) (node (node (lf 43433863667727) (lf 2031736) (lf 43433863667727) (lf 43433863667727)) (lf 1360113478899384334) (lf 120410953375891) (lf 13872528070709319761976)) (node (lf 5838659591) (lf 16443154581) (lf 1794139) (lf 3260709)) (node (lf 51131384569883) (lf 630857) (lf 1612345848116068390) (lf 3539291))) (node (node (node (lf 13355835527) (lf 113260167282716) (lf 13355835527) (lf 13355835527)) (lf 12416524455) (lf 129756131049612) (lf 132507057856689)) (node (node (lf 113811198697607) (lf 138553095848026) (lf 113811198697607) (lf 113811198697607)) (lf 62125695688721) (lf 102762974726248130400632852) (lf 14020102025498824769596)) (node (lf 819742003734659206) (lf 1515577) (lf 53332555816989) (lf 3277107)) (node (lf 17044242358287) (lf 12027736550504451858438) (lf 66528037642281) (lf 3408231))) (node (node (node (lf 2885902347) (lf 131951999451166) (lf 2885902347) (lf 2885902347)) (lf 10994736874783114616842) (lf 53331750412365) (lf 133605898215603)) (node (lf 97317584773261) (lf 32439284424723) (lf 119311441748167) (lf 8657969249)) (node (lf 50029859676187) (lf 1414163272303001642) (lf 6376087631) (lf 3547567)) (node (lf 53328528793629) (lf 5973286983) (lf 1925227) (lf 3244397))) (node (node (node (lf 95118293082253) (lf 117660227125306) (lf 95118293082253) (lf 95118293082253)) (lf 7315365933) (lf 63228026200147) (lf 139104933028083)) (node (lf 12013723795) (lf 1482805) (lf 6510288981) (lf 3244301)) (node (lf 87421711769739) (lf 68723570860061) (lf 15101264032) (lf 3162451)) (node (lf 1482921) (lf 58829979639883) (lf 68727060930667) (lf 3342709)))) (node (node (node (node (lf 1543626759) (lf 102264245534736) (lf 1543626759) (lf 1543626759)) (lf 1035927981531660455) (lf 1053962173398212746) (lf 1135037413930401964)) (node (node (lf 96216999387275) (lf 126457662455886) (lf 96216999387275) (lf 96216999387275)) (lf 97318524510351) (lf 981902380739747986) (lf 136904835801273)) (node (lf 47832446984211) (lf 1396146674501828646) (lf 12765570287955625000986) (lf 3309863)) (node (lf 103914654638235) (lf 1745101) (lf 128108608413863) (lf 3375457))) (node (node (node (lf 7305658333200028598407) (lf 131951865233436) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637815465) (lf 44535523106831) (lf 16175136944)) (node (node (lf 7600842271574581174410) (lf 136354475212896) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 132503030849709) (lf 16443449557) (lf 139104597409980)) (node (lf 963870386419851398) (lf 8120639543) (lf 68725987057749) (lf 3424567)) (node (lf 10551960965571011592206) (lf 127008023060679) (lf 136905372803303) (lf 3539303))) (node (node (node (lf 11476770955) (lf 102266795671606) (lf 11476770955) (lf 11476770955)) (lf 129204227498123) (lf 53331750412305) (lf 133605831098546)) (node (lf 792721505079378056) (lf 11289668611578937106450) (lf 118761685926086) (lf 3227907)) (node (lf 50029725442059) (lf 12685107379) (lf 6375989279) (lf 3293509)) (node (lf 2214830097) (lf 5436416009) (lf 1630362445917470762) (lf 3375473))) (node (node (node (lf 918828892453707914) (lf 128655343566906) (lf 918828892453707914) (lf 918828892453707914)) (lf 12685025453) (lf 63227757748243) (lf 139104664576181)) (node (lf 14161436819) (lf 7852171315) (lf 8120967257) (lf 3522841)) (node (lf 120409073885339) (lf 139100906021021) (lf 194621209362531) (lf 3391829)) (node (lf 30239724216359) (lf 12175256455500821782538) (lf 68726792478765) (lf 3449251)))) (node (node (node (node (lf 4764917767) (lf 123154966773776) (lf 4764917767) (lf 4764917767)) (lf 1384489) (lf 7315497035) (lf 62129722695761)) (node (node (lf 113809185431687) (lf 119861129461846) (lf 113809185431687) (lf 113809185431687)) (lf 11745452199) (lf 5973385299) (lf 1121530463204868280)) (node (lf 47832446984199) (lf 12416639155) (lf 14698561738) (lf 3359023)) (node (lf 846764701413228692) (lf 56630151028807) (lf 127008761233574) (lf 3514795))) (node (node (node (lf 92368641532038) (lf 102265185058846) (lf 92368641532038) (lf 92368641532038)) (lf 32438747504683) (lf 12322848423588720590862) (lf 64329148424243)) (node (node (lf 44532435656719) (lf 133056342933606) (lf 44532435656719) (lf 44532435656719)) (lf 132503030800529) (lf 1761367) (lf 139104597409980)) (node (lf 5973155873) (lf 136901614297257) (lf 68725718556701) (lf 3359035)) (node (lf 10805829783) (lf 127007486173319) (lf 136904835915945) (lf 3342697))) (node (node (node (lf 13624270987) (lf 119858981978166) (lf 13624270987) (lf 13624270987)) (lf 1053944579064430763) (lf 62127843418129) (lf 66528306159669)) (node (lf 3422740499) (lf 133603213615283) (lf 118211594469526) (lf 3350935)) (node (lf 32437673615371) (lf 12550824107) (lf 53332287299617) (lf 3162443)) (node (lf 123705863954589) (lf 13490512009) (lf 130307900137643) (lf 3424627))) (node (node (node (lf 43432789811215) (lf 1687630) (lf 43432789811215) (lf 43432789811215)) (lf 15906349229) (lf 12470512453668838203410) (lf 1135043461982863540)) (node (lf 117108525670547) (lf 12416622771) (lf 123709622509769) (lf 3408159)) (node (lf 120409073868947) (lf 1135011022429913260) (lf 16242229475) (lf 3473751)) (node (lf 56628540203047) (lf 129206509478091) (lf 13429788191944845393964) (lf 3375485)))) (node (node (node (node (lf 11208302727) (lf 86871887822876) (lf 11208302727) (lf 11208302727)) (lf 3825606697) (lf 7315628109) (lf 13577380161132188991568)) (node (node (lf 113810124955787) (lf 126458467762266) (lf 113810124955787) (lf 113810124955787)) (lf 792729753094504590) (lf 7852466261) (lf 68727329366077)) (node (lf 100615985488007) (lf 12282388647) (lf 120410617757850) (lf 3506479)) (node (lf 1302559) (lf 56630151012359) (lf 62129454243881) (lf 3260771))) (node (node (node (lf 1006739467) (lf 119857371365406) (lf 1006739467) (lf 1006739467)) (lf 58827831894059) (lf 113813011087502) (lf 1666395641519685682)) (node (node (lf 82209907429036952849072140) (lf 138554706460786) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 32439284441139) (lf 12617996333166656897094) (lf 8658067569)) (node (lf 1269787) (lf 33539064487979) (lf 6510338135) (lf 3522875)) (node (lf 10671579279) (lf 1035941177416278150) (lf 136904835670185) (lf 3457387))) (node (node (node (lf 7453250302387237781643) (lf 136351656640566) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094009387) (lf 1728595) (lf 68727597867061)) (node (lf 5570453523) (lf 133603213598867) (lf 66526963769431) (lf 3514795)) (node (lf 50031738707979) (lf 33539064504349) (lf 106390194929471083827036192) (lf 3440975)) (node (lf 123156108132496) (lf 1044953874296258696) (lf 1062978719843958954) (lf 3178869))) (node (node (node (lf 43433863536651) (lf 1884262) (lf 43433863536651) (lf 43433863536651)) (lf 26941189316623) (lf 133605361361107) (lf 2039929)) (node (lf 5838659603) (lf 12685090997) (lf 136904298930377) (lf 3522847)) (node (lf 8043618172539877081226) (lf 1499311) (lf 57731273482279) (lf 3391835)) (node (lf 10847144912192706764806) (lf 129206375243915) (lf 132507057873069) (lf 3383707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2132461c485099d 0x10ca462c811054e 0xa12463c44d0a82 0x1ffc3d248c980ea) (w 0x1bd63ff86f49197 0x6a2466c7ef0e35 0x15405548cf82b6 0x234e04d844091a3)) (q (w 0x21aa46ac7ef0fd9 0x15cc2c848d782b6 0x1c5e3ff871691b3 0x1fb43c9c7ef0f25) (w 0x166c34047ed8abe 0x237637a878e91b7 0x237e37187fd0d75 0x1ff2470c7ff0fd5))) (q (q (w 0x1aec3c787fd8ffe 0x1faa472c55f11c7 0x166c46d85831196 0x23a63ff873691cf) (w 0x1624475c6dd0f55 0x1ff63fe87ea91db 0x236e46d88ef8d76 0x145a470c8e10e55)) (q (w 0x8a42e248f18802 0x23d6011844291e7 0xed41c883f90015 0x1ffc3e748f78752) (w 0x23ee37086fe91f3 0x1f1a47ec2350bb9 0xe242fb874d0fd2 0x23fe0fb82828bef)))) (q (q (q (w 0x1f3a480c6430bb5 0x201c35d47178e2e 0x1aec37088089207 0x1f4c37d46ff8dfe) (w 0xe4c22149058e3a 0x11740e9855e920f 0x2c245840c9213 0x24360ad81aa9217)) (q (w 0x2a487c23f0509 0x1fcc392491185be 0x1c960f182d10e02 0x1a92489c3010cf9) (w 0x197e35e865f06c2 0x169e15285a70c41 0x6aa3d2c8f90f49 0x40c0d648f9920a))) (q (q (w 0xbdc17049158396 0x24662fd8628922f 0xe243c587e90e99 0x199c32645398a72) (w 0x24762fd85da9237 0x247e444836f10c5 0x1e52490c5b90d21 0x1f4c3b047958f2e)) (q (w 0x1d8e3cb87628ec3 0x1b6c397471f8e3e 0x248e46e855c8db7 0x24960b5816d0015) (w 0x1df63c787ff0ef9 0x1ce2493c6df0e79 0x249c3c249298ff6 0x5940b3800a924f))))) (q (q (q (q (w 0xe2436b87509257 0xecc21e492d8e16 0x200e40186ba925f 0x1472498c40310ed) (w 0x1b7438e493387ea 0x21f429f8878926b 0x5f4004817a926f 0x20ec2a6888a82f7)) (q (w 0x20e42a6887882fb 0x153c2a5883c9117 0x5cc005417d82fa 0xd2249dc1711273) (w 0x1b7c399493d857a 0x24fe3f787748e67 0x250e26189418df2 0x1be23b8c7ff0ee1))) (q (q (w 0x1f4c40249458db6 0xa1c38ec6bb0e3a 0x1c863708720928f 0x1d7a4a4c77b050e) (w 0x137c42f494b927e 0x1e3a4a6c85910aa 0x1fec3fc47718ee2 0x1b7e36f86fc929f)) (q (w 0x1c2a37ec7490711 0x146a36bc1e30dae 0x199c34a470b81d2 0x254e266844492a3) (w 0x2a4aac48709a5 0x2a4abc877013e 0x24a4396495981d6 0x192a4adc3150692)))) (q (q (q (w 0x1ffc3ad495d8cce 0x1fec3bf475b8f1e 0x221a4afc7730fff 0x199c34849618d7a) (w 0x2596361888692c7 0x10dc4b3c7610df5 0x25ae303862c92d3 0x25b643e86c5110d)) (q (w 0x1cba4b7c8eb0eed 0xc4c143872f919a 0x10f402b80aa919b 0x250c0d649718886) (w 0x25d63f7875e92e7 0x22124bbc4030a2d 0x166c2c3497988d6 0x25f62b5884492f7))) (q (q (w 0x25fe14389050359 0xfdc12586050bbd 0x260630586288bbf 0x260e11282290c5d) (w 0x6b2403c797100d 0xf6431749858dfe 0x262636e87d0930f 0x20ac458852d1139)) (q (w 0x9ac13b85e09057 0x262e1db84429163 0x26361b3823f0695 0x1f5a4c7c45f0a3d) (w 0x8ac15c49918fde 0x26561da802e9327 0x1cb24cbc4790721 0x1a1a4ccc7d50ff6)))))) (q (q (q (q (q (w 0x46c005499b8fd6 0x1cbc187499d8242 0x1cbe164823f0512 0x1c044cfc7f30d91) (w 0x9044d0c1e30006 0x13bc34249a38472 0x269e3298848934b 0xa224d4c7fb0fa9)) (q (w 0x1fec3d349ab847e 0x269c42547d58faa 0x1b2c3648002934f 0x47c08c800a8d93) (w 0x47e01584428233 0x1a1a365c6530c7d 0x1c624d6c31311c2 0x5d428d47198ff6))) (q (q (w 0x26c6072800a935f 0x1b8439f49b38046 0x1cfe19789a48dc3 0x1fda4d2c1f70b11) (w 0x1b7439849b591d2 0x16402d85e28e63 0x26e62008444936f 0x26ee02a80570bc5)) (q (w 0x18924cdc59b1335 0x17724dec45d054e 0x194435649bf8bf6 0x19441ae86b09383) (w 0x27162fd86ac9387 0x27024e3c1f70e5d 0x1ac24e4c63b0bca 0x5dc28d49cb8ca2)))) (q (q (q (w 0x273e3e987be939b 0xc1435649d18e76 0x1cc43d549d38d66 0x1eae16483488e63) (w 0xd2a4eac23f0ba1 0x1ab24e8c5d113a2 0x1fec3dd49d78bca 0x276e2b585d293b3)) (q (w 0x1ef24eec5e50d65 0x17343ebc7d70fde 0x1b841a349df8c76 0x278e2d8862893c3) (w 0x1eea38bc7170509 0x174c14287198e32 0x27960fb830e8f77 0x1d9e3a487f30ecd))) (q (q (w 0x1d5a4f3c6510d09 0x100428f47578fe6 0x222c054884c93d3 0x27b60f6831293d7) (w 0x145c28e80ed1271 0x27c6445802d13df 0x21ec2a588770802 0x100421e88790a8a)) (q (w 0x151443d854b10ee 0x10f443b49f390f2 0x27de43c854b13eb 0x21e42a289f110f5) (w 0xcbc44349f193ee 0x27e6359888893ef 0xd741b389fb8bca 0x110a4fec34b0ba2))))) (q (q (q (q (w 0x21e42a58877005a 0xe441d5859093ff 0xfd448584810af2 0x8a428d84030016) (w 0xe041c1820d042a 0x27cc44589ff1276 0x21ec2a5887713e2 0x1eea240c8790a8a)) (q (w 0x16444418569118a 0x218c1148983047e 0xe041be8215041a 0x29404c89eb0876) (w 0x222c24080710152 0x220443c854b10ee 0x12064f883e113e6 0x134c1d484f30721))) (q (q (w 0x2c24387bb89ae 0x152443d840307ea 0x100c43d490b9072 0x47441c800b0a92) (w 0xe0448549eb8246 0xefa485c48113d6 0x135c26989eb87a6 0x27ce1c0883893e3)) (q (w 0x242c43b89ff8a9e 0x27ce2a189f29217 0x280627b83a909a9 0x1eec1c884a90ac1) (w 0x242c43e4a039402 0x110c43b490b93e6 0x9401689ff13e7 0x147a485c90b140b)))) (q (q (q (w 0x179c3114a07890a 0x1fbe3f787a89413 0x1102505c3b30889 0x283e28e8a0d80a6) (w 0x284643b84870016 0x145a509c3a90721 0x20e42a4887b1422 0x242c50289ff0702)) (q (w 0xd9c412490b8902 0xa401684d693ff 0x281449d851e940b 0x110250ac87b1072) (w 0x145c43d4a178152 0x85450b88390a92 0x2866240892f1216 0x286e012802d087d))) (q (q (w 0x151c50a4a199432 0x120450c88770a9e 0x28661d4843c942b 0x255e43b80a512ad) (w 0x21ec50b85491071 0x24bc50d8a11042a 0x2854485848110ee 0x153c4f788389423)) (q (w 0x27be508854710f6 0x194c1ae86b11111 0x1ce434283490ca2 0x1cb437186d90fd6) (w 0x218c164830f0e56 0xcbc28e813f02ea 0x1ae426c84f9110e 0x20e4485885103da))))))) (q (q (q (q (q (q (w 0x21ec24288850a9e 0x120450a8a110a8e 0x27bc014802d09aa 0x255c22046d98902) (w 0x21dc41c84870e57 0x14f42a0854310f6 0x120450a86d910fa 0x1cb627985608db3)) (q (w 0x21f443d83f50722 0xe0c41c85430a92 0x12041d983a9042a 0x1ce601686d91216) (w 0x11e400583fd0721 0x8541d7851b090e 0x21ec016893b0706 0x21dc2a785471072))) (q (q (w 0x1b6448584810e72 0x27be1e984d28e73 0x28460b884870a35 0x21dc27983f50721) (w 0x20e42a1854f10fa 0x121c26b84cf0236 0x285639c86d90902 0xe441fb85790b21)) (q (w 0x135c114848908fa 0x20e4054899d041a 0x21ec2a3854910ee 0x2c39c890b142a) (w 0x286e24086d900ae 0x21f441c899d1401 0x141c29e85490812 0x28761c586d90902)))) (q (q (q (w 0x13dc41c854310f9 0x121c26b84cf0236 0x120450d8a1d10f6 0x1b6402b800b0e72) (w 0x286c14e82149437 0x151c4f942159216 0x85439c8a1510f6 0x153c4f9429d8016)) (q (w 0x286e10a8739142b 0x121c43e84f709a1 0x110c43b84090a82 0xe2c50d8839133a) (w 0x1b64240800b053a 0x158214ec2150e72 0x150443e84d189ee 0x85439c89f30902))) (q (q (w 0x1504498887a9437 0x1ce422149318a7a 0x133a10ac215143b 0xff41c8847909e6) (w 0x1ce4240854710f6 0xa74498887d1436 0x85443b429d8db2 0x9450e4215853a)) (q (w 0x1e4397429d842a 0x2044431884d1102 0xdf41c1832f07f6 0x22141c8888703b2) (w 0x121427b84f90382 0x281426a84790a2a 0x242c428848103da 0xa401287390db2))))) (q (q (q (q (w 0x21f42a78839042a 0x21dc2a3887b0a82 0x1ee44fe4215853a 0x8bc2e1429d8e6e) (w 0x220c240c6290c5a 0x1efc2e885e50bce 0xd9c1a5873b0dba 0x15940da888a8db3)) (q (w 0x6d42b246dd8f76 0x5ec29e872f90fa 0x21ea0bdc3f510f6 0xfdc1fd88770a8e) (w 0x13cc27b83908e6f 0x21f443c84d30e73 0x10242a0854b0a2a 0x21f23dcc05b10ee))) (q (q (w 0x151429e88791406 0x1cdc3dc840110f6 0x242e1c188388f73 0x153c2a0872f1071) (w 0x20e20bdc17b10ee 0x135c1da85431276 0x145436e893710fa 0x16c0bd840b081a)) (q (w 0xed426b417b8f72 0x5a4492888b0dbb 0x75c2b2472f8a2a 0x21f44fec839124b) (w 0x281643d853d0a92 0x1cbc41c854f10ed 0x20e2397ca0502d2 0x21dc207854f02ea)))) (q (q (q (w 0x1b74005440f80b6 0x14540ba81771116 0xdf441c4a0580b6 0x103c502887b0a92) (w 0x5ee3dc872f02f6 0x15e44e3859710fd 0xe4419787371102 0x13e427b84c7110e)) (q (w 0x11e403c88850ac2 0x218c4268851090a 0xe0c1c088110a36 0x21e40e081d906fa) (w 0x152c41c887d10f6 0x8542a785410a8e 0xf6c4ca440f82f6 0x23dc1c8800b09aa))) (q (q (w 0xfd42018479090e 0x21dc0bd82150a36 0x13fc1c84215881e 0x1cde1e983908e5f) (w 0x146c22185610952 0x5ec1fa8215126e 0x279a10ac40f10ee 0x222437186ad0fd6)) (q (w 0x221c36c829d065e 0x136427c83b3047e 0x5442b084431102 0x2144412842107ee) (w 0x75c5018863109a 0x7041be83830702 0x21e443e88391402 0x21ec2a2853d0a92)))))) (q (q (q (q (q (w 0x5ec2078877042a 0x15920bdc3e10d72 0x152441c82158372 0x222a14ec87b02f6) (w 0x15942b087390372 0xa760bd829d07ea 0x21ec41c848712ad 0x135c207c53d0a86)) (q (w 0x10ec14e893710fa 0xcea14ec17b0852 0x8540bd433b83ca 0x150443e854f1072) (w 0x14720bdc29d10ee 0x153c41c817b036a 0x5ec21f856510ee 0xa7611f8862842b))) (q (q (w 0x6e441c854f13e9 0x8560bd82150aca 0x21dc41c89570889 0x135c2a08543090e) (w 0x5ec10a893710fa 0x21dc0bd843c842b 0x85610a887b0a8e 0x1a4434c83010cf5)) (q (w 0x1b6607685168d73 0x110401380530016 0x1b8e43d821502f6 0x15823dcc17b0a2d) (w 0x85443d87b9098e 0x1b8c43b854b10f2 0x1ee61c088508dc7 0x5ec43d86e30a39)))) (q (q (q (w 0x15940dc84408dc7 0x20e42a3887702f6 0x1a12371c6e30a92 0x103c28f48f789c6) (w 0x20e41da893b0882 0x14f443d817b0a86 0x85443e854110ee 0x254a0bdc6e3126e)) (q (w 0x20e44ce8931013e 0x21f42a088770a86 0x24c40b9851f02f6 0x21f42a18839133a) (w 0x15ac440421582f6 0x159a371c87f081f 0x20e40bd81b7836e 0x1ce41fa843e9263))) (q (q (w 0x394005802b099e 0x153c28d88771366 0x8540bd899d1072 0x146c02d8516926f) (w 0x10fc43b4937926e 0x5cc02988390a9e 0x27242e6495380b6 0x153c0db8838932b)) (q (w 0x254c28e840310ee 0x5ec26484cd042a 0x8c50a4215926e 0x8544ce800b1072) (w 0x5ec49b84cd01d2 0x1cc63988312842b 0x152449849378b0e 0x85443d853d10fa))))) (q (q (q (q (w 0x254e32886909263 0x10fa4d9c2f70671 0x24c4265873907f2 0x267429e887d10ee) (w 0x20e408d854712ae 0x5ec10a887b0a92 0x1a5411885c0842b 0xe0c42644cb8d22)) (q (w 0x8540de888a9263 0x273c2e849c782f6 0x21ec4e3851a9393 0x271e10a88790a8a) (w 0x4b401589570885 0x100c08c89c701d2 0x151443d854b10ee 0x5ec10a888b10f2))) (q (q (w 0x5ec074872a8233 0x21e42a588771116 0x10fa395c119042a 0x6ee49d81bb0056) (w 0x5ec0dd872b0a3d 0x21ec2a588771116 0x46410a88790a8a 0x5ee38b86228233)) (q (w 0xe24001899f0e91 0xafc16389a08377 0x1c5e182867c842b 0x1aca395c92d03c5) (w 0x12bc356488b86ba 0x267e3608888925b 0x157a4e3c3d30779 0x121426949e788ba)))) (q (q (q (w 0x285623f851a940b 0x1a5250dc4010879 0x135a50ec6910462 0x49400549ef93de) (w 0x4140d44a1f823a 0x1fec37b4a218a9a 0x1aec3fe86849447 0x156a512c6530ffb)) (q (w 0x1ffc4004a2791c6 0x28ae35d850d1453 0x28b629e86c10a4a 0x28be1f183e90375) (w 0x134a518c5730c91 0x16c2054a3389f2 0x6b251ac51b0a2e 0x7aa51bc311128a))) (q (q (w 0x1ab417f8a3984ee 0x190251dc695143a 0x1a0251ec5d3068a 0x173251fc5990ca2) (w 0xf5c01c4a418bce 0x16bc31743d78042 0x130c3b8855e9487 0x1dfe511877e8ee3)) (q (w 0x288e0ad8511119e 0x291623684610375 0x1f4c402c8050d75 0x29262cc862e948f) (w 0x1e0a397c4fd0e5d 0x174c28687bf0fa6 0x23742af478387ce 0x1f4e0a281a88f7f)))))))) (q (q (q (q (q (q (q (w 0x166c27787ed0d0d 0x41427089428fdb 0xecc26b4a4b9442 0x293e2928510949b) (w 0x2946221802512e1 0x156a506c05b1419 0x1d62529c50f0efa 0xc1f886d50e8a)) (q (w 0x295e30085da94ab 0x2642214a5987ee 0x297616d864a94b7 0x297e2ce84590c3d) (w 0xc44399c7330ef1 0x298e4a2831094c3 0x156a532c5ff03d5 0x6b23bac7750f26))) (q (q (w 0x187a3c9c4c11282 0x250c0d44a67889a 0x164a534c1151287 0x157a535c2030b66) (w 0x8941084a6d8892 0x1aec403877894df 0x1bfc46748078986 0x29ce40086ba94e3)) (q (w 0x200253ac525144d 0x1fe635d87f90ff6 0x1d441c448018d46 0x29de3fb86a48ea3) (w 0x1f4253cc6ff0351 0x291e30f87d1948e 0x201a3bcc7970ef1 0x2412a4807822a)))) (q (q (q (w 0x202253ec2e114f7 0x1aec1a68a7f8dc2 0x2a0e202800a9503 0x202439ac7470e69) (w 0xcbc542c6bb0622 0xac2694a878212 0x9c21e4a89899e 0x238c2ac4a8b8882)) (q (w 0x2a3e1b38348951b 0xc52548c1c30ac9 0xefc2674a938e6a 0x13642674a959512) (w 0x2a2c1e04a978726 0xcdc34c4a99887a 0x2a7627c84ca9537 0x2a0254fc4f90ac1))) (q (q (w 0xbcc3314aa182b6 0x2a9608a81a89547 0xe243cd87f30e91 0x2a9e2cd85828e93) (w 0x16dc2c982270d31 0x16dc10185929553 0x19ac16a864a9557 0x28ee51d86b0955b)) (q (w 0x2a323a6c74d0711 0xb41de4a8d889a 0x2ac62c88aaf8b26 0x165a559c3b70b2d) (w 0x1a42479c59111e6 0x199c3564ab58b5e 0xd360ad834c956f 0xe4455cc3f71531))))) (q (q (q (q (w 0x2af61fd85169577 0x193255fc2290b81 0x1442560c66b05aa 0x14142674ac382b6) (w 0xe22563c393158b 0xbf433e474f8e9e 0x1a1a564c6490c9e 0x9942fb48ef91de)) (q (w 0x162410e85ac8bef 0x16ec0f54acb8b06 0x11b42308a2e959b 0x2b3e134862c88c3) (w 0x1e123b3c7670711 0x29fc35d47858f2e 0x2b4608a831094ff 0x102253fca7f0691))) (q (q (w 0x2b4e2ee85db00ba 0x1ab23d4c9750f51 0xf842ed49758cda 0x1aec514850e95ab) (w 0x2b5e1cd88c69453 0xd4e1a9826b04a9 0x18a256cc3b3099d 0x1dc4c24adb8b5e)) (q (w 0x2b7e03b81aa95bb 0x25a603b89690355 0x1cfa48ac5431229 0x1524467473f8d8a) (w 0x293e29e8a4e919f 0x169a484c6c71211 0x1b0c47345a78d86 0x279e36389e691cf)))) (q (q (q (w 0x29d23b8c53f0ee1 0x150c5254a758a7a 0x294e29e8a529497 0x1fb24b4c54f12d1) (w 0x1b4c00147ed8d8a 0x1b5636a80028da7 0xa366c6cd0005 0x1b4400146cf8d9e)) (q (w 0x6e372801a8007 0x78a368c70103c5 0x1c140f146e58e06 0x1c0e38381e28e03) (w 0xe220f1c70903c5 0x1dbc25343898e96 0x1aee40486ba894f 0x1bca253c7fb094d))) (q (q (w 0x1d1c37646f38f2e 0x1bbe3a386ee8ddb 0x1e6a00dc7470035 0x1fcc3a947058fe6) (w 0x1c263f987128e0f 0x1b92366c7f50d99 0x1fd41c446e58fea 0x1c4e3f4879c8713)) (q (w 0x1b3a3a3c7e90fc1 0x1fa438046cf8fd2 0x1d2e3f4874c8e03 0xa3a6c7cd0f3d) (w 0x1f3438140038f9a 0x1d4e3c6876a8e07 0x1d3a369c78d0da5 0x1d14388474f8f1a)))))) (q (q (q (q (q (w 0x1b563a286d48e23 0x288a3a2c54d1549 0x1b0453a476b8a92 0x1e360e58a4a8edf) (w 0x160a3cbc54d100d 0xee4247479b92de 0x18ba3cec0ef0016 0x183c13981e50b86)) (q (w 0x1e7e0a88a8e8b87 0x192a3e6c319122d 0x12023f0c48f01de 0x168c39547e98c0e) (w 0x1f4431147f38b42 0x1fd636987288fa3 0x10e23fdc3f51531 0x51c3a248079296))) (q (q (w 0x192c255864e9013 0x10e44b381aa92df 0x292e02b840c9447 0x183a53ac443087a) (w 0x183e314862f04e6 0x1ab435882770c19 0x44c08686d4951f 0x6ea570c1ad154b)) (q (w 0x188a571c39d072a 0xe3c2814ae59312 0x2ba636a87a295cf 0x1db2575c1db0ac9) (w 0x117c3264aed8daa 0x2bc607d81c095df 0x1732579c1471441 0x179c3e84af593b2)))) (q (q (q (w 0x16cc13782b88fa3 0x181c314862d0d66 0x2be61dc800a95ef 0x4fc57dc45f0a35) (w 0x135a57fc4c115fb 0x1fe43534b018772 0x2c162f286a29607 0x110a583c7850f59)) (q (w 0x2c2602b80050782 0x2c3654c8b0b881a 0x1a9c3cf86370a1d 0x178c13686108c6f) (w 0x1352588c5db161f 0x4242604b1381f6 0x2c5e012800a962b 0x28ba530c2c914c1))) (q (q (w 0x1ed2517c39d072a 0x17ec5694b198e9e 0x17d43a787c89637 0x2ba42b647c984ce) (w 0x17344e78776963b 0xf9c1cd856b097e 0x15c0054b1f88d6 0x2c8e1c989b89643)) (q (w 0x14545068a8b0015 0x2c9e0e48a20964b 0x7aa594c5e70c3d 0x1d541d24b2b85fe) (w 0x19c45474b2d8daa 0x2cc609f851a965f 0xf84599c13f0a39 0x2cde33886ac966b))))) (q (q (q (q (w 0x117c59cc3e10a2d 0x2cf62008b109677 0x134a59fc5af1561 0x54431b4b4188be) (w 0x14b428746378a5a 0xc143594b43828e 0xc161828678968b 0x3e23c0c9910f01)) (q (w 0x3860ce819901c2 0x18a20cec02709ad 0xc143594b478b32 0x1d9c23a43058d5a) (w 0x28ae1f38a2a9693 0x1d522d4c2230b51 0x15a43204b4b8daa 0x2d3e1c78504969b))) (q (q (w 0x7aa3e5c6d70f95 0xc125a8c2b7056a 0x179c3514b53925a 0x133c074849296ab) (w 0x16c42c84b5789aa 0x1b525adc3af16b3 0xebc5ab4b5d8106 0xebc2c84b5f871a)) (q (w 0x2d8e1ea862896c3 0x176a5b2c5731591 0x2a8c3434b678ae6 0x19b423d86489547) (w 0x2a8e551868096d3 0xb545b5c66f0c95 0x17ec3038a3496db 0x106420a843296df)))) (q (q (q (w 0x11400786d496e3 0x11da5b9c4370866 0x2dd625f84c301b2 0x5b45bbc4070a39) (w 0x1a042d4868496f3 0x2dee0b5800a8b53 0x1e2e3a5878b0a75 0x176a5bec7a10ad9)) (q (w 0xfca5bfc5fd07f6 0x2e0621b8433008a 0x1b525c1c4230191 0x4945804b8581fa) (w 0x2e1e1e985049603 0x47432684d7095e 0x2e2e243800a9713 0x187c312841f0bed))) (q (q (w 0xe4c26a45f78b36 0x107c20a85cc971b 0x2e4636b87b6971f 0x16c44f783230b29) (w 0x194c5aa4b93875e 0x165c1ea859296ab 0x2e5e5a38582972b 0x24062fd89011389)) (q (w 0x2d3a5ccc3b909a9 0x2d8c2674b4f8716 0x248e49181a89737 0x2e6c5cec3d91231) (w 0xb5c3254b9b8bf6 0x3b42484b9f8cde 0xfec55e8ba18a3a 0x4fc49e4ba3871e))))))) (q (q (q (q (q (q (w 0x12fa49ec51b0c9a 0x117c25f4ba58736 0xe2c2d8860e974f 0x2d0607d8b409753) (w 0x14725d5c45f0c7d 0x181c1824bad87c2 0x3b4205851c975f 0x2ec651a84910012)) (q (w 0x15725d9c1211731 0x1d5c37e4bb591c6 0x2c642d54bb79702 0x2ee6016820c9633) (w 0x26525ddc6070d59 0x146c28e845f07c2 0x164c5dc8590932b 0xebc27d84d49773))) (q (q (w 0xc9c26c8694977b 0x2ad425586b8977f 0xc6c5dc4bc18b5e 0xc6e2c98aa90d32) (w 0x145a5e1c5fd0c51 0x4342624bc588be 0x17f42ed4bc788de 0x2f2e2dc83909793)) (q (w 0x2f3627d84f50721 0x178c302805904a9 0x16d42c84bcf8bb6 0x2d862da8b6097a3) (w 0x2f4e29784db0ab1 0x2ac62c883d31561 0x2f561c685b90d71 0x1aca5d0cba10a2d)))) (q (q (q (w 0xc6a458c6031162 0xcd43494bd78b5e 0x1b4c3874bd98ce6 0x295e1fd8a568e1f) (w 0x2f6e339836b0d61 0x1f404186d50eb1 0xe6c5e384371702 0x200c4c8863a97bb)) (q (w 0x2f862cc859097bf 0x1a445f1c5990b0d 0x2f9e19a869497cb 0x180c5f4c3730d65) (w 0x2fb619b81ea97d7 0x16ec315822b0d31 0x19cc0f54bef8bf6 0x2fce13482b897e3))) (q (q (w 0x1ac41b8837303d5 0x2e962358ba497eb 0x193a5f3c66b17cd 0x15cc18d4bf78916) (w 0x2fe613b86b08637 0x3ac18b835905c1 0x2fee349864d05ee 0x145a5fec1030351)) (q (w 0xe3c2804bff8842 0x11345944c018716 0x19ac16b864c9653 0x301630486ae9807) (w 0x301e1c88607156d 0x1f843244c0988fe 0x18de1b386368fc3 0x2cf659e838f1741))))) (q (q (q (q (w 0x2a62605c3b30b21 0x23c2606c43d07a6 0xfd45d04c0f8952 0x304e1fb83909823) (w 0x160a60ac26d04a9 0x30661c98c178ad6 0x23d61da88f509a9 0xe44265c6710995)) (q (w 0x132e1c684ca9837 0x2a60ec4ab0721 0xfc260fc0970122 0x19921f8c6fd0eae) (w 0x308631d864105de 0x2c52611c4ab11e1 0x2cbc1c84b1589c2 0x30461c78c10984b))) (q (q (w 0x110a59bcb370721 0xecc49788f51642 0x2cf62008b3c9643 0x309e32d82c10c79) (w 0x130425f80170749 0x2c8407484d4874b 0xc12590cad90766 0x2d5a614c3910c02)) (q (w 0x1102615c38d0752 0x30b62f1805580aa 0xfdc5e44c2f880a 0x14740768b249793) (w 0x1a9a592c40111e2 0x7cc2c24c318ca6 0x4540d641f38b46 0x30d61f084409867)))) (q (q (q (w 0x198261bc3930b05 0x165261cc74f0fca 0x1c42204c3b8b32 0xbd424f8c38987b) (w 0x31062028440987f 0x310e244811d09a5 0x1a8a622c6690c91 0x110261fc6a9187e)) (q (w 0x10843144c4787ee 0x312e2d7892f1893 0xe4c19389ed0b29 0x31361fb843c93db) (w 0x313e1c885b90c1d 0x2ae218dc5af0635 0x24b41c84ab98716 0x314e2fd8b9d18a3))) (q (q (w 0x1aba62ac22b0c5d 0x110a62bc62d04de 0x292e1d9892f1496 0x170a62cc115119d) (w 0xbe417045c38842 0x3126624860e98b7 0xb3a2e1c5c30901 0x1d3c3f242cf8e4e)) (q (w 0x31762cc860e8e4f 0x11041c983f50b06 0xedc2224c5f8886 0x318e12185d298c3) (w 0x1652632c20b1565 0x124a633c20b076e 0x8942ca4c698952 0x16441ec88f298d7)))))) (q (q (q (q (q (w 0x31be3bc87da98db 0x7aa5d7c38f175d 0xeac5e84c718c12 0x31ce192838497a3) (w 0x1a4a63ac2250419 0x183263bc5b7066e 0xeb4221460d871e 0x31e623584c0875b)) (q (w 0x12fa63dc1650381 0x100c0054c7d88d6 0x414235879298ff 0x266e46f899a8f27) (w 0xae2493c9270695 0x18cc5ea4c81844a 0x320e27c8ba097ab 0xe2c1e98b9d14e9))) (q (q (w 0x321e3398694990b 0x28da644c6890d59 0x1b841a54c8b8206 0x181c6448628991b) (w 0xe442548a349913 0x1b6211806c991f 0x23ca648c1510a1d 0x3a40054c938ae6)) (q (w 0xed426a4c958052 0x3266277876e992f 0x1aa264dc5730bc5 0xed42214c9d86ce) (w 0x54c0ab86d4993f 0x5540ac86d29943 0x32961fb88d29947 0x31d6012829318e9)))) (q (q (q (w 0x1922653c2950c59 0x15cc654c4af0952 0x15e45fd851a9957 0x123a5fdc5af0b22) (w 0xbe43584cad8952 0x29560228a54995f 0x1ac236cc6d90a39 0x4144b94cb186e2)) (q (w 0x32ce5e1872e92e7 0x143265ac2010b25 0x2e923bec55b0efa 0x12fa403c39b100e) (w 0x140a4afc51312be 0x1c9c5514cb7895e 0x33411683d68e4f 0x9cc3594cb98192))) (q (q (w 0x8a41094cbb84de 0x2d9c2b98b0e8427 0x32f61ec8390961f 0x32fe2b98cab1562) (w 0x330616b866b0c95 0x18b2661c3e50ba1 0x5444c64cc584de 0x331e506800a931b)) (q (w 0x33260a385490355 0x2e5a665c3ab0721 0x25c2214b9791d6 0x194434b4ccd876a) (w 0x18ec4cc8312999f 0x1a4434c8651064e 0x133c64a84d49333 0x334e157862c99a3))))) (q (q (q (q (w 0x2a4e0c9c10c75 0xbf41704cd581ce 0x3366327864919af 0x193a66dc5ef0d49) (w 0xbf43274cdd890a 0x193a66fc4850c92 0x337e2428cdf05c2 0x16442cb82290419)) (q (w 0x1b7425484d499c3 0x2944c54ce3876a 0x2bc60388af099cb 0x30562f18c150bb5) (w 0x165238cc7190ba1 0xecc2cb4ce787b2 0x33ae1c9858899d3 0x3382676c3af0721))) (q (q (w 0x7c44d04cef8766 0x15ac31d41f183f2 0x33ce164863e99e3 0x33d61f085e50bc1) (w 0x18fa384c7090da1 0x1c841414cf79352 0x33ee164830e99f3 0x110a67ec3b30885)) (q (w 0xf5426a4cff898e 0xbfc19c4d0187b2 0x27aa681c695143a 0x27ae26b84d3004e) (w 0x165a5c6c4d91719 0x1352682c025004e 0x5a428e4d07875e 0x27764ee85d09a13)))) (q (q (q (w 0x183e30783d50885 0xd1a685c5af0b25 0x339a686c2bf06c2 0xf541e04d0f8756) (w 0x344e1e983c09a23 0x18a252ec66714b9 0x180c0f54d158b72 0x245c17b83570bba)) (q (w 0x1ac268bc695143a 0x3466333864b069e 0x32f648b8cbd0d25 0x19240778d171a32) (w 0x1ab268bc6670c96 0xdb43574d198c02 0x245c17b81eb0c06 0x345a68dc695143a))) (q (q (w 0x3bc68c8d1b1952 0x345e333864b0c92 0x794115862f0c21 0xe441ec86930672) (w 0x32f41ab8cc10bba 0x192c32480ef1a2e 0x10842f14cbd9952 0x11444b44cc18bba)) (q (w 0x25a6432880f106e 0x25a444486bf1501 0x159409f81c31106 0x14040be851d0196) (w 0xe4c1dc879d07ae 0x341410483830b2e 0xaf400582551516 0xb840f481e7046a))))))))) (q (q (q (q (q (q (q (q (w 0xef20bec0ef06ae 0x9446178ce1098e 0xa340be43d7800a 0xd5c17081e904aa) (w 0x17f42e083d701de 0x79c1c58421084a 0x3bc660835705c2 0x18b42cb85c082fb)) (q (w 0x954263828d052e 0x176c1fd83ff0fc2 0x79c0f4869302fa 0x33041ab82e1122e) (w 0x3bc68b8cbd0716 0x5f6654864b0c92 0xf5e03c80871019 0xf5c41d80751025))) (q (q (w 0x1e76043898487af 0x20424b4c1150981 0x73643e8839039a 0x213265ec3fb0a39) (w 0x51441349e593ca 0x156a432c8651076 0x17fc2ee4d1b8a6a 0x28744d986949a3b)) (q (w 0x10d20bec64b02fa 0xe6c21c4d1f889a 0x21da690c893116a 0x299a691c61f089a) (w 0x278435d4a678d8e 0x21dc043883893c3 0x349e36987149a4b 0x28c0054245848a)))) (q (q (q (w 0x2e541de4d29813a 0x34b62b985969a57 0x34be43f839b10f1 0x1ab2698c5730b25) (w 0x180c2ee4bf997f2 0x1acc33b4d338496 0x113c22e88928cef 0x149429388329a6b)) (q (w 0x34de2fd862a9067 0x34e636b87a30add 0x27c269dc3e70865 0x11f41c84d3d8912) (w 0x20a429a88a69a7f 0x199c35748339066 0x1dd63ba8c789a83 0x164a6a1c56b10b5))) (q (q (w 0x19445774d458b32 0x20ae419882a95df 0x20ce2698a89024d 0x34726a3c26d03d5) (w 0xf6455f4d498496 0x157255fc6930d2a 0x32a42b04d4b889a 0xc0417b864a9a9b)) (q (w 0x35462cd86209a9f 0x16f62de89830b25 0x10ca6a9c2b703d5 0x27126aac4bf1296) (w 0x18aa5a2c5fb168a 0x18246624d578b5e 0x35662c584ce998b 0x356e339836b0d5d))))) (q (q (q (q (w 0x31526aec9910c81 0x19c450e4c558b76 0x35862fd86ae9abf 0x14426b1c6730d59) (w 0x1ea42c14d6587ce 0x2d5c00383be8f53 0x179c5234d678926 0x2f346564a478d7e)) (q (w 0x8c41ec85c49ad3 0x8fc2e742318d1e 0x35b60e8881e9ad7 0x35be1ec83d311b1) (w 0x123a6b8c5b70b25 0x2a6b9c3bd000e 0xb540be4d758912 0x16c41c84d778c96))) (q (q (w 0x16d41c84d798bfa 0x35f602d817e9af7 0x1102191c32309a9 0x267c43e4d7f8802) (w 0x15ac4768804933f 0x138c27088ae91db 0x360e27788989b03 0x1f562c187d50c81)) (q (w 0x226e6c08d831135 0x360626783d51529 0x1924073832119ad 0x25bc654847b09a6) (w 0x31e4637864099af 0xe2c3074c6f88d6 0x360e2dd862e8c1f 0x1a625fec1c517f9)))) (q (q (q (w 0x2c626c2c4cf07aa 0xe0441b4b19872a 0x18043594d8786f2 0x214e04388529b13) (w 0x1b5242ac10510a9 0xe426c5c75100f6 0x7642b246758cea 0x1b6028806c9b1b)) (q (w 0x2822561c5491585 0x1af46184a098d7e 0x25a62a689689863 0x2d0a63cc54518f1) (w 0x153c56f4b438a92 0x2f4e29f8bd295bf 0x2e92486c5491219 0x15345e34ba58a8e))) (q (q (w 0x2bce0e28af2978f 0x352a619c54d1865 0x13ec6c24d4b8d8e 0x2ca63638b289b0b) (w 0x236a58cc39b1631 0x1af451248db8d86 0x1e0e2a38782944b 0x2a323fdc38b0ff5)) (q (w 0x15144af4a8d8d8e 0x1e4e2a4879292bf 0x25ca691c6c71a45 0x152c6aa49738a9a) (w 0x2b862a68ae09aab 0x2f72641c4fd1905 0x140584bdd8a9e 0x1c09740af815e)))))) (q (q (q (q (q (w 0x1b1c52f40b18256 0x4be3608bd28257 0x31f229fc53f1629 0x13ec6154a5f8a8a) (w 0x2f4e2a08d1e962b 0x2d52615c5411a95 0x15045464b558d86 0x28ae2a38a2a951b)) (q (w 0x2c7a403c54b100d 0x1b0c2fb4b1f8a96 0x25bc33e864a8bef 0x676011819c98fb) (w 0x347e002800702f1 0x2aba6a5c2b30c5d 0x1612557c8d90ae6 0x163c1094d8f8ad6))) (q (q (w 0xe6c2c34213805a 0x22541cd88b88b1f 0xefe1df84d49b23 0x20926c9c05d0881) (w 0x2e542e24d9583a2 0x166c4604d978b26 0x17412a4d999172 0x29126cdc5dd0bb6)) (q (w 0x11444464d9d8732 0xd9c618488d902e 0x177466086109b3f 0x34ae69585969b43) (w 0x22b444e8c791131 0x22b61f385129133 0xe26d1c3e70ba5 0x109403743dd87ba)))) (q (q (q (w 0x109604d80ca80df 0x30126d2c3330e55 0x4a2602c6090cee 0x12ac33d402b8056) (w 0x369e329885e8cf7 0x31826d4c59b0d05 0x40436a4c61814e 0x19de33b86ae9b57)) (q (w 0x31e26d6c4511411 0x183433c4daf89c6 0x30c2306c6b10cee 0x1a9a33cc6bd0ff2) (w 0x1fdc3fcc50f15de 0x2bbe48188df0f0a 0xcbc27181091359 0x36c61648310935b))) (q (q (w 0x281a5f6c33517d9 0x24326d9c05900ba 0x20a237fc0770dfe 0x6ac4868db5828a) (w 0x8fc38c890e9b6f 0x35ac3eb863c8e33 0x2ee23ebc2c90ad6 0x199c3494db98b5e)) (q (w 0x274611f89d09b77 0x24da6dac15b1b69 0x3ec269493783ee 0x36fe3628bb49b7b) (w 0x207a6e0c6c511c9 0x219a6e1c15102b6 0x21526e2c837020a 0x1c7c21a48558206))))) (q (q (q (q (w 0x33e435d471f850a 0x371e242851a99f3 0x2012511c54f1445 0x4541894dc98d7e) (w 0x2ff60a28bfc9b97 0xc526e6ccd509a5 0xbcc0f14dcf858e 0x19cc4b64dd18436)) (q (w 0x21c4bf4dd3933e 0x2d0e3bf8b4292ff 0x33ca44cc7791131 0x23144414cf388d6) (w 0x375e2f38d6a9bab 0xcea6ecc39b086d 0x249c288433b83d2 0x56c03a81aa924f))) (q (q (w 0x3776297874e9bb7 0x1d426efc25b1b41 0x178a6f0c5330a5e 0x13ac5364de3880e) (w 0x37762998ddc94db 0x2aca6f2c7a10add 0x540fe4ab38412 0x37a611b86d69bcf)) (q (w 0x1b5a41ec8551079 0x16126f5c32d0656 0x1c42214ded83ee 0x37c624589cc9bdf) (w 0x30d26f9c0971315 0x273c2e74df580e2 0x37e6292855c9bef 0x2ee26fdc4010db1)))) (q (q (q (w 0x100c64a4dfd844a 0x2442018440992b 0x38060ab86c89bff 0x35c2701c5af0d25) (w 0x38162b98d718402 0x37262f38df71b91 0x1782646cc8d0d75 0x123a703c5fd07ee)) (q (w 0x1442704c64f12de 0x1fe2705c6a90b96 0x37e23fcc94f0ffe 0x1b226fcc6bf08ba) (w 0x8d414f4e0d8222 0x3c1e581ba9c1f 0x107401f84a501a2 0x6a42ad855d0d4e))) (q (q (w 0x1fdc0c581890356 0x23a437986df0f2a 0x51429a83490e7a 0xfe360854306ce) (w 0x150c0ad85251245 0x16cc69b40d18d82 0x62e2938c908313 0x2eaa20ec49b0cc9)) (q (w 0x19444e244a58ca2 0x1bce33386b08a87 0x36a239ec3630da1 0x149c5da48e98d86) (w 0x2eae1c98be29247 0x16142c483c90b59 0x36a622f89e89a6f 0x384619681ef061d))))))) (q (q (q (q (q (q (w 0x384e14481a70629 0x1b44700c1531c01 0xd940fa81ef1c2b 0x2a041a38d0d1c26) (w 0x1aec37087350e42 0x385e19689a09c27 0x1612706c10b1c19 0x13ac2ac4e198ae2)) (q (w 0x278611f89e09c37 0x15b270ec72f0acd 0xe4270fc6d10e0a 0x10743204e218c0e) (w 0x15cc68b441d8c7a 0x389615082869c47 0x389e040807b0da5 0x16aa714c0ef05c1))) (q (q (w 0x99c3118621079a 0x17ec31645ab84c6 0x10046168c149c57 0x38b6159862c985b) (w 0x38be13482730bc1 0x18b4317860b1795 0x38c611f83469797 0xfcc1cb84490865)) (q (w 0x332719c7590ea2 0x264220406780ce 0xc0417f86ae9c6b 0x38e62b586409c6f) (w 0x2cda71dc2a10c5d 0xd7435b4e3d96fe 0x17041ec86949c7f 0x2db2720cbd90ce6)))) (q (q (q (w 0x1f2c2fc4e438ae6 0x39162d8862e8f97 0x174a723c6730d61 0x39262b58a7313b2) (w 0x2432725c7b71a6d 0xb745fb4e4d810e 0x27561f389d497ef 0x1742727cc851615)) (q (w 0x1dbc43d4e519bea 0xb4a72ac8891ca7 0x149445242d38fea 0x16cc31747f59182) (w 0x1b3c37881629183 0x6b4482828882c7 0xb4e06d82d29caf 0x298e08a8a630e89))) (q (q (w 0x178272cc04f0335 0xe6c4d246058c0a 0xe442df86989cb7 0x213469289848b7f) (w 0x113440e4e5d9072 0x1652409cd351026 0x1494581481d8b6e 0x16ec15b862e9607)) (q (w 0x214e42988349a6b 0x6b268ec24d1a39 0x1f8272fc105010e 0x12ec2874e618cce) (w 0x304c2ed44bb8f0a 0x251e0fb89469cc7 0x125c20980811b15 0x143c2888cc908e2))))) (q (q (q (q (w 0x289c3ff83cb11f6 0x149c5398bb50d76 0x12ec53c4d8b828e 0x130225dca271206) (w 0x289c53c87790a12 0x2b9437d4e659206 0x399e20385e095cb 0x39a643b80791021)) (q (w 0x12ea735c6c90f89 0xaf453f44bb82b6 0x39be2d786989cdb 0x215e44b811510ad) (w 0x1a8c353841b0f91 0x19e15a80668837 0x1442351c5790b25 0x2ed43ff86a78826))) (q (q (w 0x7aa3e4c52314e6 0x1c0bf489785fa 0x1a40ca417f800a 0x39ce11280ce9ce3) (w 0x350270cc7051c31 0x23021b9c60306e6 0x43453c4e75856e 0x39de0408e271946)) (q (w 0x58273cc2c914fd 0x2a73dc6cf0de2 0x386a73ec5750416 0x7dc2c74e1b8892) (w 0xb2423586408b1f 0x3a0629087509cff 0x9d61bb82750329 0x3a0e0ae815f0da5)))) (q (q (q (w 0x2f861c98be114cd 0x398a48fc91f1049 0x16fa731c3910c02 0x118c0dd45bf8996) (w 0x218c11f8aa09d0b 0x130a16dc2bd05b6 0x2a8a550c4c11b3a 0x1f943a88aa38b42)) (q (w 0x289c73b86d50a42 0x2a840d2810d0ede 0x1fac26f808100f6 0x2a86401893f11be) (w 0x289c2ac81a30d4d 0x1e3c3ff8aa10a46 0x68e26f88df14e6 0x20921a6c23f0699))) (q (q (w 0x181c56d46a78a4e 0x5641f685129543 0x367613481ea87db 0x7dc6c74e77845e) (w 0x21146ed881a9d0f 0x8346cb481b90de 0x21d4486884a9d13 0x8d42f2817a9d17)) (q (w 0x206e40d88a082f7 0x3992450c56b1ad5 0x35b2732c4e1020a 0x219453c4d6d8396) (w 0x397c22687be90cb 0x219608288650f7f 0x1efc4b9839b1169 0x219444947bf810e)))))) (q (q (q (q (q (w 0x211c2268dc090cb 0x202a449c8491076 0x2d9a746c1d103a6 0x225264dcc9b04da) (w 0x20ba413c8270a6a 0x24fc57f41d183a2 0x20be082880314f2 0x20ba57fcca90fc1)) (q (w 0x1efa417c4e10396 0x1c9a3dfc4e10396 0x17ec6cd4e8f8942 0x31e44a088ce9d23) (w 0x3a5622688e49d27 0x19f2489cc231225 0x3a2c4534c239846 0x21d40ad88a69d17))) (q (q (w 0x3a6663684d49d2f 0x1d440a815b101d 0x209a74dc1ad0352 0x3a762ad855f089a) (w 0x24ba74cc3b31d31 0x23cc56c8b5f192a 0x23ce6cb83b318da 0x1c8414480470355)) (q (w 0x1ec48186bb0dbe 0x3256210851c95b3 0x178a74fc3b309a9 0x2e1c26b4ea184a6) (w 0x199c55f4b8789a6 0x18b42108a74957f 0x78a751c3b3125e 0x11647474ea58546)))) (q (q (q (w 0x289c46d87eb08a6 0x3a3e2cd88df1b82 0x3a9e411814710d1 0x26524dec59b1379) (w 0x8fc4ed49958ad6 0x2002754c3e113b7 0x8bc2c94eab8bce 0x23e41424ead8406)) (q (w 0x3abe270886691f3 0x371a758c65311b5 0x8cc1ee4eb382e6 0x1be13c806e87bb) (w 0x37626eac27b1ba9 0x151c69d4dd98a96 0x62e29e818a9a77 0x25fa1f6c54907d9))) (q (q (w 0x1504536497f8a9e 0x35463618d5094db 0x386a6fcc53d1bf1 0x1b0c4de4e1b8d8a) (w 0x30160f48c04937b 0x29a22a5c54b1cbd 0x71c01f454d8a9a 0x7860f085aa807f)) (q (w 0x1e722d5c6c11605 0x14f43ba454f8a9e 0x1e766bf8c5e8eeb 0x29b2534c53d1b15) (w 0x150470d4a6d8d8a 0x317e2a38d649607 0x376a336c66d151d 0x15146374d658a92))))) (q (q (q (q (w 0x1f4635f87d08a8b 0x16aa5e5c2b51795 0x151c37f453d8a7a 0x15062a08e328a8f) (w 0x29a216dc54905b5 0x38ec05e4549838e 0x16ae31c85d2817b 0x1bfe0e281c91015)) (q (w 0x375c2d3865f1a71 0x11446ec45a78bce 0x219c26f886a9017 0xb3e00182ce90cf) (w 0x2c4a534ce8f1171 0xa3c2204b138726 0x1ce454a428f8bc2 0x23ca637c485157a))) (q (q (w 0x302c6748e990452 0x34e6242851691e7 0x362e1b381450691 0x33226cfc52d1b3d) (w 0x21a4411880f00ea 0x1c3400081fe9993 0x864000c6e50e4a 0xd2c144826305d6)) (q (w 0x1b9611f890f069a 0x1bdc37d8929126a 0x8fc540470d82b6 0x4fc28d8db48e4b) (w 0x207c0e7880c9bb7 0x219c43946ff8dfe 0x219e6648836901b 0x3932664c079121d)))) (q (q (q (w 0x2e2270dc0870e1a 0x2e262448c4305ba 0x37624aac11d12a9 0x72c41c4e33889a) (w 0x222475888849cbf 0x3ac60e988109d33 0x3a6643f8e991105 0x29a275ac5511136)) (q (w 0x20bc4494a699ca6 0x154444d851d0806 0x220c53488790702 0x3ad42a8889b0c66) (w 0x224c3df8864905f 0x16c0b9816d0882 0x29a443c882f00a6 0x18cc1bc884d1106))) (q (q (w 0x1efe2a8889b1d6a 0x842417c48b0a35 0x244c611832503ce 0x21944718e9c90cb) (w 0x15d441780e502d6 0xb74245864d0c9e 0x220c53487bf0016 0x154444d8eb50c66)) (q (w 0xe0472f47bf86fe 0x3a623dfc7bf10cb 0x16c005489389de 0x2e2428d88e38a2e) (w 0x15444418a69090a 0x397c3df88930c66 0x31023dfc4ef0702 0x179435a48938122)))))))) (q (q (q (q (q (q (q (w 0x227c2a488b68d6b 0x3a022a4c843105a 0x157c2ad86d508b2 0x20403d84ef01fa) (w 0x1f243c786df121a 0x56c53888df1206 0x10044ed8880905b 0x2764747851d07c2)) (q (w 0x3a5443b489f94e6 0x20b443d84ef113e 0x213434e83811072 0x1efc43f886510c6) (w 0x3064440489f86f2 0x3a5443b8893087e 0x200c3f7859b1d1e 0x1f3c4de881109de))) (q (q (w 0x21fc426869d11be 0x2092449c05b00a6 0x20b4293883902ca 0x1b647548880905b) (w 0x21dc416887b11e2 0x1a745138e8f1d2a 0x20b653989d901da 0x136426f84d310f1)) (q (w 0x394076882d116f 0x218c42688930016 0xde444f886510fe 0x378a3dfc8830f7e) (w 0x1a9c43d482d84a2 0x1efe1bf87be8d4f 0x220443d88ad10ed 0xfc602283f09127)))) (q (q (q (w 0x2d2244fc2fb0335 0x13646de48ad81b2 0x1efe3df88869227 0x124c1c684a9077d) (w 0x4341cc81ba877f 0xe6663c8a5f0226 0x38e202ac05d00a9 0x23b444049db88d6)) (q (w 0x2432534c87f110a 0xe6441d4c198346 0x1dbc4444399974a 0x218c53888389847) (w 0x394e07d81231c73 0x24342e98df510ed 0x20e411f856b1c9a 0x1b7c1c088631102))) (q (q (w 0x213453989d91206 0x37d61bc887f110a 0x20c45f5cbeb1d21 0x2fac2a44831917e) (w 0x20c452f83991b22 0x149c2918381185e 0x1dbc51387790a42 0x21342bb803d1206)) (q (w 0x27c21ccc87909be 0x246178e53077e 0xde46fa83990aee 0x3ec71c43998f7e) (w 0xe661bf8398877f 0xf1452283a110fd 0x152643c84c30982 0x1bf2418cc191089))))) (q (q (q (q (w 0x43436487df1546 0x212a45fcd870226 0x2772522c8bd069a 0x2784540835d0a16) (w 0x291441889dd847e 0x1b8448186df117e 0x1dbc53989d90d76 0x148c290880311aa)) (q (w 0x20c61c084df144e 0x21b4459834d1085 0xe0470482bd1062 0x289c6e085230a92) (w 0x1aec26f87790dc2 0xf400488791206 0x22fe42685750c66 0xe424eec2bd13b9))) (q (q (w 0x277440d4a458fd2 0x7ac11582b7064a 0x18a4317860914de 0x308c5b68a451a02) (w 0x1efc51383bf10c6 0x276448186df0aea 0x13bc40dc84d14e6 0x22fc2ba838119ae)) (q (w 0xe661bf83790732 0x246245fcc991111 0x200c46a89c5147e 0x1efc45f84ef13bb) (w 0x68c57043998732 0xe6c2c0883b15b2 0x1ecc2d489030dbe 0xe4c1c4875114ea)))) (q (q (q (w 0x12fc1c583c30d02 0x192c22f8a450ca2 0x2c16e864f12de 0x184c43c83811112) (w 0x148c31985750f7e 0x1dbc3c7855b0a42 0x237c3f589030ef2 0x68e1cc8df5109a)) (q (w 0xe2600584891591 0xe245228d7513dd 0x68c1c08cd7077e 0x37d42ba83990f7e) (w 0x308a0d1c4ef06f2 0x9ac602438989be 0x22fc1dfce91137e 0x1efc0d183790aee))) (q (q (w 0x137c4ee83888787 0x2e240d187bf10f2 0xe642a883c30016 0xe2c21084808347) (w 0x10f21c4ca75087a 0xdfc0d1439987c2 0xf0e1bf884c8347 0x3a420d1c1a310f5)) (q (w 0x22023d9c9bf04d6 0x26444ec88bf932a 0x22144018a7313ba 0x2e2c43c499590fe) (w 0x15f444084bf080e 0x147422f8bdf0ad6 0x1fac32986810a36 0x13bc481877911be)))))) (q (q (q (q (q (w 0x68c43f88851112 0x27764c182108afb 0x68a51fc2fd195d 0x13bc3df857d132a) (w 0x21fc45f88848afb 0x34bc63f8876917f 0x137c4818779097e 0x34bc43b499590f2)) (q (w 0x122c242899494df 0x15f428d851d08be 0x13bc72a457d8346 0x222429a8824932b) (w 0x5b4564ca271547 0x2c0b58ac895b3 0x15f44ca84ef15b2 0x117c53784be932b))) (q (q (w 0x2c02d8a0d0a2e 0x240c3bc88791593 0x392256cc1a30afa 0x218c4428881047e) (w 0x27741924b8990fe 0x2e244264beb864e 0x2b6436c83e106fe 0x221256cc3790346)) (q (w 0x220443f88631142 0x179453989d9109a 0x331c51a8479060a 0xdd2450cbaf06fe) (w 0x12bc3588b8985fe 0x27743048b87064a 0x3b40b5895516a6 0x15f445080eb01ca)))) (q (q (q (w 0x2b641bf83790aa2 0x13bc3df89950346 0x1acc0b583749143 0x26dc669800b168a) (w 0x68c45085fb077e 0x1efc2bb899506f2 0x1c9445948a18afa 0xaf42a4883110da)) (q (w 0x18cc0058e09007a 0x24fc09f87c90aea 0x2134401887b11ca 0x193a2a4c87909be) (w 0x1524392c0eb01da 0x22842be837f0aea 0xe0440d454986f2 0xde443d8c2316d2))) (q (q (w 0x13bc2ba85491142 0x24fc564454986fe 0x152443c84df1006 0x1214471481b8afa) (w 0x15d42a487251036 0x1ff22a4c57d1142 0x34bc5d3481b97d6 0x289c49f88270a2e)) (q (w 0x310443c84df1006 0x5b42f085fb1a72 0x2c02d805300b2 0x22842a487bf0afa) (w 0x194440d405b8346 0x394076864d116e 0x15f43df805b01d6 0x16e432837f1142))))) (q (q (q (q (w 0x3a120b6c4a90721 0xb0c0f841a388de 0x152602d888683e3 0x15da2bec3f50e5d) (w 0x10044dc8c15076e 0x5bc0cd47bf800a 0x338c24986dc82df 0x8c4192481b800e)) (q (w 0x8c667486470b2a 0x193a413c0570885 0x1eea418c2dd0912 0x2e823ddca011a7e) (w 0x2912432c38f0842 0x21b627c84f309ee 0x283a450c19b03b9 0x1b6400548b38806))) (q (q (w 0x101c28b48e39166 0xfd439c4955946a 0x27761fb8738932b 0x24bc24085fd0e71) (w 0x283e2b084f713ba 0x213241ec1091079 0x6d464a4ac986f6 0x136026806a95b3)) (q (w 0x30a439c84851579 0x11fc51a406b89e6 0x5cc5bb4ba7871e 0x2dde67688c282e7) (w 0x360a5f5c5af1561 0x36e42d78593044a 0x306657d86ca980b 0x21424dcc3b71371)))) (q (q (q (w 0x56c2874c2393ee 0x71441c450f8232 0xd9c49341c5904a 0x249e1f3811902a2) (w 0x1c7a63fc119144d 0x39b4577471f80f2 0x2ad2577c1510232 0x1dfc62f4c958cd6)) (q (w 0x7dc38e82889933 0x16ec54d471d8232 0x2bbe1b38aee9537 0x1f32657c15b1071) (w 0x1afc44147cd81ce 0x1a442c58648998f 0x335e2f389d499a7 0x220a676c3e71481))) (q (q (w 0x46446f496592ca 0x308c542885091bf 0x35b443e4d3f8232 0x3364073864e9adb) (w 0x397c43e4d7589a6 0x361e36388829b07 0x7426c8ceb110f9 0x4645138877151a)) (q (w 0x21dc226888283a3 0x25864b08888944f 0x20441f380790871 0x37d608c88771102) (w 0x208c41b8b4310cd 0x218a433c86910ea 0x114438f4b4386f6 0x2204441881107ce))))))) (q (q (q (q (q (q (w 0x214238fc1191baa 0x38e6692887f0e3a 0x326608c8c990355 0x2072729c4e51691) (w 0x8242cb42018402 0x331c444481d8772 0x39b62b48c14998f 0x28a2389c7130f8d)) (q (w 0xdac0f54a298232 0x16ec3144e8186da 0x367c4da879e9d0b 0x6a608c81a8936b) (w 0x12fa0d6c1190359 0x4642af44bf8232 0x156e08c855a8abf 0x6ba0d5c1190355))) (q (q (w 0x46448441af8232 0x144608c85109213 0x1572286c1190a19 0x4642ac455d8232) (w 0x130e08c84c28ab3 0x1302262c1190989 0x46428944c18232 0x10d608c84348a27)) (q (w 0x10ca21bc119086d 0x46421c44338232 0x261608c89848873 0x279a51bc119146d) (w 0x46451249e78232 0x1f4e08c87d2944b 0x2a123f6c1190fd9 0x4645434a858232)))) (q (q (q (w 0x1ff608c87fc950f 0x200a35dc1190d75 0x46453948038232 0x240e08c890294e7) (w 0x2e02402c1191009 0x4645b94b818232 0x2a0608c8a8096e7 0x29e25bac11916e9)) (q (w 0x46431b4a798232 0x2dc608c8b708c6f 0xe925dbc119176d 0x46469043a58232) (w 0x239608c88e49a43 0x291a648c1191921 0x4644764a478232 0x2f7e08c8bde91db))) (q (q (w 0x236a5dac1191769 0x46440048db8232 0x367e08c8db69003 0x29fa33cc1190cf1) (w 0x4645fe4a7f8232 0x36de08c8dc097fb 0x37226dfc1191b7d 0x4647054dc18232)) (q (w 0x278608c89e09b93 0x1fe23e8c1190fa1 0x46470947f98232 0x248e08c89229c17) (w 0x33e2709c1191c91 0x46425d4cf98232 0x251e08c89468977 0x1f22724c1191cb9))))) (q (q (q (q (w 0x46464647c98232 0x2b7608c8adc991b 0x322a72ec1191cc9 0x46473c4c8b8232) (w 0x39e608c8e8e9ccb 0x266a47cc11911f1 0x464755499b8232 0x395e08c8e569d1f)) (q (w 0x346a74cc1191d35 0x4644774d1b8232 0x16e08c805a91df 0x224a534c11914d1) (w 0x46474a48938232 0x250e08c89429d2b 0x1df2538c11914e1 0x4642a4477d8232))) (q (q (w 0x152608289428233 0x18bc5f6822b1365 0x17f42ba85af1c06 0x2a4c3d749438c16) (w 0x21fc2c181f70212 0x26ce537887910a2 0x71453789731071 0xe041eb8d7d0336)) (q (w 0xde416e887901f2 0x38bc157884d1366 0x7ac5a8826f04e2 0x15a415e84f909b2) (w 0x1de426149b38aea 0x160c08487ad1afb 0x21e4537885110fe 0x13e426c89b305aa)))) (q (q (q (w 0x16ec55e8abb0ad2 0x2b6c31485750b32 0x192439789430c5a 0x250e27f84f90c9a) (w 0x20f642a883d1069 0x29bc43f879b097d 0x32cc55d859910f2 0x13fc27c84d90aea)) (q (w 0x288441c479b8ad2 0x159409f81c3036a 0x17341f3887b0a3a 0x1dec3bb88fb139e) (w 0x21dc42881090982 0xa544c949b39102 0x26cc2208565018a 0x10843178bed10f2))) (q (q (w 0x380c2b985e50c16 0x1cbc3cd8adb0b5e 0x117c27c84d90ad2 0xedc005479b9286) (w 0x16bc5f585911166 0x15f46064e9b89f2 0xc7c1074e9d89f2 0x7641c24ea98522)) (q (w 0xb5e0f582b905ae 0x66c755c37d03b9 0x9bc15a82e101f2 0xe0c4504eb183d2) (w 0xb5c17c82fb0566 0xba16bceb103d6 0xc845a880af0076 0xb5c16a838106fe)))))) (q (q (q (q (q (w 0x18b42dd800b1d52 0x108c624851507fa 0xeec0778c070842 0x159427f84f91d3a) (w 0x63402642d78e5e 0x18b421380c704e2 0x31e18b8916809b 0x1dec47d81a91071)) (q (w 0xb5443c883d0982 0x31c34985bb03d6 0xd640da804d0c16 0x2dfc16b851d027e) (w 0x13642b2872f0386 0x192c0778e9b08be 0x13e43cd87e11286 0x6360eb8824809b))) (q (q (w 0x1d8c4878c3d1be9 0x1f0c3e0887b0e42 0x190c1c985cf17fe 0x164c2ca823f0ad2) (w 0xac44c182b7109a 0xa84440886303d6 0x18a42f28c490c5e 0x1cbc27f8c070cd6)) (q (w 0x268a16bc04d0d12 0xc4401882ed01aa 0xfba176c13d0276 0x26cc25384290a52) (w 0xcc369874f08ca 0x2f2018c031026a 0x35403083150502 0x7d400d403381e6)))) (q (q (q (w 0x4e401989a300e6 0x78c3ab86e70062 0xbb419486d10e02 0x1bbc37687731892) (w 0x9042e6877b0e6a 0x1ddc4e785cf0472 0x18a42f281090986 0x15a41c988511522)) (q (w 0x21e444488811022 0x21342c9859506f2 0x85c1588225056e 0x1cbc20882d703d6) (w 0x19ac32884f909b2 0x301c02686890c5e 0x1a24397898109fe 0x2524261401b809a))) (q (q (w 0x25ca018c10903ee 0x21441c088390392 0x21dc40880790062 0x213443c887f14de) (w 0x7ac15082b1056e 0x3124314860b181a 0x13e426c872f0c5e 0x19ac27f8c070036)) (q (w 0x1a24659804d0d12 0x19ac0f5401b809a 0x248460340338fc2 0x1ea421c404d8cce) (w 0x6c2b040618736 0x17fc717862c8037 0x6c27e8560817b 0x724408401b910a))))) (q (q (q (q (w 0x218c1b38e3081ab 0x3ce4448881104a 0x6b209ac9410989 0xfd4497413980ee) (w 0xbb614f884c85af 0x1d4217dcb13086d 0xce218bc4e709da 0x24422143218602)) (q (w 0xeee0928c9686b3 0x1a6434a85b91839 0x1196043843687df 0x129e22385230ab9) (w 0x66a273cd010b81 0x5140d5419b81c6 0x14004812889db 0x1bd43c7855e8253))) (q (q (w 0x126406e81ba8a53 0x128c06981ba8b83 0x182e2438a4c8947 0x290a373c6711569) (w 0x355a139cadb04e6 0x34c0d447578bfe 0x163a069c0fd0276 0x23ec35d479b8b32)) (q (w 0x652450c1af0f53 0x1712490c06302ce 0xf6c01c494383ce 0x260611f8a809293) (w 0x11342af875b086d 0x26ce2fd8ada8eb7 0x3972589c3d31435 0xa9c4644c1d8d8e)))) (q (q (q (w 0x325e27084be9193 0x21ea0bac1750a39 0x11444084d5798f2 0x38be03b88109beb) (w 0x1e0632087810a25 0x149443e852d0319 0x39a422884349d37 0x41c0dd4ea99022)) (q (w 0x31e4295814f0296 0x1ffc49f850d0a26 0x52e235875d0ebe 0x53e6ec894b1749) (w 0x28a2295c2070b2d 0x4d40d7475f88d6 0x514531494b820a 0x51c48f4eb18592))) (q (q (w 0x11ac289491f82b6 0x3ade17f86b09d6b 0x213275cc6730d2a 0x1dfc2894ebb8562) (w 0xe4c03889728eff 0x77275ec43d0882 0x39ac2fc4ebf8706 0x76c71788389cd7)) (q (w 0x14b42b2882503ae 0x1ffc23588070a1a 0x2aec43b8ba50ee6 0x21fc26c84ff09fa) (w 0x21ec4448cb30b5e 0x331c00d86331746 0x258427c88790e5e 0x3a6c2b241d7933e)))))))))) (q (q (q (q (q (q (w 0x15dc56a81d69577 0x18cc65985fd0b5e 0x331c4b0872f0036 0x32042c941d7933e) (w 0x285c2d782731486 0xf841f38877181a 0x1ee250bc1d909f2 0x21e426c8c790212)) (q (w 0x2584663801b09f2 0x285c2b24ad5933e 0x2b543b987ff0a1a 0x15e444488811576) (w 0x21e4235863303ae 0x2584663801b09f2 0x305c43f4a17933e 0x31241c985990b5e))) (q (q (w 0x1c443b84410886 0x70c40887930272 0x2bcc412856515d6 0x1dec3bb88fb11d6) (w 0x285c41c810518f2 0x13e443c84d90036 0x22044cf8cc712c2 0xfd475e4a1783ae)) (q (w 0x213471688109577 0x29bc4b9808700ee 0x70c55d887715b6 0x21e450b887b0aca) (w 0x13644b0872f09f2 0x204255dc99f198e 0x219455d4ad595d6 0x21ec00d863309f2)))) (q (q (q (w 0x331c4b0872f142e 0x39a44984abb933e 0x267c55d88391b1a 0x10845a380609577) (w 0x15ac55d8c8307c2 0x21e400d863310fe 0x21ec0eb888109f2 0x331c4b0872f142e)) (q (w 0x13e45f58877133e 0x6c31981d70af2 0x30444cf8961198e 0x13e43978a1710f6) (w 0x2584663801b0c66 0x6e441c41d7933e 0x75c2b0899e92c3 0x267e143884c83af))) (q (q (w 0x1d963b288fb0355 0x1104065805100dd 0x1096159842480a3 0x374c0f58cbb03ad) (w 0x158434c86950b76 0x2aee2b0896c942f 0x18243488dd303d5 0x75c68a85b9168f)) (q (w 0x181c71b81ea982f 0x15841158c170722 0x315c55d8a1703ae 0xe4430386290d16) (w 0x75c2b0822b182e 0x388262bcabb142e 0x315c317862d0b72 0x21f262bc1d71576))))) (q (q (q (q (w 0x320e2b08c819b0e 0x340c3584c5798ae 0x19c474f8695063a 0xc760eb89650996) (w 0x1ab2663ccc503d5 0x287417f81eb0c12 0xc7455d86710d2a 0x1ac218ec1d718ae)) (q (w 0x1ac40eb4d038ce2 0x315c55d8671063a 0x2eec0eb431d83ae 0x331415c4c579902) (w 0x18a43448c569b0f 0xc7427c8c81179a 0x32040eb8bcd0c0e 0x7aa62bc31d09f2))) (q (q (w 0x75c6ad86af06da 0x18b414a8af69ab7 0x29141c88cfd0c0e 0x25b44b284f309ee) (w 0xc760eb831d18ae 0x1a4262bc7e11109 0x2846c94e218ce2 0x77212bc25704b2)) (q (w 0x2ae26c9c4430372 0x2ae668a839115b6 0x18bc30385b91619 0x2c36715862d1486) (w 0x38be0eb8cc51655 0x2c34313868b0d5d 0x38de6e986908d5f 0x38bc3578b470c51)))) (q (q (q (w 0x2aec62a81d7063a 0x274c66346af8ac2 0x16ec5a3c1d70d66 0x1abc50b4e9b8c52) (w 0x2aec18e81d7161a 0x1dfc40446af9906 0x19c451d4a17828e 0x315434c4a3b83ae)) (q (w 0xe442dc8c171d3f 0x15840268ba107ea 0x28ee6418a3b03ae 0x20e460bc83d0359) (w 0x28ec3574ebd839a 0x3202357c31d1576 0x364a51dc96509fe 0x2aee357856507a6))) (q (q (w 0x1c64431836f02dd 0x2ac0f3800701f2 0xa840eb884d0572 0x66c28d416f80e2) (w 0x7ac1b8800b02d6 0x22040b782b1014e 0x110c4c38abb124a 0xf4c50d85e5071a)) (q (w 0x1824036840307c2 0x28ec0eb83d90c52 0x23ec75e406d8d5e 0x218c3e1837d06f2) (w 0x21342b587190b9a 0x22145e8829510fe 0xa8418e86f30af2 0xf6431485e5130e)))))) (q (q (q (q (w 0x28ec221807103ae 0xf4c50d888107c2 0x5be357806d12da 0x66e4b68c551c5d) (w 0x25b40b786ab0d26 0x28ec1ec862900da 0x10f464286af03ae 0x1abc0eb83d31476)) (q (w 0x7340d5883880db 0x4fc2218071037e 0x1abc27e84a90a36 0x5be03683f50722) (w 0x15ac355cca91109 0x5bc37b89d90b9a 0x2fec440857510fe 0x12a4257840107c2))) (q (q (w 0xfd41c8892d0bca 0x5be0eb86af00da 0x110c0c781b303b9 0x1ac40b7896d0aca) (w 0xe44254851b095e 0x75c03686af07ea 0x63c0da81dc82df 0x12bc358896d0aca)) (q (w 0x2744498471983ae 0x2aee44089af10c6 0x2aec0e685491071 0xe4c38c84fd10f2) (w 0x146c1ae813f02de 0x24b425486b10bca 0x136418e8391095e 0xf840eb806d0d5e)))) (q (q (q (w 0x32020b7c40107ea 0xfd40b789650e5e 0x2a2c471416f8d5e 0x25cc4b0416f82de) (w 0xc7435784d910f2 0x1104038843d0726 0x25b438cc5650386 0x2a64550839091c7)) (q (w 0xa4c351496189fa 0x380c0cd89930de6 0x9cc3038391095e 0x2c342d789b315b6) (w 0x25840b78a990882 0xc74357806d11c6 0x2504260429383ae 0x238e4e981ea8d47))) (q (q (w 0xa4e14987191901 0x6142c28281017d 0x41407f80171cf6 0x186c30a823f0482) (w 0x31e452f85130a1a 0x1de43c285cd0ba6 0x1f6c37688eb139e 0x15ac23587dd0fb2)) (q (w 0x2214235856b1382 0x159421081c3156e 0x32044418dd50e5e 0x21e41f084d903ae) (w 0x5bc43d8811063a 0x5fc6af0526 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(13,136905372737650),(21,963879732268687506),(24,255042247670868609510232416270),(25,616567590146571189319584022696),(31,4612122900030191558685),(38,9335174031211086151892),(40,71636492556932600411832456),(42,13892935819),(45,74961887142613322904313953),(48,31435871780660140250316814),(51,8892109854235006476430),(53,626472621950201671078523887816),(54,113812943536257),(55,130302598029450),(87,927837191354318991),(88,117659959279767),(94,132506923385005),(95,616566682750896890438023438383),(99,102266997989522),(104,309514329630138465305336471574),(105,86448526675474819022315539),(106,9663946783),(112,7822266262949580742796),(121,94909975052706117683920943),(140,9150620989088540393569),(143,113809588076679),(148,117658348609675),(149,13577312604388663763017),(151,12987070831177098764368),(154,1292580927314640918),(156,10551893412126692392977),(165,6794891970938654644530296574771229),(167,284757342233196325944519417870),(177,27202970889757340920266758),(182,119311173255368),(183,120410415956097),(185,129207314407563),(186,120410080764063),(189,586835264922934209310628372494),(190,9187577560622870315190),(191,981886983952621703),(196,9335137998015349260457),(197,12765583798204147130397),(198,123705863954460),(205,1085490668183691393),(206,118211594018951),(209,34759827421229969580310534),(212,1288047087694594070),(213,1288047087694594062),(214,1288047087694561294),(215,1288046537603203086),(219,123709554942103),(221,3099395317538511470598),(226,10604478497),(230,123155906691105),(232,72543149938068035941924952),(235,2064513),(240,911232676960712175905661231149),(241,222104838832168),(248,2332732137901572505995236178280458),(249,13208413748962376736809),(256,1121523314097250473),(265,128106460790951),(266,17833685210871661313736710),(280,330794342172799683370721218246018749218966),(290,17531121683048928624328710),(299,1053956124741828779),(313,136905372786861),(314,623978908407807981102010941588),(327,8707921662516351344815),(329,113813010645121),(334,102261762416683),(359,17531416866987303042629638),(361,34456525915544701768908806),(363,1040451924875927757),(365,601694174053453080856019460127),(374,792727004046802990),(381,100953275899579284265820174),(386,1139547061408858324),(395,224306882355276),(397,75264598474127207284015278),(398,118211392700545),(400,134702591033512),(401,972895730301067431),(413,16644513965),(422,94904624852840169098043423),(425,851278747542053002),(428,113812742217867),(441,9335174031210683146397),(452,74962293200719308108980422),(460,13893156939),(466,846849518089030855946956030024),(470,113812943519879),(477,972895730905047175),(479,626472622208528154501192302766),(481,1499182),(491,927828394320977935),(494,15637487750),(502,12765628834200420605963),(503,9187564034978970435768),(504,32039633624114613744893967),(519,128650578813027),(525,63140926257732844179407098236942032968),(526,921139219441970303187357696050),(530,8892262984867868934280),(537,1504246261309063238),(538,1504246261309063182),(539,1504246261309030414),(540,1504245711217672206),(560,27506272503543844001349638),(562,12322785372643577421855),(576,1117025214578606280),(593,28110329535413350150782982),(594,1666466566462398514),(595,106390194929469433955590176),(605,316941969902793790093026131999),(607,1540279456911474758),(608,1540279456911474710),(609,1540279456911376406),(610,1540278906820018198),(613,9335174029561080512725),(616,15101255881),(627,8855486620552029077654),(630,10551803340134145040398),(646,1558296054712647754),(647,12765561280206010277919),(648,1558296054712582170),(649,1558295504352788506),(660,10589007612393806233632),(661,1040455772025577647),(668,29017651170518961222123548),(670,563013731606028348),(671,1540284404713799735),(672,67797402372312750923445173886997069834),(673,139104396075125),(674,34760233285634986286137366),(675,38688983890906357032017937),(676,3247018808625517027354),(677,10551929466763308433439),(678,26599578080272879938953242),(679,4722722293080878473238),(684,12987084341976316444752),(685,12987084341976316444704),(686,12987084341976316379168),(687,12987084341976047943712),(702,9187491979034602627275),(711,108202698242195238399959087),(723,4237642543515028428393852329292736487647207468),(724,7627077366491404415415201427030088),(725,109412029908191688335450154),(734,1085494518957547689),(735,626472924366146531820909822121),(736,28110587807869520008265734),(737,76171477306278366437531848),(751,8670987641972487217325),(763,61147003124512628533347499552801423432),(770,1058458625931321514),(773,8523382168583599734931),(774,626472622208523650349258932396),(775,9298244509316563935374),(795,7708172398800220013494626989596701),(815,14020088512500382261301),(822,9335147007963584700620),(826,1139545409590984885),(827,9335169527061367193780),(828,563016481593065532),(829,1135041812513841332),(849,1292581477406097430),(851,119857237205085),(853,124259378307186),(855,118761148514433),(858,139104597016685),(860,9298280542513307254996),(861,3539072),(868,213856219643910),(869,13651153631026661179442),(870,216055242899462),(871,218254266155014),(872,213308745809960),(873,222652312666118),(874,224851335921670),(875,224853617901608),(876,14698496147),(877,3449143),(878,968389382498336903),(879,3514655),(880,3547451),(881,128658296430691),(882,3501628076212217737214886696519013108675723278),(883,9335174030110903435477),(887,3547417),(889,139104933011644),(890,3383583),(894,213310893555784),(895,86871888756769),(896,218256548134952),(897,220455571390504),(898,3187043),(899,3187015),(900,164380478373928),(901,120406859243667),(902,47688366808428672603897123629693132814),(903,162179173138438),(904,3350823),(905,2990435),(907,1135043461982617789),(910,4722830383870988599310),(911,72544182901672625974927402),(912,3547439),(914,133605830647955),(915,62476312257366017395436919340032163912),(917,3099395317540793450536),(918,15101255893),(919,136904298930380),(920,1616823056242884630),(921,2810167),(922,3547447),(923,119311240364231),(924,123709622509772),(926,14314948153214964662301),(927,1693419988130209847),(930,10551929453568162258970),(931,3252597),(932,195168951697480),(933,218258695880776),(934,3285347),(935,222656742391880),(936,224306009833544),(937,3318099),(939,9187564045425672847533),(941,316946805790526174150630047758),(943,4722884447410435317786),(944,3481935),(945,3514703),(946,1508723469435748366),(947,186372858675272),(949,27808651491856696322809878),(951,563003285842886688),(952,316941969755201819257287737366),(954,2596433184796295188168745448374294),(956,3514711),(958,316941969902793790644325793824),(959,1292583126337929242),(960,34760233285631686878838810),(961,32342381650910976496230442),(962,3514715),(965,37480131907821365445066780),(966,436896997308620826),(969,34759975017706602023346190),(970,3514721),(971,4722762847470307696671),(973,108207457502166255464276015),(974,886441239347285044121161228386),(975,11585118278274758623261),(978,3023207),(980,2351232),(981,11585073225236054728730),(985,76473450479738993235148974),(988,1302582),(989,8302003220902327795859),(991,599234011486632664189098901639),(996,4722803382066446860314),(997,37480832969660159670714408),(998,102266997989527),(1000,563012083009585200),(1001,10551803340134145040406),(1002,34760454700612563551961138),(1003,287236849716500806075570118703),(1008,9003105606939157643476),(1012,9335169526511208865992),(1014,36574175471427284195803168),(1015,3449191),(1017,36573880323514957748928556),(1018,9298276025712023183453),(1020,8458366497383761163934009743867930),(1021,1035948325181448397),(1022,576527280542253112),(1023,3416411),(1024,576529479565672540),(1025,3440768),(1026,3473536),(1027,284757342233196325944452268046),(1028,86441553801710807428620317),(1029,100949475365900790123339790),(1030,9150593984536695742522),(1033,1080977169931051089),(1037,8929206034605582499975),(1038,1040455773166362759),(1043,113813078196363),(1045,1135030266030686301),(1046,1058470171944280203),(1047,133605360877715),(1048,1094498968694874259),(1049,7969961829223346978962),(1054,117659959279639),(1065,7600878300365559554063),(1066,117659958239255),(1067,8043744286519219970071),(1074,1090001416650145997),(1075,41875103893079899000691297442077204512),(1078,9335137995266167873751),(1093,16980475965),(1094,8265069165717538734161),(1097,12766200861180406939674),(1099,134702188298408),(1100,1062225701984066208323351543830),(1101,136354475982937),(1103,6936791021664173506700),(1104,576477796478664718),(1110,34457559077345613054541847),(1112,139103993151661),(1113,14698537099),(1115,945838393240854617),(1119,916185046192999028430816895130),(1120,132506654736553),(1121,1094495120471548102),(1122,95667176218673),(1123,12322934001327489499206),(1124,11142342353119804121105),(1125,3383655),(1126,16926990832651539683917838),(1127,10551947470165694996502),(1128,6420237140058287759494),(1129,113813010899089),(1130,3449209),(1131,8264979067335235330075),(1132,1094503917638443206),(1133,544999334170386520),(1134,2892063),(1135,3383424),(1136,3088695),(1137,139104060014760),(1138,576514084523606048),(1139,36574286196931022469922886),(1140,13872496542763753201720),(1141,3481959),(1142,4722884455657577693222),(1143,576527279736946744),(1144,129207314825423),(1145,74962330121229603585056975),(1146,118761685901447),(1147,13872528070710125060152),(1148,14508844018487257410519054),(1149,3547423),(1150,129758144512043),(1151,11142297321521979711530),(1152,9335147008513407606986),(1153,3506304),(1154,2482463),(1155,13892698183),(1156,1585329197751664657),(1157,1433630),(1158,10551947470165694996494),(1159,11142315338119512449038),(1160,1094477525801844870),(1161,118211593576471),(1162,1288082823433150478),(1163,837771247731761298),(1164,139104396075240),(1165,1139547611231568050),(1166,1139543212648317130),(1167,851248505401106459),(1168,5903674262249404506251),(1169,4722803382066648186909),(1170,15100797085),(1171,309517351981630540618521722909),(1172,3416379),(1173,87421711769734),(1174,139104060383445),(1175,127008023109834),(1176,1302574),(1177,120410416455834),(1178,3481903),(1179,31435871654542306642878486),(1180,986375739971616902),(1181,120407194820742),(1182,94909679945351480543248443),(1183,3449175),(1184,2810143),(1185,1117024664621220021),(1186,2547999),(1187,4722830383871055749134),(1188,119308287025286),(1189,3210102802479893921806),(1190,9150593984536427307062),(1191,3416445),(1192,1139547611231617208),(1193,136904768684149),(1194,986403780941152395),(1195,87420973473870),(1196,98416693690502),(1197,18136064257745605194104854),(1198,1139547611231699122),(1199,27506309415048039130251290),(1201,1139547611231748312),(1202,16644964481),(1203,2744607),(1204,12617969311018801094687),(1205,139104395829424),(1206,16644833409),(1207,133605831123122),(1208,7637843854910089724038),(1209,3247018808625517027342),(1210,139104530301141),(1211,120410617798795),(1212,133047014580307),(1213,13208413754460270542886),(1214,8633787858466026315806),(1215,23878056036510077672480790),(1216,4722848400468722704410),(1217,16174620839),(1218,576478346570022926),(1219,132505715417264),(1220,3481969),(1221,127007485706375),(1222,94905289007702009469853725),(1223,120410080493651),(1224,3449203),(1226,8302021240799134081227),(1227,986406530055766216),(1228,5050894460773731803735194545209366),(1229,4722911480553876947000),(1230,118208171532426),(1231,1360182748199043086),(1232,1918659564040838266886),(1233,32340684347767820887670790),(1234,13208332681418425950255),(1235,9298275992726473170974),(1236,3416435),(1237,11142315338119445266446),(1238,4722911475605000609830),(1239,120410617634975),(1240,85222285721734),(1241,1139547611097555175),(1242,37783396492986988307562525),(1243,129207784136843),(1244,8671010166567827783815),(1245,129207784038539),(1246,111225640025575111036100625),(1247,1139543212648317098),(1249,16979501117),(1250,139104597450987),(1251,977398780709625990),(1252,1914089222441615402),(1253,16980082805),(1254,120410617634963),(1255,3481963),(1256,32644945066126123295170586),(1257,16980476085),(1258,109411771653779054783848495),(1259,16980541549),(1260,3416427),(1261,111829881547431942942285874),(1262,8670983143871089336523),(1263,35063092006408789468790858),(1264,4722848401019082522671),(1265,132506990731465),(1266,11437765008663691845682),(1267,12987016787981636993041),(1268,1058466323049865370),(1269,8486470663288824971407),(1270,93700311349817185785012246),(1271,118211594494102),(1272,8486470663288824971398),(1273,13288718414),(1274,13557612622),(1275,16643465271),(1276,15839232124),(1277,12617482349),(1278,15100780574),(1279,85770296074299),(1280,1013428127551529110),(1281,1013428127551553686),(1282,1094495120471548054),(1283,1094495120404332698),(1284,13577366650333239574576),(1285,1040449725315760270),(1286,13892804747),(1287,9150670557277851410639),(1288,120410952949907),(1289,968390482010407111),(1290,133605361361050),(1291,225331384312115152915699851293),(1292,118211393175753),(1293,129207314800838),(1294,136905573990569),(1295,118209782145162),(1296,1288077324331507738),(1297,23879015370781403396653070),(1298,563016481593032760),(1299,131955220553809),(1300,576511335945879578),(1301,4722848418613416312911),(1302,563003285842837578),(1303,27506272508047443628711954),(1304,1099011915513651410),(1305,1121520016703504534),(1306,1053962723422486732),(1307,16926990841650492131688462),(1308,130304812941480),(1309,131955959603329),(1310,7505387856700126030729720984199195),(1311,16980025523),(1312,13356005721448725102666),(1313,136905372786864),(1314,9335169526511208923336),(1315,563012083009781840),(1316,16174678121),(1317,8634116677871190270156),(1318,1040449725517127830),(1319,12765709902292852490266),(1320,7637843854910693818512),(1321,316941969902793790644325449754),(1322,32039412254177976394047494),(1323,1139539913509396685),(1324,1139539913509298381),(1325,113812742332561),(1326,9335174031210079281335),(1327,12618090910408166268998),(1328,12654984380961251581974),(1329,26296202859679909463449626),(1330,1085497818096238760),(1331,13577312604388730871887),(1332,8929278100440655380518),(1333,1085494518957400233),(1334,12987052816778052313120),(1335,126458200178759),(1336,4722776342873476685846),(1337,3408000),(1338,1053962173465329862),(1339,15200693646216236204092),(1340,576478346570055702),(1341,837765199746654355),(1342,56221766037669437796352171),(1343,576493741612089370),(1344,576493191252230170),(1345,1058459725509836934),(1346,576491542320398358),(1347,576527278595825714),(1348,118761685926023),(1349,13893189767),(1350,508960090381549647),(1351,1139544862251368652),(1352,1843233),(1353,1950088878576943126),(1354,8486475169637500305608),(1355,118211593576519),(1357,1121528812863414441),(1358,75264635363109005894017224),(1359,16711950551),(1360,1139547611097522381),(1361,138548934877277),(1362,1842020078430904330),(1363,13208413754460270772294),(1364,1121523315976634537),(1365,1121523315976364201),(1366,1121529913046130869),(1367,73450914556265487358607560),(1368,8560329705974532849870),(1369,1040455772629491847),(1370,1121530463808970968),(1371,139104933011692),(1372,75264524664632913168072911),(1374,129207314825421),(1375,76473745663680668939780263),(1376,1121529911972389045),(1377,12765561280205473407007),(1378,74961665925842512922607814),(1379,74961665925842512922607687),(1380,1531950),(1381,891425031574052344718489616454),(1382,1121528814004240556),(1383,132506990256299),(1384,11437373169657520209951),(1385,8707921672962785788108),(1386,15100780560),(1387,100949475365906288218857546),(1388,1067473521968685215),(1389,136905372827879),(1390,4722722284834474082321),(1391,10551893412126692425745),(1392,123623216985036756824997898),(1393,26297235985448724523532298),(1394,10589007621191241433136),(1395,1117012018962473160),(1396,195164521971718),(1397,15100780689),(1398,186368428949510),(1399,73446966471072129072193565),(1400,720663361888641039),(1401,1288079527045750813),(1402,1878060425422848074),(1403,9335137995814581158032),(1404,1040449724778430602),(1405,14698102867),(1406,14697521179),(1407,9003105606939157668054),(1408,1040449725516931207),(1409,12987052816778924777545),(1410,14020592919508079771740),(1411,2941275),(1412,8486466158039729242251),(1413,579425459663930110101102878920),(1414,76473745654661373983580336),(1415,76171292834334579537576138),(1416,9298240006267967471818),(1417,1058466323519627465),(1418,9187568539678377894089),(1419,91819019985034),(1420,297137346941367964621597106216),(1421,76473450479738995181469900),(1422,3911169165215450349574),(1423,284758853980834210783664201807),(1424,127008090284239),(1425,1058466322848006215),(1426,15772377295),(1427,1288077324264357905),(1428,111225787599529900205940815),(1429,103916265373864),(1430,30830486416546749686562822),(1431,9335174029561348923596),(1432,14698561563),(1433,14698496027),(1434,14697455643),(1435,1139547610761756872),(1436,14698561611),(1437,14697521227),(1438,623994928667413969166757707983),(1439,75264524642109967228846280),(1440,118761684885527),(1441,1433658),(1442,139104396075189),(1443,132506990215297),(1444,34457559077345613054541842),(1445,179771359182854),(1446,1666456664415027250),(1447,136354476007629),(1448,132503232192657),(1449,1139547061408858329),(1450,114852565094406983399596124),(1451,8929206035155875692742),(1452,1085494518957547718),(1453,1085494518957662409),(1454,15089792453708613804042),(1455,8929264583050610270409),(1456,1121523315976626377),(1457,132506990485703),(1458,76171477315286115515269330),(1459,1094504467595583690),(1460,1139544311555875029),(1461,1139544311555596466),(1462,1139544311555612853),(1463,9335137999114055860430),(1464,1504253408134668358),(1465,123624987840968476690931730),(1466,846853145309220565352855535686),(1467,73450766923757856256327884),(1468,129207314391179),(1469,986374640459923590),(1470,222108463186019),(1471,1085496717980950733),(1472,827043686533867342118183862342),(1473,7564079388915934544008),(1474,1841989291568349190),(1475,9150593985088197378198),(1476,851282596570955932),(1477,986406530055225478),(1478,118207567044679),(1479,1630361895557636173),(1480,198465338834984),(1481,8892371093253520957623),(1482,127008761258150),(1483,15680817959912600256582),(1484,1040450275608019079),(1485,9335137998014275797193),(1486,1139543212648243401),(1487,1139544311555645621),(1488,1089991520709935306),(1489,1090000317138518221),(1490,103367400792108542938767439),(1491,1094503367010066638),(1492,1135039612953878729),(1493,1612416773058781222),(1494,14698102859),(1495,1139547061408899277),(1496,73148646149317541506957516),(1497,1040450275608092807),(1498,576514084792041504),(1499,6774587278111916776881606179225670),(1500,8560329705972183711912),(1501,139104597450957),(1502,1121523315238314134),(1503,136905572950073),(1504,76171514204273961841918163),(1505,132506923630797),(1506,14698496083),(1507,12618090908207934595091),(1508,1085496717980852429),(1509,1121528812594897041),(1510,136903762043084),(1511,71032730754029767500349595),(1512,1121523315976560841),(1513,12322934001327489499150),(1514,9298280541962477576307),(1515,9187564043226314375342),(1516,1139547610493149365),(1517,139104932552885),(1518,465561775549407417097021457150760446427167),(1519,576524531696156754),(1520,911193692718559914615343013959),(1521,1612416766616059942),(1522,108208048433055081739894822),(1523,1121529912375042229),(1524,139104060022941),(1525,75264524642109967430238414),(1526,136901614297260),(1527,9335174030111171870889),(1528,1139547611365474472),(1529,797232803033186448),(1530,139104596852893),(1531,1094498968963309715),(1532,16980541613),(1534,1288061932712222749),(1535,130306826453197),(1536,123159866687693),(1537,1121529911972421813),(1538,9187564043226314096814),(1539,9335174031211086119112),(1540,76473745663681217957617864),(1541,1044962122311327951),(1542,1035947225669820618),(1543,1058466323519676623),(1544,1089991520709894349),(1545,1058462474557808840),(1546,8670987639222433071242),(1547,86446092128651529427345422),(1548,111833718681880553656836146),(1549,76473745650164371560169672),(1550,4169401059855831400479),(1551,113809252556943),(1552,921139219441970303187357958226),(1553,16644489273),(1554,9335174029561348849864),(1555,13651153627726985224245),(1556,9335169527061300281544),(1557,12987016787981905813536),(1558,8670987648569691291822),(1559,129207784562827),(1560,14020088512500852293692),(1561,10551929453568162258958),(1562,13892698187),(1563,1612398074985767010),(1564,36272091640008665385730100),(1565,127006881923177),(1566,13893189647),(1567,63140926257734053179022696360545189960),(1568,129206508961931),(1569,1094493471136735379),(1570,1121529913046376658),(1571,129206509478030),(1572,1135039612953886923),(1573,9187564043225576104141),(1574,129206509478086),(1575,9298280541963685626060),(1576,1139540462661107912),(1577,1139543212648243404),(1578,136905372410025),(1579,9003029041347177382002),(1580,86441553801713007995387935),(1581,851282596369686674),(1582,1135039612953657449),(1583,12765628834750780792858),(1584,1040445326933483655),(1585,13355924648406880313355),(1586,1040455772629557383),(1587,1044962121035997319),(1588,1089990971155439762),(1589,1044962120431968425),(1590,9150666051479267909830),(1591,601709891971112877298493800648),(1592,1139543212782157992),(1593,56221839815635784063762582),(1594,100067437764751),(1595,1121530463137489065),(1596,12618090910408166268950),(1597,5903674262249538740366),(1598,9298276039463032750258),(1599,576514084792107040),(1600,16107962497),(1601,16107896961),(1602,9335137988668561154249),(1603,1139547609419415733),(1604,1139547611097407693),(1605,2066283061724913590286),(1606,576493741612023834),(1607,8634062634125302005960),(1608,12765561280206010277917),(1609,74962367014719950362837190),(1610,9187573055923462799541),(1611,1540284404713799750),(1612,264946977058585738679398121486),(1613,1094503917571096749),(1614,114852675792881974466011165),(1615,118211392684167),(1616,1842004685268148230),(1617,1824007878944710662),(1618,1058459725644292241),(1619,132506990272655),(1620,133605831155925),(1621,1094503917571219669),(1622,981904030141407378),(1623,86867525984283),(1624,139104596959389),(1625,9187564045425740357849),(1626,1044962122311000233),(1627,1117027412326662344),(1628,896304296508899468),(1629,16979992749),(1630,129207314784410),(1631,73450914551754191149842636),(1632,129207784546474),(1633,13355929156954645700650),(1634,139104395698349),(1635,1139543209560932520),(1636,91277847339953085911261201),(1637,1040448076048335047),(1638,118211392708743),(1639,1121523865061097589),(1640,972895730300936330),(1641,75264635376620353927921863),(1642,98416425255046),(1643,896306371543924372040243961903),(1644,8966135548799832473746),(1645,114852675792886373519163437),(1646,1094498968963571890),(1647,73450582456316567458594962),(1648,8523413684433464967302),(1649,968391031765778567),(1650,127007485845639),(1651,1040450824424702118),(1652,1040455773166624934),(1653,1612398074918617126),(1654,109412398870107956041179215),(1655,69823804979453883109982342),(1656,13651113095330943262802),(1657,111829918476942290041921591),(1658,129204025663563),(1659,1878064824006098994),(1660,576487143736950822),(1661,11437499272096421175334),(1662,127008023109774),(1663,977399330801049742),(1664,128107534688406),(1665,139104932765884),(1666,127008760782983),(1667,1040450275608436886),(1668,120410080534685),(1669,1121528813870399654),(1670,11585118260682304167978),(1671,1040450824827379878),(1672,1049465171377447046),(1673,1035947225669755014),(1674,136905372827849),(1675,9335174031210683580598),(1676,139104597401805),(1677,106390195055573522660458525),(1678,1085496717980688557),(1679,837756402579759239),(1680,827016490278240978391219650574),(1681,13577731441903123890273),(1682,113260301246479),(1683,164378196393990),(1684,96217938935951),(1685,8523413693231168536710),(1686,1094503917571063974),(1687,126458199138375),(1688,1094503917638443174),(1689,1139539913509036205),(1690,136905372278929),(1691,891425031574052344718489354278),(1692,133605361377482),(1693,12322906976431257542726),(1694,73450730012249808406995078),(1695,1116992771736354838),(1696,1139547611231781052),(1697,8486321992267675230262),(1698,127008760971369),(1699,130304208887976),(1700,1085496717980590253),(1701,132506721837201),(1702,133605831221461),(1703,133605830893749),(1704,13577348635934797389872),(1705,1085466478122467473),(1706,26599578134329822517215302),(1707,12618554794363924963350),(1708,8597223194671640666322),(1709,9187577556771357917313),(1710,1896078671618916402),(1711,1139547609419653289),(1712,1139544862318485692),(1713,139104932954293),(1714,86441553675605619815735313),(1715,4908912642396202648349303235002568),(1716,9187460452737296728210),(1717,13355929156955920621615),(1718,123155906789409),(1719,1094503917571219657),(1720,1121523315976298665),(1721,65894353330339971014918343),(1722,73450582442805770187129014),(1723,9187577560622870315189),(1724,8892398125847945208020),(1725,1121524415823773900),(1726,1932092624492609558),(1727,129207314800782),(1728,8597218685024632193230),(1729,15033679905),(1730,1121514518809747640),(1731,76473450272546471334445200),(1732,139103993176252),(1733,11585118260681968443421),(1734,15100797073),(1735,13208386729564038815782),(1736,15033565217),(1738,10469777441),(1739,9150666051479267508390),(1740,9298276032309361516649),(1741,8707921672960638042284),(1742,98967926169768),(1743,86446239585456102966550542),(1744,9298240006267967209642),(1745,13355924648408021327914),(1746,36573105438660073663922220),(1747,9150404784419448447030),(1748,1058466322848104531),(1749,1841989291568414730),(1750,111225787599529898527817745),(1751,12618117945200271351830),(1752,11437499272096421175318),(1753,1094495120404078731),(1754,981870484633411611),(1755,544988887132012576),(1756,75264524642109965081100456),(1757,1139547611231748280),(1758,118761685925911),(1759,544988887400448032),(1760,563012083009732650),(1761,711654509138894875),(1762,963872585442344983),(1763,133605361377434),(1764,63145347830456800377835441619514777626),(1765,11437373169657520111647),(1766,7969961829223145488518),(1767,11437247068317056942099),(1768,1819518574713471015),(1769,134705208270977),(1770,131951059410991),(1771,109412398870107956040917039),(1772,12322888959833724805134),(1773,945841687614447643),(1774,1824026575072108616),(1775,9298240006267967193133),(1776,1837537373954220104),(1777,1058470171944239243),(1778,222109000056931),(1779,10847144907794660253719),(1780,15089702393262884872232),(1781,1842038771873669164),(1782,13208337187768711438383),(1783,13893156879),(1784,133605361148051),(1785,127007485730951),(1786,79172421165135),(1787,1914089222441812010),(1788,106390084321065885076029457),(1789,129207314800787),(1790,70126220951324129169359015),(1791,120410415964299),(1792,1751932692720738310),(1793,1121530463808970936),(1794,9187573052624927580329),(1795,1085496716705767594),(1796,8966135553199758000274),(1797,316950431165883833704062992415),(1798,1751930493697449994),(1799,792729752825872427),(1800,11437526291494759424041),(1801,4722884455657577725994),(1802,17833574498879822037737478),(1803,299598718729367594470465421318),(1804,117581244339748101895807014),(1805,18943669410329915909079727572120764447),(1806,136904298823840),(1807,3911169165217732329512),(1808,1139547610493419733),(1809,9335174031210683621558),(1810,1360184397399375886),(1811,1823983689688825871),(1812,950361788171845811),(1813,139104396075184),(1814,132506990272657),(1815,1085471426461630593),(1816,11585037196439035723823),(1817,100949475365906288218857486),(1818,113813010768017),(1819,9187523506980705968257),(1820,69520835506141548071215146),(1821,16175136817),(1822,626472924403067052012930293960),(1823,139104597409853),(1824,626472924366146514227314466984),(1825,9335147005214604058805),(1826,132506654941360),(1827,139104932561077),(1828,7600842271573506523158),(1829,1010267275345448851108805279782),(1830,86441553765684210439553055),(1831,42041724006837904197098694317402849483),(1832,13356375013869389955087),(1833,2454453841690544221455374980022290),(1834,1135026959375073312),(1835,14206428078128464511811598),(1836,6936745973573070520459),(1837,108202661326189092844003375),(1838,4722803382067117948959),(1839,10603995169),(1840,76473745663672971553325268),(1841,9335110971468507898056),(1842,4722884429816101527578),(1843,1062978719373934731),(1844,113259361722383),(1845,307042983687456023622700843014),(1846,8670879544034477555811),(1847,1121528813870317752),(1848,7563885732483294199953),(1849,6235751686022261489800),(1850,132506654679185),(1851,128105185681579),(1852,2596455474971368998528150712025120),(1854,8634098644228005576842),(1855,111829881506892948957519927),(1856,139100906021032),(1857,1824007880823758854),(1858,136905372827817),(1859,108203104088588605979025455),(1860,614090803558139169737283010694),(1861,708177872841491411418101317646),(1862,85771571437601),(1863,4722929496602325114972),(1864,76473450479738993033724076),(1865,284753715345052498618726211606),(1866,4722875442959758254112),(1867,9298140900131283918875),(1868,708167595791243854139286085654),(1869,136905372827777),(1870,9187514500331408662735),(1871,1121528813937426601),(1872,1058470170803527819),(1873,72846414748459278966317232),(1874,14905478146905801613352),(1875,8043618171433854951451),(1876,100952906644960378473758767),(1877,102815143002256),(1878,1040455771018895529),(1879,963872581348958266),(1880,284752505349182113926925770781),(1881,1094495120403980427),(1882,12765664862997775466522),(1883,139104596992181),(1884,139104932790453),(1885,132503030800430),(1887,96218073235600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2537134,get4 s2537134 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2537134 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a242dd8d870d6d 0x75c3038b0d0c52 0x2c2c0b786af063a 0x21fc0b7831d017e) (w 0x171c13d806d0526 0x25943f48b0a817f 0x75c2e380bf030b 0xa4c0b7806d063a)) (q (w 0x259427e8c80817f 0x75c1fb8c530722 0x1bb6149806d0d5e 0xe4c2c186150b99) (w 0x1ddc22188eb139e 0x4143c984c100e2 0x11ac2b583831072 0x10840e18ab7110a))) (q (q (w 0x3204441872f0aca 0x21e41f084d903ae 0x21fc0b7887b063a 0x2fc42686af0526) (w 0x103205fc6ed1102 0xc740eb8b091912 0x1b4357829302de 0x1bb40c280bf0dda)) (q (w 0x5bc036831d03ae 0x66c35840bf8526 0x181c1c884af1c06 0x75c4b68c8115b6) (w 0x61605f806d0d5e 0x5440ad818d1071 0x18561b78eaa831b 0x257a38cc1d70d62)))) (q (q (q (w 0x21e4431846b031a 0x274442647db8e32 0x218c0c682e106fe 0x28fc4ba85e51102) (w 0x1ac41ae84a90c9a 0x110c1c987db110a 0x1034004856500ae 0x1bb40b7887b071e)) (q (w 0xc7426c829307c2 0x1abc25781d7030a 0x221432686b1069e 0x110c2b283930fb6) (w 0x1bb4206887b00ae 0x75c1c784af0952 0x5bc35784d9063a 0x1f6e0c2829307c2))) (q (q (w 0x1b4357831d0a05 0x5444af406d8fb6 0x56c4fe47db88d6 0x11ac3ed895f104a) (w 0xe4c30a887910c6 0x15e444286890b22 0x21ec55b86ad0d66 0x1594376872f0842)) (q (w 0xf8405f818500da 0x1abc26c816f0526 0x21ea036c1d7063a 0x2fe09f81471266) (w 0x21ec55b87931109 0x110c1fa842100e2 0x21e42a48393087a 0x1cbc4128839017e))))) (q (q (q (q (w 0x158426c81d709f2 0x15940ed81d90386 0x31467e416f80da 0xe3c303862d0a06) (w 0x278c62841858716 0xc7606284428527 0x18561c88e4507a6 0xf844e884251099)) (q (w 0x17946ff851700de 0x29d41c9854880df 0x21e44318ddb00de 0x12a4358835d06d6) (w 0x18240f58615095e 0x1ce462988810526 0x20e473a8949030a 0x75c6f9816f12ca))) (q (q (w 0x7640e1856109b2 0x5be036856503b6 0x347c03781e71291 0x76c0ec886306ea) (w 0x2204496860900da 0x4fc25786b106ba 0x3034584840d0a36 0x314c0b7856510da)) (q (w 0x1584254838d071e 0x1420c2c96503ae 0x7ac04b8035056e 0x6144e6836b0016) (w 0x314c3588609081a 0x12bc254892d1612 0x1b40ed838d071e 0x25940eb886d181a)))) (q (q (q (w 0x1460b785650ac2 0x140c1e9831d130d 0x75c4b2886d00a2 0x5bc03685650ac2) (w 0x21ec55b897880a3 0x75c60687fb0842 0x288437c893f0982 0x76c41280bf0386)) (q (w 0x41427f84fd0722 0x21e403681d91072 0x5bc02884d909f2 0xa7a028c5610aca) (w 0x252400f809b0566 0x4fc4e8806f109a 0x20f2037c5e50a36 0xf642218bd90132))) (q (q (w 0x12fc26085010726 0x2fe26c845f0952 0x24fc05f806f1c9d 0x95c1f085cd0f7a) (w 0x17945e68879181a 0xd745ed88630c0e 0x2574442856b06e2 0x17ec4408a3f0aea)) (q (w 0x1ac40cd8e0310fe 0x2d1c30481eb1ba6 0x1b46408d3503ae 0x66c34a805112da) (w 0x18240f58dd30d62 0x25b46408d35168e 0x1460eb806d00a2 0x2e5c3bb406d90ee)))))) (q (q (q (q (q (w 0xe6c58f8ba50bca 0x112c40b406f8ad6 0x144c24c85550e96 0xb9c20e834518be) (w 0xacc157874703d6 0x8fc2fc884d0f8e 0x26a469d8da30476 0x1e9c3b1878513b2)) (q (w 0x75c34e85830f5a 0x3204309896d0cfe 0x2fe2b5806d07ce 0x5be23882cd0f01) (w 0x616121823b1cd5 0x1b840cdce3f0695 0x5bc0c28da30f86 0x18ea0ecc3e70d3a))) (q (q (w 0x1ef43c189910942 0x61437e8da308ce 0x7640af815d0d92 0x1a7405f8397073e) (w 0x1b4640861303ae 0x12844ef40bf8ad6 0x1ef44c885091842 0x90c0cd41d98b9a)) (q (w 0x5740b7419b82be 0x144c0ec850c82df 0x1b543f3875108ce 0x641cb819b02de) (w 0x1fbc3c285850b06 0x1f0c3de87c10dc2 0x1a242dd80bf0b9a 0x181c31686290b32)))) (q (q (q (w 0x1bc43c8bcd0822 0x13640eb869d0ad6 0xf9c4b6867f1902 0x2eec5e6401980da) (w 0x22143338ca90fc2 0x25b40eb887b0032 0xf6434940199902 0x192460480ef018e)) (q (w 0x323a037c66712ba 0x13ec5d840bf9912 0x1bc05f838b071a 0x75c44085750032) (w 0x21fc640896d00a2 0x32246294019867a 0x32044b681d70032 0x3a143448d5a8033))) (q (q (w 0x75c2fd891900df 0x18a2063cc8112da 0x1be640896d00de 0x2c7c442866715fd) (w 0x25b426c81d710f6 0x1ac20cdc87900da 0x1a4c0ecc22b1c5e 0x95e0eb8c8112da)) (q (w 0x95c149c6671761 0x2fc1c6898707b2 0x17943038bcd0336 0x31c440857500de) (w 0x75c43f801910c6 0x66640896d00a2 0x15e433381d91b75 0x24643038bcd1562))))) (q (q (q (q (w 0x642d78a4315b6 0x32044b6805103ae 0x7ac19b89168033 0x257432482f701de) (w 0x218a037c96d03ae 0x8fc44040bf86f2 0x75c1ae87b30696 0x31e431827b1902)) (q (w 0x1b84431818d0691 0x15a42e687c3069e 0x21ec1f385651952 0x22040368051146a) (w 0x1ac41ae89750bca 0x314c257864d057a 0x12a400c81d7071e 0x76608488508337))) (q (q (w 0x16cc31782b70e31 0xdac58f81eb10fe 0x2d4c35885e50c12 0x1ffc289818d10c6) (w 0x159425784d90ee6 0x11ac440806d07ce 0x13cc43c819b110a 0x12a46298a3510f6)) (q (w 0x13f40eb8051071e 0x6344e842578032 0x17941ae837910c6 0x15942578b530d62) (w 0x81c426888107ce 0x15e452f83930b2e 0x2e9443f8c7903b2 0x13cc43c806d04ae)))) (q (q (q (w 0x21ec0cd888509b2 0x1442548c53146a 0xe3c00c84fd03ae 0x99c130834a831b) (w 0x1ce41ec8ab08337 0x17945a942578722 0x21e45d8887b163e 0x13640eb873910fe)) (q (w 0x220402888770032 0xbdc2bc825685ef 0x1440eb8baf18a6 0x95e00c8885031a) (w 0x75c64480190e5e 0x15ec522425784ae 0x18cc00d83d9031a 0xbde0eb801904ae))) (q (q (w 0xbdc43f85b3198d 0x18a40eb86b313a6 0xc61cd803085ef 0x21fc2ca81ed1199) (w 0x14443b84d90062 0x6341c883d307b2 0x21e40ec8c2310a2 0x95c319801b0e72)) (q (w 0xa844c3401b8032 0x21341c0801a863b 0x6e0eb82f70c0e 0x25cc0f6859514dd) (w 0x6c41c810512fe 0x70c028887709b2 0xf6439c88790aca 0x21340c6839107a6))))))) (q (q (q (q (q (q (w 0x640eb82f70c0e 0x10966c68d248037 0xc7400d44719cd2 0xe44028884d08e2) (w 0x75c17b8607031a 0xdc475f401b8032 0xac40f5866f0d62 0xf6400d8d4b130e)) (q (w 0xbdc30486070722 0x159412b81d7031a 0x414485401b8032 0xdec4678862831b) (w 0x20e447d883d04af 0xe0c0e187c306fe 0x17942b485650b9a 0x13f427c8ab71cc2))) (q (q (w 0x75c00c801b12ca 0x2fd441242f78a0e 0x259427c887915e6 0x242c0eb80190036) (w 0x1446b88ab10d12 0x6400d896509f2 0x1445378d54863b 0x259427c887909b2)) (q (w 0xf661f3801b0032 0x98400880db0489 0x1042a285d3147a 0x15ac1cd8b1f0b12) (w 0x23ac3b088b51a42 0x144c4d48777139e 0x11ac26087730ffe 0x2c7c43f424587ce)))) (q (q (q (w 0xc741ec82450c36 0x144260877b11f6 0x171c2bc827b09b2 0xf9c17b888508d6) (w 0x644b284f910f2 0x13e443c818d0036 0x63600d801912ca 0x1ffc0a581610a25)) (q (w 0x3554378875d072a 0x90422886cf086a 0x1c7c7348811047e 0x104426c80511106) (w 0x63442683e70b8e 0x363408380ff08d6 0x13e443c81051072 0x259427e8a3b0722))) (q (q (w 0x220a07fc0190036 0x247c35841078036 0xdf455888390d12 0x6427c80510d3a) (w 0x218c0eb801b12ca 0x15e40c6884d047e 0x1ffc28985c70c66 0x136407f84c10ee6)) (q (w 0x259427c887908d6 0x52e1f3801b0032 0x186c38f84250869 0x220c00c801b00a2) (w 0x1d844e7814b0ba2 0x11ac07f84c10eee 0x259427c887909b2 0xf9c2e380190036))))) (q (q (q (q (w 0x41a07fc18d109a 0x152c41c8d8d1d52 0x1f0c3e088fb0ec6 0x15a42b285cd0386) (w 0x221455b8e610bca 0x13e443c805101fe 0x6400d896509fa 0x21341f3850703ae)) (q (w 0x297444240ff831a 0x8fc403885110c6 0x375438f8e690062 0x21e426c805103ae) (w 0xf9c00c896509f2 0x171c2ba818d109a 0xc600d80ff10fe 0x20e469281471445))) (q (q (w 0x2bac6c68825038a 0x21341f380510062 0x3fc43f839b031a 0x644b284f910f2) (w 0x25040d440318036 0x147422f813f0982 0x29ba07fc42117fe 0x15241c981078b22)) (q (w 0x171c2bc84d900a2 0x1ab434485650386 0xe44018887b10ca 0x21e40eb8a3b09fa) (w 0x6c00c896509f2 0xbc1c984328297 0x256c39d81ed0ec2 0x79416487ab0076)))) (q (q (q (w 0x2c22881d910a2 0x20441c0886306ea 0x6c40d989af02e2 0x221444188791b1a) (w 0x274c5d083fd07c2 0x146c0c7813f06ba 0x13e443286b30aca 0x28ec4b284fd0722)) (q (w 0xee0eb80190036 0x4fc01d814b1071 0xee018887b0a36 0x273c4d48591117d) (w 0x41426087770ee6 0x1a242bc887909b2 0xe4427c88650d5a 0x75c00c8a3b09fa))) (q (q (w 0x35520a5c01b12ca 0x36344088451020e 0x1c4e3814b1072 0xec22f85150922) (w 0x21941f086ad0d12 0x136402885791742 0x13f41c884f910f2 0x171c00c8a3b12ca)) (q (w 0x220c0eb803110f6 0x2b642b2403b8036 0x259427e8391156e 0x75c00c801b1476) (w 0x20e408280fe820f 0x2adc2b281c3020e 0x1364018887b0076 0x13f41c884f910f2)))))) (q (q (q (q (q (w 0x6400d8a3b12ca 0xb242a2403183ae 0x218c0ec88510ad2 0x21fc1be83811562) (w 0x20447348451029e 0x1441c18d8d109a 0x2214441887909b2 0x2e8c43d86ad0d12)) (q (w 0x13e40eb8601156e 0x28ec4b284fd0722 0x6c03680311102 0x2b54412403b8032) (w 0x23ec5798b27020f 0x41448f8c790ef6 0x2e8c43d803b1072 0x180455b86b3110a))) (q (q (w 0xe4403680311102 0x28ec27c84fd10f2 0x136400c801b12ca 0xc5200cc1d70d3a) (w 0x64641401b8592 0xee1c180ac8063 0x1cc2056c019036d 0x15ac6c28589064e)) (q (w 0x2f5c43f8a9503ee 0x18cc02888810af2 0x3ec2678393109a 0xce20a5c01909a6) (w 0x2a5455a8e6f0ce6 0x25b40a58b9b17de 0x134c0918851015a 0x1440eb838310f2)))) (q (q (q (w 0x11ac22f80310032 0x48e6c08690815b 0x27142ba414b956a 0x258c33386490b5e) (w 0x53e00c81d7110a 0x25b40b0c0190ac1 0x117c056814f031b 0x33141ba40ad8062)) (q (w 0x2dbc0eb89d30d66 0x14428d89af02d2 0x2b443d818f83ae 0xc2056c03108be) (w 0x15ac4ef418f831e 0x2d6c348887f0ca2 0x22042f2838d0922 0x644b18579110a))) (q (q (w 0x102c00483e112da 0x1440eb85fb0c0e 0x6c471083908363 0x75c4b680190c0e) (w 0x1ac45c4869a8367 0x641c8867102ea 0x6de0eb8d0912da 0x9164b680190d21)) (q (w 0x21fc42887d71099 0x2d6c54d88630706 0x19cc14981eb02ea 0x6dc1c682450ca2) (w 0x258c44285790366 0x17944b6801900a2 0x17ec44086070c12 0xb243ea417583ae))))) (q (q (q (q (w 0x214443c88630736 0x11e44428bdb0ad6 0x30240f5887f0702 0x16e42dd85af0722) (w 0x17ec44081750b32 0x2b401886090c0e 0x5d60c781d712da 0x174c06d804903e1)) (q (w 0x273c06383470b0a 0x1f743ec86e111d6 0x218c426863b047e 0xdb41c1856b04b6) (w 0x194444081eb06ba 0x2dfc4e986b3110a 0x30242bb887f1776 0x16e42dd85af166e))) (q (q (w 0x31e0eb896d0b32 0x6ce359826f0c55 0x31c31441b783ae 0xc4056818f02ea) (w 0x5d63148030818f 0x1ab43388d670919 0x6402881d7156e 0x5d42d785b9018e)) (q (w 0x25420bac96d0062 0x25b400c81d700de 0x144c1cf8e8280df 0x1fbc3c287e50b06) (w 0x277c3de87c10cca 0x1bc442856b0b9a 0x19c41738bdb10c6 0x7ac43f8575092a)))) (q (q (q (w 0x16e42dd85af0722 0xc40eb869d0b32 0x22041f3896d0cfe 0x15ac4a989de831f) (w 0x644b1888507ce 0x12320f8c1d712da 0x1b9c2c88391075e 0x258c2bc81f110fe)) (q (w 0x181c2fd8881031e 0x75c0ba85e50c12 0x25b405680310032 0x2f5a0bac0c710f6) (w 0x2b6c2fd85790706 0x53c319801903ae 0x916018896d02ea 0xc412dce9b12d9))) (q (q (w 0xe6c0a5887884c3 0x19443de87ef0b06 0x7c44ef85cd0b32 0x17ec44083e70ad6) (w 0x91443f82610bca 0x31c43d8175029e 0x6402881d712da 0x2b60b080ad0062)) (q (w 0x31e2c18b070a25 0x31a0a5c7650869 0x56c442846b0ad6 0x19c45ed886300de) (w 0xe6c1c881eb07ce 0x182430388810aea 0x21fc2cc85b90b76 0x290c317862d1c56)))))))) (q (q (q (q (q (q (q (w 0x20e40c6803103ae 0x192444240c7815a 0x204415980c6829f 0x21ec0438077109a) (w 0x2b401881611072 0x181c22f818e818f 0x38ac6c085e50c12 0x75c521862f0c5a)) (q (w 0x634018801900a2 0x1dc42688110566 0x20e443d8879010e 0x158406380ad0062) (w 0x3adc1f740c78032 0x2dbc1c881eb0956 0x18b42dc85bb0c12 0xacc4b580510c5e))) (q (q (w 0x21c42680771022 0x640c680c71072 0x31e0eb8031015a 0x2ec40f58cbb1c55) (w 0xe342dc804d17b2 0x2a6c0eb80510716 0x1360188019031a 0x2f640f58609036d)) (q (w 0x640c68a9b03ae 0x181c14941618062 0x1b9c2d78adb1232 0x2cec21c4175956a) (w 0x1bec49f8761098a 0x63e61981150df2 0x146c1f0813f1445 0x17ec71e41b78a2e)))) (q (q (q (w 0x23ec09f81aa83e3 0x160c1f087af0a3a 0x7c4440856b00c2 0x6dc60488850aee) (w 0x214402681610b32 0x5d443f839b031e 0xc400c8051096e 0x20e40eb80c7031a)) (q (w 0x181c5a3404d815a 0x16bc6c084790722 0x6454d805102c2 0x1860eb818d0062) (w 0x2f640f586090365 0x6454d80610b72 0x21e40eb818d0062 0xf8421c4061809a))) (q (q (w 0x4fc26a851d0726 0x1d840d681ab01f6 0x5863ee87d911f6 0x75c5fc8a1d03d5) (w 0x247444041758032 0xdec5eb887f0ad6 0x18fc2b482c910c6 0xc400c81d70c76)) (q (w 0xbfc0ba418f831a 0x640eb86b10d2a 0x21fc5f7840e82eb 0xdec1b68bd703d6) (w 0x634018801903ae 0x2d0431f41b38ad2 0x27344194245946e 0x218c0d9863b08be))))) (q (q (q (q (w 0x214419382450592 0x2b441c816100c2 0x19cc3288019018e 0x21e40ba8667110a) (w 0x6ce0c681d7009a 0x7c422f8cf11101 0x16e46c0887f0aee 0xc402886991cde)) (q (w 0x31c056883902c2 0x199c44286510032 0x75c026887902ea 0x6c40c741f1831a) (w 0x181c5b7839108be 0x7c434581b30d66 0x19443388667110a 0x184428816102ea))) (q (q (w 0x64028804d10f2 0x75c063818d0062 0x2fa2026c0ad1072 0x360c02640518c12) (w 0x13600c8561015a 0x6454d80c7182d 0x63401880ad1072 0x21ec1f3888080c3)) (q (w 0x1bec3b084391232 0x31c0eb839b00c2 0x63401885bb009a 0x2aa45f7857880c3) (w 0x21fa0b0c5bb12c6 0x6340b0887900c2 0x1860eb80190062 0xf9c0d689670871)))) (q (q (q (w 0x21ec42888810206 0x28743388b570726 0x134063806117de 0x258c05688391536) (w 0x63400c80310b76 0x2b46c1406183ae 0x1840e1856700c2 0x642b340618032)) (q (w 0x1440f541758386 0x2b40ba8d82831f 0x1bdc2b58af482eb 0xf9c48688850bca) (w 0x220443186f30d6e 0x374c5a28bdb06e2 0x16bc028887f03d6 0x31c0c6803103ae))) (q (q (w 0x2b441c817500c2 0x38da0d8c04d10f6 0x75c0d8818f0032 0x6c6030818d0062) (w 0x17342e98b8f0309 0x15ac4ec839f02de 0x221437b8c991446 0xf9c0378d9f02b6)) (q (w 0x2f6c440857510c6 0x1a740f48dd3168a 0x5d4063861303ae 0x13443d80ad1072) (w 0xc42d7887f0362 0x182412d406f831a 0xc40eb806f03d6 0x51c412403180c2)))))) (q (q (q (q (q (w 0x2d5c43c406f90f6 0x288c1c9851308d6 0xc44b1888510f6 0x1ffc0eb818d0032) (w 0x6c403781ab0dee 0x20e40ba80c7009a 0x22c4440406f815a 0x19c403783e107ce)) (q (w 0x63400c81d70d22 0x136018804d10f6 0x218c19382c91915 0x2f645ed869b10a2) (w 0x221402681eb1ba6 0x640eb803112c6 0x5d403080c7031a 0x2432018c0ad1072))) (q (q (w 0xc2026c15b0efe 0x6603680190ac2 0x2fc2018c27303d5 0x1a64348860918aa) (w 0x16ec63840618c52 0x2b34030406d80c2 0x1be66286b280c3 0x18675c806d00c2)) (q (w 0x21f2036c8df0f1d 0x264440140ad9d1a 0x262440240c78c7a 0x138c08284c082df) (w 0x6162968aee82eb 0x29ca0c6c7790989 0x21c0d741b199ee 0x6bc21884c48367)))) (q (q (q (w 0x272440241d78a26 0x916292855a83e3 0x1a6212dc58b0d21 0x2012130c6910642) (w 0x237c53b4293939e 0x332a17bc5e70d7e 0xbfe220844307ea 0x285218ec45d0ab9)) (q (w 0x11342af4321827e 0xdb631c85128673 0x7c21cac7631205 0xf9c28941f187ce) (w 0x125c02281ba87b3 0x1f246488ac301b2 0x1b7c0d5800f0f0a 0xf2c0a28a791206))) (q (q (w 0x21fa1f7cbb518fe 0x8ec4d043fd954e 0x6ac1a58043001e 0x24a448186df14f2) (w 0x13743a8440b94e6 0x14d45da440f89b6 0x35f448144118d82 0x194c40044258736)) (q (w 0x115422d86fc88e3 0x1ae27b806a88ab 0x89c061801d006d 0x1a641ef85950886) (w 0x13fc2da83ab0ace 0xde00c8a72803b 0x20fa061c2930ba5 0xa4e52f84c310ae))))) (q (q (q (q (w 0x207c4148ac31045 0x228c0ad887087bf 0x12360e5887c88b7 0x2a02279ca930d75) (w 0x1afc48144f78592 0x42453084c289fb 0x1456629806089ff 0x15413685d704b1)) (q (w 0x6467c4259853e 0x15162fe8ab8853f 0x1526359826b0bb9 0x1104221821304b1) (w 0xacc04d862f0c5a 0x1ea4486421386fe 0x101412885e284b3 0x159e3d481aa8aab))) (q (q (w 0x1d422e8ae50355 0x174e072870a8b67 0x1fb230ac10314e1 0x166c49b461b889a) (w 0x19c439b86988c57 0x21c21c463f8d26 0x45409a8c328d17 0x31e2b580c6826b)) (q (w 0x22a234dc44d0fa1 0x1302357c8430396 0x1ade401893f15f6 0x240a373cd5710f1) (w 0x1bc66be86ed8032 0x31a434a84ab0925 0x204c44688aa8927 0x282c20285788e17)))) (q (q (q (w 0x149425d471999d2 0x56c38681aa8977 0x1c7e22884368e1b 0x380a398c3e11481) (w 0x187a39bc3350cd6 0x130a39dc3c50792 0x1d7627087478212 0x229a3b2c93f1005)) (q (w 0xd2428883df06ce 0x367c37b89290ffe 0x47426b43df9b6a 0x21ea37bc3b30912) (w 0x21fc43c888513b6 0x31c44247739102 0x31e00c888110fe 0x4d23c0c2091729))) (q (q (w 0x137c2ad478388be 0x1e9e23c851a8f27 0x25c23d6cbcd00c1 0x2cd421c47af86b2) (w 0x1f0633386488f7b 0x346a336c38f0cd9 0x75449047c38d82 0xc76363831c8fa3)) (q (w 0xce2122c6c10489 0x1b1402d43398d8e 0x1b064bb895480b7 0x462362c52d124d) (w 0x143d741198032 0x1f560e58e5c8f5f 0xa4a3ebc6bf1d1d 0x8c45264293896e))))))) (q (q (q (q (q (q (w 0x1f6600c8d3e8463 0x16ca0e8c01903a1 0x19fc02d45b3854e 0x1b0e361899a80b7) (w 0x1d6a3edc01914d1 0x1af4238475b8d8e 0xcd619a8e4088e3 0x1aa35ec6c71d29)) (q (w 0x72c60e406b89f2 0x1f7600c8e488397 0x38e2118c3b30461 0x6416d47e18032) (w 0x16ce36385b285b7 0x2be2363c15b0dc9 0x3acc6e384d702e2 0x341467e46e5890a))) (q (q (w 0xd9466d47e799de 0x1c0439182aa8fdb 0x1c063e6864c8557 0x218c41c8d250099) (w 0x13842af47cd90f6 0x201e3348cd29003 0x18a2409c61115a5 0x33042fe862d1cee)) (q (w 0x9d613a8196902f 0xf6240fc32f0ff9 0x3a9c0d543d982b6 0xb7c32748299b3e) (w 0xba4169483f8912 0x2ada169c3150626 0x35b2432c6f31472 0xfba436c1c30332)))) (q (q (q (w 0x205c58d43ef8a4e 0x221c30d888290e3 0x186e43e887710fe 0x22361eb8dd511f1) (w 0x228e3798277156d 0x218a294c5290355 0x21ec43b88110a8e 0x229e41c85478032)) (q (w 0x2912036c01900d9 0x2c142f048ab8cce 0x14943c88255129e 0x1944444824503ca) (w 0x246c1bf8d830422 0x47426c83250c9a 0xde437b82dd0702 0x1c43b80191886))) (q (q (w 0x84643d887d0912 0x6441c8d830c29 0x200c3f785888f23 0x22fe0fb88b58ad2) (w 0xe4c1c1884d182a 0x643c8811b09ae 0x178a3c8c8630012 0x3692466c5db1a8e)) (q (w 0x17cc27484f10662 0xe4c2c343318be2 0x7dc038861d087e 0x120221fc71d11fe) (w 0x32cc2b044d189a2 0x271444444e98b5e 0x117c26044f18a4a 0x15cc55488cc8be7))))) (q (q (q (q (w 0x23e63358d768c3b 0x101c26989b10a35 0x242e69c84851512 0x245e2198415176d) (w 0x246a48ec8f91199 0x193248fc0ed01d6 0x7ac3378a3f02da 0x35443d28aa682db)) (q (w 0x157c2248de08f4b 0x209c50c49218ab6 0x43c4d048278752 0x14e2196c32d022e) (w 0x3a742b04539883e 0x24de16489b4924f 0x250640287610871 0x208a4a4c3e70869))) (q (q (w 0x36d443481471b86 0x254e3338a1c9047 0x33ca4aac23f1919 0x26a449487ab1386) (w 0x220c361887e8f57 0x626158818892b7 0x29ba2a5c54b10ed 0x17324afc3931926)) (q (w 0x22041f38805139e 0x2d7a4b0c01910f6 0x37546d649658e72 0x34f24b3c8831022) (w 0x1fc38e496d800e 0x43c6e74977847a 0x88c10d858492f3 0x1526301854892ff)))) (q (q (q (w 0x13b22a2c38f0a89 0x254c59547a98f52 0x1c924a8c6f312a2 0x33445ca49898ae6) (w 0x264e2b983af1ade 0x11ec4b78ca91b99 0x26be6ca887c9337 0x23924d8cd4310b9)) (q (w 0x8fc47f49b589be 0x303c58983909383 0x1aec47d82569387 0x40c2a8848d0032) (w 0x1040b1425790a2 0x34c1898db10022 0x1bbc39a89150352 0x1f0c34287f111f6))) (q (q (w 0x6448c88890ca6 0x40c2a8848d09de 0x1cd46d88b4281a7 0x1b6460f41638206) (w 0x24242008d7f1022 0x16640698883144e 0x1e643f8855f0d0e 0x6412b887b02c6)) (q (w 0x308c428888709de 0x1aea069c551091a 0xf3c25141638032 0x4ec189801100f6) (w 0x1cd448a81a9027a 0x10640b188fb0dde 0x13bc00c855f0ab6 0x1b40818551091a)))))) (q (q (q (q (q (w 0x214444380d3109a 0x15a44d240d39846 0x4f639c85608277 0x213212bc5e10bfa) (w 0x1c400c829b0e3a 0x8d4497887f0882 0x17f456743cf84ae 0x47414d87bb04aa)) (q (w 0x2c1e7885106f2 0x2a2c220825700aa 0x1fbc09d885084af 0x95438d83790bb6) (w 0x18b41508269050a 0x10e209dc84d046a 0x641ca43cf8ec6 0x1fbc3cd862e8947))) (q (q (w 0x220c4a388030542 0xe6c00c84a30e3e 0x122c0b889e88aa3 0x25020b8c87712ae) (w 0x20ba342c0191a5e 0x24c046800b1276 0x1a14682803a8ddf 0x5c421480710dde)) (q (w 0xdf460a403b87c2 0x1bbe28f848b1a52 0x1bba38dcc230625 0xee2b989bb0076) (w 0xec377cbad0d09 0xee0b88071037e 0x12140ce893b1b8d 0x1544408403b8076)))) (q (q (q (w 0x21f454f84d082e3 0xf842048a2d0842 0x74c72a455190f6 0x17842fe873910fa) (w 0x375471588890aa2 0x1c744a382350542 0x21fc002801900e2 0x28c42680251a5a)) (q (w 0x29401d80931022 0x9c01184d509b2 0x74e3dc819d08be 0x74c43c81710f71) (w 0x28c0498957109a 0x34b443f800700e2 0x922051c025004e 0x328c0ad81718e2a))) (q (q (w 0x251c450825d02b2 0x56c05f41d38e3a 0x23ec0e981af10a2 0x41405fc0190d76) (w 0x20e403885c7001a 0x21fc42688790146 0x21ec01280271a5a 0x11843b284c48aa3)) (q (w 0xe546ec84390896 0x29bc1bf8851022a 0x254053881110ee 0x6403888790aa2) (w 0x9c696887f001a 0x21ec0518839004a 0x7241bd85468897 0x20e404a80a71022))))) (q (q (q (q (w 0x40c0e940958146 0x9620e9c87b0032 0x21441bc88631522 0x1c404a884d03a6) (w 0x21fc00680190b8e 0x34b443d80a31072 0x2fa0e9c025004e 0x20941b78e550342)) (q (w 0x186a05fc87b028e 0x3041b7ce2b1846 0x395404a80a3015e 0x112c01184d509b2) (w 0x9c69681d310fa 0x3141b74461804a 0x395437984610332 0x51c41280bf1b06))) (q (q (w 0x342e38071027e 0x135426c887b1072 0x21340e9887d0046 0x112c04a80a3015e) (w 0x9c696887f06f2 0x389471540af804a 0x14a437d8a27126a 0x640388e550356)) (q (w 0x135426c80a31072 0x112c0e9887d0046 0x21fc1bc885103ee 0x213401280271a5a) (w 0x74c6c180af012a 0x240444440af8146 0x294c1f08a270a4a 0x56c6c187cd0a52)))) (q (q (q (w 0x6403880af10c6 0x136443d80a31072 0x67422f802309aa 0x9c0e9887d0896) (w 0x132057c095109a 0x314c44140bf8732 0x9220a3c45d189a 0x1c84144828704ba)) (q (w 0x56465187990e2a 0x39540a385290abe 0x218c1bc885103ee 0x25c40881cd017e) (w 0x21f404a884d015e 0x67426c845f03a6 0x1c443d844b09aa 0x8c00680190b8e))) (q (q (w 0x34b4051883910fe 0x286a04ac025004e 0x672057c095004e 0x13844b940bf890a) (w 0x6761f08684828f 0x74e05f80710a3e 0x74c09f8b391445 0x29bc41c807108be)) (q (w 0x2540578877017e 0x940138d2d0146 0xdbe4a5883883a7 0x21e41b7813f0ddd) (w 0x2bc43b8a6f03a6 0x25405f80a300e2 0x2be01280271a5a 0x23ec3b087bd035d))))))))) (q (q (q (q (q (q (q (q (w 0x414261877b0eee 0x21dc537856309b2 0x34b443c88391436 0x2fc0578d830386) (w 0x9401380a3012a 0x14c5bd402780e2 0x21dc0388684812b 0x25428f83e113d2)) (q (w 0x2de40054095804e 0x12dc01380950916 0x1ea443140958af6 0xe4c09a885106f2) (w 0x1c404886ff1436 0x209401d88390032 0x15c28f845f012a 0x20e40a2894a8147))) (q (q (w 0x71409a40af904a 0x2bc431837910a2 0x147c22f80a314de 0xec41c807100ae) (w 0x28e04a857b096e 0x27a428f819d10ed 0x1c4051800b0916 0x28e2bd84b7004e)) (q (w 0x218c057c0190f51 0x209441c8071038a 0x28c029800b02ee 0x25601d8027012a) (w 0xaf408a81ed09e5 0x27a432788511a56 0x2c245898917ee 0x25443f85731376)))) (q (q (q (w 0x20e40138019096e 0x26246e3403b8076 0x9c2b989bb0016 0x21e204ac03b10f2) (w 0x27aa051c03b1b8e 0x14c00580e511e2 0x21e424280270146 0x71201dc0950076)) (q (w 0x26146c1809595d6 0x64038837b0156 0x9c005811b1072 0x381c09e40a381f6) (w 0x56c450413d8536 0x46c41c80a310c6 0x21ec00c807101f6 0x28e013800b0076))) (q (q (w 0x13c444484af1155 0x95c43e855b048a 0x1bb20bbc4d90032 0x1c40cec1af0dbe) (w 0x218c01d887b02b6 0x1414346821083a7 0x84624482dd0c9a 0x221c1b7c8db1105)) (q (w 0x19441088a3304ae 0xb74078864d0966 0x21fc0e9810310a2 0x10ec1d484d309b2) (w 0x28c4f5842909ae 0xec013800b0912 0x214447589a483a7 0x21fc00c8119100a))))) (q (q (q (q (w 0x1e4410888508733 0x21ec43e839909ea 0x10a4005848910fe 0x256c1c08c228423) (w 0x8445198257110e 0x2a44268c150ad2 0x136401d81d31072 0x10ec1d4839309a6)) (q (w 0x122405189eb09ae 0x21320e9c0270016 0xdec41f8851117e 0x135c1c981d306f2) (w 0x6400584890146 0x22d2051c87f004e 0x7dc4dd887f0032 0x2b2443f88510146))) (q (q (w 0x20440e488a683a7 0x274047837b1072 0x220a047c03b0142 0x1bd422e878f02ee) (w 0x21f40e681ab0a52 0x204441c84d90032 0x194409e836e813b 0x134c26c80eb0c9a)) (q (w 0x3940768a33110e 0x26c1e9843b013a 0x25b426984d70152 0x28c07680e5027e) (w 0x9c038808f0016 0x23e43f803b10f6 0xe4c3d28a9f110d 0x95c4418dd513ea)))) (q (q (q (w 0x21342f2842910fe 0xe4c0e9409d811e 0x56c43189f506f2 0xec43d88830b66) (w 0x286408808f109a 0x1a5432683191065 0x11ec5e6866909a6 0x383422a40a98722)) (q (w 0x4645da898510a2 0x222424a85250152 0x381c2fd8a190722 0x27443e81cd0142) (w 0x26ec2f085690bca 0x2401e805700a6 0x1c440880ab11a2 0xec43d80270032))) (q (q (w 0xf62148839011e 0x21fc70385fd0275 0x134c25783910726 0x135c1d480eb0c9a) (w 0x14e00580ed01ca 0x222443e8d830edd 0x239c443891f09f2 0xe4c21d80531106)) (q (w 0x135c2b4865109b2 0x394392864d09a6 0x2c05180eb01da 0x9c038803d0122) (w 0x21fc047803b10f6 0xf64518950804f 0x178a029c59b1d0d 0x21ea02bc5db02f6)))))) (q (q (q (q (q (w 0x233c047c0711afe 0xe4204ec1151866 0x218a050ccab1ade 0x13bc6db409d813a) (w 0x3e418181988147 0x3822054c00900c6 0x22042ba887b05b6 0x2a2c1c883f707ea)) (q (w 0x20e404b83ad1316 0x3961bf884d0702 0xb6c4c0832110f5 0x37cc2ba896f057a) (w 0xe0441c80191102 0xdfc426837910c6 0x20e4483878c81d7 0x56c04b8aeb10fa))) (q (q (w 0x3b641c886310f6 0x4ee0e2810514e1 0x3ac6bf887b01da 0x25c43c801901ca) (w 0xde443183811072 0x20e400c813a81cb 0x384c43f40eb90f6 0x22041f08df3047e)) (q (w 0x347c0758d7f0a3a 0xe0404b88790032 0x22141bf884d10c6 0x384a075c37901ca) (w 0x37cc11f887f186a 0x6407687bf1102 0x218c1c0809710f2 0x394442837f109a)))) (q (q (q (w 0x25e00580eb06f2 0x18b2072c599186d 0x2a2c1f085d10bca 0x273c48782a11baa) (w 0x220411f8805126a 0x1d41bc88630032 0x20e4408837f109a 0x72412c40eb8702)) (q (w 0x218c00c840110f6 0x20e4408807506f2 0xdfc42680eb0702 0x25e00580971516) (w 0x3ae4418dd51411 0x2262076c16f0c49 0x33e209dc90311ca 0x305209ec2350542))) (q (q (w 0x16bc633416f87ee 0x1c67e809682ef 0x2fc04b417b800a 0x2fe003800502f6) (w 0x5ee0038005012d 0xedc05f8a1b0af1 0x8c440d40bf98ca 0x82c0028a1f1732)) (q (w 0x8461c08d8283a7 0x5dc05f81d302f5 0x5ec27c83ba817f 0x8e011811e82ef) (w 0x20ac43383df1071 0x3e41928195057a 0xde4556868f02fe 0x31a42ba8629156e))))) (q (q (q (q (w 0x10842118211109a 0x77c1f083f5189a 0x1c405280a7004a 0x33345458bcd08be) (w 0xed436e8ce3193e 0x1c0bd83bb024a 0x239205fc177017e 0x1364666881108ba)) (q (w 0x25c441887d0776 0x5dc00c8007000a 0x2fe0bb8211017e 0x21f440889e71105) (w 0x47e09286dc81f3 0x49620280550bc1 0x17a0bbc49908e9 0x28341fc806500aa))) (q (q (w 0x1c409a40558122 0x389c6f2405f8726 0x19611f890f11fe 0x1c14713871d0add) (w 0xa8c15286d103c6 0x19611f8dd700ca 0x2460b3808d0381 0x4d667084cd19b1)) (q (w 0x1a520bdcdfd0b25 0x11ec33484d30e02 0x9520e9c39102ff 0x17f405e862d051e) (w 0x3a7a0efce0707ee 0x40c46742118b76 0x48408d89388463 0x95e24286e50a36)))) (q (q (q (w 0xa3e1708c5b113d 0x133a048c1d50121 0x201c267425b84b6 0x35d218ccbcd0722) (w 0x135a190c4cf0b16 0x1924326858b01ce 0xc842c5883e81cf 0xc860738689099e)) (q (w 0x39421b7c2d51c11 0xe664028985139e 0x239429084490ea1 0x1e54253831718fe) (w 0x6446f43b59206 0x29e406c851287bf 0xfe6481878502aa 0x108e1cd84df0985))) (q (q (w 0x146c09f8b390295 0x10ee19783128297 0x1d1a208c44d0821 0x4340eb444b89c6) (w 0x12f421b41d788da 0xc5a22ac6bd089a 0x241c2614317970a 0x31aa230c6f9127e)) (q (w 0xe2c3f4422f845e 0x13160ad81ae896f 0x28f2278c1511049 0x11a4320451f87c2) (w 0x1f1c364874b058a 0x18642fc87cb0f8a 0x11400982650442 0x363c1448cf90792))))))) (q (q (q (q (q (q (w 0x201447586bb0e42 0x30c20b8a731352 0x121449e42c58ad6 0x194c17b4417910a) (w 0xe561ca8d3a88d3 0x4e2294c56b19d9 0x29fa09cc07705f6 0x140a17dc6bf06ce)) (q (w 0x151e2fd8b9d125a 0x32fa2a8c7ff006d 0x6c22afc57316fe 0xb2433c8e650a12) (w 0x34b4442458b8ca6 0x148429186fc8b67 0x17e605487d08b77 0x59c3e884b10151))) (q (q (w 0x148c22385588153 0x148e37988848963 0x32e20e9cbcd03a5 0xea452d461b80d2) (w 0x345c44246258722 0x1a1611f8e0a8c93 0xb2415f82c700c9 0x20143428721139e)) (q (w 0x337444240658d76 0x13dc57e81b08d1b 0x284485468f8592 0x193e32788848d77) (w 0xd1a35fcba71109 0x18e432746dd842a 0x2212377c45f0ad2 0x21c26246f39236)))) (q (q (q (w 0x16fe5e685be898b 0x202a37dcbcd190d 0x40c41c407780ee 0x10e61f384388dff) (w 0x220a380c96d1109 0x11a6444888108d2 0x1d1e1398c9503d5 0x159e00c80870acd)) (q (w 0x382076c01901d9 0x2f7a070c27104de 0x9be00c846b0ca6 0x9c60ac83e90a25) (w 0x220a0ebc15503ad 0x28bc21a43e987fa 0xb2414084f287fb 0x23e2279c01909ee))) (q (q (w 0x272c40f47658ae6 0x22123bbc01909de 0xb544424485890a 0xb6616c888485ab) (w 0x2212335c66b1109 0x192c442466f8cde 0x193632688848c97 0x22122b9c5731109)) (q (w 0x18cc2bc477b9222 0x191632288848af3 0x2212323c6471109 0x18cc17246438c86) (w 0x156e00c855a85cb 0x1a1a333c6671109 0x6434046878032 0x1a0e00c86828d03))))) (q (q (q (q (w 0x221223dc47b1109 0x120c442447f88fe 0x124631984908907 0x2212245c48b1109) (w 0x6431144898912 0x187e00c861e8c47 0x1882354c0190d51 0x6435246218032)) (q (w 0x157600c855c8d4b 0xb8a2acc0190ab1 0x19a444242e38c66 0xb7e16f88848cd3) (w 0x261216ec2dd1109 0x281c442478d8032 0x15de31985768f23 0x1ae23b8c0190ee1))) (q (q (w 0x6463f46b98c66 0x1e9650a88848f37 0x22123d4c0191509 0x6454347b9956e) (w 0x1ef656088848f77 0x1e5a3e1c9751109 0x19b444247978032 0x1f165b288848cdb)) (q (w 0x2212182c6330609 0x236444247c796d2 0x1f3600c87fc8f97 0x200a2d4c0190b51) (w 0x6440247fd8032 0x201600c8a2a9007 0x2212405c0191501 0x6453c482f92de)))) (q (q (q (w 0x18de00c86369067 0x221218dc31b1109 0x18cc5af486796ce 0x227e00c8c3e9133) (w 0x2212450c8c31109 0x18cc5d048ab927a 0x22fe6218884916b 0x2e8a461cbe71109)) (q (w 0x18cc61448cf8c66 0x23663198b5291a3 0x2c5246fcc931109 0x18cc59e48e78c66) (w 0x240e66f88849203 0x23920bec17d1109 0x2c3c44248e58032 0x1c9e00c87269213))) (q (q (w 0x23b2488ccbf1109 0x645ef48ed8032 0x246e6a68884922b 0x221248fcd4f1109) (w 0x31f4442492d92ba 0x24f655788849273 0x22124a0c0191769 0x2dac442494b9a82)) (q (w 0x256e00c89ac92a3 0x183233bc6330ced 0x6447b460d8c66 0x25766dd888491ef) (w 0x22124b6cc031109 0x36cc442496f99b2 0x25d600c8a7e92e7 0x22124c2cdc71109)))))) (q (q (q (q (q (w 0x646e449ad973e 0x272600c89e0938f 0x22124e6ce431109 0x2ab444249d196da) (w 0x2786704888493bf 0x1fe600c87f91109 0x382a4f1ce231109 0x18cc60849e78032)) (q (w 0x248e00c892293eb 0x22120f0c01903c1 0x38144424a079be2 0x251e00c89469413) (w 0x153a20dc0190835 0x643e4454f8032 0x282e00c8c8c8f93 0x2b723bac0190ee9))) (q (q (w 0x643ea4a0d8032 0xb6e16d88848fab 0x399250acc9b1109 0x6473c4a198032) (w 0x23ce31988f29447 0x2212515ca311109 0x2afc4424a2f98de 0x23be00c88ee9463)) (q (w 0x1f6a519c0191939 0x20c444247db8c66 0x28de5fb88849063 0x29c21dfc633077d) (w 0x18cc5d74a398032 0x206e319881a9477 0x1df23dfc6330f7d 0x1c94442477d8032)))) (q (q (q (w 0x1c7600c871c8e4b 0x221251ecd751109 0xdcc4424a3f9a72 0x294e5bb888486e7) (w 0x612514c0191451 0x2f020c2c8850032 0x642534a5d8c66 0x1d7e00c875e894f)) (q (w 0x2212019c0331109 0x258c44247c18f82 0x2986603888492c7 0x13da33dc6330cf5) (w 0x6420544f78032 0x185600c86148817 0x1092534cd311109 0x6406144258032))) (q (q (w 0x7c600c81f08187 0x1e4a1f7c01907dd 0x6435b47938032 0x12ee00c84ba8d6f) (w 0x2212400c0191001 0x18cc3b947378e6e 0x124e31984928ee7 0x1cea063c633018d)) (q (w 0x18cc634473b8032 0x1b96372888494e3 0x1c620d8c0190361 0x643f647198c66) (w 0x1bde37b88848fdb 0x2212403c8071109 0x228c4424a73988a 0x242e48588849147))))) (q (q (q (q (w 0x221221fc019087d 0x18cc4b2461d8c3a 0x23e647c888492cb 0x2602432c8651109) (w 0x6440f49818032 0x96600c8258903f 0x24824a9c9531109 0x20fc44249218032)) (q (w 0x5b60b68884907f 0x22124afc95f1109 0x644bb491d923a 0x264e4c9888492ef) (w 0x25521b7c36f1109 0x262444249558032 0x39e07388849313 0x2212050c0a11109))) (q (q (w 0xc64442403b8076 0xed600c83b48633 0x4f209ac1351109 0xf4442413d8032) (w 0x5fe0bf8884807b 0x22124cdc99b1109 0x6402b4a05940a 0x95e12b888480af)) (q (w 0x4ee00c86330275 0x2212190c3211109 0x641cc4027804e 0xfe600c83f88733) (w 0xb12319c0191369 0x641ca42c58032 0x157e2af8884872b 0x12c22c5c0190b15)))) (q (q (q (w 0x74c44244b18032 0x1a1600c868483a7 0x1a3a032c01900c9 0x1aec44240198032) (w 0x1aee3a388848d1f 0x267a3a3c7651109 0xd344404765918a 0xd3643d883910c6)) (q (w 0x141426383db005d 0x117c449402f970e 0xd9c4e3834a8a0b 0x39620a8c1510a5a) (w 0x181c33a434b80b2 0x37da1b3c6b30d62 0x229233ac8030ad6 0x1a92442c89d09be))) (q (q (w 0x1b1441246358c6a 0xcd2362c88110ee 0xb24063433583ce 0x3a1c42848a590a2) (w 0xe52462c87f1102 0x1ea24cfc877144e 0xb244c049b58592 0x193432887cc938f)) (q (w 0x29e62f286a494ef 0x22d628b84a91169 0x194c61885390d49 0x29fe07184908a73) (w 0x31e4540c93f0ff9 0x2a1e15e864c950b 0x982545c13f1065 0x2502549c2110b72)))))))) (q (q (q (q (q (q (w 0x18240374a998a4a 0x18265b18b5880df 0x2132556c075128d 0x37b443f4aaf855e) (w 0x16643fe87ef156f 0x161447588029573 0x13c6278887a9577 0xc3a55fc4530ab1)) (q (w 0x1b0a560c3111bce 0xf4c6734acd89be 0x2de05b890e87a7 0x32465c83db099d) (w 0x15b46e8863c959f 0x16042ca887e95b3 0x1d8c2cc87650e3e 0x58c37680ed0e42))) (q (q (w 0x114442686131baa 0x1a8c0d645819022 0x240c39289848d47 0x1d963288a868e4b) (w 0x17ec3e186090721 0x1ee2304c57316fe 0x317434049038bf6 0x2b761c98a5a950f)) (q (w 0x290a572c46b0749 0xe4c38f4aef8566 0x2bce0af84f68e3f 0x1ff2171c2f905c5) (w 0xc040f54af59322 0xac41578e6f156a 0x5860b08260855f 0x6c2180c7f5115d)))) (q (q (q (w 0x11a444347f588d6 0x15b438985f488d3 0x2cfc5f58bd48beb 0x22be4ff88888e27) (w 0x28643af86a10361 0x19d2350c2c908d6 0xa9c556475f8bce 0x2a0654084c093ff)) (q (w 0x203c74c815b0efd 0x2c2018379102a 0x1d43c6440387c2 0x10f406a845f0806) (w 0x3a441c84c90776 0x2c1ac83c301f6 0xd6607484c90776 0x100e1ac80e9012d))) (q (q (w 0x100a3bfcb331065 0x1bb21acc3590252 0x1334015418d831a 0x221a015c0e906b2) (w 0x218a1acc87d0c66 0xac0584403915e 0xac47a81268163 0xae05884c901d2)) (q (w 0xaa058c0d31071 0x8c09640d38702 0x255c26684428047 0x8c01580e90852) (w 0x1cf2011c0d301d2 0x5244e486c906be 0x7d44e382c9029a 0x42421d402b83de))))) (q (q (q (q (w 0x374576847681a7 0xe6c212818d092e 0x1e3441980410106 0x130422f86f281d3) (w 0x1bb43d48779057a 0xff421b41278212 0xff626c803c825b 0x312c21dcbcd1641)) (q (w 0x125e1a08ad088ef 0x13262b98bc90141 0x13362b98b7f0d1d 0x632347c401125d) (w 0x8142d9473d822a 0x20562b98c2c901f 0x1f9a457c4f91641 0x121447847e78ae6))) (q (q (w 0x29e0538c9e91eb 0x255e2b9837b0e49 0x7aa556c47f14e5 0x2f605e8a9b1186) (w 0x38aa2afc4c90abd 0x29ac4e689bf1b3a 0x277449749cd8ae6 0x33044c5840895db)) (q (w 0x25bc17e8357119a 0x1f2c114814f0c9e 0x15cc6828007000a 0x246a17ec5b30416) (w 0x4f431643578ae6 0xe4446f8cc11af2 0xbf41ab848f1326 0x1c2b987cb03da)))) (q (q (q (w 0x16cc104884d000a 0x8263448560827b 0x1f2c2b9813d02fa 0x158209ec5b30416) (w 0x2be666082fd8142 0x15cc67085b3052e 0x120c5394aff827a 0x15cc18f864e8907)) (q (w 0xc7c4174a738b66 0x2c1657f85b30ae6 0x29cc5828323091d 0x16cc2b98cc10142) (w 0x2422191c00915fe 0x20bc6bc85c50716 0x233416a89df13a2 0x15cc191805d10ce))) (q (q (w 0x2bfc2d987cb0452 0x9ac35989388453 0x95416e85d703d2 0x15cc1bc800b182a) (w 0x16cc57f8207027a 0x824325413d8452 0x16cc09e8573063e 0x15cc57c8aff0f96)) (q (w 0x81e2b98af8827b 0x35ca104c60105f9 0xe2c2b08229898e 0x4f410487c315a6) (w 0xeac609426b8ae6 0xe0c0ed88a6863f 0xd441a981c306ea 0x15244e985650c9e)))))) (q (q (q (q (q (w 0x17418f826b0d66 0x15cc10487c310ce 0x24f2104c207027a 0x53c3e28a9f0d12) (w 0x82409e85730452 0x2b4c1c5814f8ac2 0x219c09e8573063e 0x2ee2114c5731236)) (q (w 0x9ae2b981e705aa 0x9ac466820305c1 0x53a135c57314d2 0xde453d414f86ae) (w 0xa2c44b8bb913c2 0x24243178c57044a 0xe2c5ca83d5075e 0x175c104813d0ae6))) (q (q (w 0xd5c103822904da 0x20e441e8e56844b 0xde42b281b90386 0x7b414c884d02de) (w 0xecc1c88c2f046a 0x53c22080710ae6 0x8a42eb813d044a 0x19f2145c357040e)) (q (w 0x365a14cc1e70b6e 0x315c2c982990066 0x53c5e483b30516 0x9b41ab82250722) (w 0x4f410382090452 0x16d4130413d8ae6 0x6aa103c391029f 0x36aa0acc07d02b2)))) (q (q (q (w 0x5545ae420981fa 0x56410481a90f1a 0x20e443e8d83076a 0x2efa104c16311f6) (w 0x6c43d48a850ca2 0x8a646e8244844b 0x30a145c2db0c9d 0xa2a14cc5c70dc6)) (q (w 0x56c2a8889308be 0x141c21488390fc2 0x8fc14c85c70aea 0x2552145c38107ce) (w 0xb6e28384f11116 0x220a18fc2211341 0xdc4ec8cd70c5a 0xa7c15081f10bca))) (q (q (w 0xa2c428823f03ee 0x222c36e432390fe 0x25dc3168883054a 0x58c370871d010a) (w 0xa840f882650bca 0xa2c42881f7053e 0x8fc191888910fe 0x1b1416d88888517)) (q (w 0xb6e21485c7047e 0x8fc16d85e503e1 0x147436c817883e3 0xb6e5e6869882f3) (w 0x1e42191c4890015 0x170426043538802 0x20440e4883886af 0xecc3cb88788393))))) (q (q (q (q (w 0x47430543b58726 0x242c55e8738823b 0x295c05043e7890a 0x341a2a8c573140a) (w 0xc8a2e2c3910142 0x1745a784d31732 0x180443387b91982 0x1f1c2e28551027a)) (q (w 0x149444443238ae6 0x154643e887b0efa 0x70c5c18bf30c59 0x17f443383e10aa2) (w 0x4f42b98cc111be 0x182e344817c8aa3 0x17ec35983510f65 0x121430588df0aa2))) (q (q (w 0x82c00f820508be 0x1f2c2d984d71982 0x20744c984d90142 0x145cc83b91a0a) (w 0x266c3e2401f8ae6 0x15462b980090912 0x182e170894304d5 0x182c49c81e71d11)) (q (w 0xe2c660842104a2 0x15cc4b7847b0b8a 0x182e00f85510016 0x2842e2847b09a5) (w 0x1084750860a8b8b 0x17142b985fd0016 0x116a305c01f0aa2 0x375444683d700ae)))) (q (q (q (w 0x8cc43680cb0e16 0x7ac1bb826b1d5a 0x15cc4dd813d1272 0x20a202bc839109a) (w 0x21dc0438289120a 0x1c5c183886d0696 0xb546cb864b03da 0xe0441c805703ce)) (q (w 0x13c42685fd0c16 0x93c1298867185e 0x2c02c805d04a2 0x8d41c7801f0aa2) (w 0x4f42b985c51982 0x2aac4ef81ea809f 0x23e430e40578ae6 0x15c670896f098e))) (q (q (w 0xffc128824f04a6 0x1714660801f0012 0x15e191804f0ae6 0xa5c10681e514f9) (w 0xc843278a6905b2 0x2c244883f1062 0x330400f804f00ae 0x13e19185730b8a)) (w 0x25cc4c289590d19 0x7c2e28cc1009e 0x4f8ae6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(12,8080196385067437056042),(13,11437499272096353927190),(14,1121523315909451977),(15,8671010164364979265650),(17,14161666199),(19,71032878373021100350234738),(21,34760565182894980355907613),(23,5030592244435372884401791496732807),(24,1121528813870022824),(25,616562451916671906465533198450),(27,416),(29,129207314276466),(30,139104932790386),(31,4612122900030191558685),(38,27506087995559712257204238),(39,1058472920454709362),(40,139104395567261),(41,886401642377635721902182293551),(42,113813211979915),(45,1035928528602734689),(47,60149335686491133622616095),(48,139104932995288),(50,37783101309035419481268255),(51,8892109854235006476430),(53,9335110970919221928151),(54,353),(55,16980517037),(59,100949475365900790123454481),(71,129206508535823),(72,716158662482206859),(74,123705662513185),(75,963884131992879242),(78,708172734500929640585205383199),(80,1058472920589369458),(81,66526963695648),(83,118211392954503),(84,8006607591352036368523),(86,123155772473377),(87,265729972281516046),(88,9150643506538531938401),(91,747748125482682656079890096145),(94,75264524660118867374694514),(95,136903090692231),(97,58830449360938),(99,1053968764427460658),(104,309514329630138465305336471574),(105,1396182410777255974),(106,9663946783),(112,7822230232504166776989),(114,1612416773058781282),(115,73753072219680453824766066),(116,282281462117727569246406565910),(117,111230030490288337657135151),(118,62129386946608),(121,94909975052706117683920943),(124,12987588814957059964960),(127,586849774873455586068528357398),(131,15099723792),(140,1117019163707097185),(142,8523382168583600005267),(143,968389382498607239),(145,75264635318065312367788238),(146,129758144356491),(147,76473745082632744527659063),(148,117658348609675),(149,13577312604388663763017),(150,826971452515142071626267508750),(151,12987070831177098764368),(154,38386042735230309766337391595998986354),(156,6775032974612055878588697816588305),(157,554663031952743786333545431062),(158,1058472921126355058),(163,3579060201952288956430),(165,66196436616743308373516302),(167,9187518998982025461928),(168,940939013525403961419945697309),(172,10551947481160811274251),(176,76473745654669071705899190),(177,432),(182,76472564896397571936026738),(183,71032730763038616022532234),(184,14905446625006609326090),(185,129207314407563),(186,1540297598853333023),(187,12470512455318239862802),(188,8080583733674698309770),(189,8560329705972183736494),(190,9187577556224219463794),(191,9187451444438664429682),(194,563012631691485213),(196,9335137998015349252265),(197,12765583798204147130397),(198,47834259308566),(199,1139543208956854429),(205,1414190210337841178),(206,17044175241230),(209,34759827421229969580310534),(212,1288047087694594070),(213,1288047087694594062),(214,1288047087694561294),(215,1288046537603203086),(216,63779392602162),(217,10551893420373029634070),(219,66196436612234760943820814),(221,3099395317538511470598),(226,10604478497),(228,10604380193),(229,508960090314432543),(230,123155906691105),(232,8855364982672240377944),(233,9187446934790850691186),(235,856757880895007686586643243027),(236,12214525975),(239,8892389103253648261258),(240,111234457600773039487164461),(241,222104838832168),(248,5755866086190589894703),(249,13208413748962376736809),(256,1121523314097250473),(259,75264155639666801374576808),(260,123155906256975),(264,136905372663977),(265,1085481322133446801),(266,17833685210871661313736710),(274,616528899539132577154924429334),(276,10588994101595125514272),(279,127006882013353),(280,10551947470167238508575),(290,12987070831177367224352),(299,1040451924875534450),(300,409860003831472142),(301,75264635322574959376261330),(304,1121523865061081256),(311,4612231017210795745367),(312,12765556771658379026443),(313,136905372786861),(314,76169189635252962353954964),(325,8485984209099603533871),(327,56221766033153742198685836),(329,846816880043695580120248672326),(332,1035891143395065898),(334,102261762416683),(335,26391433527334),(341,4132304886632550826000),(343,9187564043225642967215),(354,2515303550009019421672902249234470),(359,17531416866987303042629638),(361,6287829244992428595538186706436102),(363,1040451924875927757),(364,99517816004722),(365,1121523864994152632),(366,100617327632498),(367,102816350888050),(369,851282596369686643),(370,819754100241612915),(374,792727004046802990),(379,563013732679901244),(381,4612194957624229470234),(382,1058472921126240370),(383,1040451924674601102),(384,9298276029017134923869),(386,1139547061006008435),(395,29319734988390493440786438),(396,75264155635162102235725938),(397,75264524660127114651353202),(398,12987016787981905428497),(399,31736221446968253834412038),(406,299607785746815195682787483658),(408,4612231016112022298681),(410,9335174029561080242357),(412,12987016787981637378080),(413,16644513965),(422,94909310897861870236352559),(425,8670956121173276180594),(427,56826383301802037027020098710056026118),(428,1117015858729320480),(435,1139543210299195573),(438,104576326593708772664172570),(439,68312352552513623454531698),(441,9335174026808475754610),(452,74962293200719308108980422),(458,481935193277063238),(460,62565896143685233074757654),(466,846849518089030855946956030024),(470,113812943519879),(474,8523328116583991533599),(477,972895730905047175),(479,626472622171607639805522198643),(481,1499182),(487,1932087675817869326),(489,127008157278374),(491,927828394320977935),(492,104576031409769848825667615),(494,15637487750),(495,413),(499,1058469622188793970),(500,13208949747138566045766),(502,12765628834200420605963),(503,3579078210303484485661),(504,32039633624114613744893967),(508,409868250168680467),(510,139104931954777),(513,138550948626493),(517,2170366398229017461856369264246802),(519,1837521980254511180),(520,4612194978516896579613),(523,94909679837262884020650043),(525,7707625169460437423097580949741640),(526,921139219441970303187357696050),(529,103367622153040725921095702),(530,463919145969901590),(537,1504246261309063238),(538,1504246261309063182),(539,1504246261309030414),(540,12322906976431190360078),(541,1121523315238363340),(543,59489078611643519304379446552884011050),(549,1540297598853234743),(554,826978101976098343806891646990),(560,10589363421503380185110),(562,12322785372643577421855),(564,9298276037814301646908),(568,563016481593196636),(571,1121528813870309583),(573,118211795902578),(575,120410819158130),(576,1117025214578606280),(577,1121520566324584562),(578,120410953375858),(580,118211661160562),(581,120410684416114),(582,15032655903),(584,963886882650996851),(585,9187460449436949430387),(587,767549120744280908782603853851),(593,335),(594,1666466566462398514),(595,12986944727088460570656),(600,12986944727089064566861),(603,1139547061341700301),(605,37782510941182860168790047),(607,1540279456911474758),(608,1540279456911474710),(609,1540279456911376406),(610,86441553765684210439544854),(612,8892389116448593272946),(613,9335174029561080512725),(614,8892389116448727556210),(616,9150670557827942850775),(627,8855486620552029077654),(628,1121528814138876129),(630,10551803340134145040398),(632,119857236893723),(633,34758794277445106273533967),(635,517946396431958042),(638,28723617905),(639,34759864332729216101974071),(642,12766200861180743499802),(646,1558296054712647754),(647,12765561280206010277919),(648,1558296054712582170),(649,1558295504352788506),(650,1139547611097555148),(655,7505387883296789250697935456788507),(657,139104932561010),(660,896306371617738378730550288463),(661,1040455772025577647),(668,63140865400600210088290008187105935388),(670,563013731606028348),(671,1540284404713799735),(672,67797402372312750923445173886997069834),(673,139104396075125),(674,9187564045424532250829),(675,9335169526511544508630),(676,139103993348269),(677,10552465399517012033567),(678,26599578080272879938953242),(679,355810211233259542),(682,1058470171138973835),(684,1585320401323098192),(685,1585320401323098144),(686,1585320401323032608),(687,72846451641947976275509362),(691,355810211233259546),(697,129208120270962),(699,15436898419),(700,15705333875),(702,9187491979034602627275),(704,59848248285538505636569102),(709,37783396492986988374745143),(711,108202698242195238399959087),(723,4237642543515028428393852329292736487647207468),(724,931039717331005828323848421448),(725,109412029908191688335450154),(729,1058472919313989746),(733,1747449987975569480),(734,1085494518957547689),(735,626472924366146531271154008233),(736,28110587807869520008265734),(737,76171477306278366437531848),(745,14698078355),(751,8670987641972487217325),(761,1540347076943732758),(762,33853944816855327812714540),(763,61147003124512628533347499552801423432),(764,64078972113837596066586763),(770,1058458625931321514),(772,9335137998015349612658),(774,626472622134709627167352127603),(775,9298244509316563935374),(778,409860005374984223),(781,7564061374518230392974),(783,1657386792527921232),(784,1657386792527921200),(785,1657386792527724592),(786,7933054828629254725777),(789,299615645461810701747874029590),(793,544988887064903712),(794,114852565067381536404766771),(795,940939013525403965817992208413),(799,9335174025161289031864),(801,134705409843314),(802,134705409581170),(803,124808731189362),(804,9335174026812032729202),(805,134155586650226),(806,134154512908402),(807,124258908258418),(815,14020088512500382261301),(819,139104933027954),(820,136905641074802),(821,136905640812658),(822,1139542662825287794),(823,139104664068210),(826,517973337956999210),(827,9335169523759611019379),(828,563016481593065532),(829,1135041810433212531),(832,1693419988130267224),(833,1693419988130267192),(834,37782879731931553494065183),(835,1693419987324829752),(837,12322780866295170981919),(838,1017933926738837618),(839,1058472920723677391),(845,4612194984015663063088),(848,37783175023969513712836634),(849,26599578134303431016497166),(850,1711436585663037500),(851,119857237205085),(852,1711436585126035516),(853,124259378307186),(855,1035951070201561121),(858,139104597016685),(859,986372986695770134),(860,9298280537014675341427),(861,9187564043225642893426),(862,508960090113040416),(863,1053962723623813234),(864,120410617774219),(865,544997684231733304),(867,427444833521999235499864098696168592367630),(868,213856219643910),(869,13651153631026661179442),(870,216055242899462),(871,218254266155014),(872,213308745809960),(873,222652312666118),(874,224851335921670),(875,224853617901608),(876,14698496147),(877,3449143),(879,3514655),(880,3547451),(881,128658296430691),(882,8523382168580378509426),(883,12618554848791562485782),(886,428),(887,97863179329587),(888,48384350666774),(889,1139547609016713330),(890,3383583),(891,8523364149785433104498),(893,9335174015815440072885),(894,213310893555784),(895,10603651095),(896,8486470661086043594866),(897,220455571390504),(898,3187043),(899,3187015),(900,164380478373928),(902,18943669410329915171187442776304508942),(903,162179173138438),(904,3350823),(905,623997044324473768516387455091),(908,69823399115032921807872115),(909,11438098318466759311382),(910,463901001343385614),(911,12323321319691535917070),(912,3547439),(914,8338914727845095194738),(915,7626493056676983223126425174900808),(917,3099395317540793450536),(918,15101255893),(919,136904298930380),(920,13356357008817132494946),(921,2810167),(922,3547447),(923,9187564043223428407410),(924,123709622509772),(925,1657386792527667271),(926,391858252256043039),(927,1693419988130209847),(930,10551929453568162258970),(931,1121525515335147634),(932,195168951697480),(933,218258695880776),(934,3285347),(935,222656742391880),(936,224306009833544),(937,3318099),(939,9187564045425672847533),(941,34155733468823776454246414),(942,1540284404713701431),(943,4612203994514123972650),(944,3481935),(945,3514703),(946,115456573587507),(947,186372858675272),(949,27808651491856696322809878),(951,563003285842886688),(952,29319698144468883111936022),(953,111834272426527470155358258),(954,284755528881373903497283764246),(955,1139514067938713655),(956,3514711),(957,842271545871089778),(959,986399371216281622),(960,1040455772226838663),(961,63774047033422727061168142),(962,3514715),(965,37480131907821365445066780),(966,17594266599438),(969,12987052816778924843040),(970,3514721),(973,53332488683552),(974,886441239347285044121161228386),(975,11585118278274758623261),(978,120410818691186),(979,120410953392282),(980,30790016974870),(981,1032518461565258786913173037082),(982,1139547611097391308),(983,932353986195079307),(985,76473450479738993235148974),(988,139104932954226),(989,66526292402226),(990,1121511768218574962),(991,581898014790542441863391010931),(992,1139547610090717298),(994,76171477279255118197964914),(995,1139534964968824946),(996,436899196801646618),(997,1058473471284658290),(998,66528238829624),(1000,716158662347989131),(1001,10551803340134145040406),(1002,53332421566495),(1003,563013732679901276),(1004,136351656067094),(1005,1053968764359983142),(1006,927837191353401366),(1008,8486430115495793778730),(1011,71032915266509249380204658),(1012,9335169526511208865992),(1014,14020088509751536082989),(1015,3449191),(1017,36573880323514957748928556),(1018,522480784801194034),(1020,1032495794575179479632694444058),(1021,1035948325181448397),(1022,420),(1023,3416411),(1024,1585320400987488288),(1025,424),(1026,481935743771099215),(1027,75264155639667351533183090),(1028,86441553801710807428620317),(1029,32438948806682),(1030,9150593984536695742522),(1031,8671010155020405497970),(1033,623994324019996184319509495980),(1034,71032915284523648158122098),(1035,1085496717980836020),(1037,8043748803866770071667),(1038,1040455773166362759),(1039,66528238829623),(1041,8043618172539943247899),(1043,118211393167499),(1045,1135030266030686301),(1046,1058470171944280203),(1047,124259109585010),(1049,17594266632214),(1054,117659959279639),(1065,7600878300365559554063),(1066,117659958239255),(1067,8043744286519219970071),(1074,1139547607003365490),(1080,76473450479738995181469876),(1090,9150593986729276547159),(1097,12766200861180406939674),(1100,8523377665534265466995),(1101,136354475982937),(1103,7707625170669437038695704552898632),(1104,986407080079966322),(1105,139104932438130),(1106,8634112154473709068347),(1107,8043708259925788590112),(1109,94909679837260135241580603),(1110,34457559077345613054541847),(1111,1121523315909517519),(1112,139103993151661),(1113,14698537099),(1114,986407629768704115),(1115,945838393240854617),(1119,972895729294139506),(1120,132506654736553),(1121,1121515066753458290),(1122,108207494967663784778072111),(1123,12322934001327489499206),(1124,11142342353119804121105),(1125,3383655),(1126,1058470170803470504),(1127,1058466323318284403),(1128,9335169523211465982067),(1129,113813010899089),(1130,3449209),(1131,8264979067335235330075),(1132,1139547061006049395),(1133,544999334170386520),(1136,3088695),(1137,139104060014760),(1138,53332220182560),(1139,9187460451637516640371),(1140,13872496542763753201720),(1141,3481959),(1142,517972787932479526),(1143,66527433523256),(1144,129207314825423),(1145,74962256293718162583183475),(1146,1058466323385409650),(1147,1693419988130127928),(1148,1121525514999603314),(1149,3547423),(1150,129758144512043),(1151,11142297321521979711530),(1152,623994324019996184869802205299),(1153,1139547611097555058),(1155,13892698183),(1157,1058466323452584050),(1158,10551947470165694996494),(1159,11142315338119512449038),(1160,71032915275520298536501362),(1161,118211593576471),(1162,63779392733266),(1163,6774587279018832520536411041497158),(1164,139104396075240),(1166,9187537018878160076914),(1167,124257230561394),(1168,123323420671523352985853984),(1169,436899197002973213),(1170,15100797085),(1171,1121522766153736399),(1172,3416379),(1173,87421711769734),(1174,1139547610090455154),(1175,127008023109834),(1176,1302574),(1177,120410416455834),(1178,3481903),(1179,37783396492986988307603485),(1181,120407194820742),(1183,3449175),(1184,53332488618016),(1186,2547999),(1187,463901001410535438),(1188,12322906976431257542670),(1189,1139547610761625714),(1190,9150593984536427307062),(1191,3416445),(1192,1139534962686836850),(1193,1139547609419292786),(1194,481918149437284378),(1195,71032915284528045936205938),(1197,544992735355396134),(1198,1139547610493157490),(1199,614090803705659092327314899015),(1200,1053962166820683855),(1201,1139547610493419634),(1202,69823768099480934096117875),(1203,111230030490288337657126959),(1204,12617969311018801094687),(1205,139104395829424),(1206,1121511768487010418),(1207,8338874179505261527154),(1208,7637843854910089724038),(1210,32989308665882),(1211,3800385095994014294027),(1212,11437373171306787553299),(1213,13208413754460270542886),(1214,8633787858466026315806),(1215,1612345298024603689),(1216,481917599077490714),(1217,16174620839),(1218,120410952908914),(1219,132505715417264),(1220,1058472916428152946),(1221,127007485706375),(1222,94905289007702009469853725),(1223,120410080493651),(1224,3449203),(1226,8302021240799134081227),(1227,986406530055766216),(1228,5050894460773731803735194545209366),(1230,118208171532426),(1231,8855364955734205489222),(1232,1918659564040838266886),(1233,32340684347767820887670790),(1234,13208332681418425950255),(1235,9298275992726473170974),(1236,3416435),(1237,11142315338119445266446),(1238,1139534963089514610),(1239,15033663521),(1240,8634112154473641828406),(1241,1139547611097555175),(1242,517946396499173398),(1243,129207784136843),(1244,8671010166567827783815),(1246,111225640025575111036100625),(1247,1139543212648317098),(1248,91277847448039477437923375),(1249,1058466323519627468),(1250,139104597450987),(1251,4243233054552609906714),(1252,481918149437308975),(1253,16980082805),(1254,9335137998015349317746),(1255,3481963),(1257,16980476085),(1258,109411771653779054783848495),(1259,16980541549),(1260,3416427),(1261,111829881547431942942285874),(1262,8670983143871089336523),(1263,1121520564311597170),(1264,8338910223695174844530),(1265,9335174026812368273522),(1266,11437765008663691845682),(1267,37781108826483329887191071),(1268,1058466323049865370),(1269,8486470663288824971407),(1270,93700311349817185785012246),(1271,118211594494102),(1272,8486470663288824971398),(1273,13288718414),(1274,986405980031524979),(1275,16643465271),(1276,15839232124),(1277,12617482349),(1278,15100780574),(1279,4169428061659701960721),(1280,1013428127551529110),(1281,1013428127551553686),(1283,120409073803378),(1284,9187537021625127215218),(1285,32989308600346),(1286,355801964828868625),(1287,9150670557277851410639),(1288,120410952949907),(1289,968390482010407111),(1290,1058472919582482546),(1291,225331384312115152915699851293),(1292,517946946456313882),(1293,129207314800838),(1294,136905573990569),(1295,118209782145162),(1296,1288077324331507738),(1297,307045703955184262902547415072),(1298,563016481593032760),(1299,131955220553809),(1300,50583642456090),(1301,1099007517198532722),(1302,563003285842837578),(1303,581901340000777810079152406642),(1304,76473745650164369412382834),(1305,14020088505352482938909),(1306,1053962723422486732),(1307,1017933924591100018),(1308,409860003831472150),(1309,1139547061341495411),(1310,68312278770055771986509938),(1311,120410953302130),(1312,13356005721448725102666),(1313,136905372786864),(1314,9335169526511208923336),(1315,563012083009781840),(1316,16174678121),(1317,8634116677871190270156),(1318,1040449725517127830),(1319,12765709902292852490266),(1320,7637843854910693818512),(1321,69823546729544850863652978),(1322,32039412254177976394047494),(1323,1139539913509396685),(1324,1139539913509298381),(1325,113812742332561),(1326,76171514199764863649734771),(1327,12618090910408166268998),(1328,9335174030109628235890),(1329,26296202859679909463449626),(1330,1085497818096238760),(1331,13577312604388730871887),(1332,1058473471284396146),(1333,1085494518957400233),(1334,12987052816778052313120),(1335,126458200178759),(1336,981904029939548275),(1338,1053962173465329862),(1339,7748434218219788238904),(1340,1711498158918238268),(1343,963886882651021427),(1344,48384350765078),(1345,1058459725509836934),(1346,517963990832963606),(1347,931007080761626286361263636568),(1348,118761685926023),(1349,85214298890262),(1350,508960090381549647),(1351,1139544862251368652),(1352,1843233),(1353,1121528812863561910),(1354,8486475169637500305608),(1355,118211593576519),(1356,563003285842821152),(1357,1121528812863414441),(1358,75264635363109005894017224),(1359,16711950551),(1360,1139547611097522381),(1361,138548934877277),(1362,1842020078430904330),(1363,13208413754460270772294),(1364,1121523315976634537),(1365,1121523315976364201),(1366,1121520566727778418),(1367,132503030833198),(1368,8560329705974532849870),(1369,1040455772629491847),(1370,1121530463808970968),(1371,13208904641871515934767),(1372,1049465163591639087),(1373,57181517660198),(1374,129207314825421),(1375,12987016787981905887309),(1376,767611684168065468537604784168),(1377,12765561280205473407007),(1378,74961665925842512922607814),(1379,74961665925842512922607687),(1380,1531950),(1381,891425031574052344718489616454),(1382,4464621029226963460152),(1383,64987511342108771915776140),(1384,11437373169657520209951),(1385,8707921672962785788108),(1386,15100780560),(1387,100949475365906288218857546),(1388,67133519155187911042231414372339908647),(1389,136905372827879),(1390,113810124972103),(1391,10551893412126692425745),(1392,123623216985036756824997898),(1393,26297235985448724523532298),(1394,6937391256114866212516770131591240),(1395,1117012018962473160),(1396,195164521971718),(1397,15100780689),(1398,8671010169867034353871),(1399,1121528813869981841),(1400,720663361888641039),(1401,4243160996958571937803),(1402,371),(1403,9335137995814581158032),(1405,14698102867),(1406,14697521179),(1408,1040449725516931207),(1409,12987052816778924777545),(1416,9298240006267967471818),(1419,91819019985034),(1420,297137346941367964621597106216),(1422,3911169165215450349574),(1424,127008090284239),(1425,1058466322848006215),(1426,15772377295),(1428,111225787599529900205940815),(1430,30830486416546749686562822),(1431,9335174029561348923596),(1432,14698561563),(1433,14698496027),(1435,1139547610761756872),(1436,14698561611),(1440,118761684885527),(1442,139104396075189),(1444,34457559077345613054541842),(1445,179771359182854),(1446,1666456664415027250),(1447,136354476007629),(1448,132503232192657),(1450,114852565094406983399596124),(1453,1085494518957662409),(1456,1121523315976626377),(1464,1504253408134668358),(1465,123624987840968476690931730),(1466,846853145309220565352855535686),(1468,129207314391179),(1470,222108463186019),(1471,1085496717980950733),(1472,827043686533867342118183862342),(1475,9150593985088197378198),(1476,851282596570955932),(1477,986406530055225478),(1478,118207567044679),(1479,1630361895557636173),(1480,198465338834984),(1481,8892371093253520957623),(1482,127008761258150),(1485,9335137998014275797193),(1492,1135039612953878729),(1493,1612416773058781222),(1494,14698102859),(1497,1040450275608092807),(1500,8560329705972183711912),(1501,139104597450957),(1502,1121523315238314134),(1505,132506923630797),(1506,14698496083),(1507,12618090908207934595091),(1508,1085496717980852429),(1509,1121528812594897041),(1510,136903762043084),(1511,71032730754029767500349595),(1512,1121523315976560841),(1513,12322934001327489499150),(1514,9298280541962477576307),(1516,1139547610493149365),(1517,139104932552885),(1518,465561775549407417097021457150760446427167),(1520,911193692718559914615343013959),(1521,1612416766616059942),(1522,108208048433055081739894822),(1526,136901614297260),(1532,16980541613),(1534,1288061932712222749),(1535,130306826453197),(1536,123159866687693),(1538,9187564043226314096814),(1541,1044962122311327951),(1546,8670987639222433071242),(1548,111833718681880553656836146),(1549,76473745650164371560169672),(1553,16644489273),(1554,9335174029561348849864),(1555,13651153627726985224245),(1557,12987016787981905813536),(1558,8670987648569691291822),(1559,129207784562827),(1561,10551929453568162258958),(1562,13892698187),(1564,36272091640008665385730100),(1565,127006881923177),(1566,13893189647),(1568,129206508961931),(1571,129206509478030),(1572,1135039612953886923),(1574,129206509478086),(1575,9298280541963685626060),(1578,136905372410025),(1579,9003029041347177382002),(1580,86441553801713007995387935),(1583,12765628834750780792858),(1584,1040445326933483655),(1585,13355924648406880313355),(1586,1040455772629557383),(1590,9150666051479267909830),(1593,56221839815635784063762582),(1594,100067437764751),(1595,1121530463137489065),(1597,5903674262249538740366),(1602,9335137988668561154249),(1603,1139547609419415733),(1611,1540284404713799750),(1615,118211392684167),(1616,1842004685268148230),(1618,1058459725644292241),(1619,132506990272655),(1622,981904030141407378),(1623,86867525984283),(1624,139104596959389),(1626,1044962122311000233),(1627,1117027412326662344),(1628,896304296508899468),(1630,129207314784410),(1632,129207784546474),(1633,13355929156954645700650),(1636,91277847339953085911261201),(1639,1121523865061097589),(1642,98416425255046),(1648,8523413684433464967302),(1650,127007485845639),(1652,1040455773166624934),(1653,1612398074918617126),(1655,69823804979453883109982342),(1657,111829918476942290041921591),(1658,129204025663563),(1661,11437499272096421175334),(1662,127008023109774),(1663,977399330801049742),(1664,128107534688406),(1665,139104932765884),(1666,127008760782983),(1668,120410080534685),(1669,1121528813870399654),(1670,11585118260682304167978),(1671,1040450824827379878),(1672,1049465171377447046),(1673,1035947225669755014),(1674,136905372827849),(1676,139104597401805),(1678,1085496717980688557),(1681,13577731441903123890273),(1682,113260301246479),(1683,164378196393990),(1689,1139539913509036205),(1690,136905372278929),(1691,891425031574052344718489354278),(1698,127008760971369),(1699,130304208887976),(1700,1085496717980590253),(1704,13577348635934797389872),(1705,1085466478122467473),(1708,8597223194671640666322),(1710,1896078671618916402),(1711,1139547609419653289),(1712,1139544862318485692),(1713,139104932954293),(1714,86441553675605619815735313),(1716,9187460452737296728210),(1717,13355929156955920621615),(1718,123155906789409),(1720,1121523315976298665),(1725,1121524415823773900),(1727,129207314800782),(1728,8597218685024632193230),(1729,15033679905),(1732,139103993176252),(1733,11585118260681968443421),(1734,15100797073),(1736,15033565217),(1740,9298276032309361516649),(1741,8707921672960638042284),(1742,98967926169768),(1744,9298240006267967209642),(1747,9150404784419448447030),(1748,1058466322848104531),(1751,12618117945200271351830),(1752,11437499272096421175318),(1755,544988887132012576),(1756,75264524642109965081100456),(1758,118761685925911),(1759,544988887400448032),(1760,563012083009732650),(1762,963872585442344983),(1765,11437373169657520111647),(1768,1819518574713471015),(1770,131951059410991),(1774,1824026575072108616),(1775,9298240006267967193133),(1776,1837537373954220104),(1777,1058470171944239243),(1780,15089702393262884872232),(1781,1842038771873669164),(1783,13893156879),(1786,79172421165135),(1788,106390084321065885076029457),(1789,129207314800787),(1792,1751932692720738310),(1793,1121530463808970936),(1795,1085496716705767594),(1798,1751930493697449994),(1799,792729752825872427),(1800,11437526291494759424041),(1802,17833574498879822037737478),(1803,299598718729367594470465421318),(1804,117581244339748101895807014),(1805,18943669410329915909079727572120764447),(1806,136904298823840),(1807,3911169165217732329512),(1811,1823983689688825871),(1812,950361788171845811),(1813,139104396075184),(1814,132506990272657),(1816,11585037196439035723823),(1817,100949475365906288218857486),(1818,113813010768017),(1821,16175136817),(1827,139104932561077),(1829,1010267275345448851108805279782),(1830,86441553765684210439553055),(1833,2454453841690544221455374980022290),(1834,1135026959375073312),(1837,108202661326189092844003375),(1839,10603995169),(1841,9335110971468507898056),(1843,1062978719373934731),(1846,8670879544034477555811),(1847,1121528813870317752),(1848,7563885732483294199953),(1849,6235751686022261489800),(1850,132506654679185),(1854,8634098644228005576842),(1855,111829881506892948957519927),(1856,139100906021032),(1857,1824007880823758854),(1859,108203104088588605979025455),(1861,708177872841491411418101317646),(1864,76473450479738993033724076),(1865,284753715345052498618726211606),(1867,9298140900131283918875),(1873,72846414748459278966317232),(1874,14905478146905801613352),(1878,1040455771018895529),(1879,963872581348958266),(1880,284752505349182113926925770781),(1882,12765664862997775466522),(1884,139104932790453),(1885,132503030800430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2537134 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15e042807f0d91 0x31ea02cccfd10f1 0xbd43fa405d83aa 0x4c596420d85d6) (w 0x63426e804102aa 0x11ac542878d1066 0x160c1e386808467 0x166c343424f8b42)) (q (w 0xaf4328864a84a7 0xb5670685ba84d7 0x1e6c36f844902b2 0xe52183c6ed11ca) (w 0xc862a985bb078e 0x6a2191cb4510e1 0x16ca188c311128a 0x7e00f80290772))) (q (q (w 0x31b2014cc3b11dd 0x128c232434b8766 0x1bc421788e487ff 0x37440fd86d288b7) (w 0x119608a8ad1062a 0x286a251c1150f19 0x4b202fcd7f00be 0x13a096c6ed0ec6)) (q (w 0x117c5a645518236 0x34a2c1ccef0aa7 0x13642b045a183ee 0x24b42c6895c8b8b) (w 0x16365f683251462 0x182e3e687650f51 0x208a109c37b0425 0x7a4070437b833e)))) (q (q (q (w 0x71e0e383ee81c3 0x2be43180af1049 0x21421f7c1451415 0xc5230ec8631432) (w 0x37ec005467d8596 0x1b52362c8b30d13 0x26dc0e046dd80fa 0x15d43238b008e17)) (q (w 0x13622f804c8c8f 0x4962fe812503bd 0x12f45b98b71081d 0x116c3c641df821e) (w 0x1f3c2bf862088b7 0x204238bc3df053e 0x21fc441883900ee 0xfae1f58c6280ef))) (q (q (w 0x1d961a380470691 0x139e4b1895309cd 0x220a14ec29d1101 0x15cc4b7477d8566) (w 0x1dd629287748f23 0x165c03881ed0511 0x14ae295884d088a 0x19d23cbc44d0295)) (q (w 0xe6c0a347c3858a 0xf3e1e786ec828f 0x94473348238736 0x2c845a789c284a3) (w 0x15fe2bf863c9053 0xb52188c1030621 0x1b7c3ca815914da 0x119c27581ba85ab))))) (q (q (q (q (w 0x156c2ae8413008a 0x1e540d58ac30316 0x104e29386df0f0a 0x2502233c37106cd) (w 0x1d8c2238435082a 0x3f436944158dda 0x21ec0ad88628a4f 0x20fe36485ba9063)) (q (w 0x10cc21a8013078e 0x10ce0ac81550a16 0x1bf2433c52508e1 0x564706830709ca) (w 0x153a436c6ed0dbe 0xab40e648718206 0x5fe27a817e855b 0xb2467d81310629))) (q (q (w 0x8dc11e89a08263 0x223649b88249117 0x36c244bc5731771 0xc4a46eca251226) (w 0x387c31e48df81f6 0x29c426b49059c22 0x15944d7490989aa 0x244e0e181c102d2)) (q (w 0x166461188ef110d 0x946c8859509f2 0x2ecc26c89130126 0x1c09083b91212) (w 0x1e1444940258702 0x6fc64f845f0dda 0xee426b8485027e 0x960908025009e)))) (q (q (q (w 0x24c489c5651b21 0x4840e180250382 0x24c5488d90804b 0x218c4e388809237) (w 0x4fc1be838110a2 0x246c1c1884d0382 0x209249bc1c30242 0x36444928811039e)) (q (w 0x242430d8408839f 0x73c2b289af02d2 0xdf464f8937182a 0x15dc48d81c10706) (w 0x48400380050386 0x144c43d41cf804a 0x1a465c84d708be 0x4fc00283e10812))) (q (q (w 0x26bc0b486ed0f0a 0x24c64f81c10aca 0x1a4a30dc1c30242 0x17f43138575123e) (w 0x3840f582bb0cd6 0x3240668427006a 0x83a01ac069169e 0xe4401783db1ce6)) (q (w 0x9400380351ad2 0x26bc0b483830702 0x24c0e181c10aca 0x135426b84a90c36) (w 0x21fa017c121039e 0x12bc32682bd13ca 0x11ec0bf8a891846 0x32201ac1630e6a)))))) (q (q (q (q (q (w 0xec401a839100d2 0x15944d7802f0042 0xe041c1837d10a2 0x73c01281c30126) (w 0x722012c1c31226 0x360c017c1c515d6 0x1462012c025006b 0x73e24380e182d6)) (q (w 0x2a107cd8d1021 0xaee01a8a11004a 0xc9c34c83dd0191 0x23405489b513ee) (w 0x364404880fb00c6 0xe0442889850386 0x2a4401282bb10c6 0x24ec54889af006a))) (q (q (w 0x2c82054c025006a 0xaf44e442bb89b2 0x220421c88768763 0xf6e26b839310f6) (w 0x1d8c1ed847d0015 0x1c405480250dda 0x9449581c30382 0xb8c0cb43db935e)) (q (w 0x3dc07889eb0aa2 0x2c02e816508fa 0x940e1899d07b6 0x133a1edc9af0702) (w 0xc9c5e684931972 0x70c1648db10fb2 0x193221cc38f10a2 0x11ec3e8828f0966)))) (q (q (q (w 0x218c0b187350872 0x244046806301f6 0x2a41ed800902ce 0x182a147c9af0702) (w 0x5fc611888709de 0x7dc38c887e82ff 0x1cd40bf813103da 0x218c1c1884d02c6)) (q (w 0x214407d8023133a 0xa3c04c887d0702 0x24402e800a82ff 0xa3c04c817f07b7) (w 0xf6a0bfc9af004a 0x1892147c099004a 0x156147899d00aa 0x324066822d0071))) (q (q (w 0x3260b385f88073 0xf3a066c1c3133a 0x22020b3c07107c2 0xddc3008607133e) (w 0xe4c0b3842704ee 0x65418180e309ae 0x2c43b81bf0332 0x940e1887b0072)) (q (w 0x5fc02a80cd0122 0x26bc034838b0152 0xb244e4888082cf 0x1ff42b48d5c8333) (w 0x65c1ae8199182a 0x117c24480e30592 0xe441c189ef109a 0xe0442881c302ca))))) (q (q (q (q (w 0x2a604880a90812 0x2a0ccc9ef0721 0x24402a80250152 0x26bc0bf80cd10c6) (w 0x2a446c8887d02ce 0x940e48095004b 0x2132012c0251b06 0x4fc27b40558136)) (q (w 0x256433887c8123 0x2a62cd8d2310f9 0xd6a066c2b31099 0xdf401a416785ca) (w 0x15c3684025804a 0x10242cc8bc282ff 0x9542b485e10b0a 0x7dc0378e910bf6))) (q (q (w 0xf8473641bf909a 0x117c1c985130b12 0x1e140908a8909aa 0x7263fe87ef0dda) (w 0x395447281bf144d 0x1fbc44081c909b2 0x21ec0fb87fd0516 0x15ec43e885110ee)) (q (w 0x21341be8381004a 0x5a409f8c9f0706 0x24c0ea81210382 0x7c28241bf8016) (w 0xee43c2890909ae 0x6fc090887f0dda 0x7540e0813f02d2 0x2c0908093193e)))) (q (q (q (w 0x48630087b88127 0x24e1be809310c5 0xe420dfce710811 0x7263178d011ce2) (w 0x21dc43d828b1101 0x38c43181bf182a 0x213438089f10aee 0x5940ea8a11000e)) (q (w 0x6fe08d805d0132 0x289c35e8b8d086d 0x1d8c012887d10ee 0x1c4116c8830dda) (w 0xa3e08d805d0132 0xa3c0e480c10329 0x5940ea847d01c6 0xa3e049811b00ba))) (q (q (w 0x1a45a882f90325 0x354a034c1990392 0x3dc5c38a431796 0x39c31740f581ea) (w 0x65c0ca82e30182 0x3d40788069095e 0x1741be838103aa 0x8b408d84d302ca)) (q (w 0xe0c1be81bf051e 0x46c02e809900e2 0x2b3c01c405d8126 0x1f4425680c88073) (w 0x75401c805d03aa 0x174031808d000a 0x135467f84d68073 0x20cc5a08a2880bb))))))) (q (q (q (q (q (q (w 0x1a6008831480c7 0x236243811b09a5 0x23ba049c0831941 0xbbc3d440c19492) (w 0x3263a787e50cc6 0x23b2073c1551065 0x30a078c0110026 0x213207ac0470092)) (q (w 0xaf437740f78402 0x46e0fb8e5b062a 0x1a1a058c0b110f9 0x5962cc86f911aa) (w 0x4c020841906ad 0x1e343cd8779078a 0x227437686f11066 0x21d209dca850276))) (q (q (w 0x218a0c9c8690eea 0x65643d81051d26 0xf1457287070b75 0x1e6c472877914be) (w 0x1d9c5ba41998dda 0x1d845b8852f0892 0x200c3cd88e5127e 0x1df452141bf8ffa)) (q (w 0x1c3c0fe41c99106 0xb24235886883fb 0x8b646b889c8403 0x1f2475a8a550355) (w 0xa3e37687850dbe 0x166434388e119f5 0x6e08a801a85c7 0x11341cd8b7117b9)))) (q (q (q (w 0x2a9420742e59856 0xbbe0cc82330f92 0x2392181c74f1ba1 0x1c7c2c0435788b2) (w 0x1bb43b188831022 0x21346ea828703da 0x20821bbc1630e42 0x215c42c884f038e)) (q (w 0xdec43c8833022a 0xf3e26f8a228707 0x35821dec38b0779 0x21da1b8c66f06e2) (w 0x45442843db8d36 0x10de5748570884f 0x10b64a0842d0a21 0x6ac43e887b0d4e))) (q (q (w 0xdc37687ff0dbe 0xdee1bd819f1ada 0x10e61bf85671099 0x17ec0c4805111c5) (w 0xc1c706832088f7 0x1b7c0ac885f1176 0x21b442841598dda 0x129c216815914da)) (q (w 0x1bb436f81ab0f2a 0x20c423d887d1066 0xdec1bf80370ffe 0x149416a886082b3) (w 0x6ac419842d0602 0x20c443e86ed0dbe 0xdfc01b87ff02b2 0xc0626c813885ab))))) (q (q (q (q (w 0x17d2183c2d510f5 0x222404a826f0336 0x144c44083e308f6 0x221c235815b07b2) (w 0x9443c887b10c6 0xdec309857b060e 0x25601b87ff1252 0x66e42688310acd)) (q (w 0x150c4444307812a 0x1e8c2b6826f122a 0x9c408988810daa 0x11ac0eb84c507b2) (w 0x9443c8863110e 0xdc3ff857b060e 0x213437687790dbe 0x66a04ac87b012a))) (q (q (w 0x394c402415982b2 0x21cc43787931606 0x3a5c2538525048a 0x556116815b02aa) (w 0x3ec3b7804f1019 0x3934745822d02aa 0x213404385670a9e 0x1bb436f879505aa)) (q (w 0x25604a819f02b2 0x2520aac2351415 0x214204ac87b091a 0x566426837f0206) (w 0x8b651c819b8ace 0x254548886302b6 0x13c43c409590f6 0x33f2122c0fb022a)))) (q (q (q (w 0x25443b426f80e2 0x21e461a8eb4812b 0x9643ff807119fa 0x218c138c15b006e) (w 0x2942183c09505ab 0x33a41d98ea3018a 0x2bb4590432199fa 0xaee15d887886f7)) (q (w 0x1ca2190c3210ac9 0x1592168c2d11c4e 0x35c16841dd83ba 0x255412c8a3905d6) (w 0x21344e688811302 0x56c183830906fe 0xa5475143d990c6 0x2c841d984c90886))) (q (q (w 0x2c16c8950852b 0x35242aa8ab303d6 0x329a0c4c5730312 0xb6653a84430c0e) (w 0xe0a1f1c2b11181 0xe1414a821303ba 0xc1c04a819f07b2 0x774233818e83bb)) (q (w 0x62416c83ab07c6 0x2541ec819f070a 0x28540f54189860e 0x15cc004840506de) (w 0xeac2d887ca831f 0x2c16e882f0722 0x2f240508b21031e 0x63e2b98a6b18ca)))))) (q (q (q (q (q (w 0xf84038804d1589 0x24bc221838b071e 0xc92026c3b31496 0x2ac50f833b0c8e) (w 0x39f411780c50572 0xc842b28ea30f5e 0x1bdc1d9818f19fa 0x63c0cf837f009a)) (q (w 0x1364318307012a 0x63e43c81051471 0x8c2026c863009a 0x10f46118c4902ca) (w 0x13244318851110e 0xc1c59083b309b2 0x25602680950312 0x218c42881151471))) (q (q (w 0x136026809510f2 0x110c0f680711355 0x7b417140958b2e 0x2c846748c0b09b2) (w 0x136026887a82cb 0x6260e185650919 0xbbc43c404d809a 0x2134038807b19fa)) (q (w 0x10a42bd825906fe 0x2c8443c41dd82b6 0xa5626c84df0463 0x20c443d822d10ed) (w 0x45402c422d90c6 0x214412c8a3900e2 0x21ec16a822c80b3 0x1bb43bc817485b3)))) (q (q (q (w 0x21ec012887908d6 0x217216cc88705b2 0xd2c59042e38206 0xc1e36b840e85df) (w 0x1e3c43e84ef0671 0x393444086f5027a 0x15ec18483c31c36 0x5da190c86310f6)) (q (w 0x1b544498c5f0eda 0x914085811505c6 0x28e43c2808300fa 0xc8442886ed04b2) (w 0x20c443d82d910ee 0x134441888710c6 0x2204137870c82ef 0xc242bd82ef0ae6))) (q (q (w 0x21ec16c818f0786 0x1640bb804d10c6 0x16643d886302ee 0xb640cf813d1b05) (w 0x2b8c261417780b2 0x148409681a500fa 0x113426f84b10ab2 0x1e140eb83df0f1e)) (q (w 0x58c47d86ed0ef2 0x21f2096c02510f2 0x21dc096818f8aca 0x134441887b0386) (w 0x37ba026c059110e 0x75e0ce812d876a 0xbac260846d05a1 0x1b1c4c08955034a))))) (q (q (q (q (w 0x21e42bd83090786 0x58c3708721004a 0x21e427186ed0ef2 0xe4c22541a5804a) (w 0x4540ce80710886 0x1bb43bc81a510a2 0x221c02681771102 0x21e443d883110c6)) (q (w 0x13616c8059004a 0x16622385330ab9 0xc020bbcd27048d 0x1bb447288fb0ec6) (w 0x16420741a582c6 0x20cc041878f1942 0x91e3c6845b07be 0x1a3466a89b71309))) (q (q (w 0x9be2b9804f003e 0xb6643b8b330acd 0xb64171c3c30161 0x245216cc04d033e) (w 0x15b41d3865508c6 0x32843d187550ea2 0x1d8c536868b002e 0x10541ef86ed0f1e)) (q (w 0x67c69285670a9e 0xb641f082e310ee 0x218c2e3857b033e 0x2b8a16cc87d110e) (w 0x6fc0ab81530a5e 0x34942b384150f36 0x116a171c877033e 0x137c17183c3084e)))) (q (q (q (w 0x1824266888910f2 0x218c026850705b2 0xb6643b887d110e 0x21f444384ef0d79) (w 0xb6643b82d91106 0x22cc4148dfb012d 0x67c058804d05b2 0xbbc01d844085df)) (q (w 0xb6602682d90802 0xbf2035c06b0ac1 0x1e42177c57314ae 0xbf63d2847f1312) (w 0x15cc392855f0ac1 0x1d5408283a68603 0x1a2c1e280171942 0x1d8c28e83e1086a))) (q (q (w 0x153c2b386ed027e 0x1342bd819f1a4a 0x2a190c87710c6 0x146c360816b103a) (w 0x117c4128569157a 0x194c3658d8b0c7a 0x2644370806b1112 0x13416c87fd02c6)) (q (w 0x218c42882c9110e 0x45416487d8864b 0xf0c192887910a2 0xc864318321109a) (w 0x21e41e181050a9d 0xc8443b804d04de 0x20b43c0800a84df 0x122c0c687dd12be)))))))) (q (q (q (q (q (q (q (w 0x21e417787c508be 0x1c9417e8301048a 0xc842b9826f10a2 0x9be0cf804d05b2) (w 0x25c42881150efd 0x22cc1bd86d910f2 0x13416c826f0802 0x2a440cf8d8304df)) (q (w 0x454123426f84de 0x7fe38781fe85b3 0x248200ac219002a 0xc865708301881e) (w 0x2d6c51d89971469 0x113c0d243258af2 0x107c5f08b70834b 0x243c00a89aa8677))) (q (q (w 0x34942a7815702a6 0x67c18483c30872 0x58c39088770af6 0x117c26f8968802b) (w 0x28ec1928a3510f2 0x1d442728920864b 0x2b021a5c05914da 0x37ac3418cfb043a)) (q (w 0x1fb4342834b0e22 0x13210ec2c90ca6 0x22243768779064a 0x1b6c00a8851043a) (w 0x1e3c3f587f70ffa 0x221c440887707be 0xc962bd826f10c6 0x13b43e9807d1c19)))) (q (q (q (w 0xcec1b7c78b0dfa 0x220c35e8c2b09ca 0x54428821d064a 0x134283857b14da) (w 0x220444388630af2 0x1f3c3c7887710fa 0x1b7c1ef87f70fd6 0x1ff436d86ed0ec6)) (q (w 0x8760cf8d8304de 0x3194459811d0015 0xbfc24a878a823b 0xf842d58980864b) (w 0x8fc28d8517027e 0x2541c984bf08be 0x137c390877913b2 0x21e40b186ed006e))) (q (q (w 0x218c2bc83c3023a 0x308c0b240959102 0x137c0968c3282cb 0x58c47d816510f2) (w 0x218c10e826f0af2 0x596428887d110e 0x14641c980710f05 0xe0e1fa843d0882)) (q (w 0x13410e809502c9 0x360c43e826f110e 0x2b1c0db4095833e 0x2e4c42680870d7e) (w 0x29320b2c48506fe 0x6de4598485143e 0x3ec419813f1309 0x6ea10ec485149a))))) (q (q (q (q (w 0x50c08984490a62 0x18cc3cd84150282 0x50604384390a9e 0x50e1bf89551099) (w 0x192a1d3c1110359 0x19442e783b58ad2 0xf1611d87ed0bde 0xf66419813f0d6d)) (q (w 0xf621f1c47f1155 0x101608a83d989be 0x9bc026809502c9 0x12842d4416590ee) (w 0x1fac700878b0f62 0x1124171879b0226 0x116c1ef84150ace 0x21e41ac84df0282))) (q (q (w 0x141c2bd861302ca 0x221c4318095009a 0x67c692887710fa 0x121443c41138786) (w 0x44c51383590296 0x21dc43e804d012a 0x44e1e1819f1a4a 0x55c0a9839d03fd)) (q (w 0x20a0c1b30986 0x25544c0826305d6 0xa2410c81410342 0x1b7c3bc8721050a) (w 0x21e426f86ed02c6 0x21dc6928113004a 0x221c04a857b033e 0xf0c11f830910fa)))) (q (q (q (w 0x6137888110c6 0x30c089c3e10db1 0x25c0a0ca370ad2 0x8fc00088b3036e) (w 0x218c02680950786 0x28d2000c26f1102 0x52e1c282b312d6 0x24e3c680931065)) (q (w 0x24c088810b0da9 0x13945c7836e82cb 0x52c44186bd1856 0xfac0b2834b1112) (w 0x12140d285691022 0x220443185070e4a 0x276437686df10a2 0x21dc536819f006e))) (q (q (w 0x116a0a5c3df0f1e 0x52c43c84df022a 0x472f887710a2 0x1341378095033e) (w 0x21e20a5c88710fa 0x262a0d0c21d080a 0x122c351800b00e2 0x6820d9c8b308be)) (q (w 0x214443e8887012a 0x256026814b0002 0x75a0d0c5690185 0x454026851b027e) (w 0x1bb43bc896908be 0x21f4012887909be 0x52c04a8851110e 0x5444040018002)))))) (q (q (q (q (q (w 0x204ac26f10c6 0x25604a81c30aca 0x17442f288d90ac1 0x25c11f86d907c2) (w 0xdc4ec88631102 0x408e837f109a 0x9bc2bc804d1166 0x2b9c543414b812a)) (q (w 0x22241ef86530fd6 0x4742b084d9110e 0x15e4000804d1752 0x75e0a5809504de) (w 0x8fc20188c915a9 0x1c84431888108d2 0xdfc441884d02c6 0x9bc000814b03ae))) (q (q (w 0x25c11f81408297 0xdfc42688631102 0x2540db88b304de 0x1f6204ac04d0296) (w 0x214443182c90206 0x28344084141812a 0x2ff441281db0206 0x21dc43180010aca)) (q (w 0x25437686df10a2 0x14742b787308297 0x20cc049813f0f46 0x2c844ca8a3e8127) (w 0x4b6096878c836f 0x21e408a856109b2 0x52c0a08851036e 0x2a4404a8001009a)))) (q (q (q (w 0x194400c40018002 0x1fa420684408033 0x2132026c005075a 0x117c28f40959c1e) (w 0x436086828e8283 0x1f3c27284eb0bed 0x29b427285f68297 0x6de22686bd1856)) (q (w 0x75e2bb837f1859 0x1dbc27284eb0835 0xf7c3fb85251532 0x8ec2f785ce83ff) (w 0xa3e0958de0850b 0x280a171c1031b61 0xa34715435987ee 0x42bb83bf137e))) (q (q (w 0x4fc28e8830851b 0xac615881ea86df 0x20cc0f181010a4d 0x19d4025834304be) (w 0x1ff43f7897f0b9a 0xb0c205404b85e2 0xbc6419897501ae 0x20c41b781410a35)) (q (w 0x272c0634141827e 0x220443f8675067e 0x218c1ae89fb06ba 0xe76444828d0002) (w 0x1ff44c8814110c5 0x18720a0c03713b2 0x22041ce81410286 0x4431828d0dc6))))) (q (q (q (q (w 0x96443d41439112 0xa362218a1b00e2 0x1fbc44383e90726 0x30b21cec8770ffa) (w 0x26e4188d7f0136 0x1c8c56185210e95 0x35fc15483e110f6 0x6ac038827f0882)) (q (w 0xe4c4bd82190136 0x114c22e828d1022 0x4ac6a8861f04c6 0x202a10cc59b10c6) (w 0x8d443d883106da 0x176c2ee83e10802 0x98e376878510c6 0x6ac30e827d0785))) (q (q (w 0x1174408809b1416 0x17946a8861f0432 0x6dc43b839d04c6 0x166c431857710fa) (w 0x1e3c43f88871106 0x1e1436f83df0f9e 0x50c3fe87ef0dda 0x2ba04dc5c70002)) (q (w 0x10bc2b2881103b6 0xe4c146887708a2 0x26c0a1888310c6 0x6ac13f8158815f) (w 0x56637686df1066 0x10045758df510ed 0x20c40a2836f104a 0x187c057897b02b2)))) (q (q (q (w 0x220c2cd88631aa2 0xf7c3e7887f110e 0x40a187fd0fde 0x12ac182409b8136) (w 0x4fc418851b0d5a 0xd7447e8a0a815f 0x26c2f280af13f6 0x444488630aee)) (q (w 0x19d415080948137 0x1a0a04acd511ad6 0xd7432882f112fe 0x2542f289f90d5a) (w 0x7b40a081ab00e2 0x26c37188810b0a 0x1fac36f87ef13b2 0x1ff401b859b0f9e))) (q (q (w 0x50c44183df0dda 0x21fc44388631112 0x2bec48a40958002 0x306204dc13f0ca6) (w 0x4fc32986a50682 0x3408c8850815f 0x21dc1a586d502ca 0x26c05785e504c6)) (q (w 0x218c2bb815702a6 0x1fdc3c78095110e 0x43fe899107be 0x21dc36e89208137) (w 0xb2442881d7116e 0x245431e845f01b2 0xf7c3c7865310c6 0x3c07d87fd1322))))))) (q (q (q (q (q (q (w 0x1fcc27786808233 0x197c299852f06ca 0x194c43184710d4a 0x50e1ef87f70fd6) (w 0xd2c03e82cd0da9 0x98c11a88771016 0x4640a185e50bba 0x26c41981ab001e)) (q (w 0x218c2bb81ff10f6 0x221c04a865310fe 0x1bb436f83df0f1e 0x26e30985c70002) (w 0x117c0ba84d110f1 0x20c4057851b0bca 0x1fdc4438863027e 0x2644376877907be))) (q (q (w 0x158208cc0010ffa 0x2bac453844113ba 0x18dc4128a2110f2 0x1fdc431819f10f6) (w 0x58c370878507be 0x1bb436f81ab00e2 0x18b42018a7882b3 0x213440882b315d6)) (q (w 0x67c43b8d2515be 0x5646bf81ab0d3a 0x21f408c81ab00e2 0x221c04a86530136) (w 0x1bb436f83df0fee 0x20c419880ae8137 0x26441ef87f710c6 0x4cc41940af8ffa)))) (q (q (q (w 0x220c46d88e9015e 0x254329887f0136 0x41ef87eb110e 0xd042e086788137) (w 0x14bc3f940af82ae 0x3ec45b855b0d02 0x17b400680af1066 0x1e3c43f814300b6)) (q (w 0x1fdc32987ed0fd6 0x117c43182c307be 0x19e424c8538815f 0x4660ad81450682) (w 0x20441bf8d651099 0x21ec0a8882515d6 0xf0a0a1c88110c6 0x1e740d5819f1a4a))) (q (q (w 0x1b843c2869d0286 0x6ac038887d02c6 0x220445280af0232 0x1ff43f787eb049e) (w 0x31c371891510fe 0xf7c3fb86530136 0x1b7c4318887012a 0x12a057c0010dda)) (q (w 0x220c23488e90bce 0x26c3718881015e 0xf7c01b87eb13b2 0x1a74000887f10c6) (w 0x12e44380950ca6 0x15742ad83cb0835 0x11342198c2a812b 0x2be1dd805a8137))))) (q (q (q (q (w 0x46641181a701d1 0x11343ad81a70ee1 0x190c3d9414389be 0x5662fd89c50d66) (w 0x1f1c1c483a91489 0xf54240415b8aea 0x136026805a83af 0x75e2fd81d71231)) (q (w 0x1202053c0a71099 0x2a10cc5fb1736 0x28dc4598485023e 0x98e716884c823f) (w 0x9fe42a84850431 0xaa619c84d91215 0x16c1a5800d0da9 0x16e1ac8440801b))) (q (q (w 0xb3630785c30881 0x14943b784d900c5 0x1a341f3857485e3 0xc164948349057a) (w 0x35fa198c4970e89 0x4fc182434980e2 0x3494131430586a6 0x9640eb828d114e)) (q (w 0x218c0cf88890bf6 0x10b20ebc87b0002 0x21dc12c86ed0f0a 0x197427588ac84c7) (w 0x7fc3b787c91452 0x7fe2928a390976 0xa362928c350ed5 0x20c443d81ff10c5)))) (q (q (q (w 0x21e20ffc6130b8e 0x28e45078359820a 0x21f4116887b10c6 0x12c44381d703fe) (w 0x18c38285ba83af 0x21e426c84eb0ae2 0x6dc1e78a23073a 0x21fc44388630096)) (q (w 0x220c2e3883110f6 0x75c1ef87cf0f1e 0xfc2031c87d0002 0x293c61584eb09ca) (w 0x1f2403185250ede 0x171c418888710fa 0x218c43d82591106 0x1bb43c283df0f1e))) (q (q (w 0x16c1ac406383ae 0x1c4031822d01f6 0x21ec4318a3904b2 0x29b406c883e80c7) (w 0x21dc449826300fa 0x21ec51c8259001e 0x1bb43c283df0f1e 0x56c0268854836f)) (q (w 0x9640388a390096 0x20c403181b710f6 0x1360008863110e 0x13ac27288ad1451) (w 0x222472a85250976 0x75e43d87c91472 0x214422f83ed1c19 0x13940578a3d0dfa)))))) (q (q (q (q (q (w 0x288c43c84d909d6 0x1a740268883079e 0x12c3e481b703ae 0x15d4418887f110e) (w 0x218c43d8a391102 0x403186ed0f0a 0x1db40828474809b 0x1f406c84990daa)) (q (w 0x20c443b889318be 0x28e412c800f1102 0x1bb43c2886310f6 0x146898560815f) (w 0x56c25b8443081a 0x102a002c2cd0882 0xccc07e86b106ba 0x236c361865105e6))) (q (q (w 0x218c440856109b2 0x354405c8ad481fb 0x5442f38a47104a 0x220c2cd80fd1112) (w 0x13443e80af000a 0x1f3c3fb87850dc2 0xf7c376816300e2 0x18c4408a3904b2)) (q (w 0x218c025887b1062 0x16000887f110e 0x146c0ac80510561 0x2142026c3711c56) (w 0x22241a5800d02ca 0x55c0a98825009a 0x1e3c431813f028a 0xd2c444400d87be)))) (q (q (q (w 0xdfc428827f02ca 0x159c0d5884d00fa 0x1e3c36f800d1066 0x221c43183df0dda) (w 0x21f4002804b0002 0x29bc0a1400d90ee 0xaa2026c87710f2 0x13643b804d00da)) (q (w 0xf7c35e814b1b7d 0x15a41c983e880a3 0xdfc07d872509ae 0x23ec465884d0352) (w 0x1e5c3cc878f1a4a 0x1340cf84850552 0x21dc441804b000a 0x18cc43c88870002))) (q (q (w 0x21f4443800d144e 0x13601d8d7e801b 0x36002804b001a 0x21e453781050319) (w 0x4fc28d83e708be 0x18c0cd883280c7 0xf0c213406390ee 0xf8408c406d8ace)) (q (w 0x4fc1f3851d10f2 0x27bc51740fd8a0e 0x1b443c4119890a 0x3f441980fb0232) (w 0x443f804b10ee 0x12c026800d000a 0x47c392400d800a 0x214451b809680db))))) (q (q (q (q (w 0x1c9459884388287 0x3a20a5c877090a 0x21dc0a58879020a 0x5d20a5c50710fe) (w 0x50a0a8cb3108be 0x1b443c81510e8a 0x1b7c3bc814b1166 0x1400685750dda)) (q (w 0x16000804b110e 0x33d4354400d891a 0x10642fb404b8a22 0x2bac06a406d870e) (w 0x14006819f038a 0x36109884c800b 0x290c4c182910571 0x2f646dc414384e6))) (q (q (w 0x290c73a81eb0566 0x29920a5c5af04e6 0x205c0508ad31552 0x5b20a8c7470ae6) (w 0x2a840a1822b07a6 0x25744b182731486 0x84435d41438b5e 0x5b63228c7282b3)) (q (w 0x74a041c083074d 0x18b431785fd0b72 0x4845e6803c82eb 0x5d615981748243) (w 0x147452e83fb1799 0x31dc0f5419b8a36 0x6de39b86671146 0x74c0e2cbff15b5)))) (q (q (q (w 0x294a0ebc4851726 0x7fe1c5838d09f6 0x2e541c8847f100d 0x284005820b0b66) (w 0x277c46683fb080e 0x82e2b98aab146e 0x1afc1c88c0102b1 0x82c0db8ba90416)) (q (w 0x3a441348e2a8417 0x13d454a4213937e 0x11543c6422b88f2 0x52a134c6ed0ec6) (w 0x52e2d789190af2 0x3ec0f6845f1331 0xebc5de8595099e 0x6445c4427f8b6a))) (q (q (w 0x11e425a86030d2a 0x2cdc3388d030f4e 0x295c5b081918722 0x96c55e8bcc8523) (w 0x18f4320865108be 0xa42158c5690af2 0x1ab2148ca57179a 0x194422f8a8f17fe)) (q (w 0x2a159c63d0c82 0x134c54485d30d82 0x35ec35c433388f2 0x71418c43338666) (w 0x7f20ffc1ff090a 0x8140f541fd8436 0x54c0fe8314840b 0x1e320fec2c91b62))))))))) (q (q (q (q (q (q (q (q (w 0x7b4014421b9bde 0xc6622f83a48053 0xd662d885bd112d 0xdb60118cd50c9d) (w 0x15b21b7c15703f9 0x297447843718e92 0xdfe34785451386 0xbcc4f4888b0121)) (q (w 0x7d40f7845f08de 0x264400d86410c7a 0xb243fe87a90db6 0x1cd400d4091822a) (w 0x1b4c3d18ad8870f 0xd1c0a98ca1046e 0xb2450c8e310eca 0x58c37087fd1322))) (q (q (w 0x15cc1ac438983ea 0xbf45bf839086b3 0x117c305438d8ae6 0xa941518214873b) (w 0xe961788878842b 0x126c23943a78976 0x17421d4c6410c7a 0x179c01b89d9175a)) (q (w 0x8ec23282f6875b 0x1b6c1d683450686 0x4fc0a981570ffa 0x30ac18e808a85ef) (w 0x1b3c36a86eb1bc2 0xda420983a88117 0x1d043ef8769083a 0x18f4706800305ea)))) (q (q (q (w 0x13dc2b5825f0486 0x1ff44c88a190592 0x42c37686df0e8a 0x25ea001c8330222) (w 0x4440fd878d0026 0x25020fdc7fd0fde 0x5da036c45300da 0x13dc085804304be)) (q (w 0x33aa0bbc00f1432 0x13ac1ab424383ee 0xb0c1b089c885eb 0xbac16881aa8587) (w 0x255441986df01ae 0x17a168c6ed1302 0xe8a02fc9e908be 0x454088810b1696))) (q (q (w 0xb2c16089a2863b 0x1b6c3c683150102 0x20416943578ffa 0x5c2169c04103ee) (w 0x251c023825d0da6 0x42c08881a70e3a 0xf7c3e7806c82e3 0x6ac0248bd280db)) (q (w 0x10541f9404980fa 0x1e3c0d3809b17a6 0x1b7c3b1804907be 0xb4c0d6407d8dda) (w 0x26e47d87350352 0x3ec213811910f1 0x1c9407488788353 0x22436686e881d3))))) (q (q (q (q (w 0x2c7473f4089801e 0x206c2c142d3822e 0x3ec1698879149a 0x20ba1b0c2c90af6) (w 0x22417f80450342 0x10a418689ab00e2 0x8fc05981630e42 0xaea0d0c2c7057a)) (q (w 0x1bb43ca879b0f26 0xb1616289a485ff 0x6c42e886510d69 0xdc4ec85090a16) (w 0x270405c871c875f 0x3a0c5be40b9847e 0x245a1ddc6a11cfe 0x136c2268c2b0736))) (q (q (w 0x137c35e43cb89ba 0x1e8c6f588dc879f 0xd9422f88790ada 0x162c36587f50c7a) (w 0x1cd4164857b0ca6 0xf4e3fe899102c6 0xf5624385d309a5 0x38cc26e80f10345)) (q (w 0x194422f812310f2 0xfac5c7863d0c82 0x1af4615897d09b2 0x20ec42188470592) (w 0x1bb43ca8763106e 0xdc4ec87fd1322 0xb161628d6a8347 0xd8c0a4817f1355)))) (q (q (q (w 0x27244e3802b06be 0x5fe0b187210592 0x288c272806d0df9 0x1cd42d0406d85ea) (w 0x45c08d818c86bf 0x396c4bb8979086e 0x1cd42e381f70736 0x46e3fe87ef02c6)) (q (w 0x95e39282570ae9 0x30a1b1c3fd0d79 0x1c9424285691672 0x15bc06143e7847e) (w 0x3774215839b0f42 0x18cc26f8793037e 0x6fe376879514da 0xfa62f385351465))) (q (q (w 0xfae4968e290f81 0x1e542ad8b251055 0x15fc34143ed8dda 0xfc6164865319f6) (w 0x182a1f9c59b12b5 0x23dc15d44058be6 0x213215dc32f103e 0x9ec055424b8496)) (q (w 0x95613d82548157 0xe1215cc27b0571 0xa5c426438584f6 0xa6e14d884c852f) (w 0x2132203c27b12e1 0x234c426440b8bbe 0x104e13d8af6881b 0x2ee218dc27b0635)))))) (q (q (q (q (q (w 0x9ec5e7441b84f6 0x10ae652884c884f 0x3382216c27b1829 0x9ec677442f84f6) (w 0x10d613d8d9a8867 0x1f7221bca091099 0x9ec1df443984f6 0x10f613d8c2c877f)) (q (w 0x84a223c27b0f7d 0x9ec602421384f6 0x11566b8884c889b 0x213222dc81d1099) (w 0x155442644639a66 0x119e65a884c88cb 0x4d2234c27b0f5d 0x9ec0b7413584f6))) (q (q (w 0x5ee13d817a82df 0x2132157c2af1099 0x9ec3f3446d9566 0x11d64ab884c88e3) (w 0xdda23ccaef1099 0x724426437784f6 0x946128884c8393 0x225a156c2ad1099)) (q (w 0x9ec0b6447b84f6 0x11f613d881482db 0xd621b0c27b06c1 0x3184426427b84f6) (w 0x5d60ba884c86b3 0x344223fc02510f1 0x3102010c0cf0042 0x11ac112409f813e)))) (q (q (q (w 0x10f42a988f0819f 0x8dc1b28346844b 0x1b844c8832b120a 0x58c3fe8a250e6a) (w 0x60c4e444878592 0xec41e241839302 0x2ec05b43b186ca 0x21a4235853e816f)) (q (w 0xec42d340bb90d6 0x15a473f8572878b 0x10bc1de84088927 0x138411843bd885a) (w 0xe4c014423189b2 0x114403c89488053 0x2b3423f805080f3 0x125600288388813))) (q (q (w 0x125e2bb843d1261 0x296c0fb839312f5 0x187c22e88111262 0x129e2cd85dd0bca) (w 0x26f438e80890629 0x57c0ae893103ee 0x1fbc253823509ee 0x58c3fe87cf0e6a)) (q (w 0x220c43d82c907be 0x14431887f10fa 0x125c2148577092a 0xcb2044c887092a) (w 0x2b5c2118e33008a 0x299c23f832b04ca 0x10243e787630ef2 0x1bb42cd805101da))))) (q (q (q (q (w 0x220c513887707be 0x1a742e3887f10fa 0x24c2028c8870112 0x12542bb8051077e) (w 0x226498849480a3 0x1ff403687ef1c31 0x1b634e85c70b36 0x7dc036895b08fd)) (q (w 0x21f4441859b1262 0x1254028887f110e 0x16142cc891880a3 0x15a43fe87ef00db) (w 0x22443f81f70426 0x5a41a9405180a2 0xfc42778e5507da 0x1cd41ef87eb10fa))) (q (q (w 0x22243fe899102c6 0x3b61848c2310c6 0x21e426f8b251ca9 0x21f443f849501da) (w 0x168c6f440ed80a2 0xe7c00785870e3a 0xc4c06b82bf0daa 0x1fbc0b18735061e)) (q (w 0x9964bb81f70ffa 0xd1c04282c70da9 0x37ac11b83650e3a 0xd2c044897704ca) (w 0xf7c0b1878f0dc2 0x21f444480ed10ee 0x146028886310fe 0xd140e080710e39)))) (q (q (q (w 0xd7c0b140ed827e 0x11fc24a887f1262 0xc3a028c88700a2 0x23a467d81c184d6) (w 0x58c39a83df0fd6 0x166c0fb85850ad2 0x308c11bc7fd0fde 0xc2443f888304cb)) (q (w 0x21fc0fb806c84d7 0x218c13582130ad2 0x1b604487fd0fde 0x13c429681550095) (w 0x1e141ef87f710f6 0x21e2025c8250dda 0xc1408c415583b2 0x100c02581d910f2))) (q (q (w 0xfc418980fb124a 0xf7c3f580370612 0x1ff44c881630e6a 0x308c444887f10c6) (w 0x144184887f03ee 0x1460368089092a 0x221a036c26b10c5 0x185443d405180a2)) (q (w 0x218c171804d0233 0x6aa135c1630e6a 0x5943ac807d02ee 0xd8c35e80491b62) (w 0x218c2e3826b10ee 0x1cd447d888310fa 0x144376876302c6 0x1bec2df81ea80fb))))))) (q (q (q (q (q (q (w 0x4820bbc46314b2 0x27443c81770aee 0x1440b188fb1072 0x1a542528d8082ef) (w 0x3164172426b8d32 0xb2426c826b10f2 0x5dc43b83630d7a 0x218c2e3807d064e)) (q (w 0x220c43e887f1072 0xf7c3c780371352 0x1de43b1816311f6 0x20e424680510dda) (w 0x35fc14d85e280fb 0x132c1c888e70802 0x5de2bb8a59179a 0x20e203ec93100f9))) (q (q (w 0xc241c2409d813a 0x306a15fc07d0537 0x1992172c8e7179a 0xbcc08b86c90fbe) (w 0x25e40af850d0942 0x11ac679830f062a 0x21ec16481f70f56 0xdc34e886310fe)) (q (w 0x1bb43c281630e6a 0x10b41f087fd1322 0xb9443c809f060b 0x19fc2bb843d14b2) (w 0x296c07c432d80a2 0xe4c2cc896309b2 0x21fc0fb89a50b0a 0x1ff43f783df0f1e)))) (q (q (q (w 0xafc19686490ad2 0xafe028807d0612 0x77c193826b10f1 0x30ac187831509b2) (w 0x289c16481f70d7a 0x21fc43e888310ee 0x1cd41ef878f10c6 0x2644376876302c6)) (q (w 0x46c43b43538ffa 0x21e408dc86310fe 0xafc1a9812106bf 0x349a15fc05100fa) (w 0x3c12f824901ae 0x33ec18783130086 0x10e0fb894711fe 0x15dc21e8c2f0609))) (q (q (w 0x11fc028807d0cfe 0xc9c0934305857e 0x11fc4b1895d09b2 0xd4e0fb8aba824f) (w 0x19242b48ab9024d 0x1f40288309060a 0x1c2c2164305857e 0xf840388d2501f6)) (q (w 0x7dc56b8e33062a 0x21f444188770592 0x58c39a886310fe 0xe7e2bb86ed0ec6) (w 0xafc23f81c300fa 0x46c23f43bf860a 0xafc18283bf07db 0x24c404e407d80fa))))) (q (q (q (q (w 0x21e415fc16311f6 0xb8a0bbc05102ee 0x24c41358839064e 0x20c2182c2c909f2) (w 0x4543a2818d15fa 0x10921dfc16311f6 0xc1443c81d90b8a 0xc24431887f10ee)) (q (w 0x26440b1873500fa 0x5de0bb80510ffa 0x385209cc4510271 0x30cc00d87450022) (w 0xbe498802e87e3 0xf20bbc07d02ee 0x199c68c84098e5e 0x1f402881770847))) (q (q (w 0x9aa212c29b02ef 0xc9c0aac15509f2 0x21fc0fb8cfb062a 0x58c39a826b8612) (w 0x218c16487fd1322 0x5dc03e8425065a 0x166455b432d80a2 0x34642b4872f12c6)) (q (w 0x1fbc19686670c92 0xc2403e81770ffa 0x1664667407d80a2 0xe4c22f85870362) (w 0xc5407d84d509a6 0x1ff43f781630e6a 0x1e3451c808e82ef 0xcb641c8103011f)))) (q (q (q (w 0x2a6429781650a81 0x289c02c8c2b0092 0x222441c832d10ee 0x171c43f887d1106) (w 0x23ec1ef878f00fa 0x218c376876302c6 0x218a228c931084b 0x4cc18a432d865a)) (q (w 0x4ce72a81f719f6 0x1f421e82c910fe 0x58c39a88630aee 0xc9c0bb8878892f) (w 0x2a6467d84d90796 0x21dc51381f70d7a 0xb2443f88831112 0x58c39a83df0f1e))) (q (q (w 0x218c24b86ed0ec6 0x1442e3845110fa 0x32bc35043cb80fa 0x1146444847f10f6) (w 0x4541f08bc50319 0x21f44418839118e 0x21dc1cd86ed0ec6 0x11fc01284511202)) (q (w 0x15dc03e86af10c6 0x125e498839b8796 0x11ac51683e10859 0x15dc21e809f10f6) (w 0x21f4444839f013f 0xf2c23f81c300fa 0x20421cdc39b092e 0x4e627c8aeb0272)))))) (q (q (q (q (q (w 0x4e443c8aeb00ed 0x362c412832d10ee 0x218c164839b1072 0x220c27e87630dbe) (w 0x58c370807d1112 0x24c4548807780a2 0x233c70e439f8736 0x20921e5c0250386)) (q (w 0x21ec3cf8497924a 0x55421e8889094b 0x7dc67d8315064e 0x218c164807710fe) (w 0xe6c2bb807d0612 0x26440b186e10e6a 0x1de028839f0ffa 0x1cd443f81f70261))) (q (q (w 0xe7c03b886302c6 0x4c6154887880ef 0x27443d88310749 0x23ec41c887d009a) (w 0x1dc026409d82c6 0x21fc07e887682ab 0xc240aa81a91066 0x3f641c842500ee)) (q (w 0x3f40aac11910c5 0x6a649880fd9072 0x21fc01d8b231349 0x1fbc03b843d0ad2) (w 0xe6e0d482a98ffa 0x220c08d813110ed 0xf7c3c7887d00ee 0x161a098c39b0352)))) (q (q (q (w 0x296c44f83930c2e 0x1494408845908a6 0x21ec0fb8df91532 0x21fc44188891caa) (w 0x1fbc1ef87f70f1e 0x2a6443d439f8ffa 0xe7c1d2c889144e 0x19fc0d4887d0262)) (q (w 0x3f403b805100fa 0x6a62b482428263 0x21e427c87251142 0x1fbc184887f0236) (w 0x24c41cd80510ffa 0x90e03b80fd0262 0x2494201804b1111 0x3f409888630486))) (q (q (w 0x3f66c1804b80fa 0x46c15481319262 0x4c4025847f00ee 0x193401180ec8487) (w 0xc52076c2bd0ff2 0x14f432880ed0212 0x1cd40fb8525006e 0x42423f40ed82c6)) (q (w 0x4dc21f85588553 0xcfc1a08a4f07c2 0xf7c3c783150626 0x1e140b187350e42) (w 0x7dc3fe87ef0dda 0x21ec07682a90a4a 0x21fc43e88831112 0x1f4431847f0386))))) (q (q (q (q (w 0x3f4098804b00ee 0x1dc098811b0486 0x12a03bc04b08fe 0xbc2025c0771522) (w 0x4ca03bc87b1062 0xcb44988213087a 0x218c43f887d0592 0x15dc0b187350096)) (q (w 0x1d1409f805e80fb 0x3f652c851481db 0x286a098c23d15e5 0x1ff43f7843d0352) (w 0x49428a88888267 0x27409bc0510096 0x1754220409d80fa 0x2f3454981d28353))) (q (q (w 0x16642b48352847b 0x254328869102fa 0x395429284d909b6 0x21fc43e813310f6) (w 0x1fdc3c786130b8e 0x4dc498851507be 0x49411e8879013a 0xc24028804b00fa)) (q (w 0x360068d9080fb 0x11fa04ac45110c5 0x10f404a8889013e 0x1f4006857701fa) (w 0x27643e80510096 0x1de46c88add0eb9 0x22a204fc47f0dda 0x18a42cc809f06a6)))) (q (q (q (w 0x7ac47c85690baa 0x34d404c80670882 0x2741c28d91135e 0xc2403e81c3001a) (w 0x1582006c0510096 0x3409280678e5e 0x3582006c0510096 0x3aec6ce835d0ce6)) (q (w 0x26fc11a8e2b068e 0x2f54115839080fb 0xb64444409d979a 0x27e43e88771072) (w 0x1b8403e809d10f2 0xb242bb8b7f02c6 0x12c006805110c6 0x1494131407d9b06))) (q (q (w 0x20e443d88311112 0x1f4191886310fa 0x254006804b0aee 0x34025807d0646) (w 0x204203ec9310aee 0x27c43c81a502ea 0x218c43e88771072 0x12c03e8931001a)) (q (w 0x12c03e890300a2 0x1f64988d8300a2 0x25e408b86d50601 0x2dfc72a409580b2) (w 0x21e40bb84d9179a 0xc5467d8327012a 0x222416481f712ee 0x218c43f887d10ee)))))))) (q (q (q (q (q (q (w 0x58c39a83df0f1e 0x15dc1098051001a 0x1d72025c07d0096 0x1bb43bc887d14de) (w 0x34025847f004a 0x135c0de851a8097 0x12142b489a50726 0xe143fe87ef0e4a)) (q (w 0xe440840958612 0x2a640c2844f104a 0x484444809510f6 0x21f408d887710f2) (w 0xe14006886310fe 0xc2403e80510096 0x3403e804b07da 0x1cd443183050097))) (q (q (w 0x343fe899102c6 0x24c441c407d80a2 0x29bc43c83bf012b 0x12a03ec00d00fa) (w 0x26440b1873504d6 0xb24028800d0ffa 0x8b203ec07d10c6 0x12c006883900c6)) (q (w 0xd7a031c07d1262 0x14403e8063153e 0x1a82006c04b001a 0x32028c87b09e2) (w 0x662006c04b1522 0x221c43e887b09be 0x3413788388097 0xf3c43b40639262)))) (q (q (q (w 0x1f6443887d1106 0x3e204ec7bb10f1 0x46e43e803909de 0x1f435e8b250095) (w 0x220c43e888709be 0x248c17f8a268267 0x4de412887b0d4e 0xb241128a270145)) (q (w 0x46c09b87fd1322 0x3443e83df0f1e 0x15ec443813310f2 0x3413780631072) (w 0x9bc4fe40a390c6 0x2342099c0a3001a 0x1ac4b241758e5a 0x21ea035c1750716))) (q (q (w 0x223436582fb15fa 0x28c164806b1112 0x220c3fe8991110e 0x4cc412800d10c6) (w 0x218c1648887013a 0x13045788bd280d7 0xf84200845f10ee 0x28e0b48d090a36)) (q (w 0x1b9c087813105a5 0x4c623f802510f6 0x221c099c2c90f75 0x1ae035847f10c6) (w 0x84c2b485430c79 0x2a0bac7fd1322 0x28440b9817d9766 0xf4c243887b09b2))))) (q (q (q (q (w 0x171c0ba88890ca6 0x218c164800d0af6 0x221c0358063013a 0xb24006826f1072) (w 0x294223406b90c6 0x45c0fa8314813b 0x13c2a88134814b 0x28aa00fc573003e)) (q (w 0x1de432887070632 0xbd43cd87cd0b76 0x10a421e887b0dda 0x1f426f85730af6) (w 0x21f42b982131106 0x20e4031801f10f2 0xc24006806b04de 0x18e44383091846))) (q (q (w 0x3403182ef0279 0x11f403e406380d6 0x21e426f887d1caa 0xc24498887d003e) (w 0x34137806b1072 0xe3209ac88700c6 0x21f426f8e5504f6 0x20e4498801f10f2)) (q (w 0x34035813504de 0x18e44380630612 0x10b41fd89110ac1 0x18c09e847d02e6) (w 0x9bc41c8931003e 0x1ac184800d0ae6 0x1f3439a81c080c7 0x1664534413582c6)))) (q (q (q (w 0x15cc09a88ef03da 0x221c43e84df1846 0xc24006806308fe 0x1ccc189406b80d6) (w 0x70c2b2806a826b 0x32c4412406380c6 0x3414888791d62 0x1ae031867310c6)) (q (w 0x1ac0bac8310621 0x21e2035c8630592 0x296421d89c3032a 0x321c26c86bd10ee) (w 0x118c0f5806b064e 0x1ae006806308aa 0x117c43c8b3114c5 0x18c57a86410562))) (q (q (w 0x15a443182c9001a 0x5d643182c902ea 0x13644e186bd10ed 0x19444678695032b) (w 0x18c57a863d0562 0x15a443182c9001a 0x1ac0ba83270232 0xe1443188391106)) (q (w 0x296421d406b8612 0x2f3413f819082eb 0x3da0c8c00d00c6 0x22c400581eb0772) (w 0x9444e98179039e 0xe140c8860107f6 0x15a41848063001a 0x5e63018b3681ef)))))) (q (q (q (w 0x6465e68d5f0721 0x18c4d9806b10f9 0xac4148406b801a 0x1e2c0a48ae2837b) (w 0xcec0ef84f300fe 0x231c5e984dd09b6 0x289c1f086bd1856 0x1a7421e842d10ee)) (q (w 0xf7c3e7878f0a0e 0x6f443c86ed0ec6 0xb2444187fd1322 0x706006806310c6) (w 0x3ae440089c3144d 0x28742da817903d6 0x18f432881950d22 0x233c0b981c10ad2))) (w 0x1e3c4c881bd10f2 0x220c16483df0ffa 0x18c006893110c6 0x2f3)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945515551),(1,20605366676720917797968311814289874970),(2,16644522015),(6,129208052826167),(10,69823066965520762815119391),(12,9039890947661952901162),(13,93695994163116321102151711),(14,1121523315909451977),(15,581901641863149195329455145007),(16,576949579437717825921834164366),(17,14161666199),(18,1761313),(19,71032878373021100350234738),(20,8522940745992001486887),(21,34760565182894980355907613),(23,15099871265),(24,1121528813870022824),(25,616562451916671906465533198450),(26,1294369),(27,416),(28,1008924524702572689),(29,129207314276466),(30,139104932790386),(31,4612122900030191558685),(33,51513710409124042249651836107134205999),(36,827030388608137522873677111307),(37,614085967374745421759193399328),(38,129207314800754),(39,1058472920454709362),(40,65892213116161468580454455),(41,886401642377635721902182293551),(42,113809185431598),(43,1751943688910684175),(44,12987070831176561827872),(45,8670983142771040370830),(46,968387732626915470),(47,581898014790398278840720031775),(48,139104932995288),(49,136355213951031),(50,37783101309035419481268255),(51,16711950540),(52,11437229051168694591495),(53,626468692535283879984677445664),(54,74962256289192566413778991),(55,16980517037),(59,65894390106687241806151711),(60,100949475383917387656323089),(62,9150666047629633970208),(65,10551893424771143294983),(68,16644522030),(69,479138344104267963209567688571807458213894),(70,986407080079646867),(71,8670901992204095709206),(72,39050514736427039979787215294714732575),(73,4036732989058965439352877135718020267739701270),(74,376862),(75,963884131992879242),(77,8782565639842110285384908540207126),(78,581898014790542433616583876655),(79,623989487246500252725117640736),(80,1058472920589369458),(81,465561777983576361213839299427312526360663),(82,11437373169107428827143),(83,118211392626734),(84,111229440473698957228081255),(85,5829819724262903169071),(86,123155772473377),(87,70730204155715729555193887),(88,9150643529629887086707),(91,91277847348960285098778641),(92,747748126294438480562763456529),(93,846818694760716676160597475383),(94,75264524660118867374694514),(95,136903090692231),(96,1085464275340427320),(97,58830449360938),(99,1053968764427460658),(100,2515308503279485165888258095636502),(102,132503030603822),(103,75259875432023017860251670),(104,309514329630138465305336471574),(105,1396182410777255974),(106,9663946783),(112,986403780672331923),(114,1612416773058781282),(115,409845160357314579),(116,307651651085891813954608257774360625143830),(117,111230030490288337657135151),(118,708172734943746073946409402399),(120,517972787932028935),(121,94909975052706117683920943),(122,58830448975883),(123,5132031530156957651398532682113079),(124,12987588814957059964960),(126,9335174030111171952847),(127,586849774873455586068528357398),(131,15099723792),(134,156547503022194906266844678020992598204422),(137,14698045515),(140,981817158051037215),(141,871582331471194297642941095968),(142,8523413695980551921847),(143,8338914727846504489074),(144,1139547610694738034),(145,75264635318065312367788238),(146,1085496716705767610),(147,9335174025155248054305),(148,117658348609675),(149,13577312604388663763017),(150,69823103431138356519755798),(151,12987070831177098764368),(152,503674731961658782924758598562487887847457),(153,544998782669381687),(154,1544765462204956694),(155,72544072554510293089919008),(156,55501070209729031645754972435726467103),(157,4543799557756877097648252462030870),(158,1058472921126355058),(160,6862706768207549816859),(161,9335174030110902845554),(163,31133418915283601339965454),(165,9335174030110902853747),(167,9187518998982025461928),(168,75264524660127114785833074),(170,981886977039400991),(172,1121528813870317682),(173,5132063720829772909830683879923826),(176,76473745654669071705899190),(177,432),(178,123615579906902095955222538),(179,465521978768795551508016021619),(182,4969752433894334578095672135663663),(183,71032730763038616022237231),(184,262474420308425731350280232983),(185,129207314407563),(186,76473745627646923850309839),(187,5050854846392788943917650935169062),(188,42041703726900854897142206760711807008),(189,8560329705972183736367),(190,8523368657781496365194),(191,284758550716163460821070184477),(193,3947868971642803986461),(194,563012631691485213),(196,270367),(197,12765583798204147130397),(198,47834259308566),(199,1310816),(200,9335174015815440203945),(201,41875103893066900871162440650368221206),(204,284757040223115862520848039968),(205,5111783787106236708159583228739699),(206,17044175241230),(208,2576034192180425337551266979949396744441413655),(209,22747295638928515260835987432075865954586244415518),(210,7932536844291819167761),(212,1067482319538479246),(213,1288047087694594062),(214,1288047087694561294),(215,1288046537603203086),(216,63779392602162),(217,38385900748465908241769819784737972246),(219,9335174030110903165042),(221,3099395317538511470598),(223,20771641887984023668058399041883815968),(226,9187564043225844564173),(227,436899195593678877),(228,1121523310539964462),(229,508960090314432543),(230,123155906691105),(232,8855364982672240377944),(233,9187446934790850691186),(235,616566985868133326889730629746),(236,12214525975),(238,4685749180932399450771056817864735),(240,111234457600773039487164461),(241,222104838832168),(248,5755866086190589894703),(249,13208413748962376736809),(253,36574175471404191230189575),(254,421969244703354975981790823339307602886662),(255,9187564043225844605042),(256,65893319875754501448589363),(258,1040430481513177223),(259,75264155639666801374576808),(260,123155906256975),(261,5050916748231932699351203630735474),(262,517963990765641781),(263,15100796944),(264,136905372663977),(265,9335137998015013797935),(266,279792282563706816537764642822),(268,76473708761182573487120594),(269,932353976664580118),(270,69823546725036846611693599),(276,10588994101595125514272),(279,127006882013353),(280,127007485337689),(281,2332729673507765141262236626706454),(283,36574175471406391864254511),(290,8671010108833265868823),(291,309514329482560009116032688150),(293,129204227498030),(295,113652235457531251960594505),(297,13872496541113814548536),(298,837764100167647279),(299,70730241089736278185074802),(300,409860003831472142),(301,75264635322574959376261330),(304,1121523865061081256),(306,614073270074962111201827807279),(308,34155733464320174276730894),(312,69823103552755339480006687),(313,136905372786861),(314,76169189635252962353954964),(322,13356005718149585920045),(325,8485984209099603533871),(326,4198810400709563766922617561538582),(327,1010270297844469834767580012637),(329,846816880043695580120248672326),(330,1040445321497026649),(331,11476983854),(332,1035891143395065898),(333,102265185034287),(334,128655343083563),(335,26391433527334),(341,4132304886632550826000),(342,8264938577274283081761),(343,9187564043225642967086),(345,916152102484763146818283126834),(348,797231703320035375),(349,13872991988751079997495),(351,71032029692123342906441760),(353,4612203991212367454255),(354,4036922185888840249218562394648995687376961574),(358,76171477306278366437564558),(359,17531416866987303042629638),(360,282282669899700414925699801114),(362,69823103872524109310328863),(363,1040451924875927757),(365,1121523864994152632),(366,100617327632498),(367,102816350888050),(369,11437499272096421175327),(370,5132066196407472397690141375299699),(374,792727004046802990),(378,544997683828957216),(379,36390151965619319924136469930243776539),(382,71032915284526946693070962),(383,8523328073703642333216),(385,35364179619045444489150503),(387,29319735037954830299922472),(395,29319734988390493440786438),(397,75264524660127114650861615),(398,23576710133417695275835402),(399,31736221446968253834412038),(400,479165095061072054420019429606068110606346),(401,9335137998015014060238),(402,38385900738542743251875440986004455452),(406,8670902062031539986464),(408,6288255105130876414079235344564255),(409,623997043955484838349176930419),(410,9335174029561080242357),(412,12987016787981637378080),(413,7464753747913861870062463093432397),(420,129207314800655),(421,123323420671536547729367072),(422,94909310897861870236352559),(427,19109822793423367188100046196108943382),(428,1040445326933155886),(432,276887973036918224417305723566735580994081216612417546),(433,76473745082646489094283296),(435,1139543210299195573),(438,8338860649461973041266),(439,51509917566327511716527200114661572614),(440,3911169165219880075336),(441,9335174026808475754610),(443,1080943080708104206),(445,1058472921126330575),(447,623997044324491785664011559027),(449,542280306682020289861585731615),(450,102266796490799),(451,130870463116266168224366623),(452,2332729662324020583085567151235103),(458,481935193277063238),(460,62565896143685233074757654),(462,36574212297353739012333590),(466,9298239996920775581728),(467,37782510941167465194053658),(468,916177787546131378791088799762),(470,8080367527354459578410),(471,5131915129939209256279175743225883),(472,940943842255763620476385353773),(474,134152364900451),(477,61479330391011064914006987279859900422),(478,319903810948424822068940415737287215726639),(481,1499182),(482,517290349550174368700421426915617247027247),(485,9187537018329544679457),(490,120411020517523),(491,927828394320977935),(492,66193153172863779785138198),(493,7600621570451344990256),(494,15637487750),(495,413),(497,94909679837261784509022267),(499,542282723832809359955435413551),(500,114852565058373787259985949),(501,76473745587089785239273586),(503,270248416054075421),(504,421997657215505529257503794614824891318303),(505,4464621029226292109350),(508,409868250168680467),(510,139104931954777),(511,360331405596942367),(513,138550948626493),(514,846787561083497463969036558358),(515,7637843846113057095727),(516,1139547610023559282),(517,8670987641972487200814),(518,113813010653230),(519,1837521980254511180),(520,4612194978516896579613),(521,9335137995814580912175),(522,436892599731879950),(523,94909679837262884020650043),(525,8560329705972183662639),(526,921139219441970303187357696050),(529,1139547610694819954),(531,71032730754029767500193839),(533,1058459725644046382),(534,8670987639222432776239),(535,8523413684433464639535),(537,69823804979453883109654575),(538,8707921672960638025775),(539,9187537021624724111406),(540,927828387811295254),(541,1121523315238363340),(542,8670987648569691291695),(543,59489078611643519304379446552884011050),(549,1540297598853234743),(550,9187564043226314096687),(552,76170370127769742374002721),(554,1121523315976249390),(557,1040455773166034990),(560,10589363421503380185110),(562,1058470171138678830),(563,1044962122310950958),(564,932353985121181743),(566,1040455772629164078),(568,71032915266509249379713071),(570,71032915284528045935706158),(571,1121528813870309583),(572,1121528813869735982),(573,71032952232041246001872943),(575,704545),(576,1117025214578606280),(577,1121520566324584562),(580,118211661160562),(581,120410684416114),(582,15032655903),(584,963886882650996851),(585,916146661986501892092209881143),(586,16644522142),(587,15100796956),(593,391843406298734606),(594,94908978856453697842929714),(605,37782510941182860168790047),(607,1540279456911474758),(608,1540279456911474710),(609,1540279456911376406),(612,8892389116448593272946),(627,626472924366146531821647741042),(628,1121528814138876129),(630,10551803340134145040398),(632,119857236893723),(635,517946396431958042),(639,34759864332729216101974071),(647,12765561280206010277919),(650,1139547611097555148),(657,139104932561010),(660,896306371617738378730550288463),(661,747785607533313108377456795690),(671,1540284404713799735),(674,9187564045424532250829),(675,9335169526511544508630),(676,139103993348269),(677,10552465399517012033567),(678,26599578080272879938953242),(691,355810211233259546),(697,129208120270962),(699,15436898419),(700,15705333875),(702,9187491979034602627275),(710,626472924365934841745554718834),(711,108202698242195238399959087),(720,11437526317885521584175),(724,931039717331005828323848421448),(735,626472924366146531271154008233),(736,28110587807869520008265734),(738,1843289),(770,1058458625931321514),(774,626472622134709627167352127603),(778,409860005374984223),(782,837769593967050778),(783,1657386792527921232),(784,1657386792527921200),(785,1657386792527724592),(789,299615645461810701747874029590),(793,544988887064903712),(794,114852565067381536404766771),(795,940939013525403965817992208413),(799,9335174025161289031864),(806,134154512908402),(807,124258908258418),(819,139104933027954),(820,136905641074802),(821,136905640812658),(822,1139542662825287794),(826,517973337956999210),(827,9335169523759611019379),(828,563016481593065532),(829,1135041810433212531),(830,11437499269896189689875),(832,1693419988130267224),(835,1693419987324829752),(836,1058466322847973510),(839,1058472920723677391),(845,4612194984015663063088),(848,37783175023969513712836634),(850,1711436585663037500),(851,119857237205085),(852,1711436585126035516),(853,124259378307186),(862,508960090113040416),(863,1053962723623813234),(866,129207314800774),(869,13651153631026661179442),(873,222652312666118),(874,224851335921670),(875,224853617901608),(876,14698496147),(877,3449143),(879,3514655),(880,3547451),(881,128658296430691),(882,8523382168580378509426),(886,428),(889,1139547609016713330),(894,213310893555784),(895,10603651095),(897,220455571390504),(900,164380478373928),(902,18943669410329915171187442776304508942),(905,623997044324473768516387455091),(907,34156139364758386114945066),(909,11438098318466759311382),(910,463901001343385614),(912,3547439),(914,8338914727845095194738),(915,7626493056676983223126425174900808),(917,3099395317540793450536),(919,136904298930380),(922,3547447),(923,9187564043223428407410),(924,123709622509772),(925,1657386792527667271),(926,391858252256043039),(927,1693419988130209847),(930,10551929453568162258970),(931,1121525515335147634),(934,3285347),(936,224306009833544),(937,3318099),(939,9187564045425672847533),(942,1540284404713701431),(943,4612203994514123972650),(945,3514703),(946,1414163272303001611),(951,563003285842886688),(953,111834272426527470155358258),(955,1139514067938713655),(956,3514711),(957,842271545871089778),(962,3514715),(965,37480131907821365445066780),(966,17594266599438),(968,71032915243979706371031154),(969,12987052816778924843040),(970,3514721),(973,53332488683552),(978,120410818691186),(980,30790016974870),(981,1032518461565258786913173037082),(982,1139547611097391308),(988,139104932954226),(990,1121511768218574962),(992,1139547610090717298),(993,307043890308155370335036063782),(998,66528238829624),(1002,53332421566495),(1003,563013732679901276),(1004,136351656067094),(1005,1053968764359983142),(1008,8486430115495793778730),(1014,14020088509751536082989),(1015,3449191),(1021,1035948325181448397),(1022,420),(1023,3416411),(1024,1585320400987488288),(1025,424),(1026,481935743771099215),(1028,86441553801710807428620317),(1031,8671010155020405497970),(1033,623994324019996184319509495980),(1035,1085496717980836020),(1043,118211393167499),(1047,124259109585010),(1048,119859249930267),(1049,17594266632214),(1054,117659959279639),(1065,7600878300365559554063),(1074,1139547607003365490),(1080,355814610286411807),(1090,9150593986729276547159),(1100,8523377665534265466995),(1101,136354475982937),(1105,139104932438130),(1106,8634112154473709068347),(1107,8043708259925788590112),(1111,1121523315909517519),(1112,139103993151661),(1113,14698537099),(1114,986407629768704115),(1119,972895729294139506),(1121,1121515066753458290),(1122,108207494967663784778072111),(1123,12322934001327489499206),(1124,11142342353119804121105),(1126,1058470170803470504),(1127,1058466323318284403),(1133,544999334170386520),(1135,1396198901371297830),(1138,53332220182560),(1139,9187460451637516640371),(1140,13872496542763753201720),(1141,3481959),(1142,517972787932479526),(1143,66527433523256),(1145,74962256293718162583183475),(1146,1058466323385409650),(1149,3547423),(1151,11142297321521979711530),(1155,13892698183),(1158,10551947470165694996494),(1159,11142315338119512449038),(1160,71032915275520298536501362),(1162,63779392733266),(1164,139104396075240),(1166,9187537018878160076914),(1168,123323420671523352985853984),(1170,15100797085),(1171,1121522766153736399),(1174,1139547610090455154),(1175,127008023109834),(1176,1302574),(1177,120410416455834),(1178,3481903),(1181,120407194820742),(1184,53332488618016),(1187,463901001410535438),(1189,1139547610761625714),(1190,9150593984536427307062),(1191,3416445),(1192,1139534962686836850),(1194,481918149437284378),(1200,1053962166820683855),(1203,111230030490288337657126959),(1206,1121511768487010418),(1211,3800385095994014294027),(1212,11437373171306787553299),(1213,13208413754460270542886),(1214,8633787858466026315806),(1215,1612345298024603689),(1218,120410952908914),(1219,132505715417264),(1222,94905289007702009469853725),(1223,120410080493651),(1224,3449203),(1232,1918659564040838266886),(1233,32340684347767820887670790),(1234,13208332681418425950255),(1235,9298275992726473170974),(1236,3416435),(1237,11142315338119445266446),(1238,1139534963089514610),(1239,15033663521),(1240,8634112154473641828406),(1241,1139547611097555175),(1243,129207784136843),(1244,8671010166567827783815),(1247,1139543212648317098),(1248,91277847448039477437923375),(1249,1058466323519627468),(1251,4243233054552609906714),(1252,481918149437308975),(1255,3481963),(1257,16980476085),(1258,109411771653779054783848495),(1259,16980541549),(1260,3416427),(1261,111829881547431942942285874),(1263,1121520564311597170),(1264,8338910223695174844530),(1265,9335174026812368273522),(1267,37781108826483329887191071),(1270,93700311349817185785012246),(1273,13288718414),(1274,986405980031524979),(1279,4169428061659701960721),(1280,1013428127551529110),(1283,120409073803378),(1289,968390482010407111),(1291,225331384312115152915699851293),(1294,136905573990569),(1299,131955220553809),(1307,1017933924591100018),(1308,409860003831472150),(1312,13356005721448725102666),(1313,136905372786864),(1315,563012083009781840),(1316,16174678121),(1318,1040449725517127830),(1324,1139539913509298381),(1325,113812742332561),(1326,76171514199764863649734771),(1328,9335174030109628235890),(1331,13577312604388730871887),(1333,1085494518957400233),(1334,12987052816778052313120),(1338,1053962173465329862),(1339,7748434218219788238904),(1343,963886882651021427),(1344,48384350765078),(1345,1058459725509836934),(1349,85214298890262),(1350,508960090381549647),(1351,1139544862251368652),(1352,1843233),(1355,118211593576519),(1356,563003285842821152),(1357,1121528812863414441),(1358,75264635363109005894017224),(1359,16711950551),(1360,1139547611097522381),(1361,138548934877277),(1363,13208413754460270772294),(1364,1121523315976634537),(1365,1121523315976364201),(1366,1121520566727778418),(1367,132503030833198),(1368,8560329705974532849870),(1370,1121530463808970968),(1375,12987016787981905887309),(1380,1531950),(1381,891425031574052344718489616454),(1384,11437373169657520209951),(1386,15100780560),(1389,136905372827879),(1393,26297235985448724523532298),(1397,15100780689),(1402,371),(1405,14698102867),(1416,9298240006267967471818),(1419,91819019985034),(1420,297137346941367964621597106216),(1424,127008090284239),(1426,15772377295),(1428,111225787599529900205940815),(1430,30830486416546749686562822),(1431,9335174029561348923596),(1432,14698561563),(1435,1139547610761756872),(1444,34457559077345613054541842),(1448,132503232192657),(1450,114852565094406983399596124),(1468,129207314391179),(1472,827043686533867342118183862342),(1477,986406530055225478),(1480,198465338834984),(1482,127008761258150),(1492,1135039612953878729),(1493,1612416773058781222),(1497,1040450275608092807),(1501,139104597450957),(1507,12618090908207934595091),(1510,136903762043084),(1512,1121523315976560841),(1513,12322934001327489499150),(1516,1139547610493149365),(1517,139104932552885),(1521,1612416766616059942),(1522,108208048433055081739894822),(1532,16980541613),(1534,1288061932712222749),(1535,130306826453197),(1553,16644489273),(1554,9335174029561348849864),(1555,13651153627726985224245),(1557,12987016787981905813536),(1559,129207784562827),(1561,10551929453568162258958),(1564,36272091640008665385730100),(1566,13893189647),(1571,129206509478030),(1572,1135039612953886923),(1574,129206509478086),(1575,9298280541963685626060),(1578,136905372410025),(1579,9003029041347177382002),(1583,12765628834750780792858),(1594,100067437764751),(1595,1121530463137489065),(1602,9335137988668561154249),(1611,1540284404713799750),(1616,1842004685268148230),(1622,981904030141407378),(1624,139104596959389),(1627,1117027412326662344),(1630,129207314784410),(1632,129207784546474),(1633,13355929156954645700650),(1636,91277847339953085911261201),(1650,127007485845639),(1661,11437499272096421175334),(1662,127008023109774),(1664,128107534688406),(1665,139104932765884),(1666,127008760782983),(1668,120410080534685),(1669,1121528813870399654),(1670,11585118260682304167978),(1671,1040450824827379878),(1674,136905372827849),(1678,1085496717980688557),(1681,13577731441903123890273),(1682,113260301246479),(1683,164378196393990),(1690,136905372278929),(1691,891425031574052344718489354278),(1698,127008760971369),(1699,130304208887976),(1704,13577348635934797389872),(1708,8597223194671640666322),(1713,139104932954293),(1716,9187460452737296728210),(1717,13355929156955920621615),(1727,129207314800782),(1729,15033679905),(1732,139103993176252),(1733,11585118260681968443421),(1734,15100797073),(1736,15033565217),(1740,9298276032309361516649),(1744,9298240006267967209642),(1747,9150404784419448447030),(1748,1058466322848104531),(1751,12618117945200271351830),(1752,11437499272096421175318),(1755,544988887132012576),(1758,118761685925911),(1760,563012083009732650),(1762,963872585442344983),(1765,11437373169657520111647),(1770,131951059410991),(1774,1824026575072108616),(1775,9298240006267967193133),(1777,1058470171944239243),(1781,1842038771873669164),(1783,13893156879),(1792,1751932692720738310),(1793,1121530463808970936),(1795,1085496716705767594),(1798,1751930493697449994),(1800,11437526291494759424041),(1803,299598718729367594470465421318),(1811,1823983689688825871),(1813,139104396075184),(1818,113813010768017),(1821,16175136817),(1827,139104932561077),(1829,1010267275345448851108805279782),(1834,1135026959375073312),(1841,9335110971468507898056),(1847,1121528813870317752),(1850,132506654679185),(1856,139100906021032),(1857,1824007880823758854),(1859,108203104088588605979025455),(1874,14905478146905801613352),(1878,1040455771018895529),(1879,963872581348958266),(1884,139104932790453),(1885,132503030800430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2537134 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6562db8ab11551 0x7aa0bcc17900d5 0x2aa42a481bd9d72 0xd820e0c6bd09b2) (w 0x1eac067815d02be 0x70443b817510f2 0xb243fe80371322 0xc24431888310f6)) (q (w 0x576031800d0b8e 0x164c2c882270c7d 0x574498415f8b6e 0x1a9a0aec17900d6) (w 0x13643cd80f90072 0x21e422f865104b6 0x264424986410c7a 0xb241ef87fd0f1e))) (q (q (w 0x18c006886310f6 0x22640c841758ad2 0x5d40ae4191979a 0x26cc43e806b02f2) (w 0x360a035c00d00c6 0x348c441415d9262 0xf7c59b87cf0bca 0x10f420d85990b6a)) (q (w 0x94467815f02ba 0x4c42ab861e82eb 0x15ec2e388631106 0x1de41ef87cf001a) (w 0x16643fe89910dda 0x1794300815f0836 0x18c0068309086a 0xc240ba815d0a92)))) (q (q (q (w 0x4c6035800d00c6 0x26ba0bac15d00d5 0x26ba0bcc6731962 0x194450e84d90146) (w 0x218c44182c90c7a 0x1d8c2b4847f0386 0x1ff44c886ed0ef2 0xc240988175070a)) (q (w 0x218a051c06b00c6 0x194431e81758592 0x5e405181eb17f2 0x4c43fe89910ad2) (w 0x21ea051c06300d6 0x5e600688630926 0x264431e82011229 0x28c0bc41c18ffa))) (q (q (w 0x11fc09887fd1322 0x18c4d9887d00d6 0x57c0de406b801a 0x11540f540a38e5e) (w 0x28c300843513a6 0x180439740a38a92 0xdd2098ceb913a6 0x32f46c480f702d2)) (q (w 0x4c40518067119e 0x3de031800d00d6 0xfec1c8872f029d 0x7945fc88b10ce2) (w 0x34031806b01ee 0x4c40f540f78612 0x21e432881c08263 0x15a43978191143a))))) (q (q (q (q (w 0x18c07b806b0146 0x2494453414f801a 0xdd457580f7115e 0x4c40a781e71b12) (w 0x57e006806300d6 0x15a40c8c1c110f1 0x1804356865101ee 0x18c0518131029e)) (q (w 0x57a098c06b001a 0x642098c131004a 0x4c45fc8651153e 0x1ac051856901ee) (w 0x218a035c063001a 0x21da051c06b013e 0x2c94441887d118e 0x165c37687630726))) (q (q (w 0x10d42ed829707c2 0x340358da10c22 0xf544db800a81ef 0x1c4c0168bcd0336) (w 0x16bc685837f0b22 0x34035806301ee 0x109c22d800a805b 0x233c28e86d9136e)) (q (w 0xb6006802d07f6 0x13dc320813f131d 0x3de3fe89910592 0x194422f8d590d2d) (w 0x36c431e8641064e 0x58c39a85690592 0x218a098c7fd1322 0x10042f0823501ee)))) (q (q (q (w 0x8d42ec80f6829f 0x9542f0415f8ad2 0xcca0c8c8b30802 0x360c05141bd979a) (w 0x18442b4814f1262 0x1ac01681bd10f2 0x2a32051c063001a 0x1fc25c8ae30a66)) (q (w 0x220c43b8bd3118e 0x126c237887d1112 0x218c164863d0c82 0x5cc12a85e107c2) (w 0x264405183850322 0x15a437687fd0ec6 0xb40de88790c22 0xc24006806300d6))) (q (q (w 0x22d452e85168147 0x28c0de8adb0baa 0xb4006806b00c6 0x17840af88628147) (w 0x53e05183fb005a 0x1ff44c881750c81 0x15a40a78bff08be 0x1142016c0a3005a)) (q (w 0x1ac15f80a39262 0xb437687790176 0x18c006843b10f2 0x1ac1d2887c8177) (w 0x2f346de8130829f 0xb242b4864108be 0x53a098c7fd1322 0x28a05dc0bb005a)))))) (q (q (q (q (q (w 0x2ec431806b005a 0x21f403b88888147 0x1ac15f88791072 0x2ee6c88931005a) (w 0x1142051c0a30856 0x53c431893100d6 0x28e01680a302bf 0x21f40bac2311ca9)) (q (w 0x21ea0c8c06b001a 0x2940dec8890776 0x58c3fe87351322 0x70643182c908fe) (w 0x342bd85c70322 0x7040a781cf80d6 0x342bd85c70146 0x2ea051c02d00d6))) (q (q (w 0x18c051800d08f2 0x340e488a68177 0x28c309802d00c6 0x2ee0ae89310176) (w 0x9820efc06b1111 0x21ec3b784d90422 0xc240ef85af10fa 0x28c0168063001a)) (q (w 0x5ec0d48ada83bf 0x360c6c8862f0132 0x2bd40bc417b8b5e 0x9423f817b0e26) (w 0xb405180bb03be 0x1ac031800d0612 0xfc0b58824805b 0x222404a82c900be)))) (q (q (q (w 0x2c035886310fa 0x22cc006840106b2 0x1004302843b10f2 0xb41258063001a) (w 0x24ec6d4405f8322 0x264441c8641013a 0x10f42b487fd0122 0x1a3c43c80918592)) (q (w 0x3402f81cf10c6 0x1d441e38b8080bf 0x1240b2409d8eb2 0x1bb43b1816311f6) (w 0x28e046817c8093 0x21e432084dd06e1 0x5a428d80a308be 0x2de404e80491072))) (q (q (w 0x12743b189910a66 0x1ff44a0882509b2 0x289c20886bd0dda 0x21f4444888310ee) (w 0xb24283857b0b8e 0x34035805f10c6 0x18c139805f029e 0x1a2202fc02d001a)) (q (w 0x11fc431809106b2 0x3420088b300be 0x6741a183888123 0x4544f3801b15a2) (w 0x1cd416488391a4a 0x12b453f409d82c6 0x7a40b4851b04ea 0x27401281c3005a))))) (q (q (q (q (w 0x244431806b1112 0x342bd805f08fe 0x1b542f8840e8147 0x1d9435481d10292) (w 0x100c55188250c3a 0x1b840ae80a50146 0xf7c0b187f70e6a 0x21f444488830592)) (q (w 0x11fc035830910c6 0x18c139809100be 0xe1a048c02d001a 0x143c176878703da) (w 0x734156883900aa 0x21ec498852508d6 0x1ac431887d1112 0x92c048805f08fe))) (q (q (w 0x28e04881cf005a 0x704051809102bd 0x1ac006857b0b8e 0x3642048c09100be) (w 0x17c0488757056a 0xb60068063005a 0x1b140da838506b1 0x1004397851d0ac6)) (q (w 0x222202fc8af13ea 0x218c196892500a2 0x17c457887900d6 0xc240068063005a) (w 0x1d12028c02d1522 0x21e404e811506de 0x20c6c588250272 0x23ec39a86e10ec6)))) (q (q (q (w 0x20e416481630dda 0x218c444888310ee 0x1ac031800d0af6 0x33a028c051005a) (w 0x17e43d81bd022e 0x4c45d98de30015 0x2bec3204083811a 0x29436987a10ada)) (q (w 0x32f4397808310f2 0x1d940a4813f046a 0x100c412861d068e 0x15ec2e38309124a) (w 0xb24035802d001a 0x58c370873510c6 0x20e03187fd1322 0x58c3708931094a))) (q (q (w 0x1ac43188890592 0x21e2028c051005a 0x13a4006408d89f2 0x146016805100c6) (w 0x20e443d88310d41 0xb443183cb1112 0x1ac028847f00c6 0x2644164805e805b)) (q (w 0x20c498405f8ffa 0x11fc2bd85c700be 0x1ac028802d10c6 0x2042016c00d00c6) (w 0x344146845d00aa 0x21f4444888310f6 0xcc205839080a3 0x2c1b6804f0906))))))) (q (q (q (q (q (q (w 0x2c9421b846d08ca 0x21e2019c57317a2 0x34443d8475048e 0x21f44448877144e) (w 0x20e4122832d10c6 0x34016806313c6 0x91419684390612 0x13e006802d1072)) (q (w 0x278c43e8b2502e9 0xb4184800d00c6 0x1ae498804e80bf 0xf7c3c78a271001) (w 0x1ac00f887910fa 0x34016804f00be 0x2444103401f8612 0x2c940ca891d07f6))) (q (q (w 0x7c09e82fd153e 0xc2400680630ae6 0x5bc1c8401f805a 0x10d2027c0090906) (w 0x7a41c7805f8c22 0x1e444f082e1091e 0x2c945e88033009e 0x7a019c57313c6)) (q (w 0x70c2b289311b06 0x79402f406b803e 0xfec1c885b508f6 0x278c17e8173085a) (w 0x7a4409405f8ae6 0x278424782e1071e 0xef2041c5730f22 0x15cc04180070012)))) (q (q (q (w 0x2402f83848013 0x7c012803300d6 0xc24006806313c6 0x2840ac4009805a) (w 0x15cc0048747102e 0x260068063005a 0x220437181410e89 0x240b188fb1072)) (q (w 0x21040d18844801b 0x133a00fc4950012 0xb65e68b2f1426 0xb601683f50a2d) (w 0x290441283e101c1 0x25444086e3007e 0x2c441887d1112 0x218c1648b8b005a))) (q (q (w 0x2401b89d9014e 0x21e2016c8b3092a 0xa006c02d001a 0x21f444086e30282) (w 0xe34e800910fe 0x30aa00fc863003e 0x22042f38049051e 0x222444188771072)) (q (w 0x1f3c3c7887f10fa 0x218c00f802d87be 0x20e40aa8009001a 0xaca006c9311b06) (w 0x243fe89910dc6 0x2a2a00fc8630592 0x117c28c80338206 0x1b8c520864107c2))))) (q (q (q (q (w 0x222444180951102 0xdc4ec87fd1322 0x7c43182c90012 0x21e44738a9c803f) (w 0x1431e89db0ca2 0x20e443d88810dc6 0x243fe899110fe 0xb2400f800d1262)) (q (w 0x13e4091403f90c6 0x195c1cb872a80bf 0x17c4438aa703e6 0x17ac2f4845f0936) (w 0x25843b986410ca2 0x21dc44086e3114a 0x1fbc184887f1106 0x243fe89910592))) (q (q (w 0xfc431801f001a 0x7c017800c803f 0x270430c8d6a801b 0x220c44086e3118a) (w 0x1c84431830910fe 0x27643fe87ef02c6 0x360068009006e 0x23cc43c81d90fb1)) (q (w 0x340008094803f 0x136402a80f88003 0x7f2017cb2119fa 0x30cc3a281570022) (w 0x21e404a801b022a 0x1e3c2bd802f0037 0x58c39a88fb07be 0x172407b887a805f)))) (q (q (q (w 0x231c1ca83e10b96 0x1f3c1e883c714ce 0x220c376876307be 0x1d440248094807f) (w 0x30ac24e833b007e 0xbc43b8a270672 0xf7c3e7878f10fa 0xbe44186ed0ec6)) (q (w 0x23ec2bd88af0035 0x209202ac1630e6a 0x23ec04a813917fa 0x21dc376876302c6) (w 0x6c441802f00aa 0x342bd85790002 0x58c39a88fb10c6 0x3092000c0091102))) (q (q (w 0x360c000401b93ea 0x649880011522 0xd7400cc0190d61 0x8fc4e4834d1112) (w 0x220441c82c900ca 0x58c37088631106 0xc92017c0090002 0x10640c3804b0132)) (q (w 0x21e46db80f90332 0x10a4479829505fe 0xbd41ef878f0af6 0x12e441887d110e) (w 0x5fc43c811b1049 0x3844025887700fa 0x1e3c0068579110e 0xbc0b1873507be)))))) (q (q (q (q (q (w 0x2444089c9138e 0x12e00088630592 0x1e6a02ac9331849 0x15443d83af0462) (w 0x4fc440857917a2 0x1e2c2f48cc280bf 0xfc24e83af030e 0x21dc51383391856)) (q (w 0x3443e804b00be 0xdc4ec83df0f1e 0x271c11f88830d3a 0x2444089c906ba) (w 0xfe00088630592 0x384443b817f092d 0x15e41848887003e 0xb2444081630e6a))) (q (q (w 0x249402a84f0803f 0x2b52025c13f17a2 0x6443d84f100f2 0xfc00f804b10ee) (w 0x8fc4e389c906ba 0x342bc88831102 0x2400086ed0ec6 0x6643182c9005e)) (q (w 0x7e68184910a35 0x220c408845d01d5 0xce41528306807f 0x38d443b83db00b2) (w 0x21f401f803910f2 0xbc1ef87cf0f1e 0xb0c0b186e101e6 0xf8416489c906ca)))) (q (q (q (w 0x6444485e70ba2 0xdc4ec823f1106 0x400488631102 0x117c28c887a8097) (w 0x4fc5aa86cb0a16 0x2494025405587c2 0x40b186e101e6 0x218c164802f0012)) (q (w 0x7841b440198032 0x3a0c10687430f6a 0x7c07181968097 0x221c025887b0a36) (w 0x20941ae813f0d3a 0x27240c180a50266 0x220c44082c9138e 0x1f3c006857b10c6))) (q (q (w 0x40b1873507be 0x11fc01281c30012 0x2c643ae400d8032 0x1a6c1f2812f0442) (w 0x11fc43b8a271a46 0xfc71a88830bce 0x1de41ef87cf0f1e 0x1540c783e10dda)) (q (w 0x8fc4e385e70ba2 0x220401788890592 0xf7c3fb88631106 0xdc4ec87fd1322) (w 0x640e180090002 0xbe47234001801a 0xc24006c92d07d6 0x127c33040198002))))) (q (q (q (q (w 0x221a00fc7d70f36 0x218c184887f04ca 0x4da017c8830112 0x4184811b04ae) (w 0x1bb43ca8495005e 0xfe443887d0012 0x12fc30b84990e4d 0x110c1f083930ba2)) (q (w 0x3e422980990882 0x137c319807d0f26 0x8fc17a803f10f2 0x4440887d110e) (w 0x1de424a869d10c6 0xf7c3f586ed0f2a 0x24044803713b2 0x1084206403f9106))) (q (q (w 0xfa025ca8f0d5a 0x1084220405582ba 0x26454786ad00bf 0x2dc4eb862280c7) (w 0x18e0318dd51022 0x1f3c03186510e7d 0x58c39083df0fd6 0x3322031c87d1102)) (q (w 0xf943c5406b854e 0x1e611f89d50ba2 0x1bf4487810f00ad 0x1e42f486190192) (w 0x23bc3e685a50942 0xdc4ec81630e42 0x18c43b8a8d065e 0x1a7444088390302)))) (q (q (q (w 0x15e23f887d09be 0x62c26081a110f5 0x18e37687850ef2 0xa7c6b586190d01) (w 0x193418585690ca2 0xf7c3f58a770c9e 0xaf411f803713b2 0xa7c03f821480f3)) (q (w 0x45c18688771356 0x1e422f84c100c6 0x15c05688250306 0x1c8423f887d09be) (w 0x8fc376877902c6 0x218c02a88871102 0xfc000802f000a 0x3e2017c8830012))) (q (q (w 0xd8c43b403f87fa 0xf7c3c7803f0096 0x24000887d0cce 0x24c46c18883005e) (w 0x35ac2f287b8807f 0xfc440803713b2 0x2401780190ad2 0x10fa017c8630002)) (q (w 0x291c05485d107c2 0x2224443859b0bce 0x58c39087cf10fe 0xdc4ec87fd0fde) (w 0xf7c440823f1106 0x2244318009005e 0x22241e28886807f 0x220c440803f0af6)))))))) (q (q (q (q (q (q (q (w 0xdc3e787f713b2 0x218c000808907be 0x1da01fc009005e 0xbdc028404b8e4a) (w 0x12c43c81150e8a 0x218c184819f005a 0x222444088830002 0x23ec43f857510fa)) (q (w 0x254004802f02c6 0x218c0818050805b 0xd140344051805e 0x10426e83ad0116) (w 0x30cc096813f02a6 0x87443c81150e8a 0x220c431800100a2 0xb443e88891102))) (q (q (w 0x1cd447d83df0f1e 0xb6004802f02c6 0x12429783d10ea1 0x1af46158b2900b2) (w 0x220c431802d10ee 0x1e3c43e88891102 0x2401783df0f9e 0xb604a848d012a)) (q (w 0x1c0c6ee87e3003d 0x343415282a303c6 0x1f3c37087170256 0x21fc1ef81631b82) (w 0x21f401f867f0002 0x220c01788890bce 0x2204431802d047e 0x342443d40498012)))) (q (q (q (w 0xf843f1801f0a4a 0x34342e8874d104a 0x276441c856f07d2 0x1946e087f70dc2) (w 0x179c1ef8163006e 0x4024857b047e 0x220c01f867f10c6 0xbc44480091102)) (q (w 0x1d7200fc02d10fa 0xa9415189a10742 0x1c7438b8979008a 0x58c39a847f03ee) (w 0x30e2024c6ed0ef2 0x37743eb8abf0936 0x138429f875d0e76 0x1744024856f0f42))) (q (q (w 0x1b843bc89d91a1a 0xdc6e0878f0f9e 0x11fc1ef81630dda 0x179c016823f003e) (w 0x220c440888910fa 0x2401788630002 0x21ea00fc03f0cfe 0x28e443c86ad01fe)) (q (w 0x136427c872f0206 0x199c498803d1072 0x7c00088630112 0xa6014844a805b) (w 0xbe61180d309c6 0x21e422f85c50981 0x21ec09f87250a36 0x20e408186151066))))) (q (q (q (q (w 0x7c43180010612 0x242ba86ed0ef2 0x15f42b0403f9262 0x4fc049851d10ee) (w 0x40c30a883310f6 0x2224440888310c6 0xdc4ec801f0002 0xfc2bd80950012)) (q (w 0x2a02016c089005a 0xb201fc6f308be 0x6e402f40498536 0x19442b286ad151e) (w 0x7c00480490576 0x21dc035820e80a3 0x2204443806d00a2 0x12401688631106))) (q (q (w 0x1fac390801f0012 0xf12028c3df02c6 0x221c4448c23046e 0x27643fb87cf0002) (w 0xf7c4408883006e 0x218c184800900a2 0x35ac4404051805a 0x199c2b486ad0bca)) (q (w 0x276400088630032 0x240168051006e 0x1cc0a681ba8003 0x243c31083cd08ae) (w 0x255435482c70a6e 0x20946ea80eb1022 0x249471a840301e6 0x1fdc3e78049003e)))) (q (q (q (w 0x58c370872107be 0x218c11f85d107c2 0x220400088890bce 0xb401b89d91106) (w 0x36344b340198012 0x2204444801910ee 0xf7c3e78049003e 0x60008009005a)) (q (w 0x60008a91003d 0x7dc4778d4510fd 0x308c67d84ef03da 0x221c43183090af2) (w 0x2404481630e6a 0xa2c0ad88768033 0x146a00fc87b1102 0x24ec016c00b0916))) (q (q (w 0x296a024cce51166 0x14fa010c62f0042 0x13bc23f8109073a 0x10400886d480a3) (w 0x243c1418751058e 0xf3425089c912aa 0x1e6c1ae82a10832 0x1443bb80c11b6e)) (q (w 0x308c277873f11de 0x221c184887d0032 0x1bb43bc8863047e 0x58c39083df0fd6) (w 0x2400088810112 0x249401588248023 0x660b1873519f6 0x168443c83e7003d)))))) (q (q (q (q (q (w 0x58c39a888710fe 0x441848c230032 0x220400288390112 0x7e00088630012) (w 0x15846c684130e71 0x138c202402b8002 0x7c015887903b2 0x1de40088c230032)) (q (w 0x221c41c80890dda 0x2418488631102 0x2640104011800a 0x8601c81d5003f) (w 0x27246b582bd0769 0x1ac4356835d0bca 0xe65c885ac8057 0x3443180030129))) (q (q (w 0x4400483090aea 0x33ec1938e028007 0x164c0f581ed0ce6 0x16bc037857908aa) (w 0x184c0e481428083 0x1cd400480030082 0x44000886302c6 0x8fc0fb82c48007)) (q (w 0x1fbc440887f0dc6 0x1063fe803713b2 0xc431869d0012 0x241848575001a) (w 0xac44040518022 0x15e4333803713b2 0x218c0018051089a 0x4400080090612)))) (q (q (q (w 0x42409a875c8007 0x2f3443c84ff10d6 0x13641938d630c0e 0x7ac3398ab51c06) (w 0x164423381ed0726 0xc242bc8593089a 0x442d7806f0012 0x24c437f402b8002)) (q (w 0x218c0b187351b62 0x218c34e80090082 0x19d4133834680a3 0x25fc3f187030476) (w 0x21fc37182f3083a 0x58c3708881018e 0x1443fe89910fde 0x1a7400488630592))) (q (q (w 0x15d400680110cfe 0x3600880090612 0x16bc550872f02c1 0x41848003001a) (w 0x159401540038022 0x49c00680030386 0x44001800d0b5e 0x54c23940038002)) (q (w 0x40c30a87531066 0xb8c4bf83f103c6 0x196432d82850c82 0x21fc37188891072) (w 0x1cd447d8881018e 0xdc4ec87ef02c6 0x24c43fe89910592 0x240018863001b))))) (q (q (q (q (w 0x272434f8d6a8023 0x220406386e30082 0xae164803713b2 0x24008804190c6) (w 0x24431802b02ba 0x218c548800c8023 0x3600480030022 0x3600680090081)) (q (w 0x11041c98be31891 0xe0c62740118886 0x1d1443d813f0f4a 0x12c43c809f0976) (w 0x21f44448839000a 0x342ba80010612 0x24001816311f6 0x249c08c402b90c6))) (q (q (w 0x3a2020c00510c6 0x21dc05785070206 0xc2443f88390082 0xac00680090aea) (w 0xc7a020c9310057 0x21dc4bb858f010a 0xec443c89790022 0x1fdc2ba83090e4a)) (q (w 0x1ff43f7873507be 0x1c844e0803713b2 0x58c3708d0d03ee 0x8fc38e80711112) (w 0xc43f88631102 0x3400080410012 0x209401088108097 0xa2c4c680b910ee)))) (q (q (q (w 0x21f4025887b1532 0x222401586e10002 0x220443f89c10542 0x58c390804110c6) (w 0x2552010c0090006 0x2494025840309e2 0x2400188810042 0x86015804110c6)) (q (w 0x82015c7fb189d 0xec44d0404182ba 0x25dc2c780850442 0x20446c1801f10ee) (w 0x1c741508979016a 0x8fc4e081f71a1a 0x218c43f88890082 0xf7c3fb800d0002))) (q (q (w 0x58c37087350e42 0xdc4ec87fd0fde 0x11fc01281c30006 0x3601080091102) (w 0x360068a910041 0x16a200fcaad0055 0xa546db8681079a 0x1b5c3db834b10ee)) (q (w 0xb243298e110fda 0x342bd80010c26 0xf7c3fb87eb0f1e 0x1b8411f8d0d0e6a) (w 0xc444886302c6 0xa540248e548043 0x237a012c00d0006 0x1b5c6f586e503de))))))) (q (q (q (q (q (q (w 0x141c0df83b110f2 0xdc4ec87350fee 0x58c370823f1a1a 0xae1ef878f0696) (w 0x20145a480dd18bd 0x395429284e509be 0x164536802b10f6 0x34010802510ee)) (q (w 0x1bb43c283df0f1e 0x86001888910c6 0x218c1848c230031 0x13c200cc0051072) (w 0x249420189550092 0x96001800d10c6 0x159428181b51309 0x7c2015c6bf0ac2))) (q (q (w 0x21dc015887b124a 0x21f45d48019004a 0x218c41c88870042 0x44408005001a) (w 0x1604480090006 0x34184802f110d 0x1bb43bc81630e6a 0x34a002c00508fe)) (q (w 0x58c39a832f0052 0x21da00cc6ed0ef2 0x20442278c490882 0x13640668c7511ca) (w 0x33ec1938e6f1486 0xc242bc8d0b03da 0x860b187350b5e 0x395420b83e30a01)))) (q (q (q (w 0x7ac26c8ba90cd6 0x290c5578ebb055e 0x9643e81630dc2 0x24c40ff80cd114d) (w 0x21f401084771486 0xc006800510c6 0x39ba014c0090002 0xcc4096832709b2)) (q (w 0x24c441c809f022a 0x84012802910f2 0x1cd447d800d000a 0xc000886302c6) (w 0xe0ae887d0012 0xc9c73781d90119 0x342c0f68cfb062a 0x8618485790592))) (q (q (w 0x76470189ed0985 0x7ac26c88790cd6 0x18bc75d82af153e 0xc24001802104e6) (w 0x1cd400680050b5e 0x218c376877902c6 0x2b6a001c0090002 0x11342b48d6b0bca)) (q (w 0x220401b89d90006 0x24000830910c6 0xe9a000c005001a 0x218c444887b1062) (w 0x1600088508007 0x12004c00310f9 0x414047400d8786 0xe0424a40219072))))) (q (q (q (q (w 0xe040024025800a 0xae1c2800c8053 0x2964172810d10f1 0x20cc12c8009001e) (w 0x20e4418887d10f6 0x10f42e380250852 0x3e431800d0aee 0xcdc2df802110f1)) (q (w 0x2094623837303d6 0x21ec48681c700e2 0x3c376804d0dbe 0x94015833510c6) (w 0x20e2010c87d1072 0x3c026802f8012 0xfdc497400f8042 0x77443d40218876))) (q (q (w 0xac431883910fa 0xac05f86c50083 0x1b12024c00f004a 0x12e012802b017e) (w 0x277c0278a831199 0x1242b98aab17a2 0xac05f800d001e 0x2964033400f804a)) (q (w 0x1262bb8025001e 0x1d43ff8637020d 0x96401b87f70dc2 0x222443d83df02c6) (w 0x124431800d1072 0x3c0068577087a 0x94211800e8093 0x124026404f8092)))) (q (q (q (w 0x61403a8106809b 0x21ec431800d04b2 0x12400788391112 0x21ea024c04d009e) (w 0x1b14026c83905aa 0x124012802b017e 0x3c024804b027a 0x3c5488d83001f)) (q (w 0x12661e81aa801f 0x30c36f83e10282 0x220414e86e30dda 0x12e006800f1072) (w 0x2fc4598a370015 0xb42027c575004a 0x443188811062 0xac0278051801a))) (q (q (w 0x13e41c804b001e 0x14641c9845f192d 0x20941f0816b0a56 0x22242f383e90ba2) (w 0x22cc43c801b012e 0x15e40208bd1023a 0x220c431804f0056 0x276443e829d1102)) (q (w 0x1bb43bc8037129e 0x3400781630e42 0x22cc0164041804a 0x1041688051027e) (w 0x9401580bf0002 0x34007888110c6 0x106656803c805b 0x2c16e848b0de5)))))) (q (q (q (q (q (w 0x2192027c0bf1166 0x1563338c770f7a 0x132016c02d1071 0x12c457801d0036) (w 0x6e016800f004a 0x2bac20183ef1049 0x218c14e88c91022 0x7600681630e42)) (q (w 0xb400788830036 0x8c5008a9c8037 0x19b42ba87c118ae 0x228c2c6404b8cce) (w 0x154011804101de 0x12e027804b115e 0x6c025801d1105 0x94015800f005a))) (q (q (w 0x2a446c1800f9072 0x3f4004400f801e 0x94007800d087a 0x44c00540098aee) (w 0x34440829d0532 0x2401580bf1166 0xf84024401b804a 0x220414e82991062)) (q (w 0x7600686ed0dbe 0x1452004c01b0012 0x2aac018401b8a8a 0x16bc5ec801b0af2) (w 0x38ec14f402d88ee 0x342c0f6800d053a 0xdfc01285af0af2 0xac0078009005a)))) (q (q (q (w 0x3abc0c94031804a 0x12643c886b1b8a 0xc4024827110f5 0x2423b802b005a) (w 0x1452004c025001e 0xc6012800f024a 0xc42ba86ab14c1 0xac030804f190a)) (q (w 0x2f2018c00f004a 0xac01289c30802 0x209c0054049801e 0x2fc5e681d3117e) (w 0xba025c0250056 0x3c09280490062 0x47c00f402f8012 0xc401780510aea))) (q (q (w 0x94015800f0012 0xbe264831a803f 0x193433481c5189d 0x2c0db82dd0916) (w 0xac02880bf1166 0x94007801f005e 0x1102004c009001a 0x2441c401f9892)) (q (w 0xc606282b88013 0x31242bc8ead0882 0x9cc2748a43005a 0x1262b289270b5e) (w 0x2454f854500cd 0x72026c025001e 0xac00780090092 0x76006804d004a))))) (q (q (q (q (w 0x3ab422080310ac9 0x290c0168c490af2 0x742d7827309d2 0x24012800d0056) (w 0xad4203401d801e 0x17fc68a862d0782 0x12c54d88c303d6 0xac05f81250e5e)) (q (w 0xb60078025001a 0x94016892700a1 0x5b2016c01d0012 0x80c63b80ab0252) (w 0x15940628a6b066e 0x1cbc210844103d6 0x56456d8a430e6e 0x74016847704e6))) (q (q (w 0x94006802b017e 0x2641c800f0012 0xa40048a911b06 0xe4c26a88788013) (w 0xffc13480fb09b2 0x21dc41c84390d7a 0x21f451380091a4a 0xa4004800d1106)) (q (w 0xf5c1bb8876801f 0x3c5758009001a 0x34942768824801f 0x3c00488631072) (w 0xe0400686ed0dbe 0x1c344404005800a 0x218c41c8d2510f6 0x12007c0090002)))) (q (q (q (w 0x140e185651b06 0x1b8c31d40058052 0x170444484a10426 0x24842bb853b0892) (w 0x26143c488e50f36 0x380465089a9062e 0x4fc0ab81451062 0xdc20a87950202)) (q (w 0x1bb421c85670412 0x21f443b8863000a 0x7600680091a4a 0x21fc00e814710f1) (w 0x3443b887d1a4a 0x2a7c24a401d8012 0x242a5401d803a 0x34012c6ed0dbe))) (q (q (w 0x21e200ec01d10f2 0x7441c4025804a 0xffc25e8878803b 0x113c21c81a511ca) (w 0x52c408800910ee 0x74006887d000a 0xc8443c402b892a 0x1b7c3ca88810336)) (q (w 0x1054001813f02ae 0x142b386ed002a 0x24000885110ee 0x21f4692802b1112) (w 0x125400e800d10c6 0x54400740038012 0x3e2bd80050012 0x214400781d70415))))))))) (q (q (q (q (q (q (q (w 0x240008003001a 0x2a7c00e8495000a 0x20e40068025092a 0x36bc43d4001806a) (w 0x601480008007 0x35444434005867a 0xdac00040099106 0x3e1268000801b)) (q (w 0x200ac77b0001 0xd6c000401d86aa 0xa60028248804b 0x2015c3790001) (w 0xdf4000402d9592 0x12e1a780008093 0x2026c3510001 0x2f6c000404f85be))) (q (q (w 0x1564b6800080a3 0x202bc9ad0001 0x3a040004059940e 0x18e68e800080bf) (w 0x2032c005059d 0x140b8400182ce 0x16002809a80cf 0x35c06c89b10c81)) (q (w 0x7429140698216 0x21846d3863a803b 0x1ec4565406b9362 0x110a036ce0d063a) (w 0x1ce2b5801f01ca 0x24b203bcc231b95 0x11ac39e401d803a 0x21e41498885129a)))) (q (q (q (w 0x21ea03cc6ed0ef2 0x3a1a03ec8511012 0x218445c88bd1b32 0x1f841a4871c80ff) (w 0x20e016887f10a2 0xe4c22285d70ced 0x7dc38e897b00e2 0x21fc44388510fc2)) (q (w 0x13440188eb046a 0x1832042c883005a 0x214026867704da 0xc7407389a0810b) (w 0x236c47483c70656 0x7ec03d897b0546 0x1c740fb88ff0ca6 0x221c428888910f6))) (q (q (w 0x24d41ef87eb10fe 0x10a4441880311d6 0xa044c8390fc2 0x1de441c8887022a) (w 0x224428847f0dda 0x3c0f582170106 0x21fa007c235005a 0x2204441807f0ebe)) (q (w 0xb4007880311d6 0x6aa007c085046a 0x241c2c3406780ce 0x1c742cd81f700e2) (w 0x23ac43f888710a2 0x1fe3f088831006 0x22033c0670f19 0x19c13e85dd0bca))))) (q (q (q (q (w 0x20e42e3887f10a2 0xf7c3e786ed0dbe 0xb42bb807f0013 0x14c440400f801e) (w 0x23ac43f888710a2 0xb400788831006 0x21fc2d08886801f 0x11fc01687fd0db6)) (q (w 0x21f2007c00f10a2 0x20244128aeb0faa 0x311c172887b10f2 0x19c0388d251afe) (w 0x1bb436f800f0b8e 0xb4428887f1072 0x1f0c0818356801f 0x220446287db0b3e))) (q (q (w 0x27fc0fb8811001e 0x1a7441c887f10a2 0x220c016880311d6 0xb04194830e801f) (w 0xa7c15282a303c6 0x14e0fb87fd0db6 0x14c11a8ddf0051 0xf841fc8e270e2a)) (q (w 0x2c94623887b1622 0x19c0388d2500f6 0x1b7c2e3857710fe 0x20e442880538dda) (w 0xb043b683a8810b 0xc744d186d50a52 0xd5c0348111022a 0x23b42ce859f0482)))) (q (q (q (w 0x231437181f70ebe 0x23ac43f88891102 0x276442880899006 0x21441c80371352) (w 0xd4016800f1106 0x17ec0268676801f 0x2160078577137e 0x268c1608657018d)) (q (w 0x1f0c1ab80690222 0x23140fb85a311da 0x21fc44388511102 0x264440188eb1072) (w 0x40c3c6408b8ffa 0x1a74042808a811b 0x8d40414085805a 0x20e07e89bf0646))) (q (q (w 0x90469b8e0d0f61 0x7ac3e1821706ae 0x1b8c0fb806f134a 0x20e443f88511102) (w 0x200c475869d0c26 0xb4042867f0106 0x19a041c00f0aee 0x161a033c6ed0dbe)) (q (w 0x3ec02e83931492 0x1c40fb880311d6 0x17415b881080bb 0x19c03a8c230626) (w 0x1ff436d81f70b8e 0x1dc43c405d805a 0x18c0f58d2500ba 0x1ff436d8577001e)))))) (q (q (q (q (q (w 0xb42e3806703ee 0x176428883910fe 0x1de160832b061d 0x15ac36981f303c5) (w 0x1a408882410472 0x23ac3c6871d00ce 0x7dc03b89911006 0x392a042c7fd0db6)) (q (w 0x44411082410daa 0x1e344a3871d00d2 0x7dc2c287fd1322 0x1f6a034c80311d6) (w 0x1c4692808f920e 0x21fc44381f7010a 0x1144d04085805a 0x19d406180f10bde))) (q (q (w 0x38ec4a340458e3a 0xb2c02289a30026 0x269431e80770b32 0x25f40fb8e8703e6) (w 0x269c42488451096 0x200c47580851086 0xb43fe89910db6 0x1a9420f85c08027)) (q (w 0x37c03282eb0cf2 0x7e400b88ec80cb 0x1e340d580f500ca 0x18f43fb86ed0dbe) (w 0x23ac12787fd1322 0x5e1ef87eb1006 0x5c03882cd10a5 0x26c442f8da710ba)))) (q (q (q (w 0x216c41a806b10c2 0x1743fe89910026 0x5e041800f005a 0x45443c8bcd02ed) (w 0x7dc1878315064e 0x17601687fd0db6 0xf241d182231b95 0x7dc4d285851a6e)) (q (w 0x19ec1c98be480cb 0x21e45e684d309aa 0xb40fb80fb022a 0x166416d887880d7) (w 0x200c4758587031a 0xe4c6f78d2480ef 0x1d54032863900ee 0x184c71386d50f6a))) (q (q (w 0x21c03d80810cfe 0x17416585c700ce 0x23ac0358313064e 0x7dc3fe86db1006) (w 0x34d440c406b805a 0x7ac046808580ea 0x18c041802d00d6 0x15dc0078017102e)) (q (w 0x15ac03440639072 0x23ac008406980ce 0x1c40fb80119006 0x268c022406b805a) (w 0xc5406d82e912fe 0xf2403688330626 0x22542b58e8711da 0x21c03d806b1122))))) (q (q (q (q (w 0x184c0fb80690102 0x1b6c40188eb0cfe 0xf72022c02d0ffa 0x9e400080cb000e) (w 0x7c31682771a8e 0x223c40c81eb056a 0x1c40438075010a 0x60168045011a)) (q (w 0x1c7411082390071 0x444214007928e 0x1794318401180e2 0x20ec5a884310b9a) (w 0x309c003801107ae 0x3a1c4d285990792 0x2114425897d03ee 0x273c4c880011086))) (q (q (w 0x18c40187fd11d6 0x19fc0418613005a 0x6428800f002e 0x1c7410f825d0555) (w 0x1b6c38d4007928e 0x7dc23f81150ffa 0xa2008c851005a 0x87c12e80470e12)) (q (w 0x4544a3871d035e 0x27ca00bc5c708fe 0x19431c80770726 0x389c36a87b50eaa) (w 0x1c4040808700f6 0x4433f8817002e 0xc5419382cb0582 0x1b7c47586db0626)))) (q (q (q (w 0x7dc37688030ffa 0x214408a8613005a 0x3c2bb800108fe 0x2cc003401190fe) (w 0x21da003c61301aa 0x1c0388087011e 0x7dc18983150582 0x1b6c23f8851022a)) (q (w 0x4443f802d0ffa 0x641c8001001e 0x1e016827d00fd 0x1c14f82350011) (w 0x171c03381f70aee 0x4028887f005a 0xa7c1528882800f 0x14c441400983de))) (q (q (w 0x214441c802d000e 0x34723808a800f 0x273c044400f8d3a 0x220c40187fd1322) (w 0x1c4288839001e 0xa7a003c001005a 0x349c014401183ee 0x18d44444017808e)) (q (w 0xd743aa87b700ca 0xaf416580250daa 0x177466085e500ba 0x1fdc2bb8011046a) (w 0x1b6c40188eb07be 0x1ec04380810ffa 0x19fc01685c700ce 0x18bc5d58dee8053))))))) (q (q (q (q (q (q (w 0xa8401cc02d1a4a 0x7dc00386130052 0x21fc033880311d6 0x385a014c02d0b8e) (w 0x21ec12f804307f2 0x34943298d7f0d4a 0x24d41ef87f7110e 0x1c43fe86db1006)) (q (w 0x2224033807b0102 0xf8401680110b8e 0x8d42ee85e30bca 0xe2021c02d0022) (w 0xa8440188eb03ee 0xb9c00380290086 0x21fc03385770002 0x19f2014c02d0b8e))) (q (q (w 0xa441c40398216 0x8d415080108053 0x21fc01489bf1c56 0x21440038577005a) (w 0x349403988808023 0x23ac309806900e2 0x4c33f88391006 0xb443f8011000e)) (q (w 0xb40088001001e 0xcc41c818910a2 0x21da000c8511072 0x1c43a2887919fa) (w 0x1e0b188fb010e 0xd5c012821700bd 0x1cd418a82bd046a 0x3a94141400f82c6)))) (q (q (q (w 0x389c174800f0012 0x1cd401c83150626 0x1ea2004c1630e42 0x1ec4d082c10652) (w 0xb40f781a70102 0x127c1e38302801f 0x2f1c3d484c10362 0x17a400780db01ba)) (q (w 0x2414083990bd6 0x4fc01686ed0ef2 0x33f443c8883034e 0xb4000800700e2) (w 0x3e04388768013 0xb400780091101 0x341d583668013 0x204473a81eb0886))) (q (q (w 0xb4037807500e2 0x40168009001e 0x33f468284328013 0x232007c02d001b) (w 0x2642888390012 0xb2008c9b90d89 0x21dc009c83910e2 0xa62518878804b)) (q (w 0x21ec23589070319 0x4543c680710022 0x4004802110f2 0x2c4010c0251072) (w 0x94000800906f6 0x1bb43bc80028067 0x45425180710022 0x940008009110e))))) (q (q (q (q (w 0x20e401988790042 0x21c443b400390a2 0x97400b4009805a 0x190418682870512) (w 0x3c526856908be 0x45408881ab10f2 0x1c844c880fb0216 0x58c3fe878d0dbe)) (q (w 0x462e3802d0dda 0x442bc800f0051 0x467e8024801f 0x2bac43e401180e2) (w 0x21ec03e8233104a 0x1bb436f80751022 0x4443c8429005a 0xb400381a71afe))) (q (q (w 0x9400780710af6 0x88c31040118002 0xa0413e83570626 0x22041f085e70ba2) (w 0x58c39a80710882 0xdc4ec83df0f9e 0x1c0d38883005a 0x2224016800f0022)) (q (w 0x1e0008003004a 0x22141e380e71659 0x3e43c813b00f2 0x11ac50b81db1049) (w 0x15941f0887b1022 0xf6443e40178882 0x3443c8115110e 0x15e4226802d0af2)))) (q (q (q (w 0x2cc42a64021805a 0xe4c2b084d90952 0x2ea44fa84430722 0x4543c680710042) (w 0xb42bc800d10f2 0x454214800e8043 0x5c040807b10f2 0x1e3403880750042)) (q (w 0xc003844d0af6 0x15e40068879022a 0xb400080250022 0x601588511072) (w 0x1240008d831522 0x40c00281628003 0x21dc00988508007 0x2442840079b06))) (q (q (w 0xac41c80071522 0x2eec20440078092 0x108a004c0010cce 0x4090400d8002) (w 0x221c2778252801f 0x143f8800f1846 0x214443f887d0206 0x401584711072)) (q (w 0x35a2007c007005a 0x122427384c7189a 0xb401584710046 0x148a008c00111ea) (w 0x5e37980138096 0x220a008c0010022 0x2a5c343400f801e 0x166c31580230fe2)))))) (q (q (q (q (q (w 0x221c081805b000a 0x20e4013885110fe 0x4015802d08e2 0x220c0088c23001e) (w 0x3b2002c0070056 0x138443d803b08c2 0x2144441887d0396 0xac41e88791072)) (q (w 0x10ba007c001000e 0x398c1d58b95040a 0x15cc4a8882f0a92 0x46000802b005a) (w 0x540f583b7101d 0x4402b8c2f0a92 0x3a008c0010ae6 0x7dc1f9400f800a))) (q (q (w 0x2144441887f110e 0x21e4007800d002b 0x44015802d000a 0x1347034005800e) (w 0x42fd87ad1296 0x8640118d00801b 0x342fd84811232 0x1f5443d400d8022)) (q (w 0x158443c883910fa 0x2c94006801b0a8e 0x86a002c007000a 0xac41c88510206) (w 0x21fa006c0070766 0xb441c88510006 0x34001c0010056 0x1364009803e801f)))) (q (q (q (w 0x3c41e8879007a 0x2142008c0010056 0x226c0158839025a 0xac0078011107a) (w 0x16458b4013800e 0x343c53a84690886 0x1584281838b0756 0xb400880130cda)) (q (w 0x3c00280070002 0x744998a8e8023 0x24b43e0804f0082 0x4400285750cce) (w 0x540078001000e 0x3c43c802d0022 0x31540f540058056 0x380c43c81b300aa))) (q (q (w 0x400388a30cce 0x12a400b401189b2 0x20e40088c850a02 0x3c41e80610012) (w 0x1c00280010056 0x110c11780308013 0x1932008c3ab130e 0x32dc25486b10096)) (q (w 0x158403780110a06 0xb400480130aca 0x14003800f0002 0x6b2002c0350006) (w 0x21ec44481030452 0x136441c885110fa 0x33f459082d700e2 0x1c01588af0876))))) (q (q (q (w 0xedc10d4009800a 0x22cc02c88390016 0x1c0158009107a 0x2b5443e400b8002) (w 0x1f40e58075104a 0x20e4441887b0f1a 0x58c47d802b005a 0x2443c883d0016)) (q (w 0x1c400f40098056 0x16bc41e88390f1a 0xb4004802f08ee 0x1400080070056) (w 0x138c00c40018006 0x4443800d10f2 0xd4001802b10a2 0x92))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h76 h95 h96 h97 h104 h110
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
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
  have u12 := (R (R (R Z3925 u32 32) u76 76) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2537134 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3882,(R u1 Z9 1),(R u1 Z9 1)⟩,Z950,Z1892,Z2787⟩,⟨⟨Z317,(R (R Z4074 u32 32) u96 96),Z317,Z317⟩,Z1141,Z2097,(R Z3092 u59 59)⟩,⟨(R u12 Z517 12),(R u82 Z1329 82),(R Z2271 u76 76),Z3488⟩,⟨Z671,(R u127 (R u95 Z1598 95) 127),Z2604,Z3737⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3944,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z983 18),(R u98 Z1937 98),(R Z2881 u55 55)⟩,⟨⟨Z342,Z4128,Z342,Z342⟩,Z1182,(R u34 Z2134 34),Z3196⟩,⟨Z556,(R u95 Z1379 95),Z2330,Z3543⟩,⟨Z725,Z1766,Z2655,Z3773⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3972,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1039,(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z382,Z4167,Z382,Z382⟩,Z1239,(R Z2193 u59 59),(R u63 Z3267 63)⟩,⟨Z619,Z1453,(R u63 Z2390 63),Z3598⟩,⟨(R Z772 u111 111),(R Z1796 u97 97),(R Z2696 u114 114),Z3808⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4049,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1083 18),Z2065,(R Z2989 u50 50)⟩,⟨(R u65 Z437 65),(R Z1282 u81 81),(R u12 Z2230 12),Z3339⟩,⟨Z639,Z1507,(R (R (R (R Z2482 u104 104) u110 110) u111 111) u128 128),Z3684⟩,⟨(R u18 Z890 18),Z1852,(R (R Z2750 u119 119) u125 125),Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,Z962,(R Z1900 u97 97),Z2794⟩,⟨⟨Z322,(R (R Z4078 u32 32) u96 96),Z322,Z322⟩,(R (R Z1155 u31 31) u55 55),Z2106,Z3111⟩,⟨(R u12 Z522 12),Z1341,Z2283,Z3495⟩,⟨Z694,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2620 u55 55) u59 59),Z3742⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3951,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1000 82),Z1958,(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z346,Z4135,Z346,Z346⟩,(R Z1203 u32 32),(R u98 Z2145 98),(R Z3201 u61 61)⟩,⟨(R Z560 u76 76),(R u12 Z1397 12),Z2335,Z3560⟩,⟨(R Z747 u31 31),Z1777,(R Z2670 u50 50),Z3787⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3979,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1048 u17 17),Z2016,(R (R Z2959 u123 123) u125 125)⟩,⟨(R Z401 u104 104),Z1248,Z2200,Z3317⟩,⟨Z624,(R (R Z1470 u31 31) u61 61),(R u63 Z2398 63),Z3632⟩,⟨(R u12 Z782 12),(R u34 Z1802 34),Z2706,Z3816⟩⟩,⟨⟨⟨Z288,Z4055,Z288,Z288⟩,(R u82 Z1103 82),Z2074,Z2994⟩,⟨(R u65 Z447 65),(R u18 Z1290 18),(R u12 Z2239 12),Z3384⟩,⟨Z648,(R Z1526 u32 32),Z2488,Z3703⟩,⟨(R u82 Z910 82),Z1867,Z2756,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z3903 u32 32) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z966 u81 81),Z1905,(R Z2805 u114 114)⟩,⟨⟨Z330,Z4109,Z330,Z330⟩,(R u95 Z1160 95),(R Z2114 u97 97),(R (R Z3118 u123 123) u128 128)⟩,⟨Z529,(R (R Z1364 u31 31) u59 59),(R Z2300 u61 61),Z3506⟩,⟨Z703,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2641 u119 119) u123 123),Z3759⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3958,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u82 Z1011 82),Z1971,(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z351,Z4140,Z351,Z351⟩,Z1215,(R u98 Z2158 98),(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨(R u12 Z571 12),(R u12 Z1410 12),Z2342,Z3577⟩,⟨Z751,Z1781,Z2679,Z3793⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4035 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1065,Z2021,Z2965⟩,⟨(R u1 Z408 1),(R Z1259 u17 17),(R Z2218 u111 111),Z3323⟩,⟨Z628,(R u95 Z1475 95),Z2435,Z3641⟩,⟨(R u12 Z790 12),(R u34 Z1813 34),(R (R Z2724 u55 55) u61 61),Z3829⟩⟩,⟨⟨⟨Z300,Z4061,Z300,Z300⟩,(R u82 Z1114 82),Z2083,Z3003⟩,⟨Z455,(R u18 Z1299 18),(R u12 Z2243 12),Z3445⟩,⟨Z657,Z1545,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3716⟩,⟨Z924,(R Z1875 u33 33),Z2767,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3912,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z971 18),(R u34 Z1916 34),Z2872⟩,⟨⟨Z335,Z4115,Z335,Z335⟩,Z1167,(R u34 Z2122 34),(R (R Z3122 u123 123) u128 128)⟩,⟨Z550,Z1370,(R (R Z2324 u110 110) u111 111),Z3538⟩,⟨(R Z721 u110 110),Z1754,Z2647,Z3764⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R (R Z3966 u32 32) u96 96),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1027,(R Z1984 u55 55),Z2932⟩,⟨⟨Z363,Z4157,Z363,Z363⟩,(R Z1229 u96 96),Z2172,(R u63 Z3235 63)⟩,⟨(R u12 Z587 12),(R (R Z1441 u76 76) u96 96),Z2351,Z3591⟩,⟨(R u95 Z758 95),Z1792,Z2690,Z3801⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4041,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1074 u81 81),Z2028,Z2971⟩,⟨(R u1 Z421 1),Z1271,Z2223,Z3331⟩,⟨Z633,(R u95 Z1485 95),Z2456,Z3670⟩,⟨Z812,(R u98 Z1839 98),Z2745,Z3839⟩⟩,⟨⟨⟨Z310,(R (R Z4068 u32 32) u96 96),Z310,Z310⟩,(R u82 Z1121 82),Z2091,(R Z3015 u114 114)⟩,⟨(R (R Z509 u66 66) u76 76),(R u82 Z1319 82),Z2255,Z3463⟩,⟨Z665,(R u127 (R u95 Z1592 95) 127),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3722⟩,⟨Z936,Z1882,(R Z2779 u50 50),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3883,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z952,Z1893,Z2788⟩,⟨⟨Z318,(R (R Z4075 u32 32) u96 96),Z318,Z318⟩,(R (R Z1151 u31 31) u55 55),Z2100,(R Z3093 u59 59)⟩,⟨(R u12 Z518 12),(R u82 Z1331 82),(R Z2273 u76 76),Z3489⟩,⟨Z674,(R u127 (R u95 Z1599 95) 127),(R (R Z2615 u55 55) u59 59),Z3738⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3945,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z985 18),(R u98 Z1938 98),(R Z2883 u55 55)⟩,⟨⟨Z343,Z4129,Z343,Z343⟩,Z1186,(R u34 Z2135 34),(R Z3198 u61 61)⟩,⟨Z557,(R u95 Z1384 95),Z2331,Z3547⟩,⟨Z726,(R Z1768 u33 33),Z2656,Z3774⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3975,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1043,(R (R (R Z2009 u104 104) u111 111) u119 119),Z2946⟩,⟨Z384,Z1242,(R Z2195 u59 59),(R u63 Z3269 63)⟩,⟨Z620,Z1455,(R u63 Z2392 63),Z3603⟩,⟨Z777,Z1799,(R Z2697 u114 114),Z3809⟩⟩,⟨⟨⟨Z275,(R (R Z4050 u32 32) u96 96),Z275,Z275⟩,(R u18 Z1087 18),Z2067,(R Z2990 u50 50)⟩,⟨(R u65 Z441 65),(R Z1283 u81 81),(R u12 Z2233 12),Z3341⟩,⟨Z643,Z1508,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3686⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1854,(R (R Z2752 u119 119) u125 125),Z3847⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3896,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z963,(R Z1901 u97 97),Z2795⟩,⟨⟨Z323,Z4103,Z323,Z323⟩,Z1156,Z2109,Z3112⟩,⟨Z524,Z1343,Z2285,Z3496⟩,⟨Z695,(R u98 Z1735 98),Z2623,Z3745⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3952,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1007 82),Z1959,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z347,Z4137,Z347,Z347⟩,(R Z1208 u32 32),(R u98 Z2151 98),Z3221⟩,⟨(R Z561 u76 76),Z1398,Z2336,Z3572⟩,⟨(R Z748 u31 31),Z1778,(R Z2671 u50 50),Z3789⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3980,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1053,Z2018,(R (R Z2960 u123 123) u125 125)⟩,⟨(R Z402 u104 104),Z1251,Z2205,Z3318⟩,⟨Z625,(R (R Z1471 u31 31) u61 61),(R u63 Z2399 63),Z3633⟩,⟨(R u12 Z784 12),(R u34 Z1810 34),Z2710,Z3817⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4056,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1107 82),Z2076,Z2995⟩,⟨(R u65 Z449 65),(R u18 Z1293 18),Z2240,Z3385⟩,⟨Z651,Z1533,Z2499,Z3704⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1868,Z2757,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3906,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z967 u81 81),(R u34 Z1906 34),Z2859⟩,⟨⟨Z331,Z4110,Z331,Z331⟩,Z1161,(R Z2115 u97 97),(R (R Z3119 u123 123) u128 128)⟩,⟨Z530,(R (R Z1366 u31 31) u59 59),(R Z2302 u61 61),Z3517⟩,⟨Z718,Z1746,(R (R Z2642 u119 119) u123 123),Z3760⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3960,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u82 Z1012 82),(R Z1979 u55 55),Z2912⟩,⟨⟨Z353,Z4153,Z353,Z353⟩,Z1218,(R u98 Z2163 98),(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨(R u12 Z575 12),(R u12 Z1414 12),Z2343,Z3578⟩,⟨Z752,Z1789,Z2680,Z3794⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4038,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1069,Z2025,Z2966⟩,⟨(R u1 Z411 1),(R Z1260 u17 17),(R (R Z2219 u111 111) u123 123),Z3325⟩,⟨Z630,Z1478,Z2446,Z3642⟩,⟨(R u12 Z795 12),(R u98 Z1827 98),(R (R Z2726 u55 55) u61 61),Z3830⟩⟩,⟨⟨⟨Z306,Z4063,Z306,Z306⟩,(R u82 Z1115 82),(R Z2086 u33 33),Z3004⟩,⟨(R u12 Z460 12),(R u18 Z1303 18),Z2250,Z3456⟩,⟨Z659,Z1546,Z2525,Z3718⟩,⟨Z926,(R Z1877 u33 33),Z2768,Z3866⟩⟩⟩,⟨⟨⟨⟨Z113,Z3913,Z113,Z113⟩,(R u18 Z972 18),(R u34 Z1917 34),Z2873⟩,⟨⟨Z336,Z4122,Z336,Z336⟩,(R u95 Z1169 95),(R u34 Z2125 34),(R Z3123 u128 128)⟩,⟨Z551,(R u95 Z1372 95),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3539⟩,⟨(R Z722 u110 110),Z1763,Z2652,Z3765⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z3969,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1032,Z1997,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z373,Z4160,Z373,Z373⟩,(R Z1230 u96 96),Z2174,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u12 Z588 12),(R (R Z1446 u76 76) u96 96),Z2354,Z3594⟩,⟨Z761,(R Z1793 u97 97),Z2691,Z3803⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4044,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1076,Z2029,Z2972⟩,⟨(R u1 Z423 1),Z1274,Z2224,Z3333⟩,⟨Z634,(R Z1498 u125 125),Z2458,Z3680⟩,⟨Z818,(R u98 Z1840 98),(R (R Z2747 u119 119) u125 125),Z3840⟩⟩,⟨⟨⟨Z314,(R (R Z4069 u32 32) u96 96),Z314,Z314⟩,Z1129,Z2093,(R Z3016 u114 114)⟩,⟨Z512,(R u82 Z1322 82),Z2257,Z3464⟩,⟨Z667,(R u127 (R u95 Z1594 95) 127),Z2594,Z3724⟩,⟨Z937,Z1886,Z2781,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,Z953,Z1894,Z2789⟩,⟨⟨Z319,(R (R Z4076 u32 32) u96 96),Z319,Z319⟩,(R (R Z1153 u31 31) u55 55),Z2102,(R Z3094 u59 59)⟩,⟨(R u12 Z519 12),(R u82 Z1332 82),(R Z2275 u76 76),Z3491⟩,⟨Z680,(R (R u95 Z1600 95) u96 96),(R (R Z2616 u55 55) u59 59),Z3739⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3946 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z997 82),(R u98 Z1950 98),(R Z2884 u55 55)⟩,⟨⟨Z344,Z4131,Z344,Z344⟩,Z1189,(R u34 Z2137 34),(R Z3199 u61 61)⟩,⟨Z558,(R Z1391 u123 123),Z2332,Z3553⟩,⟨Z729,(R Z1769 u33 33),Z2664,Z3784⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3976,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1044 u17 17),(R (R Z2010 u111 111) u119 119),Z2947⟩,⟨Z387,Z1245,(R Z2196 u59 59),(R u63 Z3270 63)⟩,⟨Z621,Z1464,(R u63 Z2394 63),Z3613⟩,⟨(R u12 Z778 12),(R u34 Z1800 34),(R Z2699 u114 114),Z3810⟩⟩,⟨⟨⟨Z277,Z4053,Z277,Z277⟩,(R u18 Z1089 18),Z2068,(R Z2991 u50 50)⟩,⟨(R u65 Z443 65),(R Z1285 u81 81),Z2235,Z3349⟩,⟨Z645,Z1509,(R (R (R (R Z2485 u104 104) u110 110) u111 111) u128 128),Z3688⟩,⟨(R u82 Z906 82),Z1855,Z2753,Z3848⟩⟩⟩,⟨⟨⟨⟨Z88,Z3897,Z88,Z88⟩,(R Z964 u81 81),(R Z1903 u97 97),(R Z2802 u114 114)⟩,⟨⟨Z328,Z4105,Z328,Z328⟩,(R u95 Z1157 95),(R Z2111 u97 97),Z3113⟩,⟨Z525,Z1355,(R Z2297 u61 61),Z3500⟩,⟨Z699,(R u98 Z1736 98),Z2624,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3955,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1008 82),Z1962,(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z349,Z4138,Z349,Z349⟩,Z1211,(R u98 Z2152 98),(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨(R Z562 u76 76),Z1403,Z2339,Z3574⟩,⟨(R Z749 u31 31),Z1779,(R Z2673 u50 50),Z3791⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4019 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1058,Z2019,(R (R Z2961 u123 123) u125 125)⟩,⟨(R Z403 u104 104),Z1254,Z2211,Z3319⟩,⟨Z626,(R (R Z1473 u31 31) u61 61),(R u63 Z2401 63),Z3635⟩,⟨Z786,(R u34 Z1811 34),(R (R Z2721 u55 55) u61 61),Z3823⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4059,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1109 82),Z2077,Z2997⟩,⟨(R u65 Z450 65),(R u18 Z1296 18),(R u12 Z2241 12),Z3399⟩,⟨Z653,Z1535,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3706⟩,⟨Z917,Z1872,Z2761,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3908,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z969 u81 81),(R u34 Z1910 34),Z2870⟩,⟨⟨Z332,Z4113,Z332,Z332⟩,(R u95 Z1163 95),Z2117,(R (R Z3120 u123 123) u128 128)⟩,⟨Z531,(R (R Z1367 u31 31) u59 59),Z2320,Z3524⟩,⟨(R Z719 u110 110),Z1751,(R (R Z2645 u119 119) u123 123),Z3762⟩⟩,⟨⟨⟨Z173,Z3964,Z173,Z173⟩,Z1023,(R Z1982 u55 55),Z2921⟩,⟨⟨Z361,Z4154,Z361,Z361⟩,Z1224,(R Z2166 u110 110),(R (R Z3228 u110 110) u125 125)⟩,⟨(R u12 Z579 12),Z1424,Z2345,Z3579⟩,⟨(R u95 Z753 95),Z1790,Z2681,Z3799⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4039,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1070 u81 81),Z2026,Z2968⟩,⟨(R u1 Z414 1),Z1265,(R (R Z2221 u111 111) u123 123),Z3327⟩,⟨Z631,Z1479,Z2449,Z3651⟩,⟨Z805,(R u98 Z1828 98),Z2732,Z3835⟩⟩,⟨⟨⟨Z308,Z4064,Z308,Z308⟩,(R u82 Z1119 82),(R Z2088 u33 33),Z3010⟩,⟨Z491,(R u18 Z1306 18),Z2252,Z3460⟩,⟨Z660,(R Z1547 u96 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3719⟩,⟨Z934,Z1880,(R Z2776 u50 50),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3914,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z974 18),(R u34 Z1918 34),Z2878⟩,⟨⟨Z340,Z4124,Z340,Z340⟩,(R u95 Z1172 95),(R u34 Z2128 34),Z3177⟩,⟨Z554,(R u95 Z1373 95),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3540⟩,⟨(R Z723 u110 110),Z1764,Z2653,Z3769⟩⟩,⟨⟨⟨Z194,Z3970,Z194,Z194⟩,Z1037,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z374,Z4161,Z374,Z374⟩,Z1235,Z2179,(R u63 Z3265 63)⟩,⟨(R u12 Z590 12),Z1447,(R u63 Z2385 63),Z3595⟩,⟨(R u95 Z762 95),(R Z1794 u97 97),Z2692,Z3805⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4045,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1077 18),Z2031,Z2977⟩,⟨(R u1 Z424 1),Z1277,Z2228,Z3335⟩,⟨Z637,Z1500,Z2459,Z3682⟩,⟨(R (R Z824 u76 76) u96 96),(R u98 Z1841 98),(R (R Z2748 u119 119) u125 125),Z3841⟩⟩,⟨⟨⟨Z315,(R (R Z4070 u32 32) u96 96),Z315,Z315⟩,Z1132,Z2094,(R Z3017 u114 114)⟩,⟨(R u12 Z513 12),(R u82 Z1323 82),Z2261,Z3465⟩,⟨Z668,(R u127 (R u95 Z1595 95) 127),Z2597,Z3733⟩,⟨(R Z940 u17 17),Z1887,Z2782,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,Z961,Z1898,Z2793⟩,⟨⟨Z320,(R (R Z4077 u32 32) u96 96),Z320,Z320⟩,(R (R Z1154 u31 31) u55 55),Z2103,(R Z3096 u59 59)⟩,⟨(R u12 Z521 12),(R u82 Z1334 82),Z2276,Z3493⟩,⟨Z681,(R u34 Z1719 34),(R (R Z2619 u55 55) u59 59),Z3741⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3949,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z998 82),(R (R Z1955 u104 104) u110 110),Z2898⟩,⟨⟨Z345,Z4132,Z345,Z345⟩,Z1192,Z2140,(R Z3200 u61 61)⟩,⟨(R Z559 u76 76),Z1394,Z2333,Z3559⟩,⟨Z735,(R Z1770 u33 33),Z2665,Z3786⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3977,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1046 u17 17),Z2013,Z2958⟩,⟨Z393,Z1247,Z2198,(R u63 Z3272 63)⟩,⟨Z622,(R (R Z1469 u31 31) u61 61),(R u63 Z2396 63),Z3620⟩,⟨Z781,(R u34 Z1801 34),Z2700,Z3813⟩⟩,⟨⟨⟨Z287,Z4054,Z287,Z287⟩,(R u18 Z1094 18),Z2070,Z2992⟩,⟨(R u65 Z446 65),Z1288,(R u12 Z2236 12),Z3375⟩,⟨Z646,Z1510,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3697⟩,⟨(R u82 Z907 82),Z1866,Z2755,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3902,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z965 u81 81),(R Z1904 u97 97),(R Z2804 u114 114)⟩,⟨⟨Z329,Z4108,Z329,Z329⟩,Z1158,(R Z2112 u97 97),Z3117⟩,⟨Z528,(R (R Z1363 u31 31) u59 59),(R Z2299 u61 61),Z3505⟩,⟨Z700,(R u98 Z1739 98),Z2630,Z3758⟩⟩,⟨⟨⟨Z139,Z3957,Z139,Z139⟩,(R u82 Z1009 82),Z1965,(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z350,Z4139,Z350,Z350⟩,Z1212,(R u98 Z2157 98),(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z563 u76 76),(R u12 Z1404 12),Z2341,Z3575⟩,⟨(R Z750 u31 31),Z1780,Z2678,Z3792⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4034,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1059,Z2020,(R (R Z2964 u123 123) u125 125)⟩,⟨(R Z404 u104 104),(R Z1256 u17 17),(R (R Z2217 u111 111) u123 123),Z3321⟩,⟨Z627,(R u95 Z1474 95),(R u63 Z2402 63),Z3639⟩,⟨(R u12 Z788 12),(R u34 Z1812 34),(R (R Z2722 u55 55) u61 61),Z3826⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4060,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1113 82),Z2080,Z2998⟩,⟨(R u65 Z452 65),(R u18 Z1297 18),(R u12 Z2242 12),Z3439⟩,⟨Z654,Z1536,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3708⟩,⟨Z922,(R Z1874 u33 33),Z2762,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3909,(R u1 Z103 1),(R u1 Z103 1)⟩,Z970,(R u34 Z1911 34),Z2871⟩,⟨⟨Z333,Z4114,Z333,Z333⟩,(R u95 Z1166 95),(R u34 Z2119 34),(R Z3121 u123 123)⟩,⟨Z532,(R u95 Z1368 95),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3536⟩,⟨(R Z720 u110 110),Z1752,(R (R Z2646 u119 119) u123 123),Z3763⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z3965,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1025,(R Z1983 u55 55),Z2922⟩,⟨⟨Z362,Z4155,Z362,Z362⟩,Z1227,Z2170,(R (R Z3229 u110 110) u128 128)⟩,⟨(R u12 Z584 12),Z1429,Z2348,Z3589⟩,⟨(R u95 Z756 95),Z1791,Z2682,Z3800⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4040,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1071 u81 81),Z2027,Z2969⟩,⟨(R u1 Z420 1),Z1268,(R (R Z2222 u111 111) u123 123),Z3328⟩,⟨Z632,(R u95 Z1484 95),Z2453,Z3661⟩,⟨Z807,(R u98 Z1829 98),Z2736,Z3837⟩⟩,⟨⟨⟨Z309,(R (R Z4067 u32 32) u96 96),Z309,Z309⟩,(R u82 Z1120 82),(R Z2089 u33 33),(R Z3013 u114 114)⟩,⟨Z492,(R u82 Z1316 82),Z2254,Z3462⟩,⟨Z663,(R Z1548 u96 96),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3721⟩,⟨Z935,Z1881,(R Z2778 u50 50),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3940,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z981 18),(R u34 Z1922 34),(R Z2880 u55 55)⟩,⟨⟨Z341,Z4127,Z341,Z341⟩,(R Z1178 u119 119),(R u34 Z2131 34),Z3195⟩,⟨Z555,(R u95 Z1378 95),(R (R Z2328 u111 111) u125 125),Z3542⟩,⟨Z724,Z1765,Z2654,Z3771⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3971,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1038,(R (R Z2006 u104 104) u111 111),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z377,Z4166,Z377,Z377⟩,Z1236,(R Z2191 u59 59),(R u63 Z3266 63)⟩,⟨Z618,Z1452,(R u63 Z2388 63),Z3596⟩,⟨(R u95 Z764 95),(R Z1795 u97 97),Z2693,Z3806⟩⟩,⟨⟨⟨Z244,Z4048,Z244,Z244⟩,(R u18 Z1081 18),Z2064,Z2978⟩,⟨(R u1 Z426 1),Z1280,Z2229,Z3337⟩,⟨Z638,Z1506,Z2460,Z3683⟩,⟨(R (R Z828 u76 76) u96 96),(R Z1850 u104 104),(R Z2749 u119 119),Z3842⟩⟩,⟨⟨⟨Z316,(R (R Z4073 u32 32) u96 96),Z316,Z316⟩,Z1135,Z2096,Z3071⟩,⟨(R u12 Z516 12),(R u82 Z1325 82),Z2266,Z3467⟩,⟨Z670,(R u127 (R u95 Z1597 95) 127),Z2598,Z3735⟩,⟨(R Z941 u17 17),Z1888,Z2783,Z3881⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
