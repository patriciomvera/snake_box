import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2577759 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 4094107701) (lf 105180088500219139439820828) (lf 1179768)) (node (lf 113810124955787) (lf 139100905906333) (lf 68726792478797) (lf 1876003)) (node (lf 50031738740763) (lf 99740291179273090748661770) (lf 3416479) (lf 1597560)) (node (lf 1335331) (lf 5973385299) (lf 3490139) (lf 1335331))) (node (node (lf 4765048839) (lf 30239992635415) (lf 6375989279) (lf 86871887822876)) (node (lf 3422773267) (lf 811075) (lf 63228563054643) (lf 1597614)) (node (lf 120409073901723) (lf 6241787981) (lf 3195173) (lf 14630666330)) (node (lf 1876149) (lf 1777875) (lf 3391851) (lf 1876149))) (node (node (lf 2885804043) (lf 33539064487979) (lf 827491) (lf 10469965852)) (node (lf 954862087519248530) (lf 1026937276964864194) (lf 134705476960436) (lf 827446)) (node (lf 8117414157133615939724) (lf 12322848423588720623686) (lf 3359035) (lf 983141)) (node (lf 129205167038635) (lf 1794139) (lf 3408249) (lf 129205167038635))) (node (node (lf 112710479126669) (lf 1548349) (lf 8121032777) (lf 10604183582)) (node (lf 6789122479188201341064) (lf 7047094345) (lf 1711436585126035516) (lf 12483231802)) (node (lf 1318945) (lf 6510223437) (lf 3342661) (lf 1318945)) (node (lf 11745411214) (lf 120960977551514) (lf 3539327) (lf 11745411214)))) (node (node (node (lf 1597575) (lf 93091568025198314593337364) (lf 139103053766861) (lf 10939990040)) (node (lf 113811198697607) (lf 516151) (lf 139104127639725) (lf 1335398)) (node (lf 87421711769739) (lf 120410282221707) (lf 3547567) (lf 13825253454)) (node (lf 811043) (lf 7852466261) (lf 3375457) (lf 811043))) (node (node (lf 11208351879) (lf 1515577) (lf 53332555800657) (lf 10469425180)) (node (lf 10403111059) (lf 1859779) (lf 1666395090623021106) (lf 1425509)) (node (lf 8043492070650799079562) (lf 14027432139) (lf 3326245) (lf 1876064)) (node (lf 1324087979878400006) (lf 1630359) (lf 3285391) (lf 1324087979878400006))) (node (node (lf 5033517067) (lf 11584834534455804051482) (lf 1876195) (lf 11678236702)) (node (lf 30238650327059) (lf 12027628456416746422278) (lf 1693419988130267224) (lf 933942)) (node (lf 86440483642843358226989070) (lf 114912858300559) (lf 3522875) (lf 15704342630)) (node (lf 6862972516324592599178) (lf 51133398212635) (lf 3219847) (lf 6862972516324592599178))) (node (node (lf 43432789794823) (lf 68723570860085) (lf 1630362445917470794) (lf 442403)) (node (lf 7969822190145161576584) (lf 13490512009) (lf 139104597278908) (lf 14630469699)) (node (lf 53328528793625) (lf 114912791199944) (lf 3162443) (lf 53328528793625)) (node (lf 63225610018867) (lf 53332555817045) (lf 1335440) (lf 63225610018867)))) (node (node (node (lf 1335443) (lf 12685090997) (lf 139103053652125) (lf 13087473688)) (node (lf 720655664502898824) (lf 4228309023) (lf 1135037413527748780) (lf 1335410)) (node (lf 120407060603027) (lf 129206509461643) (lf 3211543) (lf 13825359950)) (node (lf 1859747) (lf 14832804051) (lf 3539297) (lf 1859747))) (node (node (lf 13356032135) (lf 8120639543) (lf 12986944728738600452128) (lf 113260167282716)) (node (lf 14161436819) (lf 1679555) (lf 66528306159669) (lf 1425522)) (node (lf 85837127663781805736280076) (lf 14832771277) (lf 3244331) (lf 983136)) (node (lf 11342766217) (lf 53332287332377) (lf 3482023) (lf 11342766217))) (node (node (lf 11476787339) (lf 103916399648939) (lf 1612345848116297798) (lf 113260301500446)) (node (lf 10268893331) (lf 13490512007) (lf 2072701) (lf 113262180548666)) (node (lf 88521357615255) (lf 114363102445710) (lf 3408193) (lf 15704408170)) (node (lf 15906218155) (lf 12765561280206010400794) (lf 3441021) (lf 15906218155))) (node (node (lf 113809185431691) (lf 8389107741) (lf 130307900137643) (lf 1597475)) (node (lf 17044376608779) (lf 1663051) (lf 25636356158) (lf 1597541)) (node (lf 6509830173) (lf 63228026200147) (lf 3490127) (lf 6509830173)) (node (lf 63225878470707) (lf 51133398294557) (lf 1597584) (lf 63225878470707)))) (node (node (node (lf 1543626759) (lf 16443154581) (lf 6510338127) (lf 15369175064)) (node (lf 936836693155217544) (lf 1441185969646010400) (lf 860241) (lf 16912769148)) (node (lf 102815008776339) (lf 8634058123378647646346) (lf 3440927) (lf 14630559834)) (node (lf 1482921) (lf 16443449557) (lf 3424615) (lf 1482921))) (node (node (lf 92919001391241) (lf 12416614568) (lf 106993846205060452603936802) (lf 15369207836)) (node (lf 117108257235091) (lf 1876169) (lf 112434528969722038816768052) (lf 1597494)) (node (lf 121508719763613) (lf 8707854109071898132620) (lf 3408183) (lf 15704342629)) (node (lf 1342104577679573002) (lf 12691792317210304249880) (lf 3309941) (lf 1342104577679573002))) (node (node (lf 13624500363) (lf 103366643826842) (lf 1908841) (lf 15369224222)) (node (lf 10671546515) (lf 5436416071) (lf 68726792364093) (lf 15369453626)) (node (lf 87971601793174) (lf 5436465229) (lf 3178821) (lf 16912449650)) (node (lf 96218677297294) (lf 121510733373595) (lf 3408255) (lf 96218677297294))) (node (node (lf 96217938927759) (lf 103916399599773) (lf 129207784521898) (lf 14630469667)) (node (lf 32437673615379) (lf 50033081278475) (lf 3227907) (lf 15705071722)) (node (lf 88521357598865) (lf 14295916691) (lf 3211609) (lf 88521357598865)) (node (lf 1482805) (lf 53332555767837) (lf 1876112) (lf 1482805))))) (node (node (node (node (lf 1138823) (lf 3825639445) (lf 105181121517887267174711324) (lf 16912613500)) (node (lf 113811198697611) (lf 851282596235411612) (lf 8389501005) (lf 1335397)) (node (lf 50031738707987) (lf 120410416455883) (lf 3449251) (lf 16913031292)) (node (lf 319523) (lf 6241820755) (lf 3244381) (lf 319523))) (node (node (lf 9597689991) (lf 11437260579666835947558) (lf 53332690051161) (lf 10469269532)) (node (lf 5570453523) (lf 1630403) (lf 1666395641519816786) (lf 13825851470)) (node (lf 120409073868947) (lf 7315529805) (lf 3227941) (lf 14630715482)) (node (lf 1026919682631073954) (lf 1777863) (lf 3441003) (lf 1026919682631073954))) (node (node (lf 5033287691) (lf 33539064487963) (lf 860261) (lf 138548935098396)) (node (lf 1237015) (lf 1630279) (lf 66528306077785) (lf 1876022)) (node (lf 1302559) (lf 12322848423588720623630) (lf 3391803) (lf 1876088)) (node (lf 102816082649227) (lf 52233044189259) (lf 3424633) (lf 102816082649227))) (node (node (lf 918828892453707914) (lf 4094124085) (lf 13282196222757368004680) (lf 138549069316126)) (node (lf 7969714099905612644488) (lf 7047159881) (lf 139104127525053) (lf 138550948364346)) (node (lf 18144022470681) (lf 6510223433) (lf 3162439) (lf 18144022470681)) (node (lf 96218677297294) (lf 990912328639266970) (lf 10201727000) (lf 96218677297294)))) (node (node (node (lf 1204363) (lf 12416622771) (lf 121510733389981) (lf 11678187544)) (node (lf 113811198828687) (lf 516127) (lf 130307900154029) (lf 15704342563)) (node (lf 102815008792731) (lf 129206375243915) (lf 3383707) (lf 15369617486)) (node (lf 1368227) (lf 5973385237) (lf 3440993) (lf 1368227))) (node (node (lf 13355835527) (lf 3825655861) (lf 53332555800609) (lf 102265050841116)) (node (lf 12013723795) (lf 630857) (lf 2007157) (lf 1876142)) (node (lf 8043618171440365453450) (lf 14832738507) (lf 3162407) (lf 835680)) (node (lf 1324114368157466630) (lf 118761350283414) (lf 3375473) (lf 1324114368157466630))) (node (node (lf 11476770955) (lf 11584834534455803985946) (lf 1941733) (lf 10603642910)) (node (lf 30238650327047) (lf 12027736542807803314182) (lf 1693419988130267192) (lf 983094)) (node (lf 86441664369572614550798358) (lf 113813078204559) (lf 3277117) (lf 933990)) (node (lf 8633859947400709554314) (lf 12765570287955625001034) (lf 3375485) (lf 8633859947400709554314))) (node (node (lf 1216014781350232070) (lf 68723570860061) (lf 1630362445917470762) (lf 1335350)) (node (lf 7969822190145161560200) (lf 14564335817) (lf 139104060407996) (lf 14631329882)) (node (lf 6509830175) (lf 114912791199888) (lf 3195211) (lf 6509830175)) (node (lf 32439150206995) (lf 53332555817037) (lf 1425552) (lf 32439150206995)))) (node (node (node (lf 1597587) (lf 12416622741) (lf 995415378645057692) (lf 113259898847256)) (node (lf 936828446616682632) (lf 499769) (lf 7315726417) (lf 983075)) (node (lf 102814874558603) (lf 129207314768011) (lf 3244315) (lf 13825409102)) (node (lf 160535408967714) (lf 16443416787) (lf 3309923) (lf 160535408967714))) (node (node (lf 7305658333200028598407) (lf 66524279136281) (lf 12986944728738332016672) (lf 119857237147676)) (node (lf 7748434236364146507923) (lf 1745091) (lf 68727597867093) (lf 1425528)) (node (lf 86322065875085) (lf 15906513101) (lf 3309867) (lf 16912449632)) (node (lf 1044936279962468488) (lf 66526963769417) (lf 3359091) (lf 1044936279962468488))) (node (node (lf 13624270987) (lf 103916399583387) (lf 1612345848116297766) (lf 119857371365406)) (node (lf 87421443301511) (lf 13893165191) (lf 68727329366109) (lf 119859250413626)) (node (lf 88521357615247) (lf 113813011087502) (lf 3440961) (lf 15704457322)) (node (lf 12684992653) (lf 12765570287405265141786) (lf 3539325) (lf 12684992653))) (node (node (lf 87420906365063) (lf 11658900734477227950108) (lf 129758144512202) (lf 1597603)) (node (lf 32437673631771) (lf 50033081294923) (lf 3162371) (lf 1876163)) (node (lf 6509830169) (lf 63228026183699) (lf 3539279) (lf 6509830169)) (node (lf 63225878437907) (lf 51133398229021) (lf 13825605710) (lf 63225878437907)))) (node (node (node (lf 2617368583) (lf 9002857885867424759956) (lf 6510338079) (lf 128653061865496)) (node (lf 1204243) (lf 581699) (lf 202317388120144) (lf 1425462)) (node (lf 120407194820755) (lf 8634058124478159274122) (lf 3490079) (lf 15369715802)) (node (lf 1876137) (lf 16443482325) (lf 3457383) (lf 1876137))) (node (node (lf 110511187435657) (lf 12416614552) (lf 106994141370980030466244642) (lf 10469818396)) (node (lf 117108525670547) (lf 1745101) (lf 112434676557187076642734132) (lf 13825065014)) (node (lf 6936696433977169445004) (lf 1695823) (lf 3424567) (lf 15705350250)) (node (lf 1342130965958639626) (lf 12691900403601361141784) (lf 3342709) (lf 1342130965958639626))) (node (node (lf 7453250302387237781643) (lf 103366643761306) (lf 8121032807) (lf 10604036126)) (node (lf 10671546503) (lf 5973286983) (lf 1711436585663037532) (lf 12483084346)) (node (lf 87971601793166) (lf 53331750412361) (lf 3195205) (lf 16912449656)) (node (lf 11745444006) (lf 120410684874907) (lf 3441023) (lf 11745444006))) (node (node (lf 113810124972175) (lf 139100906021037) (lf 1941613) (lf 14631067738)) (node (lf 50029859659795) (lf 58829174300683) (lf 3293443) (lf 933955)) (node (lf 88521223381137) (lf 14698569875) (lf 3342681) (lf 88521223381137)) (node (lf 3825639475) (lf 68725987057741) (lf 1179750) (lf 3825639475))))) (node (node (node (node (lf 1204359) (lf 7852204085) (lf 139103053766869) (lf 85772107743256)) (node (lf 96217938911367) (lf 1135011022429913260) (lf 13429788191944845590604) (lf 1876131)) (node (lf 85232590957988797898440714) (lf 129206509478091) (lf 3482023) (lf 119860592590926)) (node (lf 352291) (lf 7852433491) (lf 3342685) (lf 352291))) (node (node (lf 11208302727) (lf 11437260579666835947542) (lf 53332690051153) (lf 10940022812)) (node (lf 10403094675) (lf 1663171) (lf 1666395641519816754) (lf 14631157850)) (node (lf 120409073868939) (lf 5436448781) (lf 3260709) (lf 138553095848026)) (node (lf 1368103) (lf 1728711) (lf 3457387) (lf 1368103))) (node (node (lf 2885902347) (lf 32439015923739) (lf 893029) (lf 10603487262)) (node (lf 17044108140563) (lf 56630151028807) (lf 66528305946681) (lf 835638)) (node (lf 18144022454295) (lf 12322848423038629232654) (lf 3440955) (lf 16912449637)) (node (lf 129205167055019) (lf 52233044189211) (lf 3449251) (lf 129205167055019))) (node (node (lf 1171471) (lf 4094124061) (lf 15638233256) (lf 1425443)) (node (lf 7969822190145161576596) (lf 14027399367) (lf 139104597410012) (lf 13825065027)) (node (lf 2214846493) (lf 114912858316945) (lf 3211591) (lf 2214846493)) (node (lf 1466419) (lf 120410617757850) (lf 10470162460) (lf 1466419)))) (node (node (node (lf 1335435) (lf 12685058227) (lf 139103053766813) (lf 10200989720)) (node (lf 6420178585566483398790) (lf 4228341815) (lf 1135037413930598604) (lf 15704809578)) (node (lf 120407194837147) (lf 129207314800843) (lf 3211535) (lf 13825261646)) (node (lf 1400995) (lf 7852499029) (lf 3490145) (lf 1400995))) (node (node (lf 11208417415) (lf 66524279136309) (lf 12986944728738600517712) (lf 10469531676)) (node (lf 12013756563) (lf 11953940565911115726914) (lf 68727597867123) (lf 1425510)) (node (lf 1286173) (lf 15906480331) (lf 3211559) (lf 15704342624)) (node (lf 96218610196615) (lf 1777753) (lf 3441009) (lf 96218610196615))) (node (node (lf 13624254603) (lf 11584825526706189451290) (lf 2007269) (lf 102265185058846)) (node (lf 10256632912558071889926) (lf 13893181639) (lf 1693419988130136120) (lf 16912449590)) (node (lf 86441664369572614550798350) (lf 114363102478534) (lf 3350935) (lf 983142)) (node (lf 8633913990596238000266) (lf 12765570287955625000986) (lf 3391869) (lf 8633913990596238000266))) (node (node (lf 87420906365067) (lf 4094074909) (lf 1630362445917274154) (lf 12482723875)) (node (lf 1269787) (lf 14564270217) (lf 1139544861982818492) (lf 1597536)) (node (lf 2214830105) (lf 114912656949392) (lf 3359055) (lf 2214830105)) (node (lf 63225878454323) (lf 68725987057755) (lf 1179702) (lf 63225878454323)))) (node (node (node (lf 873787397950750854) (lf 16443187381) (lf 1135028616360984732) (lf 119856968712216)) (node (lf 936836693155233932) (lf 499745) (lf 893033) (lf 1335416)) (node (lf 120407060603019) (lf 8043708269824413548682) (lf 3490077) (lf 138552290541646)) (node (lf 1417379) (lf 14295916693) (lf 3342691) (lf 1417379))) (node (node (lf 84122371432583) (lf 8120639541) (lf 12986944727638820388896) (lf 10469769244)) (node (lf 46732801122323) (lf 1679561) (lf 68727597867061) (lf 16912859260)) (node (lf 121508719730843) (lf 14027432077) (lf 3391797) (lf 835685)) (node (lf 1400875) (lf 53332287234073) (lf 3391859) (lf 1400875))) (node (node (lf 11476885643) (lf 102816351084699) (lf 1612345848116068390) (lf 10603986974)) (node (lf 10671562903) (lf 927851487757353094) (lf 68727329366077) (lf 12483035194)) (node (lf 720663361889681550) (lf 1712209) (lf 3522881) (lf 138554169589866)) (node (lf 15906349229) (lf 121510733439179) (lf 3359103) (lf 15906349229))) (node (node (lf 96216999387271) (lf 103916399665309) (lf 129758144512170) (lf 13825064995)) (node (lf 50029859676187) (lf 58829979623499) (lf 3187075) (lf 835651)) (node (lf 88521357631641) (lf 12470404363979179180050) (lf 3162451) (lf 88521357631641)) (node (lf 102816485367955) (lf 68725718605853) (lf 14630912090) (lf 102816485367955)))) (node (node (node (lf 4764852231) (lf 31339772796951) (lf 6376087631) (lf 10201481240)) (node (lf 3422740499) (lf 614467) (lf 64329148555315) (lf 12483674170)) (node (lf 102815008776331) (lf 5436448843) (lf 3522847) (lf 14630568026)) (node (lf 1482925) (lf 16443416725) (lf 3342697) (lf 1482925))) (node (node (lf 1138699) (lf 12416516248) (lf 125359560868002) (lf 128653330300956)) (node (lf 99516339658901) (lf 1876173) (lf 139104664330421) (lf 14630469686)) (node (lf 8117288054694580748428) (lf 52232104534087) (lf 3473719) (lf 933989)) (node (lf 102816082665643) (lf 14564368537) (lf 3252619) (lf 102816082665643))) (node (node (lf 86321394720907) (lf 846779546229620890) (lf 7047274569) (lf 128653464518686)) (node (lf 1253401) (lf 7047028807) (lf 1711436585663037500) (lf 128655343566906)) (node (lf 87971601760398) (lf 5436465225) (lf 3227973) (lf 87971601760398)) (node (lf 96218677297294) (lf 120960977617098) (lf 3473791) (lf 96218677297294))) (node (node (lf 113811198713999) (lf 139100906021021) (lf 8389501035) (lf 786467)) (node (lf 32437673615371) (lf 58829979607051) (lf 3326211) (lf 1597554)) (node (lf 88521290514584) (lf 981901281160872082) (lf 3359067) (lf 88521290514584)) (node (lf 4094074931) (lf 53332555702301) (lf 15704653930) (lf 4094074931))))) (node (node (node (node (lf 1335431) (lf 7852236853) (lf 121510733455517) (lf 86871619387416)) (node (lf 113810124955783) (lf 516155) (lf 139104127639757) (lf 835619)) (node (lf 87421711769747) (lf 129207314784459) (lf 3514795) (lf 13825212494)) (node (lf 417827) (lf 6241853525) (lf 3318163) (lf 417827))) (node (node (lf 10134610055) (lf 11437260579116744491030) (lf 53332690051105) (lf 11678220316)) (node (lf 12013707411) (lf 1728707) (lf 1666395641519685682) (lf 1425504)) (node (lf 6862900449933387776138) (lf 7315628109) (lf 3309861) (lf 827488)) (node (lf 56628540137479) (lf 1728663) (lf 3244397) (lf 56628540137479))) (node (node (lf 5033385995) (lf 11584834534455804051498) (lf 958565) (lf 10940039198)) (node (lf 30238650343447) (lf 56630151012359) (lf 66527500640313) (lf 15704342582)) (node (lf 17044242358287) (lf 114912858300615) (lf 3506491) (lf 16913309820)) (node (lf 129204361715851) (lf 51133398278219) (lf 3187075) (lf 129204361715851))) (node (node (lf 43432789794827) (lf 8389107771) (lf 1925227) (lf 1425571)) (node (lf 7969822186296669536392) (lf 15638012103) (lf 139104597409980) (lf 13826023502)) (node (lf 2214846489) (lf 114912858284177) (lf 3293511) (lf 2214846489)) (node (lf 32439284441139) (lf 1810525) (lf 10604380190) (lf 32439284441139)))) (node (node (node (lf 1597579) (lf 16443154611) (lf 139103053717661) (lf 102264782405656)) (node (lf 7600842263877932630150) (lf 4228341791) (lf 1067481769849749676) (lf 933923)) (node (lf 102814874558611) (lf 120410416439435) (lf 3244303) (lf 128656685744206)) (node (lf 1466531) (lf 14564368595) (lf 3514795) (lf 1466531))) (node (node (lf 13355901063) (lf 3825655833) (lf 12986944728738600517664) (lf 13087506460)) (node (lf 14161240211) (lf 1646787) (lf 66528306159701) (lf 15704899690)) (node (lf 85837127663781805736280084) (lf 13758980237) (lf 3162411) (lf 933984)) (node (lf 92370185240710) (lf 66526963769429) (lf 3457393) (lf 92370185240710))) (node (node (lf 10403045515) (lf 11584834533905444192282) (lf 57731273482279) (lf 13087522846)) (node (lf 87421443301523) (lf 113812943986823) (lf 1693419987324829752) (lf 13087752250)) (node (lf 86441664369572614550765582) (lf 114363102478478) (lf 3375425) (lf 16912449638)) (node (lf 12684992683) (lf 12765570287955624935450) (lf 3416479) (lf 12684992683))) (node (node (lf 96216999387275) (lf 8389107765) (lf 1630361895557480490) (lf 12483584058)) (node (lf 17044376608787) (lf 8560262142083443769480) (lf 778303) (lf 1876035)) (node (lf 53328528777241) (lf 1728595) (lf 3457359) (lf 53328528777241)) (node (lf 32439284424723) (lf 53332555816989) (lf 12483428410) (lf 32439284424723)))) (node (node (node (lf 1105927) (lf 16443220149) (lf 6510338139) (lf 10201333784)) (node (lf 936836693155233928) (lf 466977) (lf 893009) (lf 16912449571)) (node (lf 120409073885339) (lf 8634004080183119200394) (lf 3359007) (lf 14630518874)) (node (lf 1417385) (lf 14832836821) (lf 3408231) (lf 1417385))) (node (node (lf 110511187370119) (lf 8120639513) (lf 63229100089443) (lf 10469810204)) (node (lf 86321931657363) (lf 1745097) (lf 66528305913909) (lf 12482723894)) (node (lf 121506840682645) (lf 15906611405) (lf 3359031) (lf 1876070)) (node (lf 58827831861259) (lf 66526963769369) (lf 3424627) (lf 58827831861259))) (node (node (lf 13624369291) (lf 103366643826858) (lf 1612345298024710182) (lf 10604027934)) (node (lf 10268893319) (lf 1646665) (lf 68727329235005) (lf 12483076154)) (node (lf 720663361889681550) (lf 53331750412365) (lf 3547567) (lf 983154)) (node (lf 96218744414351) (lf 121510733439131) (lf 3383707) (lf 96218744414351))) (node (node (lf 113809185431687) (lf 139100906021045) (lf 129758144315562) (lf 13825761358)) (node (lf 50031738724379) (lf 58829979639883) (lf 3195139) (lf 1597542)) (node (lf 88521357631633) (lf 14698586323) (lf 3293523) (lf 88521357631633)) (node (lf 98968060313746) (lf 68725987057749) (lf 1179744) (lf 98968060313746)))) (node (node (node (lf 2617434119) (lf 31339772698647) (lf 6376087583) (lf 10201530392)) (node (lf 5570224147) (lf 680003) (lf 64329148424243) (lf 1425475)) (node (lf 120407194820747) (lf 6241755211) (lf 3178789) (lf 128657491050586)) (node (lf 1876141) (lf 9003002018649834406036) (lf 3359083) (lf 1876141))) (node (node (lf 1812062219) (lf 1531963) (lf 1876069) (lf 10469916700)) (node (lf 117108525703317) (lf 1876181) (lf 138554908639412) (lf 786486)) (node (lf 8117414157133615939732) (lf 43435743043599) (lf 3522871) (lf 1876082)) (node (lf 102815948431499) (lf 14564270233) (lf 3375481) (lf 102815948431499))) (node (node (lf 95118293082253) (lf 102816283967642) (lf 66527500755017) (lf 10604134430)) (node (lf 119309428007063) (lf 5973352521) (lf 1711436585662906428) (lf 12483182650)) (node (lf 87421510402190) (lf 6510223439) (lf 3293509) (lf 87421510402190)) (node (lf 11745443982) (lf 120960977617050) (lf 3506559) (lf 11745443982))) (node (node (lf 96217938911371) (lf 139100905971869) (lf 7315742797) (lf 1335392)) (node (lf 50029859659787) (lf 99739700883462732043010058) (lf 3350935) (lf 983107)) (node (lf 88521290514576) (lf 1744981) (lf 3391835) (lf 88521290514576)) (node (lf 7852171315) (lf 68725987057693) (lf 1179762) (lf 7852171315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d761af84190681 0x1d7e0c1818908a5 0x145a3b0c2eb0581 0x52c2a787638bae) (w 0x1cac22d87308ecb 0x1da62eb854e8ecf 0x1dae14581010295 0x1984370841702d6)) (q (w 0xd941a7476d8e46 0x155628485548edf 0x170a3b8c0ed04b1 0x132c2a987738b8a) (w 0x170c2e285ac8aa7 0x1dd608086d48b5b 0x1a6a3bbc3bf0581 0x1dc2f547798512))) (q (q (w 0x17142c5477b8112 0x116c264477d8b86 0x177e2ef84f08eff 0x13c23c0c51b0a0e) (w 0x16fc3c1c50b0baa 0x1e1e2eb85888f0b 0x16243c4c5d70ba9 0x1e36219878b89e2)) (q (w 0x166a3c7c5d70a81 0x1e4e22b87918a0a 0x1dfa3c4c7890b7d 0xc341ee477f8f0a) (w 0x1e5e19487608f2b 0x17543ccc5d70b55 0xd941b382c08f37 0x1e7e3be84cc8f3b)))) (q (q (q (w 0x169a28ec5090a39 0xab4242855d0b7a 0x169e0e281e2890b 0x17823d0c1b504b5) (w 0x19323d1c4f10a12 0x77a3d2c649038a 0x34c0ae47a78116 0x1eae04581e08f53)) (q (w 0x1eb614382890d6d 0x5ac3d7c1010299 0x105c20d86528f63 0x1c5c20f86548f67) (w 0x5ac2fb47b38f66 0x1ede11882228f6b 0x53a3b8c2610ee1 0x5a61488169018e))) (q (q (w 0x1ee60e781d109cd 0x18f23ddc78f0a9d 0x1ef63198631061a 0x5623dfc27d04b1) (w 0x56a3e0c64901aa 0x22c35d47c38116 0x1fc00a47c58d36 0x1f1e34d86b90cd6)) (q (w 0x16323e4c50b0b95 0x16c42b7458d8b1e 0x15c62c785708adf 0x154229dc5030a75) (w 0x523e5c5cd0b9e 0x15f23e6c111022a 0x151a3e7c5890bae 0x173c2a145478a0e))))) (q (q (q (q (w 0x151e2a385808fa3 0x1f4e375867b0029 0x1f5634c87030029 0x1f5e33f86ed0029) (w 0x1b3e367866f0029 0x15823ecc1070212 0x1f6e29482ad09fe 0x13c23eec37b0029)) (q (w 0x1e8c29f47df8bb6 0x102418183e08f47 0x1dde1de87768fc3 0x1f8e352808b0e09) (w 0x1f963eb80810e0d 0x1c1c3f3c08b0d4d 0x1f763ee83e48fd3 0x49e0078013024d))) (q (q (w 0xb04342c6850029 0x1fb608f80148fd7 0xa9c1ee47ef8236 0x105c38d47f1854a) (w 0x105c39247f38e52 0x175c29b47f58e66 0x113427247f78a9e 0x1e6428b47f98896)) (q (w 0x146629d85188a2f 0x1e6635c866b0029 0x17323fdc4090581 0x141c28d47fd8b9e) (w 0x146e11887308a0f 0x22c0af47ff8d7e 0x200e040815a9003 0x68a402c5590559)))) (q (q (q (w 0x14a234cc7470d32 0x158427fc19309fe 0x192a101c2ad0406 0x1fc0ad45298512) (w 0x20260678158900f 0x202e040807f0d45 0x48408e81190fa5 0x47408c8014901b)) (q (w 0x204614486be901f 0x5623cfc79f0869 0x175c2b648138236 0x173c2bf456d8b12) (w 0x52628c81488aff 0x23228cc2cd06a1 0x20561a8834d00a6 0x190a40bc30f07b9))) (q (q (w 0x18ea40cc26704ca 0x115240dc6db04ca 0x1a8400a445588b6 0x19dc00a481d8cce) (w 0x106c32d481f8dce 0x10dc32e48218e56 0x1cb2412c65f1047 0x106c3978827886e)) (q (w 0xffc21a4825904a 0x20a632a86210cc6 0x20ae32c841b0e51 0x20b633f841b0c8d) (w 0x20be31a80f50e2d 0x20c418c1c303bd 0x20d63c0814e9067 0x1c5a2d7c5050b5d)))))) (q (q (q (q (q (w 0x20de31a873307ea 0x11de0e781d508ed 0x20e622583330921 0x16fc41dc5d70b3d) (w 0x126c2d684ce907b 0x11f439887670b5b 0x21060bc85f6907f 0x8ee11e81990475)) (q (w 0x16da11ec36f0755 0x12942a288438b8a 0x211613581f10492 0xc62423c7670995) (w 0x21261a883530652 0x12e02580510121 0x1d9c235883d0995 0x16ca41ec73108fa))) (q (q (w 0x6d441e484b8bae 0x21361698350907b 0x213e06a817502b1 0x1da614c87690b3d) (w 0xf7c1f2832b062d 0x214e3f1808b10a3 0x19441f283a506a5 0x215620d84190f66)) (q (w 0x1f8a42bc47d09c1 0x1a8a42cc419082e 0x1f2c14c485b810a 0x1f2e1ff827109be) (w 0xc0c1a587770755 0x21761bd80d107ca 0x126a42fc0890c91 0x16ac430c47d08b6)))) (q (q (q (w 0xdbc25185b30a16 0x35c1a883ab06aa 0x1ddc32f84ad05a6 0x217c32848638c9e) (w 0x1f2a432c41b0832 0x97a3e5c4ef02e2 0x7940f8864d022e 0x16cc23784a5036a)) (q (w 0x13342df850b0b3e 0xc0c4318607076e 0x1944169835305e2 0x197c256864b0832) (w 0x20ec2e548678836 0x11f426d84691077 0x541bd83df07ce 0x1f3442a82f1061e))) (q (q (w 0x20b441587b310ce 0x208432784190ca2 0x219e20d865f095a 0x7940f8825f0c99) (w 0x16cc23784a5036a 0x13342df850b0b3e 0x5442e8607076e 0x106432882f1061e)) (q (w 0x106c32f864b0c9e 0x21861aa886090d3 0x16ac43083a51029 0x16cc03880830a16) (w 0xdbc1bd84a3002a 0x19443e6886907ca 0x197c256864f0832 0x173c29c48158836))))) (q (q (q (q (w 0x217c40a48618b6a 0x20b441587b310ce 0x106c41084190ca2 0x137c3e485b2902b) (w 0x1f260f8826b094a 0x5442fc2d306a5 0xedc0b7879e90cf 0x218c1a8860706aa)) (q (w 0x12b420c865105a6 0x1e7e1ff841b0cbe 0x1fc41f2810d0829 0xa9415382b10566) (w 0x1f261ff87c88567 0xd2c20a83970755 0xdec1f283df0606 0x5220ac0d90236))) (q (q (w 0xc3c431c0db01b2 0x16b2434c3e502be 0x1fb22d6c47d08b6 0x5740ad80a901b6) (w 0x57c1d388688fdb 0x21ae0de81de90d3 0x694436c1e10d4d 0xa643dd824890df)) (q (w 0x1c1c20e871690e3 0x21d62e384f290e7 0x21de0c980010a3e 0x133243cc4af0999) (w 0x12b4330487b876e 0x12b43e5862090fb 0x1974330865f102a 0x16d243fc41b0cc6)))) (q (q (q (w 0xdec42848818b9e 0x21438b87d70236 0x1a9c19d841d00fe 0x214a428c6ed0fd2) (w 0x21440f811b06f6 0x214e40587e30d46 0x1334252884b0b7d 0x182c05983b703ca)) (q (w 0x21741ef8159026e 0x46c06c837b082a 0x1acc00a8437095a 0x1ac435586670d6a) (w 0x214c04580870d5e 0x10643f1880b0566 0x89209bc851082e 0x105627784a510c2))) (q (q (w 0x7c436a883d04bd 0x185c063841503ca 0x1cb4376882b10ba 0x1cbc3998731095a) (w 0x1c1c04180890fae 0x21fc35386550842 0x202e09b87b3104a 0x48c31a88450da9)) (q (w 0x1f5c40580ed0f9a 0x12b438380890106 0x1954398872f0842 0x21fc37687330d4e) (w 0x4dc3d9882d104a 0x202e395813789de 0x1c34410808b0d59 0x4de09b880b0832))))))) (q (q (q (q (q (q (w 0x106409b87c50c95 0x4de09b86bf0836 0x4da3e2c2330c2d 0x1b9c429480b8ffe) (w 0x8c409b483d8ca2 0x5408d885c908b 0x1c0430f80870102 0x19843a187130d2a)) (q (w 0x214e117884b8e46 0x106420b8137108a 0x1d4a422c80b0836 0x8c442948618462) (w 0x21f643e866290a7 0x46c11b885d0c19 0x1b2c0438081002a 0x19ac32586bd0d76))) (q (q (w 0x106c42286b90d86 0x4dc40584170832 0x13d42798000826f 0x202e08d87d689e7) (w 0x211631a81770bed 0x21fe0c5818d03c5 0x220e11782310c3d 0x99c12687bb0531)) (q (w 0x1d5c3ad86e103e2 0x1eec125424d89de 0x1eee27782670532 0x18ac442c4ad0f95) (w 0x11ba443c7bb0dbe 0x1b8c21b82650ed2 0x1d543a787590c86 0x13bc441824d110e)))) (q (q (q (w 0x183411b8886849b 0x93612686cd0d96 0x1ccc39687ff107d 0xeb40ef81b5049a) (w 0xbc41ed83550756 0x54169835306a2 0x47c090811b021a 0x21a40b0815101da)) (q (w 0xacc09b887f0fda 0x10dc25687c8849b 0x1a2434886250cde 0x5434a868d0cd6) (w 0x1ab2337c7d50fae 0x8c434d45ad8b5a 0x16b635985ad0f93 0x1d4c25688830f95))) (q (q (w 0x16b436387510c7a 0x20fc2d6872c907f 0xd541d583ad0d6a 0xb4c1a9835107b6) (w 0x46c086866f01b6 0xacc09b811f0242 0x199c43445ad849a 0xacc09b824d0b5a)) (q (w 0x1d1c1188884849b 0x1b0c3a186390e7e 0xf6c1d587770e52 0x19bc16983530606) (w 0x47c090811b021a 0x4dc12680d502be 0x8c43e5424d8566 0x12b420c86310b5b))))) (q (q (q (q (w 0x1cbc20c87108cdf 0x1afc20c86ba907f 0x1cc420c8712910b 0x1c5420c8732910f) (w 0x1b5409083de9113 0x137c0f8836f07ce 0x16cc2e684a50946 0x153c2a8850b0a02)) (q (w 0x10dc13881610532 0x1ffc39586350fda 0x13bc337867f0e5a 0x20fc44384ad110a) (w 0x222e0f884148aa3 0x1ffc39586d5086e 0x220c445488d8e5a 0x1c3c38686d1086e))) (q (q (w 0x16412d888d0832 0xf9409c840b062e 0x213c06183a707be 0x1544086815f02b6) (w 0x20fc44384ad110a 0x222e02c83e48aa3 0xacc12685511111 0x1064382424d826e)) (q (w 0x97a2a8c873082e 0xd4c3e981e500b2 0xea406d80d9082a 0x1af4085815f0186) (w 0x151412448738e42 0x16dc0af850301da 0x99c20a84a50186 0x18cc43986d303e2)))) (q (q (q (w 0x10dc25682310f96 0x1af438e87210e46 0x105627784170e3e 0x99c26f83c50491) (w 0x142c28185cb0a8a 0x7c425285b30b6e 0x8340fb43c589de 0x57c12d825f01b2)) (q (w 0x20dc237810b036a 0xf1436a867f0786 0x1cb421b8731095a 0x1afc39787170e56) (w 0x9343fa8551082a 0x11f426d43c3826e 0x172c2d183c30f97 0x16cc2db850b0a06))) (q (q (w 0x10dc39884ad094a 0x1054397872b0e5a 0x4dc12687f50aa2 0x47416988488787) (w 0x1643eb4849901e 0xea406d80d906a6 0x794424815f04be 0x12b41e286d50786)) (q (w 0x1cac3978717086e 0x19fc39686bf0e62 0x1fd42a884150dda 0x11ba126c137049a) (w 0x9840da84df1076 0x1e821e1c25904be 0x168c26f846f04c2 0x16dc28585030b96)))))) (q (q (q (q (q (w 0xf0c0f284a50b66 0xf7c1f283e705e2 0xf1623e84688787 0x16dc17885030b46) (w 0xdbc1d284a306a6 0x1cbc39884ad082b 0x1ddc3e284cc8f43 0xf123e2c6ed075a)) (q (w 0x1c1c169835305e2 0x8cc423483b8842 0x1f141d580d70c2e 0x20ec2cf850b0b7e) (w 0x1f5c16983530606 0x1afc1e18123024a 0x1e843978731095a 0xeaa2cfc4210e0e))) (q (q (w 0x1f340f082d3005a 0x92413586350d4e 0x7c437684ef01da 0x20ee35f872f0daa) (w 0xf7c1f3826709bd 0x21261818352908f 0x211c41d83a30f8a 0x140c2df85cb0a8a)) (q (w 0x12942d985b70a16 0x1e842cf86d503e2 0x195425684210e0e 0x1cb435f87310e5e) (w 0x20ac3d981370e66 0x9344108825105a 0x5bc2c584348b3f 0x170c310850307fe)))) (q (q (q (w 0x181c11984cd102a 0xd4418183550eee 0x1ecc1d683a306a6 0x192c20c86511056) (w 0x197c33084ad0c9e 0xffc26f43a38836 0x45c12b862104c2 0x7940f8864d0786)) (q (w 0x78c32444358836 0xb0c1d5458b834a 0x165c11384570186 0x16d4280858b0a72) (w 0x192c2778435094a 0x106c32f8661095a 0x48c135864c886b 0x1f3400a84df0c42))) (q (q (w 0xf74169805507ce 0x11bc178835310aa 0x168c2e88435036a 0x1944410882d0f66) (w 0x1984256864f0832 0x10d61d1841b0cbe 0x35c3cf82330c0d 0xb4c1a983ab0606)) (q (w 0x45c09280150c42 0x7c432683c30246 0x10d428185b7094a 0x2084416882b0f66) (w 0x193c32584190ca2 0x106c32f8661095a 0x197c25684150746 0x1944331865d0cc2))))) (q (q (q (q (w 0x20942cf84190836 0x4de09b824d1042 0x45c3e680890391 0x108c1f08829049b) (w 0x136c1f38427084a 0x198425685890b96 0x74423d865f0cc6 0xc3423c805108e6)) (q (w 0x10f420c86510f66 0x20ac416841b0c9e 0x14412643a3826e 0xf8419b8490849b) (w 0x13bc0f8824e8787 0x142c2a087a5082b 0x6d432f864b0746 0x11e40e883c301da))) (q (q (w 0xc34416843d08e6 0x1064328864f026e 0xe8e3d9882b0836 0x1054211c5090a91) (w 0x136c32684258ba6 0xf7400a83e70246 0x1541a983a505a6 0x6d41e180ed0746)) (q (w 0x11e4256847b03a2 0x192c330865f08e6 0x198c327830d087a 0x1ecc415882d0ca2) (w 0xe8e20d8419026e 0x221c213c4ad09bd 0x222431883ff04d6 0x43400a885f086b)))) (q (q (q (w 0xe8c20c82b30236 0x41c13586328a13 0x12b423d87d309ba 0xd4c391847305a6) (w 0x1fd42a886eb087a 0x105c09b85090fe6 0x9ac26f45098746 0x8cc266454987fe)) (q (w 0xeac0ba83ad0c2a 0x1f4c06d82d302ba 0xdbc2a48633020e 0x154439184ad094e) (w 0x7c41d184170fea 0x150428585cb0b7e 0x162e2a285030b6e 0x162c186810d0869))) (q (q (w 0x106409b80550a12 0x142c2e5818d0746 0x21a438944358a82 0x142620c8549095a) (w 0x220a2c5c8690c61 0x1c522cbc15b02ea 0x165c2c5850910d2 0x14261d184190566)) (q (w 0x35439182330c29 0x57c06182250a12 0xe8c20b84ef086a 0x142c2e581f1031a) (w 0x150c28085390a82 0x14261188712886b 0x106c20c841710a5 0x165e3dd88888b17)))))))) (q (q (q (q (q (q (q (w 0x167e18680870fb9 0x30c0ac81610b2e 0x4dc277858b044a 0x14429c81f1031a) (w 0x140421a87e30566 0x105c20c81b50a86 0x21c351458b8746 0x162c08d8015010a)) (q (w 0x1f8c1598051031a 0xe8c20b8419086a 0x165e119887a8b17 0x1524318884f0c26) (w 0x167c4448713095a 0x162c3f180ed0566 0x16fc2e5843500a2 0x105c09b85410a16))) (q (q (w 0x10d60c683a30832 0x1442cf82671111 0xe8c159818d026e 0xe9c44580148b17) (w 0x57c06d80d90b47 0x6341d182b30b16 0x162c13387f48b17 0x10d420a824701da)) (q (w 0x10560da84ef03e2 0x71404781770cdd 0x167c44487130da2 0x2c06c815f02b2) (w 0x105420c8137000a 0x23e1d182b3031a 0x5221ac84f0cdd 0x1442cf858b90b6)))) (q (q (q (w 0x63420c813702be 0x170e04783a30566 0x23c2e180db0b45 0x23e1d182b3031a) (w 0x54186808710bd 0x48402a811b0da2 0x106409b82b3011e 0x23e0c684150746)) (q (w 0x12b408585ad0c65 0x57a2d1c4170e46 0x71435245ad90b2 0x4dc20a808f0da6) (w 0x22c42f408f882e 0x15408d81c9002a 0x11cc0e883c30242 0x1aec20ac43d061a))) (q (q (w 0x1af4159818d0d86 0x106420b8137011e 0x1cfc20a408f8746 0x106409b82b30e22) (w 0x1c84047818d0746 0x11e2047c417011e 0x1cfc348830d087a 0x4dc39082b30e22)) (q (w 0x23c1d18419082e 0x644224843c882b 0x165c21a86128b87 0x136c2e685010b82) (w 0x11ec1bd83df07ce 0x1c4c256888508ea 0x11e418688890832 0x23c1d182b30b86))))) (q (q (q (q (w 0xc4c2c58415026e 0x11e418684190cee 0x23c1d182b30b86 0x19dc431815f026e) (w 0x11e41898419061a 0xacc09b808f0b86 0x1e3c2e544358746 0x9ac2a485d18492)) (q (w 0x434368863103e2 0x12b421a80ed0242 0xc3444288890e26 0x13bc15985c308f2) (w 0x23c1d18419026e 0x99c12442b3882a 0x13bc2e5850b0a82 0x168c36981f101da))) (q (q (w 0x99c26e4435882e 0x168c36984350a93 0x16b420b8723095a 0x11e423d831110c6) (w 0x19ec35e843d08ea 0x1fcc3fa85510dd6 0xe8c04784150566 0x14f2047c137082e)) (q (w 0x1fa40af42b38a0a 0x154419d87b30747 0xc441a94415811e 0x36c06c88630fca) (w 0xcec33f86ed0752 0x15402b8478886b 0x9ac2e884de8a0b 0x1f5c08388370c6a)))) (q (q (q (w 0x13bc40786d503e2 0x1ecc399867f0dda 0x42c36a453d81da 0xf44253883703e2) (w 0x17043e283ab06de 0x142c280857d0b66 0x1c5c39485cb0b9a 0x141429e82d301da)) (q (w 0x10d420a86ed0b86 0x1ccc39884ad0f66 0xbc404786bf0e5e 0xf4609b8551060a) (w 0x13740da847b08e9 0x1b543ff82670f76 0x5740b080ed0216 0x14f4169835307a2))) (q (q (w 0x105437685c30a0a 0x12b409b87b3086a 0x1afc39787330e62 0x137a253c551011e) (w 0x129c41b863504e2 0x14f4169835307a2 0x105437685c30a0a 0x12b409b87b3086a)) (q (w 0x1afc39787330e62 0x14f40438551011e 0x12b421a84150a0a 0x1afc39885c30e5e) (w 0x1bb409b87b30aa2 0x88a1e8c08f0e66 0x1ffc27784cb089e 0x16dc25287310e56)))))) (q (q (q (q (q (w 0x140428185bf0a72 0x15042a185450a16 0x23c27781f10492 0xd4a20ac08f0e5e) (w 0x12b439744a7861a 0x1afc20a853d8e62 0x43436a863504d6 0xf4404787330242)) (q (w 0x109426d441581da 0xf7409183e70daa 0x3b416983a50fae 0x1cbc35f87330a7a) (w 0x11ec23c81b50a0a 0x1084383830d08e6 0x1bb42e183d10caa 0x109609b8415011e))) (q (q (w 0x74421288390699 0x1c1c186847908e6 0x105432a84210b86 0xf4404786ed026e) (w 0x11cc0e883c2882b 0xf0e2e1830d08f2 0x10963eb80730bed 0x195435380790bed)) (q (w 0x10541e187070842 0x4dc376872907a2 0x14c23c453d811e 0xe9c0af454180a2) (w 0xf0c21087068afb 0x1ca437681370caa 0xf0e20a83d1011e 0xf442d1c3a707c9)))) (q (q (q (w 0x105429e83c302be 0x16b418988628b5b 0x105429e83c302be 0x23c376867f07a2) (w 0x1e42f9408f826e 0x133a09bc4190d46 0x4dc0af43c388b6 0xa9420c867710c6)) (q (w 0x17dc09bc30d0626 0xf4403c86a687a3 0x4dc33f886302be 0xe8a09bc2a50626) (w 0x4dc2a8833b086a 0x218c3f1815e8627 0xc4418984170cf6 0xa9409b85510676))) (q (q (w 0x106420d8650826f 0x1c1c21086548627 0x1ecc18683138626 0x15c08d842487a3) (w 0x139220ac3d1026e 0x6d40f144218956 0x14f601881e0884b 0x16b6277826510e1)) (q (w 0x10543f681610a36 0x43436a863503e2 0x1cbc35f80ed0242 0xf4415281370cfe) (w 0x13ac1cd8412882b 0x3b42d688448827 0x16ce0b083d1026e 0x1a9c2e0c1c503bd))))) (q (q (q (q (w 0x17461e8813702a6 0x174436a81f10b65 0x139a2d9c72f0d7e 0x1f9c0ae44138826) (w 0x15c33f88630b66 0x15441e882a5026e 0x19ea20ac7ff082a 0x1f8a2d9c677061a)) (q (w 0x16cc431815d061a 0x15c20a84170832 0x17461e882a5026e 0x17442a8811b0b15) (w 0x10642d9886302ba 0x4dc02b8415082e 0x16b22c5c3d1054a 0x1b4431885ad83e2))) (q (q (w 0x20fc090810d0b67 0x10640768551110a 0x4dc2c58161082a 0x105c2fa45d187a2) (w 0x174e2e8830d082a 0x16b436985c10d49 0x1c842e981770c66 0x3b42e8830d0d7a)) (q (w 0x54c0b08415082e 0x4de1e881370b16 0xf4635e82310e45 0xc344428231110d) (w 0x105420b813707a2 0x21a4040859e826f 0x46c0a98866882b 0x181c20d86168b17)))) (q (q (q (w 0x106c11886608b3f 0x47c2c545d18ffe 0xb4c00a458b882a 0x10541a9811f0236) (w 0xf0434a87011096 0x4dc20c87130286 0x1cc4118822f0ba2 0x162c35d45d38462)) (q (w 0x4dc20c86b90cd6 0x210430b458b8ba6 0x174c365858b046e 0x1afc20d864a8b17) (w 0x192a2c5c5d30b16 0x1c022e9c41b0ba2 0x21400a46158462 0x564090811b0392))) (q (q (w 0x12243f6805110c6 0x170c23c8473031a 0x19ac30a86b88cd7 0x162c09b808f0ba6) (w 0xaa421e458b8ffe 0x105c1e8443d8322 0x7222c5c58b0ffe 0x574043808b101a)) (q (w 0x174e0c6805510c6 0x56c0ac808110c5 0x1b4a2e9c18d0ba6 0x3b440686330b5a) (w 0xea41b6815f02ee 0xd4c1a782d3059a 0x1c842e9816110b2 0x162c20b86eb0d7a))))))) (q (q (q (q (q (q (w 0x122423c85510f66 0x1fcc21e8473090e 0x18d22e9c08f026e 0x41c30ac6d50b5a) (w 0xd4c16987d7101e 0x162c076815300aa 0x11e40c685510f66 0x1bb409b87f3087a)) (q (w 0x5842e9872f0d7e 0x1ecc21a833b0746 0x7221d1c5d30aa2 0x154043808b101e) (w 0x10d41d1815902ba 0x15443d985d30dda 0x11cc2448479031a 0x23c09b87f3087a))) (q (q (w 0xd3c166836c8747 0x63423c436d86a6 0xf9415384150b86 0xe8c09b8153082b) (w 0x174e20287fa886b 0x10243f5466f87ba 0xf7408f811b080a 0xb941d2841505a6)) (q (w 0x10d41a9834f0546 0x10d61d18137011e 0xe9416887ef07c9 0x17cc20c85f685a3) (w 0xeac17582ed0126 0xf9408f815100c6 0xb44244840d086a 0x1014239844b0582)))) (q (q (q (w 0x11e40c6808f0812 0x54609b83a30b86 0x1b9a1ebc3d70af9 0x5422bec6ed0832) (w 0x10d42be83a307ae 0x162c20c861482a3 0x10d441f888502c2 0xf84086812101da)) (q (w 0x16cc1d1813702a2 0xf840768121021a 0x4dc442883f02a2 0x10d40b083a30b16) (w 0x11940cc81f682a3 0xdac0e482ef04b2 0xb0403980850046 0xdec1bb84e3002a))) (q (q (w 0x122424383a50742 0xf840c680510896 0x54c23c847307ca 0x10d42be81510b86) (w 0x8e1d18137011e 0xdec1f2824d02fd 0xe8c3538089002a 0x1441898489105a)) (q (w 0x10f423986ed08f2 0x8c04781371056 0x48c1bd83e482a3 0x1dc0e4801502a7) (w 0x1bb40a8817f80fa 0x11cc244882d0746 0x11e40288313011e 0x4dc011882b087a))))) (q (q (q (q (w 0x179c028817e82a3 0xe8c0a8841b0c9e 0x11cc2448479105a 0x23c09b882b087a) (w 0xb020a8c0230626 0xb340bfc3dd080a 0x5441a982a3074a 0x10f423984870626)) (q (w 0x4dc04780231056 0x121c0bf40238746 0x11cc15183a5059a 0x20ac189843d06a6) (w 0x5461d18137011e 0xd4c0bfc57d0cd5 0x23c0a8815d0752 0x54601183a3026e))) (q (q (w 0xe8c09b817f011d 0x12240e4417f8046 0xaa4090847908e6 0x22c33584150ce6) (w 0x4dc047817f0102 0x8e0a880230746 0x5fe04488650d4d 0xf94153837b002a)) (q (w 0x144189882d0746 0x20ac21e815108f2 0xc4a126c1370046 0x8c0a8817f82fe) (w 0x1f5c20d864e85df 0xeaa1b5c82d002a 0xb04166834d05d6 0x2a41ee840505d7)))) (q (q (q (w 0xbbc1b5801306f6 0x11cc0288487049a 0x20ac189843d08f2 0x4dc1d181510046) (w 0x13043dc4023811e 0x10140e68137833a 0x5461f283dd0246 0x6743dc83990981)) (q (w 0x48c05481cd0756 0x123c273424d86f6 0x1da2177c0b304a2 0x188423785d102e2) (w 0x13bc20d865d0c96 0xe860118821104a 0x195423787b50ed1 0x9841d0872d0ffe))) (q (q (w 0x8c410882509de 0xe863d9808f081a 0x29c0fa84c105dd 0x1f41d082590156) (w 0x101409b81cd0396 0xc0c1a5824d07be 0x23c0da815105e2 0xc4c416882b0046)) (q (w 0x232053c7b306f6 0xeac17683490132 0xb041a5825f0156 0xc0c13d8063080a) (w 0x2174047840d02fa 0x96c189882b0026 0xdec09183df014e 0x179a031c7b306d6)))))) (q (q (q (q (q (w 0x1fdc112408d8836 0x19543da80c70532 0x1f404686bf0ffe 0x167c0f2826100c6) (w 0x48c42e825f04b6 0x29c009882b09de 0x18e18987b306d6 0x29e20687cd07bd)) (q (w 0x8cc06381490449 0x1ddc06883aa8293 0x3cc0a441518026 0xc4c03e808c8293) (w 0x58c0f88148811b 0x1cbc32a86d50c6a 0x2340a4c6bf0e62 0x1ecc41680a70b3e))) (q (q (w 0x19242778065011e 0x5442cf81490836 0x13bc181834b00c6 0x29c03283131056) (w 0x20b41b5801306f6 0xbaa031c08f0f66 0xf7405484050812 0x4c1bd806307ca)) (q (w 0x20ac3d9808f06d6 0x106c35340638626 0x18e0bf8062811b 0x1082046c08d0c91) (w 0x232053c4a308f6 0x18e18980630106 0x526260848f09c9 0x10140b1c12307bd)))) (q (q (q (w 0xb3416982c106d6 0x23c1a783510606 0x18c189882b0f66 0xb342e9881682fb) (w 0x3c1878353074a 0xa8c16685d282ff 0x16920e5c35307ba 0x85c272424d8b62)) (q (w 0x5260a4848f09d6 0x5260a4813703bd 0xbae181837707aa 0x77a177c1d103bd) (w 0x73e17784eb039e 0xdac177c02d03c1 0x13941cc83ab0152 0x20ac189806302fe))) (q (q (w 0x1ecc1ef808d011e 0x5241758347091e 0x20ac18987b30606 0x18c04681cf0046) (w 0x7340ef4149811e 0x20b40e7814902fa 0x23417582a502fe 0x1ecc415831300c6)) (q (w 0x13020a4c08f0046 0x964273817d841e 0x4dc24781cd0742 0xd441b381df036a) (w 0x10141ec82c1059a 0xa9417883030292 0x18c0bf882d0046 0x23c3d9882b0626))))) (q (q (q (q (w 0xe940e5408d811a 0xc4c031808d06a6 0x18e04787b31056 0x47c08d86850395) (w 0xea40af83a50546 0x105c33d408d85a6 0x16b431941378cfe 0x18c3e981070293)) (q (w 0x1b4c35e816101da 0x5220bfc4170e42 0xf44369817f0212 0x3b420b86bd0e42) (w 0x4dc407815d02c2 0xa8c03183a902be 0x88c159859a8293 0x21bc0bfc4ef08ae))) (q (q (w 0x1b5421b851b03e2 0x1cb435f872b0e5e 0x23409b880f0292 0xa8c011808f05a6) (w 0x18c1d4815f0586 0x4de16882c0811b 0x526151867f0e52 0x106433b870b026d)) (q (w 0xf7420284090292 0x18c047808d0aa2 0x1302046c3a50546 0xcb427584e5042e) (w 0x1c2c1ec82bb026f 0x8c0478551062e 0xcac09b414980ae 0x23c3f983190576)))) (q (q (q (w 0x21fc33341378046 0x52416982b3802a 0x15c09b811b0832 0xea40af82a3011a) (w 0xc443642d180c6 0x4dc08d82d10fae 0xea40af808d00ae 0x16b2046c0630546)) (q (w 0x18d43f681610a36 0x19fc35f872f0daa 0x18c086812101da 0xbae0f8824885a3) (w 0x13a427281d5091d 0x36c1d587970732 0x23c3fc80630046 0x10640a483510606))) (q (q (w 0x4dc1ec83db05a2 0x20720a4c08d00ae 0x52415942d190fe 0x18c02b81370236) (w 0x52620b86a4826f 0x10640a488690d45 0x36400a805903be 0x18c09b815f01b6)) (q (w 0x5402c81df0d4e 0x18c0af80db01b2 0x173c2d04149826e 0x52400682d08567) (w 0x4dc0af80d901b6 0x168c0af413780c6 0x1f5c20c881e8293 0x147c258819285a3))))))))) (q (q (q (q (q (q (q (q (w 0x158c2df84f50b2e 0x5fc29b82c90a16 0x8cc01981a50446 0xb0430982d705da) (w 0xeac1cb84090eee 0x19d400b84ef07ba 0x10dc38587090dca 0x7c41a984190e1a)) (q (w 0x151413282488067 0xdbc25485b70a06 0x18c421b81f10066 0x1064387870d0da2) (w 0x2214011808f09de 0x484076883f110e 0x46c16880db021a 0x15440318149023e))) (q (q (w 0xce046813706a6 0x98423d84ab09cd 0x16d41248469094a 0xcf428085430b42) (w 0x21bc111817f0a72 0x1c1c36a843703e2 0xcc396872b0a36 0x20fc0a480ed0242)) (q (w 0x4dc1a98551110a 0x18c011808f09de 0xd4c2be4033811a 0xce0468033054a) (w 0x2363a684370ead 0x13aa047c423048d 0xa9c1f241378736 0x171c2ba4149854a)))) (q (q (q (w 0x22c03d85ea82ff 0x105c20c883d0467 0x18c0a1802310a2 0x171c2b440238066) (w 0xce15682ff0ab2 0x2072031c4ad0e29 0x1ea2168c0870116 0x17142cc4087810e)) (q (w 0x29e053846885db 0xd4a17fc24d08d9 0x182400a43138116 0x21d42ac433d8c22) (w 0x21da1a3c2ad0002 0x56a0f7c1e703de 0x1f6c0c9434980da 0xf9419583de86d7))) (q (q (w 0x13c43c484cc8657 0x10ba1d0c4ad0733 0x15fc2ec43a38f16 0xf2e27883cb07a3) (w 0xbce17982f9068d 0x91623782450951 0xbe617b80f5079d 0xf56107821704ad)) (q (w 0xf5e02b804f069d 0x572202c48708e5 0x149c0c9441582f2 0x10d6103836a8843) (w 0x10f622e83630935 0x89222bc2050531 0x5e40aa44658f46 0x1e040a5446d80da))))) (q (q (q (q (w 0xf0e2df83c289df 0x89227ac45b08a1 0xd7c24d45018512 0x16e02e805a8a07) (w 0x10ca285c35b0865 0x17542eb858906be 0x166427a451b89e2 0x149e27885db0b8a)) (q (w 0x189a29bc5d909e1 0xfbc35a853984fa 0x173c2ec454587da 0x136c2a8c4f10b9a) (w 0x15a61af84308ab3 0x17aa2b0c5610559 0x5840ac457580e2 0x17543c3842c8afb))) (q (q (w 0x93c21185e08b17 0x155c29f459989e2 0xd3c015834c8a7f 0x155e2ee84f08057) (w 0xab22cdc79b09e1 0x173c29b455d8aba 0x167e12585438a86 0xab22d0c101079d)) (q (w 0x8dc305455f8abe 0x16963be84c88b47 0x522c5c58b09e1 0x218c0ae810700e6) (w 0x192431385eb0212 0x5840b581710f82 0x1a722d6c6a10cce 0x14e608080f50a72)))) (q (q (q (w 0x1ab22c0c58f0b01 0x1dfc35645278a4e 0x16ce05f839e8b63 0x1ad22a1c5430491) (w 0xf441e645b589ca 0xaa42e143d189e2 0x130622684c08b6f 0xdf20fbc18f03ed)) (q (w 0x6340e4437d854e 0x7360c681cc8393 0x6ba18ac2a50629 0xa8c16a41af8316) (w 0x12fe22684be85ab 0x123a18cc2a50631 0xa9418b448f8896 0xc6e152831a862f))) (q (q (w 0x1232248c44b0921 0x204168448d8896 0x5f6226817c85a3 0xb2a0ddc1850375) (w 0xa7418042cb8536 0x118e22184628603 0x12e225dc4470975 0x60c0d444b9888e)) (q (w 0xdd614f83748353 0x6aa0dcc1850371 0xa6c16441ab8306 0x10e60c484388593) (w 0x5a221dc1890875 0x107c3b541698836 0x171614487b68b87 0xbca2e6c41b0f61)))))) (q (q (q (q (q (w 0x13ec000429d853a 0x13ee27e800085e7 0x227bc4f70001 0x147c0c9400189f2) (w 0x13f6290819289f3 0x64a28fc5230325 0x14d410441938a4a 0xab62ad82ac8413)) (q (w 0x822278c5e109e1 0x163c28a42098b9e 0x14862e385628a2b 0x14ba291c5c70a55) (w 0x17242b545258b8e 0x13de2e484f68a57 0xab227ec5c909f9 0x16f400042ad8b92))) (q (q (w 0x147e2de851e8003 0x64a297c5bd0ab9 0x161c2b341938b52 0x156e2c385768a6b) (w 0x157a179c58705e5 0x153427d455d8b0e 0x62e0c5801489f7 0x520c8c1910029)) (q (w 0x63400a41818302 0x63e0c78014831b 0x520cac1950029 0x191c00a454d8d06) (w 0x158e34480148abf 0x522b3c6910029 0x1a5400a456b8c4a 0x161e34680148aef)))) (q (q (q (w 0x68a00ac5e90029 0x340d14007800e 0x4600881a2801b 0x10e20d1c6730345) (w 0xa8421d44398542 0x10e622084388877 0x5f221dc4410875 0xaa40c8417d8726)) (q (w 0x60633881808323 0x68a2a6c6f10a99 0x193c2af41a38de6 0x158e37b85628abf) (w 0x15aa2b3c6fd0acd 0x1c042bb456b8c5e 0x161e37c85868aef 0x173200ac5f10029))) (q (q (w 0xa4c265458f851e 0x1e0c3fe85bf09ba 0x1c0c745a98a6e 0x1e0c1e145bd801a) (w 0x171e13282988787 0xdaa2e4c2df06d5 0x1e0c2a745cd88be 0x155c12683c48b9f)) (q (w 0x17560a686488ba3 0x175e27481d5091d 0x126a2e8c5d10d5d 0xdcc14e459b8b36) (w 0x17662a884de853b 0x12422e7c5cf0531 0x11cc23c85db83a2 0x1786014818a8bbb))))) (q (q (q (q (w 0x20722f4c07302b9 0xf5e1ed83d70056 0x13921edc48306d5 0xc342ee45d78bae) (w 0x12ac25685b48bbb 0x13ac10b84c08b6b 0x1514275421789ca 0xbdc1e5454587ce)) (q (w 0xb2e00e82ca8797 0x18261af83430eba 0x1aa4308c4b10841 0xf1c25146158cca) (w 0x182417b84390c2a 0xab42ae85650b26 0x1aa424d845b08c2 0xd7c1f483eb0d3e))) (q (q (w 0x177c2b887df1086 0x16c2304c7830b56 0x1acc304847b0b6a 0xd7c2c5461587ce) (w 0x1a8c30a86a68b17 0x1a8c35386b10b16 0x1f2414c46158d4a 0xf9c35984eb04c2)) (q (w 0x189423d86088c4b 0x10ac35984f10aaa 0x103c20882c08c13 0xd7c2d68430881f) (w 0x1a8c208c5df0b1a 0x1a8c30483b70c16 0x1ad435886b30d4a 0xf4a304c6a70c2a)))) (q (q (q (w 0x5cc14c4615848a 0x132c22d84388c4b 0x10840fe8201094a 0x137c241855d0b26) (w 0x1ff41d983af09b6 0x14dc2c588430ee6 0x12b43e584ad0fbe 0x18be29b87fd07da)) (q (w 0x1822323c5ad0c15 0x1acc31783c10676 0x1826354869f0cca 0x162c1db84110c15) (w 0x5cc32344118d66 0x182630486b08b17 0xb2e1a182cb0681 0xe82317c32d062d))) (q (q (w 0x160c2014647852e 0x28c1ba452f8a5e 0x10ca051c4a50946 0x1acc358835f0c8e) (w 0xe621bac5df0b1a 0x177c2c68433052e 0x116c29a82ca8b07 0x5c4297831f0842)) (q (w 0x16d423d849b08c2 0x1a7c35485830962 0x16bc2b883e70cca 0x16341af84330aae) (w 0xa5c43c42cb8bbe 0x1acc1af84330596 0x177c2c687df0ee6 0xb2e358860906ea))))))) (q (q (q (q (q (q (w 0x132c210822d0d35 0x1f7c3b986ad08b6 0x1aa41fd84ad0aba 0xebc1d986650d3e) (w 0x1216193848486eb 0x119c29ac45b0936 0x160e359869f0d52 0xc7e193831f08d1)) (q (w 0x20140bf86110145 0x1abc21b831f0aba 0xacc2d786ad0b06 0x1f7c29b85571086) (w 0x199434f86a906ea 0x10a41d783b30c12 0xb2e35886b30596 0x10421bac4ff0b39))) (q (q (w 0x12b43e542cb8596 0x167608b82588823 0x96c2dac20d03ed 0x154c14c460984be) (w 0x12d425983da8aa7 0x137a259c4e109be 0xb2c35344b5898a 0x11cc0e084908597)) (q (w 0x157430841c188f2 0x102c20382c089bf 0x11e419b85da8c23 0x14c40dd45db88e6) (w 0x1e2c218451f8a3e 0xdbc17880a68a63 0x722053c3df07c2 0x11cc23c848b00aa)))) (q (q (q (w 0xe5c19887608917 0x122423b84ea872f 0x1226133829888ef 0x7da183c3070809) (w 0x101612b825b015a 0x13ae27c85250371 0x14963ef88430945 0x18540db837309f5)) (q (w 0xfa42a285610d3a 0x199434f86a907d6 0x1516234847b08de 0xf7214ec3710539) (w 0xb0230ac337065a 0x9bc27f46478662 0xce02480328ccf 0x12603282d10ba9))) (q (q (w 0xe8a168c1d10391 0x1c440e45d58b16 0x7fc25d407180ee 0x1e5203bc4a30952) (w 0x1221cdc39b0726 0x5f427644bb81da 0xf841bd84ba8cd7 0xf5a25dc30d0f2a)) (q (w 0x1e541f083d7815e 0x2e40594673861a 0x842b282c88cef 0xd842578453055a) (w 0x149c2d8845b06c6 0x1ab4165869f0d52 0x137a33dc7df05da 0x16c41b18361095e))))) (q (q (q (q (w 0x137e332869f0d52 0x1a9a2b2c2ad0ac9 0xd841b545d58baa 0x199434f86a90862) (w 0x16b43e484cb0962 0xecc3c185890b7e 0x116c1db860b075e 0x1ac435385d50d5a)) (q (w 0x126426745ad8d66 0x124c16184508bab 0x16e425c467f86a2 0xd8c1b546838aba) (w 0x48c024468586c2 0xc441a7468981da 0xb3c188c071103a 0xb3e038836706a2))) (q (q (w 0x1c416083050edd 0xb3e35586a1059e 0x1a3622980210591 0xca348c785099d) (w 0xacc2d7846b087a 0x10dc29b85570ba2 0x11f4165869f0d52 0x1772019c6ad0d5e)) (q (w 0xf8408b85b70916 0xfdc1f38033061a 0x1a941ff862707f6 0x1a9c2d686b507da) (w 0xce35882cb0d46 0x1a6a245c1b708dd 0x1c4426416982d2 0x5ec09f40718622)))) (q (q (q (w 0x5343058539016e 0x19403d864902d2 0xe7c3bb85a280f7 0x16c422d84ab099e) (w 0xb041bc80bb0d66 0xd3c1a88305059a 0x1aac350807100f6 0xfbc313803307ce)) (q (w 0x1ab416586a30b5a 0xd542ef85070b7e 0x1e0c2c485eb0866 0x84228407b8d4e) (w 0x11a42a2849308a6 0x10dc26f8077078e 0x177c2c086ad09a2 0xbb429b88810566))) (q (q (w 0xd8c2ae85b90fbe 0xfac1f4869f0d52 0x1aca03bc5ad0d4e 0xf4c12784a10cf6) (w 0xd3c27d82f10082 0x5342e180650032 0x41c076869d0c92 0x1c403d809b021e)) (q (w 0x17ac2b080770d5e 0x1f44219835506c6 0x14dc2c485070b02 0x1a7c35487830bbe) (w 0xfa41f580330cca 0x1a9c2d683ef0c4e 0x1a9435882cb0d46 0x10a41d9853480e3)))))) (q (q (q (q (q (w 0x1ab43c185ab0d66 0x134434f86a908ce 0x16b435386a507d2 0x10dc29386b280ef) (w 0x116c359407b8d5a 0x1484164802108a6 0x1aa403d82db100a 0x16b41f483eb0d3e)) (q (w 0xbb421b82cb0d4e 0x1dc35786ad0fbe 0x1a94358803300e2 0x1de2df84c880e3) (w 0x192203dc5a50865 0x3b4024814d0236 0xd5433f404980ca 0xbb4219804908d2))) (q (q (w 0x1f7c2c485070566 0x10dc3c185df0a6e 0xf7c3ca82f10d5e 0x16b41f386a707ba) (w 0x1ab403882cb0d46 0xd541eb40498d62 0xacc4408433014e 0x10dc3c185370b12)) (q (w 0x1474344409b8d5e 0xe942c881c906a6 0xf8423c84330a0a 0x19cc186847706aa) (w 0x1a8c2d683e70d4e 0x16dc01980710596 0x1a9c024809b0092 0x1c401985ad07ce)))) (q (q (q (w 0x1ac435682cb0d46 0x160c28b84ba8093 0xb0416782d706da 0x72412984e90736) (w 0xf8423c8505015e 0x1e54186830708ee 0x13441f386ab0d42 0xcc03882cb0d46)) (q (w 0x1a9c21485b70d5a 0xce2d68049070e 0x28c261868d08a1 0xecc402852102fe) (w 0xc7c34f86a90d66 0x1f7c159888105da 0xcc35784370a6e 0x1c416583c10d4e))) (q (q (w 0x1241c386b10d5a 0xaec24740338b5a 0x1dcc2ea84328093 0x1c62ef87df0b1a) (w 0xce353858b0065 0x92a04dc5cb0965 0x3dc1e640a78a8e 0x5a603c869a8177)) (q (w 0xfbc366827d0c51 0x5dc2f642cb87da 0x1aea183c629059f 0xe2c101431186be) (w 0x4be098812f064a 0x17b2098c1070f31 0x8dc365420380f2 0xdb60e2825e864b))))) (q (q (q (q (w 0x4c21c5c46107b5 0x3f427d41318212 0x9bc14c439b81f2 0x4841f2426f846a) (w 0x96c106825e873f 0x440068798878f 0x45c12d43d78d86 0xf5e00383d688ef)) (q (w 0xf8a259c07503c1 0x71412d44bb8222 0x137e10684e8899f 0x145e1f080af07b9) (w 0x57a293c08b06a1 0xca418c42038406 0xca629383530633 0x1e6229cc08b0b81))) (q (q (w 0xc522a2c11d0232 0x151e23c8475065a 0x177a1ebc6c307ad 0xedc36545838516) (w 0x164603e81e08b17 0x2b612d80ad04ad 0x7da2d1c5d307bd 0xf1439945a5841e)) (q (w 0x36408d815e8b5b 0xf841c886468b5f 0xd421c8c2e507ca 0x36440943198632) (w 0x16e60e186088b63 0x17460c6818b03c5 0x174e15182a50625 0x3922eac0db02b9)))) (q (q (q (w 0x47c40545dd816e 0x11e416884728bd7 0x189e06c815885a3 0xd3a323c0d90679) (w 0x56a1c8c3530722 0x15941644649823e 0x7c411145658536 0xa8422088768ccb)) (q (w 0x19ee25684ca8ce7 0xa340f38269048d 0x19fe21b84a4851b 0xcb623a832d08f1) (w 0xca344c35f0be5 0xd7c1a1468d8ef2 0x99c04784f08d2b 0x6e41798532811f))) (q (q (w 0x3400385668373 0x46c404469d8e7e 0x76c02785e08d3f 0x96c05685e183be) (w 0x14a614585288d43 0x1964003800d0abd 0x57a351c6590022 0x95a352c0cf0232)) (q (w 0x5e42f446a78422 0x9ee13d84048d53 0xf94195808b062d 0x4de09b84c08d57) (w 0x13a42738337091d 0x13a60e8848e866f 0x52356c08502bd 0x1abe042807f00f2)))))))) (q (q (q (q (q (q (q (w 0x12fa105c20b0d4d 0xfbc3214137826e 0x2140f044bf87da 0x1ad617b83408d4f) (w 0x189a37bc1070c4d 0xcac18b46278232 0xa242f6431787ca 0x1ab606d86ac8657)) (q (w 0x6341bd86ab0b5d 0x70c09081490d5a 0xa243e345af838a 0xffc39246ab810a) (w 0x1b12390c4bf0c66 0x9dc12b4761886e 0x1de4355815a8ed3 0x151e0e285468ed7))) (q (q (w 0x1de42a282ef02b9 0x1dac3bc86ab0512 0x1aac08c815a8d57 0x1aac03c832a8d57) (w 0x1c8441b432b8ef2 0x12ce0d684b28d57 0x762195c32b0a51 0xbba390c1ad00ea)) (q (w 0xc842e442ef804e 0x137426d849b0402 0x172608a83e089b7 0x11da3b5c03b01c5) (w 0x148427c447784fa 0x177c2b883428a43 0xf3a3b7c41d05ee 0x11f42cd477d85ee)))) (q (q (q (w 0x1e061f686528b37 0x155a3c2c30d069d 0x76a3c3c4370f26 0x20c2028c1e100a2) (w 0x1ed42f3407f80fe 0x33c069879883b7 0x1e2e01881ae8f13 0x16f22d0c41f0b41)) (q (w 0x34c35445bd8022 0xbe620e82f88d53 0x160a20fc41f0f5d 0x62433945838836) (w 0x1a0e22386828ce7 0xf6a0dcc1850371 0x110c1c543db888a 0x23e143808e8717))) (q (q (w 0xc522e6c4430b99 0xc56239847500b2 0x107a2dec1a30b79 0x106434a428f851e) (w 0x15a620c8568883f 0xf2a2dcc00b0b71 0x22c19443cb883a 0x4287806a8653)) (q (w 0x1a5621b84528a1f 0x1d6a3c7c30d0721 0x7223c9c74f08b6 0x72623a847300b2) (w 0x118a3cac52d0351 0xcb4248437586ea 0x116c3ab446388ea 0x116c3a944918e96))))) (q (q (q (q (w 0x442bb47978e92 0x1e6e3a18007001a 0x39a3cfc2f708dd 0x2e605c80b3071e) (w 0x1d1a1c7c0a90251 0x1cfe3a1873f095a 0x15dc3ea84ad0d39 0x1cfc003800d0022)) (q (w 0x62e008818a8d3b 0x86a0c9c1930a95 0x132a10dc3950726 0x714350439388b6) (w 0xa9415881c08a97 0x3bc27d41c18552 0x45c1f040ef81e2 0x4de09b84e681e3))) (q (q (w 0xcdc09b80490981 0x1e5209bc2150093 0xbc41f2421589fa 0x15462a884268983) (w 0x96239fc1f10449 0x36c323474784ee 0x1e560de80ac8c8f 0x1e8600880070319)) (q (w 0x1c723d1c0f30c65 0xbdc38b47a5886e 0x4043d147a98e0e 0x4400387d68f47) (w 0x1c00a47af801a 0x19923d8c00d0022 0x7340ef4665850e 0x1882014c0030052)))) (q (q (q (w 0x1eba3d9c0f70202 0x1c2b147af8e52 0x1cde39b800d0022 0x150a3dac2870aad) (w 0x59c14c4543850e 0x35c0c647b7845e 0x29c1e747b981a2 0x1eee1fb855c814f)) (q (w 0x158211bc2370c49 0x142a3e0c3fb07ee 0xfec3dd450b8766 0x1f1600f81aa8f77) (w 0x13fa3e4c0230f05 0x1f43c2422d845a 0x1f3603c815a8f97 0x1f5627c85230355))) (q (q (w 0x11aa3edc3ef0a61 0xc3428b47dd849a 0xebc1d983da8fc7 0x1f9e04481e08fcb) (w 0xaa1a4c1090691 0x3f4279402b861a 0x106c0b585ce81fb 0x23e011808e8837)) (q (w 0x1fa614c87c90a9d 0x150a3f6c58d0ad1 0x32c27947ef8046 0x2ee1f780ba8fe7) (w 0x14da3fac52309f1 0xa1c3e447f78046 0x13c601184f08ff7 0x1f6a175c28705d5)))))) (q (q (q (q (q (w 0x3e407e47db850e 0x3f606487f281f3 0x108421c84b10949 0x1541c847f38b26) (w 0xeea2a0c4790a82 0x11ba1ddc2ad0af2 0x202621b85370566 0x202e22882db0991)) (q (w 0xa62407c6af03bd 0x8c431448138462 0x1d6c1f68722902b 0x42898104902f) (w 0x6940f080328003 0xfb42fa410580ca 0x64e0c982728a27 0x9c4318427383fa))) (q (q (w 0x208611584f8903b 0x603380690001 0x1762412c08903c5 0xc9430645d987da) (w 0x343d043259106 0x3409447a18346 0x8c42f641298022 0x11c431748298c02)) (q (w 0xe74060462f80b2 0x144c30140a5814a 0xe763c086628183 0x4a63d0812904bd) (w 0x144e1fe83f90ac1 0x13ba3c0c26d09fd 0x110c264482b8202 0x8c42e7482d888e)))) (q (q (q (w 0xf3a2e7c6610c96 0x14dc298857f063a 0x17c0a0483187d6 0x4a62de81288283) (w 0x1ada41bc6670f81 0xa040a048398202 0x101c05f813c8283 0x101e28880cc8503)) (q (w 0x20ee089810f0fad 0x179241ec1f10a85 0xa741e6483f82e2 0x1cc0aa429d879e) (w 0x11f4387484181a6 0x205640a8640908b 0x1e6a284c5090d75 0x11b21ebc3d70462))) (q (q (w 0x1ba41b5446d8212 0x4f233cc7190cf2 0xf8a0e9c28503a6 0xfbc17c428587ce) (w 0x1ba636e862b07c7 0x211e36d83930dc1 0x212e371828f0cc5 0x181a0e4c44b0391)) (q (w 0x1c4a303c16b02e6 0x1b82309c613076e 0x17e43d843b7876e 0xede1db860e8f63) (w 0x10bc218835f0c25 0x184e42587248c1f 0x212e37181010e49 0x340d180070315))))) (q (q (q (q (w 0x62e23e8558800f 0x200a0d1c18d08f1 0x1b432448038212 0x206040815e8c93) (w 0x191a052c2190149 0xa1c124421981aa 0x92e143824a8493 0x91a127c287049d)) (q (w 0x107435a4247850e 0x2ee20b80ba8c8f 0x1eda1a4c1770691 0x106428546b58512) (w 0xdd622183748833 0x29a275c18509d5 0x111424240a7850e 0x142e1438598890b))) (q (q (w 0x167a0f7c18703dd 0x14a42e74599850e 0x173e143873e8b3f 0x106a39fc41d0ef9) (w 0x105c2ec441b8516 0xa7620e829c882f 0x10762fa83ef0bc9 0x158a0e8c1d10f41)) (q (w 0x11f439645d9886e 0x1e861a487d68efb 0x1e4e34883a10f25 0x1a820eac1d508c5) (w 0x12420e0c1c50382 0x15923c9c6910f26 0x1592229c4530042 0xf6c26d47b7895e)))) (q (q (q (w 0x2136079824889b7 0x1f3c39f485184d6 0xb0c27a47cf8ad2 0x118e0c6846290a7) (w 0x10521edc20107b5 0x176c28b441580f2 0x174c2e845db861a 0xb343f082c08ba3)) (q (w 0xb4618682d0859b 0x50409f827f0021 0x2dc01c803b081e 0x2c00785e08283) (w 0x5ac310427f80aa 0x5ac32845d382e2 0x215620683de8c43 0x157a42cc16b0cb5))) (q (q (w 0x1e4300485b82d6 0xe040fd836a90bb 0xe8c418854306c6 0x3dc3ed80bb0532) (w 0x1e0c2a7826507de 0x2ee14385df0b02 0x15da1c0c40d0c81 0x12a22a1c119023a)) (q (w 0x137a3c1c1870312 0x1fc40d1420f841e 0x137e0b985e28347 0x19622f1c1710ad5) (w 0x67c0e4485f82d6 0x22c2e841c98892 0x15d604185748ba3 0x58a173c2e705a9))))))) (q (q (q (q (q (q (w 0x36c2f4416386f6 0x218e06a84148bd3 0x6560c8819508c5 0x7840e681970f15) (w 0x8c08083cc88c7 0x18863108706879b 0x185a432c16b0e59 0xa1c244486782ce)) (q (w 0x194e0b586528913 0x181232ec8650cb9 0x9ac053416782ce 0x186a135c02301ee) (w 0x31c3b2461b82e6 0x17da063c0230d6a 0x1ff425a44df89be 0x8c29b83a30836))) (q (q (w 0x14de3298716896b 0xf120b3c16502cd 0x186c39643c585ee 0x18d40b286548c37) (w 0x34407145d38ba6 0xd7c3284653816e 0x1c5235ac0230a62 0x6342f04765903a)) (q (w 0x1a322f0c113021e 0x2114235468d8046 0x1cca40ec7150e1e 0x8c019477d8efa) (w 0x211608586ac8067 0x632432c57f0fed 0x98435048698386 0x5ac330486d8532)))) (q (q (q (w 0x5ac325486f8e62 0x219c32a48718d7e 0x8c1e848678c0e 0x52e011814a87a3) (w 0x10ca0a7c023029d 0x8c21744338046 0x536011814c885f 0x10c21e7c023079d)) (q (w 0x8c21644318046 0xf4e01183d2885b 0xd021a1c0230685 0x8c1a243418046) (w 0x20d60118834868b 0xe821d1c0230745 0x8c23243a18046 0xe66011839888cb))) (q (q (w 0x1f7a2d4c0230b51 0x8c2ef47df8046 0x155e01185568bbf 0x13ba285c0230a15) (w 0x8c3c644ef8046 0x166e011859a8f1b 0x14923c3c0230f0d 0x8c03d45258046)) (q (w 0x14c6011853080f7 0x15623bfc0230efd 0x8c2a845598046 0x29e01180a68aa3) (w 0x1f6a3dac0230f69 0x8c40447db8046 0x167e011859e9013 0x20c2082c0230209))))) (q (q (q (q (w 0x8c2cc48318046 0x183e011860e8b33 0x1e4a41ec0231079 0x8c1e147938046) (w 0x62e011818a8787 0x146a348c0230d21 0x8c038451b8046 0x20ae011882a80e3)) (q (w 0x9aa011c0230175 0x3dc05340bb87ea 0x49e093814884d7 0x15820eec1dd0065) (w 0x10c21d8c3b1076a 0x13ea1dac35707d6 0x15b421840c5818a 0x564083856687eb))) (q (q (w 0x18fc2ff846d0d52 0x197c0b9861d02e2 0x159a2b6c16102d6 0x15b406780d30692) (w 0x197c30e863f0bfe 0x34e0b5817302e2 0x159e09e839701d5 0x15b607183970131)) (q (w 0x26a30ec51d09e1 0x26e14382670f92 0x1cba31fc7fd0fed 0xd7c21940d381a6) (w 0x2094041818e8867 0x63e18c83528107 0x53218cc4370ea5 0x15ce1a185730a3a)))) (q (q (q (w 0x197e36a85c70c69 0x1afc30b882f018d 0x20961f38430818f 0x12ac26a84e70e29) (w 0x119226ac26108f6 0x18fc26e482f83e2 0x21d629487f690e7 0x4f217fc2ff0aad)) (q (w 0xeb41d14877816e 0x21fe126855690f7 0xcda439c47d10e5 0x7da442c2610956) (w 0x71443648878162 0x9dc1ea84e69113 0xf562b885de84ef 0x3ba17fc2f705fd))) (q (q (w 0x3be0a6814f0196 0x13820a7c2f707a5 0xcac35b463f8c7e 0xd642b0432b850e) (w 0xa1c1d1488b86ba 0x3642dc8798911b 0x1514400888f81b6 0x224e17788009123)) (q (w 0x1afc306858b0f19 0x14e409587ad02ea 0xc429384a706aa 0x224c00280030f56) (w 0x22c177815d02c2 0xffe1ff85308257 0xa60f081cf0051 0xa436683ff0d7d)))))) (q (q (q (w 0xf641aa810d0c52 0xc41a98527031e 0xc35b81e1050e 0xbbc0ae81611126) (w 0xca2014c12b0116 0x4ac01481210a7a 0xa604580031126 0x118c02a83a90101)) (q (w 0xa4448808b0f4e 0x7840cb81ae80ab 0xd4c02c8081839a 0xa4448808b00aa) (w 0x1ada02ac08b03be 0x224408d86bd0fb6 0x5740b081310c52 0x1e9c0e387990152))) (w 0x1afc045802900aa 0x12b86aa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14955417426364607916704153666395979791),(3,1026919682631073959),(6,1026919682631073931),(8,1026919682631073939),(10,80274013634694),(17,247617327665806401165731299357),(20,932341340804538422),(21,1058466322915647623),(25,1425470),(36,1139539361203126444),(37,770203506942501000),(40,11745411211),(42,1053956124003524662),(45,61057026490673648194666635),(49,9298086821201158496334),(56,4464548963384239259680),(59,1855549574715605080),(61,36574286156395326617550880),(63,102816082550923),(64,70729023424475179238113414),(65,512565815771121345115649622159),(67,932333094467477639),(70,8053940323),(71,68723436568618),(77,309521583517151596751792594978),(81,111838108835827811588194388),(82,134700644655253),(83,27808651491857247890653210),(86,103366643761299),(92,527418073891008798754985894024),(93,4612095886679368613917),(96,1135026962529263709),(98,1012654900665982928595003195398),(99,539789010843633348454650216479),(105,933921),(119,67962582217077293945117595999240691726),(120,990912328102273181),(124,117570471193471488694116358),(126,117570471175457090184601610),(130,4161069071),(147,986395533261389980),(148,564566551271195428713596698780),(149,7711671364151397277750),(151,25942769225122153660684405521167855158816384720922),(152,716158662817660982),(155,9335156011861217321132),(160,42041460236456695129922967692427534473),(164,14698438810),(165,10551816850933027127318),(166,10551816850933027127310),(167,12765628834200420999194),(168,8412661165696778182803),(169,120410080764051),(177,120960977428627),(179,85772107784223),(180,87420906364982),(190,16443400371),(191,3187027),(192,80273610948643),(197,563013732277125182),(198,873792345753075846),(199,8634058125027579117706),(200,124804368777350),(201,37480390031619712922959900),(202,9298217465724473000070),(209,581900130890490747562029564038),(212,161631833481222),(213,161635054706694),(215,11275657350),(220,2435231450148756340742),(221,163834346430474),(224,1135036311331627183),(228,129207985717422),(229,76472970792326687863947406),(232,1067478468093370536),(233,5111711970866114490478215791067284),(234,9298226495469085237418),(237,10604380193),(238,93469629595710),(247,30225580726326077035724806),(251,12081062034),(257,788217356300238902),(260,126034796609696959604080660),(261,102816753819818),(263,139102986346675),(266,3689592037711708176390),(267,139104060408020),(268,87421308977176),(269,7859263338288086687922),(278,15089981642828732096546),(281,13892837519),(283,11806461196059500052505),(285,1515672),(286,118760544583763),(290,7505387856700126030729720984199195),(291,1414163272303001642),(292,1414163272303001626),(293,1414163272302936090),(294,3481963),(295,1414162721943142426),(309,27808651491857247890653213),(311,11806479223652149010464),(313,37480390031619712855851036),(315,1139540460647653546),(317,1139513522142945450),(319,11745321099),(320,66196547657538609962229900),(322,986403780672307293),(326,11585118260682304167978),(327,10551947470165694996494),(334,57491443542417847953778846112267059206),(342,14499591248083033849922),(345,3416427),(356,1468216364308684806),(357,6973711486325084610614),(358,626466576730749234180510990490),(359,88521357631542),(360,71032730817082911062605962),(362,113263121064070),(371,128106930692230),(373,11585073225236054728730),(374,3449191),(375,11745288327),(377,14942159955973048975366),(380,104576031414278396255133725),(383,3984978655114472964138),(384,12175328513094859710474),(387,88521356787740),(392,113256207884342),(393,932356186829086879),(394,8707921672962785788108),(395,8634062630277010899082),(396,1053908291220725859),(397,1053962173398212746),(399,1630361895557636173),(402,1245241),(404,70730204160225930347012234),(405,10737934390),(406,129207784546474),(411,1139544861848338604),(414,684627416971264024),(416,1504246261309063238),(417,1504246261309063182),(418,1504245711217672206),(419,2028448957264014187361744988487686),(420,87421711687819),(437,30226244885683271100694562),(438,1058448728716075162),(442,4427691511731091570722),(446,119860996235410),(448,1139532216457429020),(453,309521583849251543470790049826),(455,8043492070650799120522),(456,68916852324294334302339214),(457,1693419988130259000),(459,1026942225639678146),(460,544999332492329016),(461,123615100291544634567647238),(462,9298140884736309698590),(463,986403780672577695),(464,4612231017210124419128),(465,436899747295903776),(472,123314123386405014953541657),(474,12986944727088460570656),(475,837753100084912186),(477,297135835857880420980431011864),(481,544992185666748472),(482,13356005718149586182223),(483,102816485294234),(485,3948017612972844769342),(486,12765561280206010277919),(487,1558296054712582170),(488,414381199000584218),(489,1558295504352788506),(490,2744382),(491,98967590600761),(493,309517956149306867214144970786),(497,104576031436796394391986205),(506,1508759207657734176),(511,4612122911575868964893),(514,103366643843242),(515,14462490561363849658374),(519,9335079443521531822237),(520,14020088512500852416604),(521,9335115470669551730844),(522,788217356233130129),(523,4612208489316584243260),(524,12987052816778052313120),(525,53330340937759),(526,981870490338205789),(527,1504255607157899278),(528,222108060123170),(529,3547451),(530,96218408665131),(531,14020088512500852293692),(534,1585320401323098192),(535,1585320401323098144),(536,1585320401323032608),(537,1585320401054588960),(538,289708195437664667597495836706),(540,194620672491619),(541,194621209395299),(542,1657384043413250121),(553,59485062437019639940388342522091995207),(554,1612355193964904486),(555,11806443162419402809376),(562,279253966913945622),(566,5866771764703841624203),(571,1139531114798727325),(578,37480722275694266527842370),(580,1441220604195176480),(581,13355924648406880313355),(582,138554371817676),(583,130307833036972),(584,933993),(601,96218610016391),(602,309521583406471126811574272031),(604,13724918087124272185396),(605,8117553796212875042963),(607,1134992874514653275),(608,120410617364555),(615,1058449279075868826),(618,927805851984052285),(621,34714767393885933318021884050347961804440849514530),(623,10201727009),(628,130307833036971),(629,450391852064268298),(631,279240771163602966),(632,3539006),(633,14351864145614343323654),(634,1612355193965133894),(635,14499438098204019736582),(636,213311967100962),(637,15089733908562725388294),(638,216060746170402),(639,224856839192610),(640,1396146674501828630),(641,1657384043480358991),(642,129207784136843),(643,3514655),(644,13825065017),(645,32438948806682),(647,23576488605835282509545478),(649,123314123386407213708361757),(650,3514653),(651,120960977551507),(652,114363102470286),(653,436897547668668448),(654,3547423),(655,3911160132179350274058),(656,179776862453794),(657,3186983),(658,522480785270915134),(660,1294399),(661,3219787),(663,2515266406971510306941989988876316),(664,436899746759032864),(666,500916249595990120877827675837286534676546),(667,119857371365409),(669,3449143),(671,3547447),(672,581900735574761486513669161099),(673,842260551895662712),(674,842260551895662646),(675,71032730812578761746538634),(676,1711436585663037499),(677,1058452577677959343),(678,80273610948709),(680,4612231017210392854588),(681,36574286156376083284820000),(682,3547457),(683,3473470),(684,563013732344234046),(685,3318099),(686,14942313105852063088706),(687,711649014735487006),(688,15052993570294320398402),(689,80273610948710),(690,30226244894692669781499910),(691,310372248648528833011484091986929035346056),(692,1585320401323024416),(693,702641815480746012),(694,37887480772761607317813633261193232520),(695,3481935),(696,3514703),(697,198094285300995596590237564942),(698,13892706443),(699,80273610948728),(702,87421510402081),(703,3416411),(704,3514715),(705,28723388447),(707,1053922586415644778),(709,53332287078425),(710,3514721),(711,10551974509357457203214),(712,113811198886033),(715,13872496542762679066649),(716,32989308600346),(717,563008784273375294),(718,986391685037965469),(719,86865445388318),(720,12765561280205473407007),(721,76472970792326687394119834),(722,16443138194),(723,1058448728514674830),(724,4612231017761222754366),(726,13356577675302262276170),(727,986391134476787871),(728,120407261962387),(729,73752592536779443454320793),(730,12685041810),(731,227),(732,102816082509963),(734,1026919683100868776),(736,129205167054990),(737,10551947470165694996502),(738,1396182408629731366),(739,11806195462790361382941),(740,990912328102027403),(742,299613227610234533880162320418),(743,11437499272096421175318),(744,7637740263871517638790),(745,10604478497),(746,87971601694855),(747,1139544861848600780),(748,5387070839946763657315),(749,9298217483321558556819),(750,65288783381671362860073107),(751,3506238),(752,7158178969947429101702),(753,5756041752418271895585),(756,87971601719431),(757,986375739971518560),(771,86871619936289),(772,102815746965650),(775,12987435652984156684320),(776,8412710713539151020189),(777,708177872841491411418101317646),(778,130306826453197),(781,128653061865505),(782,2351166),(784,113260301500449),(786,11806353090426855424025),(787,102815075917971),(791,130305953980587),(799,563009333223735356),(803,12322906976431257542726),(804,986376289995858059),(809,7969714102104837218440),(814,128653464518689),(815,96720928460580076518834208),(818,11437499272096421175334),(819,1842040973782655010),(821,9335115471769533120691),(823,76472970792326687528386754),(825,445884951620042758),(827,64383048328715367900954771),(828,8043185786288417079348),(829,13872514559911175979064),(831,13651113095330943262770),(833,297140974714950986839901093940),(834,30226724537062932370325538),(836,113259362132049),(838,174),(840,544992735422562360),(842,13208386729564038815782),(844,1135006073687965820),(846,1135006073687965813),(847,986376289995923603),(848,873801694353678506),(849,810742502202261534),(850,842260551761551502),(851,96218408804487),(852,87421443252359),(853,138553096110173),(854,96217939001479),(855,96217938935951),(858,62265509318180440266506270),(871,837749804301860922),(884,7018293135022669957784852675117087),(891,87971601817747),(912,788223404620783751),(923,98967590600806),(927,12765628834750780792858),(931,1139513522210095258),(942,1504255607157899334),(943,196819561537571),(944,63229100056630),(945,3383583),(946,1135020366264647741),(947,860256),(948,1139513522210095274),(949,65289410570967669760229521),(950,86446239720618523519361046),(951,3948013103325701980174),(952,102816283074587),(953,3449209),(954,837722313356206107),(955,1026940025743884441),(956,1425471),(957,13892706439),(958,138554169466976),(959,544999333499174974),(960,1842027227269840925),(961,203417369329699),(962,1058466322915647630),(963,4243233078742872473638),(964,716156463526002742),(965,13356040359),(966,436897547735777312),(967,71032804604059206437519502),(968,3481959),(969,1134973632456933432),(970,846779546028318867),(971,15704342633),(972,80273610948662),(973,98967590600824),(974,8412670175645416308881),(975,13355924648408021327914),(976,5866771760855215292512),(977,981870484633411611),(978,981847947866824794),(979,113811198918815),(980,981897975645864011),(983,98967590600800),(984,98967590600848),(985,711654509138894875),(986,3473467),(987,2454461274771351914339831692976134),(988,873792346222944394),(989,122408351372412926619615298),(990,7490080713748104462364),(991,1139513522008596634),(992,123315045737123898500644930),(993,932341340871843994),(994,161635054706711),(995,716152614698401846),(996,3383358),(997,8670956117324985655441),(998,788217906391629969),(999,32342344757422828875415578),(1000,3416379),(1001,981864992377716826),(1002,3763586179589405425670),(1003,80273610948704),(1004,6862904954082770862138),(1006,1914089222441812010),(1007,3440702),(1008,1139531116141191322),(1009,1058466873409659027),(1010,309521583849215517422550155298),(1011,113811198886023),(1012,34088887451680),(1013,64080595611984007657504902),(1014,1932097572630552608),(1015,32989308665882),(1016,14765744323),(1017,8195009592078595304595242908794914),(1018,162184676409378),(1019,3407934),(1020,16980418780),(1021,3383355),(1022,3416445),(1023,786489),(1024,932341340804694166),(1025,932333094467510411),(1026,14315123807345938333762),(1027,788217906391629963),(1028,4243233078743140909098),(1029,931039112868096016611281748041),(1030,842260551895662682),(1031,96218677239954),(1032,786495),(1033,11806461176817912307744),(1034,10469449756),(1035,1135026960918650973),(1036,138548934582331),(1037,102265051201597),(1038,109417084888092659004588074),(1039,927821796849270862),(1040,1747451634826797090),(1041,8633787858466026315806),(1042,1585388571379499040),(1043,1053905541636317280),(1044,1179705),(1045,3357586677029776121878),(1046,206716307021912),(1047,4243030392569445408790),(1048,3579078220201102409754),(1049,113812004266123),(1050,279240771163570190),(1051,309515236545922659105995464738),(1052,837719562094108699),(1053,842259452384034912),(1054,517946946456313882),(1055,85771571437601),(1056,5903674260600472608903),(1057,3449203),(1058,842269348257308807),(1059,1693455722257793080),(1060,986402131606552718),(1061,9298140900131283918875),(1062,11584825526706189361181),(1063,87421711761561),(1064,11585118260681968443421),(1065,1612398076126617698),(1066,1139531116342124698),(1067,1711436585058926652),(1068,86868264493089),(1069,5829828728713110102049),(1070,96217938911352),(1071,125904685375521),(1072,128649974456375),(1073,96217938993297),(1074,2842686),(1075,10604445729),(1076,7158178969948368552070),(1077,102816082665614),(1078,792340264944765192415224463392),(1079,10604183585),(1080,10603642913),(1081,563013732276879420),(1082,3408030),(1083,66496823744058005826723980),(1084,13872496542212319518776),(1085,977334451627868192),(1086,1134993975368638494),(1087,2973758),(1088,3416435),(1089,10201014327),(1090,1139539360128868413),(1091,14161445043),(1092,792352656692724705340506439712),(1093,15052993570294656000066),(1094,436899747295879200),(1095,6899870500923672551478),(1096,7637794315864011489334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577759,get4 s2577759 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577759 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6409580d91001 0xa402a87a7038e 0x65e06c87988257 0x9ac36682610825) (w 0x1af431483ef0176 0x65c40040bb8d7e 0x224435b80bb020e 0xa40e38799036a)) (q (w 0x11c418282f10f0a 0x1e9c045812b069e 0x9942cc402980aa 0x1e6205dc0f700ab) (w 0x19240ae80a905de 0x4ae2f680790f9a 0x65e06a84150bd9 0x22341f7812b0d79))) (q (q (w 0x65c306858b02de 0x3643e3412b8d7e 0x1ada0b7c15b02b2 0x4c42a286290256) (w 0x2142ea412b82de 0x99411b412b8256 0x17b414381790c1a 0x1b1a0b7c7fb0a9e)) (q (w 0x1af42a383ef0f9e 0x1afc0b786b70242 0xa435d86cb0b6e 0x3b4001812b02c2) (w 0xc1c04280db02be 0xb3c09540298256 0x15144478202832f 0x65c314816f0d6e)))) (q (q (q (w 0x1afc365812b0052 0x4ae133863e8053 0x171a0b7c4ad0ab1 0x65e0a1852902ca) (w 0x1b820e3c87f08dd 0x59432041cd8462 0x8de0f8850a839f 0x4ac26e838d0971)) (q (w 0x9ae3e485cb04ce 0x3f4124826309f1 0x3e44104147828e 0x7bc0a384ef08ca) (w 0x15020a3c4f10846 0x103407841ef861a 0xde01b80e681e3 0x1b420bdc17b0ed5))) (q (q (w 0x1942e042cf86be 0xc1e087813a860b 0x19521d4c8270e55 0x217c3944413873a) (w 0x11be34485f688c7 0xa3a238c1c508e9 0x2a40ae428f8c3a 0x1de2253c08b0f86)) (q (w 0x12e614485290052 0x149e15182a506a5 0x9ea29cc07d06a1 0x13a4247827b833a) (w 0x2241698848891f 0x14f61f3856889d3 0xdde15b83770b45 0x7422a0c0790bf9))))) (q (q (q (q (w 0x21542e941d18896 0x167613e859c8b17 0x20aa1bbc2bf06ed 0xa8c16645a3850e) (w 0x147e0c2851e859b 0x1232095c2870255 0xa44077448d891e 0xa4615b836881df)) (q (w 0x7ba011c1710045 0xaec14841ef801e 0xa2e14584b48523 0xe4a15bc7a70065) (w 0x192a247c72b0ffe 0x12843cf44b58462 0x1f242c445c787a6 0x74c09f45d58c1e))) (q (q (w 0x1c1408086d083a7 0x4040a7460f8ca2 0xc6e029831a829f 0x1c1c396877d05fd) (w 0x123c398461d8e2e 0x12d625a8660891f 0x1cc20e6c1cd0d6d 0x1ad231fc7130a36)) (q (w 0x1ddc32944138826 0x2ce06880b28ca3 0x206431582710dc5 0x104e29484128d13) (w 0x11e2041c08303c5 0x1d620e8c47303a2 0x92c127826703e2 0x7760d281dc83c7)))) (q (q (q (w 0x147a125c83f0bed 0x91e1248247008a 0xc1a097c2df025d 0xeb43484249816e) (w 0xc1e4448032849f 0xd0a35ac8650e7d 0x84c071476b85ee 0x1ecc315421381d2)) (q (w 0x18ae3d186d301ea 0x1af23bcc2650c61 0x114c22847a39072 0x1eae0b8873088a7) (w 0x5560b0885d02a9 0x11e220ec41d0745 0x1eb60e282a9054a 0xc8c23447b39112))) (q (q (w 0x220c312431d863a 0x5c430b43238c3e 0x5b431a46058c0a 0x1b6a0b6c60502e6) (w 0x1b1a30fc6dd086e 0xb1c1a346258ec2 0xdcc1b8879f008a 0x1cfc1a2831d05b2)) (q (w 0xbdc3b583cb086e 0x16042ab824d0ade 0xea42d640458bbe 0x9c431d42d98e5a) (w 0x1f9c01943458e9e 0xdce03e868c868f 0x4aa0b2c1650ad5 0xca2d6c531092e)))))) (q (q (q (q (q (w 0x8b41c9473f9066 0x8d426384da845b 0x10b4249816e89b7 0x13fa216c7c90b12) (w 0x1fca100c4dd0402 0x80423e838b03f6 0x132423087c10f76 0x18b431186370efe)) (q (w 0x172c2df83f7095a 0x7ee3ef88430f92 0x172c0fd83b309b5 0x188c31b87c90b56) (w 0x7ee1fb84ad0c5a 0x21ca100c3a10c81 0x210c05184390cce 0x1f242df83930fbe))) (q (q (w 0x1eec402859302fe 0x7ec10083b30f82 0x18dc25f83f707f6 0x12b4268862d0c46) (w 0x1fca0bfc6350c82 0x132c1c9838b03fa 0x120c2ae84db095a 0x5bc2d585cb1086)) (q (w 0x18dc3e487df0aa2 0x12b40c5862d0c46 0xebc1d987c90b7e 0x7ee0bf86350c82) (w 0x7ec3e4842d00ed 0x1904256863502fe 0x5fe0ea847480ef 0x1a2a0eac0c302bd)))) (q (q (q (w 0x6260c281890f3e 0x7ee39686b50e0d 0x1274100c5bb04d5 0xa34235808f09fe) (w 0x108c3da824d08fa 0xa1c133887309e2 0xa1c27f8200811f 0x1fbc0a282248403)) (q (w 0x155411581e70912 0x99c14384f10a7e 0x21440808400828b 0x15840f882eb06c6) (w 0x108c27f82010b0a 0xc84133828709e2 0x1d32135c1450256 0x1d0437f856108ba))) (q (q (w 0xa1c1338873071a 0xa36370847d0256 0xaac18f843706e9 0x4ac3da824d051a) (w 0x1b8423e820109fe 0x1c4a100c7410d26 0x9ac44586610f4e 0xcc0da82010b36)) (q (w 0x1bfc349808f09fe 0x99c439838d0e82 0x1d4c23e812b050e 0x3b40aa408f8dc2) (w 0x8943f786610186 0x79c0a286b30912 0x14fc2aa808f0456 0x1b84133828709e2))))) (q (q (q (q (w 0x125c3f2807a811f 0x5fc0e0407b892a 0xa243644145838a 0x5fe0f782d082ab) (w 0x1e341f4835b0ac1 0x16341da83b10746 0x27c1e941c18bbe 0x177c2c080fb09de)) (q (w 0xf9c1fa834283cf 0x7be1f283df05e2 0xbc42c4882507b9 0x3b40a685730ec6) (w 0x42440341ef83de 0xb401385a68403 0x9ae1af83fe805b 0x13c428e83050299))) (q (q (w 0xd4c02c818e850f 0x31606283b080b3 0x13942b084ab0459 0x126c364847b08fe) (w 0x1a3c3ab84910766 0x1f7c3b9873d0df6 0xe1c1f387c90b56 0x34c0aa878d0a62)) (q (w 0x1fa2116c7510e96 0x13fc3338873040a 0x166c17187c1040b 0x1a3c3a8822d0eb2) (w 0x14c43c6873d0df6 0x1b7a116c0d302aa 0x9842a5842104d2 0x1cf4347849509ba)))) (q (q (q (w 0x1a0a134c6b10dfa 0x9a426184d708ae 0xe1c3e485cb0a9e 0x1eec1fd822d0f1a) (w 0x34c0aa85310df6 0x1b22134c7590e7a 0x55406987e90456 0x126c26c828d89fe)) (q (w 0x1bec34787c104d2 0x14c43e485ab0e7a 0x9a63ac80d302aa 0x165421d84510e95) (w 0xb8c24d84d9051a 0x1a3c3ac826905b6 0x16ac3ef82ed0e7a 0x554298878d0f92))) (q (q (w 0x9a6116846701a6 0x1d2a146c3b30ead 0x1cf437d87570a6a 0x119c0aa87c90b56) (w 0x14c41c3828d09a2 0x9a406981550f1a 0x8c43f440d3845a 0x11543a5422d8cce)) (q (w 0x16441a881a50586 0xd7c38885ff00fa 0x10d2134c3550d62 0x1a4426582df075e) (w 0x153c3ef87730532 0x9a43ab428d8f92 0x34c0aa87df05da 0xb4c044835281a7))))))) (q (q (q (q (q (q (w 0xf543234089861a 0x1fa4121846482ab 0x34c397424389de 0xf84178824481a7) (w 0x91642a840d06de 0x132a134c4ad10e5 0x10dc1e242d1852e 0x2a4177833c85bf)) (q (w 0x8043e6807902ba 0xfac40242e38c16 0xb8c30242ef87d2 0x58426f86170c0e) (w 0x4de09b833685c7 0x77c182c07d0c01 0x1d4c3b7872286eb 0x96c00285b48717))) (q (q (w 0xe340568576871b 0x155c12682de8743 0x194352832485bf 0xbe402287e90cc2) (w 0x139432083e70f56 0x11ec16f875b04fa 0x1d0437f82f708d2 0xe342bb87130d26)) (q (w 0x177c2c083a104c2 0x12942558557049a 0x210c069874d086e 0x1160f283750fbe) (w 0x1d4c02283170e45 0xdd41c685770162 0x138c270875a808b 0x11c423d816307ce)))) (q (q (q (w 0x1f242e580450a8e 0xe342bb85b706ea 0x1b2c14483a104c2 0x134c29240458b72) (w 0x155c12684690796 0x97a0b1c2f70972 0x3b41434045808a 0x73e33081cf0a52)) (q (w 0x150a12fc1c50089 0x43c0e74287810a 0x13c30080750aee 0x14a20e7c25f050e) (w 0xdec18b428790ba 0xb7e0e7800b0246 0x180403a806f0aed 0xd7c39842df85be))) (q (q (w 0x1c4c14380650716 0xa1e18281cf05be 0x91a16fc4f50db5 0x16a115c1f10456) (w 0x20443fb405b80de 0x1cb43d483d30afe 0x1be09080ed0e2e 0x1fa4298835f0ec9)) (q (w 0x91e35584b90c3a 0xe00182d30651 0x1e7a17cc4370f3d 0x2363918713011a) (w 0x1732182c2f70b8d 0x18c434a83f307e2 0x61c182870d0dca 0x132a1c5c5f50653))))) (q (q (q (q (w 0x127c38682f50b9a 0xc141e7829f06e2 0x2341c585f507a2 0x177c2c087c90b7e) (w 0x61c2ab824d0f22 0x39c1ca837c853f 0x105420e83ad0756 0x39e11483250ffe)) (q (w 0xdf415f821b000d 0xc841708678800f 0x1624217878d0652 0x1e442ef85810f92) (w 0x127c0378557049a 0xeb4266869110f2 0x105411d80070756 0x6f4129808d053e))) (q (q (w 0x6b407681df036a 0x155c12687c90b7e 0x39c11181e903ca 0x58401880250006) (w 0x36c422808502ba 0x4843ef853b000a 0x1a9c0d282890d5a 0xa72003c0d30052)) (q (w 0x18f438783ef0832 0x1ce43a9872d0e3e 0x39c1118187000e 0x211400b80050006) (w 0x36c0ae816101da 0x9401881a5010a 0x16043e485890d4e 0xa243ef853b0bbe)))) (q (q (q (w 0x1ab409080d30052 0xb62001c0850b82 0x46440740078f52 0x34c2ec81c6802f) (w 0xbdc00b8025836a 0x151c2c3880d103e 0xa240c881210ba2 0xc08c811d0a8a)) (q (w 0xbdc0128608802f 0xc2e8881f002e 0x16bc30440258512 0x5c00180250fa6) (w 0x161c0e28608804b 0x9600b8003004a 0x57c3f48231039d 0x189c0b08289002e))) (q (q (w 0x9406c80ad04c2 0x1bc43087e880df 0x58414480ad04c2 0x57a037c0250c4e) (w 0x9400b80d90a82 0x2172037c06f038a 0x23614487e90462 0x10dc3cf84d508d5)) (q (w 0x13e429185f50356 0x16fc41683990962 0x60c2ab824d0f92 0x8ec0ba824681cf) (w 0xba42de80490366 0xeb41d582d50572 0x8942e2801f01ce 0x6d40eb81e503ea)))))) (q (q (q (q (q (w 0x98443682590f2a 0x4c18b808d0462 0xc03c862702c2 0x153c0af885d01a6) (w 0x20043ef853b0f92 0x119c00b802501b2 0x232037c28900de 0x236058825904c2)) (q (w 0x57c313816100de 0x1be00b802501b2 0x57c31381610119 0x93a046c01701b2) (w 0xb9c42e83ab0462 0x20040af82890006 0x1bc0468459002e 0x80a012c02501b2))) (q (q (w 0x943cc80d9002e 0x1f72001c07f0006 0x1c3c00bc557086e 0x11aa012c4b90e1a) (w 0x155c12682ff0f4a 0x1fe22d869480df 0x1e82046c17305c5 0x146c36840b18bd2)) (q (w 0xa434d40d98daa 0xcac43d86be8053 0x192c35f816b07ce 0x18340b986be81cf) (w 0x18a40b886be8233 0x48620a869a823b 0x2dc3cc884110e1 0x47402e81610266)))) (q (q (q (w 0x3843c4887082bf 0x1740b0815f0357 0x584048815f823a 0x1b40398798835b) (w 0x6b405b807390e2 0x9c3cc41b3823a 0x159c070804f0152 0x1ae4361815f0366)) (q (w 0x9e0d6811d02c2 0x4f2054c1610355 0x1b402e804f01ce 0x4740b080eb0152) (w 0x17404c404f835a 0x9e0b0811d004e 0x9c3cc80750d35 0x4740d6804f016e))) (q (q (w 0x37c0908870804f 0x21043cc4027804e 0x1e2407180b70266 0x47402e802702c2) (w 0x1b4048404f90e2 0x13c0b088710f12 0x584027809080eb 0x1d407180b700e6)) (q (w 0x9e08e802702c2 0x8e2027c16910e1 0x4c40ad40738422 0xd408e816110e2) (w 0x4642f6804f004e 0x13e1f68530804f 0x154a03ac7ff0cbd 0x1f1411140998462))))) (q (q (q (q (w 0xa3c32540a9844a 0x1bb206fc6b70d7a 0x39e004800f10b6 0x1afa075c0130ca1) (w 0x46601386bb0a36 0x196208ec8170e61 0x29c08081c90f86 0x11d418a82f1036a)) (q (w 0x66c22481a103a2 0x11342738261057a 0x1b643fc83e70896 0xbf428740a78e36) (w 0x16842c78019013e 0x118c35185c3079a 0x1bbc340833b0f86 0x13c428e819b0e52))) (q (q (w 0x29c39d87f70afe 0x1b6409a81390e36 0x684141840d07ce 0x112c22684e7033e) (w 0x1f342fc41218ff2 0x1c2c17b85a10cb2 0x1cec3fb857f0242 0x4d409c871b014e)) (q (w 0xa0c20683e70db2 0x1134273819f0342 0x29e01987f90896 0x5c413083d70fd1) (w 0x1134273827d0c72 0x66c05387290896 0x5a053c19f0342 0xf6c2ac412188fa)))) (q (q (q (w 0x10a41d78393084e 0x1fdc3bf87730ffa 0x1bbc340869d0fbe 0x67c0cd80a70d32) (w 0x1ca41b187430342 0x67c0cd873701a6 0x8b436141318342 0xfdc1fd83b30ac2)) (q (w 0x1a0421f85310f1a 0x29c34c87290dde 0x67c0d0819b0e86 0x1aa43f541318262) (w 0x18e43d8846d0dee 0x684231817101aa 0xaf40cf819b0572 0x58439486f3057e))) (q (q (w 0x1f7c3b985970c32 0x1ca43a186c30d3a 0x6840cf819b014e 0x14c2053c4b90262) (w 0x216c3eb41318d0a 0x13402b813c8267 0x15e25c8346809b 0x4d61ce818b0cc5)) (q (w 0x1360b0804d0ba5 0x5209cc4b90e7d 0x1744019415f80fa 0x12e415b41698972) (w 0x12e40ef80328337 0x12e41898032833f 0x68605382c08067 0x72a0d5c0a70eed)))))))) (q (q (q (q (q (q (q (w 0x29c0a841ad814e 0x46053801082a3 0xe5a006c0a70019 0x29c30841b3814e) (w 0x72e053840e8393 0x19ba0e7c0a70721 0x29c09441d1814e 0x75e05382cc8253)) (q (w 0x1e720efc0a70ad9 0x29c3c74203814e 0x5fe053817e8423 0x3aa0a0c0a70281) (w 0x13d437f40a7814e 0xa8414d87df05da 0x2132075c6f50972 0x3fc0a6421b84ca))) (q (q (w 0xb0c11e40ff80ce 0x10c2111c4510952 0xe940d6422586ae 0x7da0d6c30d06a6) (w 0xde433b422d841e 0x8f600980e68477 0x4c607582950261 0x4c20adc06502b5)) (q (w 0x202a123c19307de 0x12e428d424f88be 0xa2625c84f08507 0xd6c07f80fd05dd) (w 0x177c3c683a30a0e 0x55214dc4b901d6 0x12e421482ef05b6 0x12e4183429d81d6)))) (q (q (q (w 0x52e25c814a853f 0xa620a6c4b90299 0x12e411342998972 0xa8625c8834844f) (w 0x119215bc4b90745 0x12e43e442b98972 0xafe25c85a8857b 0x1fda160c4b90fbd)) (q (w 0x12e42ef42cd8972 0xb9e25c855685c3 0x13ea174c0eb05e5 0x3ac29a42f381d6) (w 0xbf6075852e85eb 0x201217fc0eb0ab9 0x3ac2b0430581d6 0xab607582ac860f))) (q (q (w 0x13da189c0eb09e5 0x12e4277432981d6 0x9be25c826e8657 0x1e321a3c0eb0735) (w 0x3ac0dc43578972 0xd6e07585cc8373 0x14921c5c4b90f0d 0x12e4298438d8972)) (q (w 0xe5625c877e8723 0x1f021cbc4b90aa1 0x3ac07e439981d6 0x3e607580f881fb) (w 0x12121cdc4b91011 0x12e420b439d81d6 0xe8e07585128743 0x20c2082c4b90209))))) (q (q (q (q (w 0x3ac00043a58972 0xec625c87928003 0x62a1e1c4b90785 0x12e4348418b8972) (w 0x1c625c8070878b 0x21b2011c0eb0045 0x3ac04d43cb8972 0x31e25c80c68137)) (q (w 0x51e25c80eb028d 0x5ba077c0eb01dd 0x3ac1dd416f8972 0xf36075888a8777) (w 0x143a0e3c4b9038d 0x12e43d943cf81d6 0xf5625c863e87a3 0x1fa21ebc4b90ba9))) (q (q (w 0x3ac34243db8972 0x4be075812e87bf 0x772147c4b9051d 0x12e40fd41dd8972) (w 0xfbe25c85ac83f7 0x7021f8c0eb09b5 0xc8a0e0c0eb0972 0x12e403b43238972)) (q (w 0x1ee075807a80ef 0x79a0f7c4b903dd 0x12e413541e78972 0x12e4075828c84d7) (w 0x81625c8204851b 0xbba1f9c0eb106d 0x3ac1b542ef81d6 0x31607580c486d7)))) (q (q (q (w 0x552075c4b90485 0x12e413441558972 0x26625c80988487 0x482134c4b91025) (w 0x12e409a41218972 0x37e25c80de826b 0x3621fac4b9105d 0x12e402740d98972)) (q (w 0x5e25c8016809f 0x2a2037c4b900dd 0x12e408c40a98972 0x3fe25c80fe8233) (w 0x4c203ac4b900e9 0x12e412341318972 0xfee3b883da848f 0x31a1ffc1430c55))) (q (q (w 0x3c0e740c782ce 0x1a320b3c575061e 0x3cc2cc41cf84fe 0x59e0e7816684ff) (w 0x15540e7c8290531 0x1f8c0d1430f8512 0x145c0b3819102ce 0x1ccc0b586628323)) (q (w 0x10060dc879e8347 0x1a32207c1c50d19 0x70c34644178b82 0x109e0f0868c883b) (w 0x82217dc2fb0915 0x8d425b80b503d6 0xca415684fd04c6 0xcaa05ac1a90a5a)))))) (q (q (q (q (q (w 0x147a0d4c7ef043a 0xc4c27c41eb8082 0xac18681908413 0x21c25385d08057) (w 0x1932043c68d1006 0xd7c0f7419182d6 0x6340af852683df 0x57e0c686e70d1a)) (q (w 0x144437681c10199 0x142c0f9832905e6 0x1b3c08085a3046e 0x93417c86f9038a) (w 0x15340c081b505ce 0x158c0af868d031a 0x1a403380d30fa6 0x70419e40cd82be))) (q (q (w 0x89c0d3884f05e6 0x3dc2b587d703aa 0x7c4076803f0206 0x7143678799046e) (w 0x93429d82f90df2 0x193c06982e70582 0x15340c081b5019a 0x1f4c032856302be)) (q (w 0x56a01fc18d0d1a 0x8dc06940cd82c2 0x334076810b0fb2 0x33601f81b50f32) (w 0x3340c685e30dd9 0x39c0c640cd807e 0x1fc201fc03f019a 0x1f5c170858d0a7a)))) (q (q (q (w 0x6340af803f01ce 0x43402a856a819b 0x1b3c0da814901da 0xa9c0668055873e) (w 0xfe0c6803f054a 0x63415282a700a9 0x1fc4206812680ab 0x3b442d814c819b)) (q (w 0xfc17085070292 0x63402a87d70abe 0xb842b8841e80ab 0x161c01f815f05ee) (w 0x1f4c346818d0f5a 0x163c2af40f780aa 0x25c0d881ae8207 0x17c4357817703c2))) (q (q (w 0xcec15882af06d2 0x141c08180bb0ad6 0x6d407b86cf05c2 0x1543e9803f02be) (w 0x634376818d0d1a 0x25e22784a4807f 0xe4420d8515025d 0x53205dc583056e)) (q (w 0x141c082821f07f6 0x111428140f785c2 0xc4c17741038886 0xd041a1801d05b6) (w 0x3ee07f80fb0792 0x5ba085c329080d 0xebc182412787da 0x141c07f80fd0536))))) (q (q (q (q (w 0xd4109412f85c2 0x1bdc058414981ae 0x1de03b86428163 0x5720adc1a5044d) (w 0x214346415f82c2 0x1caa042c0db02be 0x64436a40db90b2 0x5be04281da82bf)) (q (w 0x2140b7803510cd 0x5de259868c82df 0x35c07481490472 0x76c433816f02c2) (w 0xa5c1e140d7810a 0x35c43783ad01b6 0xdec25d4085810a 0x35c2e4813281af))) (q (q (w 0x16a06bc5d3010a 0x4cc0b0868d0096 0x219c01d85d3010a 0x35c07381c903b6) (w 0x174c0428133022a 0x7240d5817a80b7 0x16c00980d1016e 0x174c43380d70816)) (q (w 0x162c0d1405b83b6 0x35e2e9837b0222 0x2460d0803b0121 0x1340298309017e) (w 0x68c099840d00ba 0x219c042816101ae 0x16c15281db0ba6 0xc241408090809b)))) (q (q (q (w 0x219c0b0805d00a6 0x14e15281db0ba6 0x102c0e4803b014d 0x4fc10681d28123) (w 0x2dc1bd80b30122 0x2140b080530266 0xa940ed85d310ce 0x444099405389a2)) (q (w 0x16c0268053022a 0x1a32026c0850ba6 0xb8c10c8053882a 0x2143eb8173002a) (w 0x16e02681610b62 0x584048c2010d19 0x1f5a02dc04d00b6 0x3540ab806d0bc6))) (q (q (w 0x21402d816d0496 0x16e02681610b62 0x47c08685e30bd5 0x58402685b100b6) (w 0x1a2441e404d810a 0x1b6101834e80b7 0x92c029c0d500a5 0x58405840b382da)) (q (w 0x1abc34640b18166 0x2cc0b0815d0dee 0x35c06a808c81af 0x58437b408d8162) (w 0x5840488085002a 0x1a3200ac0b3011a 0xe4039407980f2 0x1d6a039c0e501c6))))))) (q (q (q (q (q (q (w 0x21dc1be408d811e 0x23e15d8331066a 0x24632980af0281 0x2c6172808505a9) (w 0x23e04780af06f9 0x9c10b82310761 0xef40d9886f075a 0x5443381ab0666)) (q (w 0xeac06183f48167 0xa44437837d0462 0x2cc013804d01a6 0x540af80b1047a) (w 0x146028868c81ab 0xec1bc808f0341 0x35406886530756 0x1340b080b10166))) (q (q (w 0x8f40ed85d310ce 0xe9c039403b802a 0x68c0e584ed0b66 0xe4c04d847b0956) (w 0x16fc21583b30936 0x116c15e83c50b56 0x76c0b0886f096a 0x174c43380bf047a)) (q (w 0x36c0b586450cae 0xee416d845480e7 0x13fc0ec857b034a 0x16641e281ff036a) (w 0x1f414a82970fde 0x21bc3b3868d05a2 0xaf416085bf05da 0x19f439386550202)))) (q (q (q (w 0x6ac1bf80db00e6 0x3741b283670406 0x76c0af8537047a 0xd5400a804d10ce) (w 0x16440ed403b8076 0xb0c22a81a5002a 0xb04176807d06a2 0x36c437803b03b6)) (q (w 0x219a039c68d002a 0x12b415f408f802a 0x4cc3dc85dc8137 0x11cc18a84750616) (w 0xe4c114809b08f6 0x23c042816108b6 0x16fc11e85d30b6e 0x1cc06d804d057a))) (q (q (w 0x26e00a886f095a 0x68a058c4ad0a91 0x132a04dc0150136 0x9041ad83a10ffe) (w 0x58c252837103da 0x62421b848105f2 0x21d444082b30cba 0xe52059c86f095a)) (q (w 0x2cc256809b075a 0x68c43785cb0162 0x188406d82bd0b7e 0x57c026853700e6) (w 0x12bc1b5409b802a 0x9c0f884a50962 0x10dc23f84f5058a 0xb04176845b0ebe))))) (q (q (q (q (w 0x2441d54027888a 0xad409987b905aa 0x11cc18a84750616 0x76c2e9808502c2) (w 0x9c2344091847a 0x15e2013c43705ee 0x132c1c483b9055a 0xa5c1ac835d0786)) (q (w 0x11ec281849b0e4e 0x116c013865d0122 0x21bc29b85b701ba 0xacc15e85bf0b56) (w 0x188406d88751102 0x1cc047815f0136 0x252013c04d002a 0x11a423d83390636))) (q (q (w 0x58432e843705ee 0x76c03086210a6e 0x121c10b40918ba6 0xefc0d581cb0122) (w 0xacc04d8027077a 0x174c11e80db10ea 0x1cc01d8015009a 0x1a3200ac0d3011e)) (q (w 0x9d409d402786da 0x7dc12e403b817a 0x9240998113037e 0x5840ce805f04f2) (w 0x174c4338015010a 0x2c304404d83b6 0x12c00a85d30226 0x44c01d800d0072)))) (q (q (q (w 0x174c433801502c2 0x77a005c04d03b6 0xec09e80110072 0x4cc08780d1016e) (w 0x5404281610016 0x8f40ed85d310ce 0x7d411d400b809a 0x5ec01c81a10022)) (q (w 0x29c08780d1016e 0x17403081330356 0x76c11e804d0016 0x2140b088670ba6) (w 0x16e4346400b802a 0xe001868c801b 0x161a005c0150016 0x460ac80cf0692))) (q (q (w 0x4408481070b0d 0x17f40b8863d0d52 0x460b0865d0c36 0x16242d183b5025d) (w 0x1a41a34015857a 0x12b41ce849a8077 0xecc15e85ab0986 0x10e2025c429075e)) (q (w 0x64c0518665089e 0xbfc2ca83a307d6 0x13621084ff0ab6 0x1714252844f0e91) (w 0x132c1f9804d03d2 0x16fc39c868b0096 0x14fc1668881057a 0x12e1d783b30512)))))) (q (q (q (q (q (w 0x4c2026c4990995 0x12c1c8804d0962 0x1ce434583af07b6 0xe2a025c2bd0b7e) (w 0xb8200dc01b003a 0x6f4346404d8fda 0x17e267868c80bb 0x1a32030c25f0d19)) (q (w 0xf2c346407387a2 0x23e3ba8716810b 0x11e2048c2930455 0xfe00982a5007e) (w 0x25633084b500e1 0x15dc0e181250089 0x28e1b183568137 0xaf42a780910911))) (q (q (w 0x2a2053c2cd0fa2 0x106409740a98fea 0xed436b86e10d6e 0x2c636a82e10b1a) (w 0x8dc06581b7028d 0x1c3c35d85a3051e 0x1c2433a86d10c1e 0x3f427c40b38286)) (q (w 0x2fe1318041016f 0x1fbc285828f0b46 0x1d0434986cb03e2 0xecc14d40cf8202) (w 0x1c436a4015802a 0x168a068c6e1039a 0xba42994015802a 0x98c05440d58376)))) (q (q (q (w 0x1a40a340a984d2 0x1b5206bc2a100ce 0x86a026c6d1009a 0x1b84365864103e2) (w 0x3963c083a281c7 0x3cc13281a9032d 0xcaa073c2bd0a9e 0xbca01dc2a10076)) (q (w 0x3a601d80cb0192 0x41e13482430d99 0x1b52084c2310119 0x43e36986d10dd2) (w 0x92088c1fb0e2d 0x99413f402580de 0x18cc31b80148227 0x8dc0738779030a))) (q (q (w 0x43c03a80e305d6 0x160415e854f07fe 0x56144842305c2 0x2c413482730571) (w 0x19b436886e1039a 0xaf42a786d30dae 0x1c1200ac015025a 0xe8c11240b18166)) (q (w 0x9b421084ff05fe 0x43e212868c8167 0x3b4079838107c1 0x3cc1228634822b) (w 0x12c412340f381da 0x3441348847075e 0x16fc08fc6b7039a 0x1b5436982bd0a9e))))) (q (q (q (q (w 0x49636b866d0dc2 0xd7c17a412d89a2 0x4642b48419075e 0x1b2c36286bb0d82) (w 0xaf42d5858909a2 0x33e06787228233 0x183c07c810309f1 0x194212412f8286)) (q (w 0x7c097814d046e 0x3ac13181a50306 0x33c11882690b8a 0x153c08c81f10d1a) (w 0xb8428382bd0b56 0x147a08cc2c10a76 0x1afc24782370962 0x1c9c398870701fe))) (q (q (w 0x16fc08c8717011e 0x4661708507057a 0x8dc064804101a9 0x40414780190d96) (w 0x50c34987230eda 0x114a06ac2e10a0e 0xfa4250849f049e 0x1042d083d30a16)) (q (w 0x160415e85bf0086 0x10e16082ed05c2 0x79c286852b0601 0x6402183cf00d6) (w 0x116c14785a3074a 0x1b0433486bd0f46 0x1c6427c40438d8a 0x43a035c10101f2)))) (q (q (q (w 0x1ac0a6823700ca 0x98c0d28183003e 0x8c413485c501d6 0x153c06a804303e2) (w 0x14ec1708507057a 0x115200fc33b0582 0x7aa021c2c3020a 0x1afc24782370962)) (q (w 0x23c3938731051e 0x16fc08c801f0e2e 0x7e0968467057a 0x3f407c80670299) (w 0x32c1ed826309f2 0x1c4c36580d70122 0x141c37086930e82 0x356144842305c2))) (q (q (w 0x4540da82370d95 0x1b8406a830d08f2 0xbd206ac4670b6e 0x3e62d583af0766) (w 0x1b5c15e804d0506 0x119c26886d106be 0x43e36d801f01aa 0x126c2f783550f95)) (q (w 0x11cc23d82bd0b56 0x116c087817f061a 0x7c06a85b70db6 0x32c13187d4821f) (w 0x7c406b82690b8a 0x1c3439a86870d8a 0xb0429d87fb0a9e 0x10641d782f481af))))))))) (q (q (q (q (q (q (q (q (w 0x40c1af82830ad2 0x4c41ef82f4822b 0x1c413183af0766 0x1c2435d850904d2) (w 0x35c22d875f022a 0x7c06a846709a2 0x1fec2d585890a9e 0x4b608782c105da)) (q (w 0x8dc03e80ed0421 0x1792097c6c50bf6 0x1e14015807d081a 0x4bc22d849b06aa) (w 0x11e423d81b50226 0x4b40bf830d08e6 0x16dc08787fb0b56 0x7c06a8143019a))) (q (q (w 0x416082814c80fb 0x13fc23d83cd0935 0x12c4257826109da 0x123c134840d0956) (w 0x19f438386bf00ea 0x354395845b0e4e 0x16fc2d5854f003e 0x43e03e86d50ff6)) (q (w 0xd5431a840d0055 0x11ec0da849b0226 0x43c186847308f2 0x1cac3fd845b0b56) (w 0x16dc06a807d0daa 0x33c370401f803e 0x134400a86b68057 0x3f401d4015803e)))) (q (q (q (w 0xb1c1828307016a 0x60c17d8451063e 0x1fc1d7845b086e 0x40c141856901ae) (w 0xac20c80150232 0xaf42d585890162 0x21d415982c105da 0x1b4a00ac01f0286)) (q (w 0x1b5c33686e1023e 0xae15e85bf0a9e 0x8dc01dc1b7079d 0x40414780cb0192) (w 0x1c8c3a9876d0d96 0xb8428381430d26 0xbc40f383ce80fb 0xcec0c78353007a))) (q (q (w 0x2c6161803d80ca 0x189406f84f50036 0x1b1c36286690d7a 0x1f416082ed0286) (w 0x5419d84d10056 0xec0a6401b803e 0x324025806b046e 0x1c413181830196)) (q (w 0x8c413485c50a02 0xac03e801b03e2 0x153c26880150676 0x14ec1708507057a) (w 0xc1200ac01f0582 0xc7c0f3831306e2 0x1ea417d814f058a 0xb842c087070222))))) (q (q (q (q (w 0x1c9c33e872d0e2e 0x1fc1618021007a 0x1cc439584f5051e 0x23c39686d50cfa) (w 0xbb400a83a90e2e 0x50c43a82b30582 0x2cc17e4015803e 0x106418f8269075e)) (q (w 0x1b4402686b701b2 0x19b437086dd0c3e 0xaf42c4854f0dae 0x100c07485848037) (w 0xe1c07382fb063e 0xf5436584370ad2 0x1a4c3a687530e26 0x2d2015c2bd0b12))) (q (q (w 0x13d417d831f0042 0x189403f84190ad2 0x162436386bb0d82 0x116c3af82b3057a) (w 0x88a01dc2c105da 0x30c1d6804b086e 0x8c4280803d80e2 0x35c22d803b03e2)) (q (w 0x14ec268801b0056 0xacc160884305da 0xf0400f814310ea 0x1484164401b802a) (w 0x211c1d98021040e 0x34416f807f04d2 0x1b6c30f86b7039a 0x1b5c33686e10dba)))) (q (q (q (w 0xbb415e85bf0a9e 0xc0c2eb402b8582 0x12a4255836f07ba 0x10dc0f8840d094a) (w 0x1d343a986cb01c6 0xa2421182c11086 0x7c411880a88077 0x153c39a86870d8a)) (q (w 0x12e160853b057a 0xdfc1d9831f0ac9 0xd5410183570722 0x14e4346404d8676) (w 0xb0c010804d00d7 0x17b4312807f09ea 0x21d415986c70d82 0xb04176804b0286))) (q (q (w 0x8c401e80ea809b 0x12c22d804d03e2 0x6c19d802b0076 0x7c160884305da) (w 0x6e0a18015019a 0x1cac079810500fd 0xea439686d50e62 0x210c15980150036)) (q (w 0xb0443a850705da 0x560a1801f05c2 0x1b3413480bf03c5 0x1d1434b86130b46) (w 0x153c0a187251096 0x108c1708507057a 0xfc4265401b8512 0x16fc2e583af0766)))))) (q (q (q (q (q (w 0x12b415e83950b56 0x1b8437186db08b6 0x65200fc6d70cda 0x176c0bf81670112) (w 0x16ac08a87150036 0x1d6c38182bd0b12 0x7c23385b70e9e 0x1d0405386ca8037)) (q (w 0x19a41d983f08057 0xfdc11883950d82 0xf6c02585ab0b96 0x12b413382bd0516) (w 0x5400f801b0056 0x26435f401b88ce 0x1ccc256845b04ce 0x6c36a87310e56))) (q (q (w 0xeb41d5401b802a 0x12a403880c306de 0x1b340f882310572 0x1d5421b84f50586) (w 0x210c176874f0eb6 0x10f41cc402b8582 0x1d4c42b820508fa 0x16ac3a086930e9a)) (q (w 0x1ea01dc2bd0b96 0x9bc26e82430d16 0xac133803b095a 0x7c15e854f0b96) (w 0xdaa00fc01b002a 0x9bc127831f0706 0x16fc17682b3072e 0x21d4133838d0a9e)))) (q (q (q (w 0x1ccc25687fb0582 0x19f439387310e56 0x7c1d4872d0daa 0x560a180150036) (w 0x6e18e847f0935 0xf6c13482350429 0x5600a80d2803f 0xee10185190341)) (q (w 0xae415080a10001 0xa0c07c83908003 0xc8417a403d857a 0x2c00a404d8556) (w 0x6000832a802b 0x1ee39c80a70ea9 0xdbc2eb861509c9 0x1f625284a90956))) (q (q (w 0x443964089886e 0x23e1b782848023 0x62c06984ad0e99 0x26638e874f07da) (w 0x69c150801d08a9 0x7616082ed0196 0x1361b0804d0721 0x42a050c3b30145)) (q (w 0x16ac02640a3818a 0x11c20f404d857a 0xfa023c067029a 0x11ba01fc009001e) (w 0x29e1eb839110c6 0xfac1f480a108a5 0x1c14389843708b6 0xb04176870d0e12))))) (q (q (q (q (w 0x1c4c031867e8153 0x22c0d640638e1a 0x71a045c5b702fe 0x210c254836f0982) (w 0x25c26540b38582 0x25e0f884ad0cca 0x7c42e780c30445 0xbb4144853f1046)) (q (w 0x1a3205ac2c11086 0x1a8434640bf8b22 0x336390868c818b 0x1a32067c5470d19) (w 0x21ac34640d19002 0x35e2f0868c81ab 0x1a3206cc4710d19 0x13a434640df8a96))) (q (q (w 0x20e041868c81c7 0x1a32073c1450d19 0x114346402d805a 0x3a6143868c808b) (w 0x1a32075c3750d19 0x20434640f390d2 0x26e04d868c8103 0xfa053c0a70d19)) (q (w 0x1aa40ca403f8552 0x108207cc69f0c92 0x9a402682ff040e 0x2c1d783b30996) (w 0x1fec1e1854f0b7e 0x116c32b86450c9a 0x198432d84b509a2 0x13623380150caa)))) (q (q (q (w 0xf6a080c00b0079 0x193433182670016 0x13600a84b5009a 0x17140d28233084d) (w 0x4160f882890a7e 0xbaa085c04d024a 0x30c2be80ed052a 0x8c414482b90846)) (q (w 0x2c085410f83e2 0x42e026808b09a2 0x14fc33281a5084d 0x5d404341118512) (w 0x190411981111106 0x1a4c3a087230046 0x22c08586e10e62 0x4043684023809a))) (q (q (w 0x1b5c36a86db059e 0x17dc01e85f2810f 0x1e42378393088e 0x1344233804b0222) (w 0x43c3fd85bf0462 0x13440268467010e 0x1e430040238046 0x1d0423380910222)) (q (w 0x8c37082890846 0x14c2f74023809a 0x1b6c36a83c3076e 0x34a01ec1cd0dc2) (w 0x41401e40238046 0x1d3a029c0d3009a 0x16ac3998715022a 0xf6c15e82670b12))))))) (q (q (q (q (q (q (w 0x119c0298231007a 0x14e0058023009a 0xc3c08e817901f1 0x99c380873107de) (w 0x153c191800b0eb6 0x1cc43ad82bd04ce 0x8c02680530dc2 0x111c22084a48047)) (q (w 0x14e04a8654809b 0x67a03cc11b01a1 0x2d2043c1db06e6 0x12d402983ad08b6) (w 0x54330865b0c9a 0xf4029c00b0046 0xf6404487bc807b 0x20f4019881b04ca))) (q (q (w 0x5a4076810d0062 0x89c061807901a2 0xf040b38427034a 0xb0442182890a7e) (w 0x8cc19d81f10046 0x2040d280508067 0x344061802f044e 0x6d402c823701da)) (q (w 0x14fc11980330336 0xce0f880230512 0x1d4c38781150e91 0xaf42d585890e5a) (w 0x210c0f8807c80a3 0x12c3a640598582 0x103405380748097 0x12c21b805907ce)))) (q (q (q (w 0x134415e854f00a2 0x8c029803d0066 0x27c131820880b3 0x173c1ed8183034e) (w 0x134144853f0cca 0x1d6160884303e2 0x1c8c1dd82c502a9 0xbec03a84c5045e)) (q (w 0x1624054843306be 0x12a41c2804d057a 0x7c41608843094a 0x10dc16682b3063e) (w 0x1d203cc0a70096 0x1e43ff870705f6 0x14402584370952 0xb3415982c11086))) (q (q (w 0x1344019805903e2 0xce01e80530046 0x166076810d00b5 0x34421380c302b5) (w 0x12a4178808e80b7 0x12c04b808c80eb 0xaf42df81090056 0xb0442182890a7e)) (q (w 0xae01e80330046 0xea416c80750255 0x164015877d0e66 0xb3415982c11086) (w 0xf40f880530046 0x3b402d404b8066 0x8cc0cd81b5046e 0x7c402982890a7e))))) (q (q (q (q (w 0xac0034053807a 0xcc025805300f6 0x8c16682b3007a 0x192c003c0d30016) (w 0x1c0144015802a 0x5611f8007802a 0xfe416e84c70775 0x15a406e810307fa)) (q (w 0x2054281875d0506 0xa7c28483250ffe 0x153c2c485ab0ade 0xc3400382bd05ce) (w 0x36423d847905e2 0x16dc07384770ba6 0x122011c007081e 0x9f42ce840d041e))) (q (q (w 0xe6c2fe4029800e 0xd3403582f10bf6 0x85c1f3839106aa 0x1f841bb848d03ae) (w 0xf6410b402b800e 0x1dec0718353091a 0x12402a84bd05a6 0x1741298123066e)) (q (w 0x1eda019c007083a 0x123c00e84510036 0x1c9c39687670752 0x1afc32a87310e56) (w 0xddc0d082d70056 0x16fc2d580330fc2 0xb9c1268791057a 0xae01181b50676)))) (q (q (q (w 0x1f840be848d09d9 0x9f42ce840d10aa 0xe8a019c007022e 0xf62b4833f01de) (w 0x9842b4850907b5 0x79410b825907ce 0x10dc00b80b308f6 0x12e00382bd0b12)) (q (w 0x1064029c0e50ad1 0x1cd431d870d04d2 0x1e0c02586c50e9a 0x153c18b837706de) (w 0xb0442182bd0b12 0x1ee40d580368097 0x7441f3840907ae 0x11ec178836f042e))) (q (q (w 0x10dc00b81c70946 0xde0da82c11086 0x1c341958047016d 0x1b1432d86870e6a) (w 0x12f405281f9006e 0xcdc02480550956 0x3b41298123026e 0x15bc144851d0096)) (q (w 0x1c0da802905ce 0x123c44282688053 0x16fc2a786bf0e62 0x14415e8029006f) (w 0x18bc335402989a2 0x3c42ce840d10aa 0x12e003811704fa 0x174011802b0051)))))) (q (q (q (q (q (w 0x12a014c007083a 0x8c01485d30066 0x1fc1b981dc8053 0x8c436286c70bda) (w 0x1e4415e854f010a 0x1c07585d305ce 0x1014130801e8057 0x153c23d844504ee)) (q (w 0xa3200fc007057a 0x126c28187090a12 0x1d7c00d8021003e 0x16ac22d807f09ea) (w 0xb9c1268791057a 0x1da43cd401b886e 0x18041f380cd045a 0x1c4c09185690136))) (q (q (w 0x7e003827b008a 0x18ec386805304d1 0x6c36286870e6a 0x16242a7801f0142) (w 0xdc0038477057a 0x1344028827b057a 0x6e00384770ba6 0x8d41d1866909fd)) (q (w 0x6a00fc0a10462 0x8c01484770056 0x1dec02a401b800e 0xbc4161835302a6) (w 0x1e4421b81c709ea 0x1c20e81b505ce 0x1d34090875a8043 0x1e5c430867a8053)))) (q (q (q (w 0x16fc36387530eaa 0xfcc2084033857a 0x1cac3a782690142 0x8436286870e6a) (w 0xaf42e5854f0052 0x860058033036a 0x1b3433186970079 0x20740e384f5088a)) (q (w 0x162421b80170242 0x1e44144851d057a 0xde05082e7049a 0xdc3a7826b0e19) (w 0x411080b2807b 0x1d3c118843700fe 0xf0436686630e2a 0x600a82e70f22))) (q (q (w 0x1044121873507e5 0x172c05080010242 0xc5c1b78783057a 0x210c01e8077022e) (w 0x1c01980290582 0x1cac3be80168003 0x5c0058000802f 0x6d420e80210066)) (q (w 0x1fc1a24001800e 0x2b408b8083034a 0x41c130825b04ae 0xb9c3c882bd0a9e) (w 0x8c00080eb0066 0x86003801b0016 0x1ccc01b804709d5 0x18c13883450cc6))))) (q (q (q (q (w 0x7940fc8077009a 0x96c12b8405022e 0xaf42a7810704c2 0xb9c2b782890a3a) (w 0xcc00082c11086 0xde0058007002a 0x1d6c08b826b00ed 0x11443787130e62)) (q (w 0x840038001006e 0x1cb2000c0230036 0x7d40034017802e 0x8620780068037) (w 0x1a011c117000d 0x95c003403784aa 0x14e12d80068097 0x1a02ac259000d))) (q (q (w 0x174003405984fa 0x176128800680b7 0x1a035c253000d 0xb2c00340758272) (w 0x1e6056800680ef 0x6e2006c00d000d 0x314003407b802a 0x206067800680fb)) (q (w 0x1a041c20b000d 0x540c940858e8e 0x22e06a80068113 0x1a046c83b000d) (w 0x4a4003408f81ae 0x17e02f80068123 0x1a013c027000d 0x105c003409581be)))) (q (q (q (w 0x26e3048006812f 0x1a052c27b000d 0x39c003407380e6 0xb60168006814f) (w 0x1a030c061000d 0xf1c0034045808a 0x2b607480068153 0x1a059c0f3000d)) (q (w 0x5420040038006 0x2d63df8006802b 0x12a2003c0f7000d 0x32404e809f0c4a) (w 0x600080d2813b 0x1d3204fc7ff07b5 0x1c406340b78632 0x5441d685e7064a))) (q (q (w 0x221c05581db0756 0xdcc13080590696 0x9c23c80a90136 0xcb4030809700be) (w 0x24a013c5b70042 0x1b401d8203065e 0xdcc3dc80390172 0xa640e78229064a)) (q (w 0x2d404282610122 0xa242aa800d00aa 0x6c024403980b6 0x16c01c805d0037) (w 0xe60598001004e 0x1dec02b8031031d 0xc400580388063 0xe60008027001a)))))))) (q (q (q (q (q (q (w 0xe402980590055 0x1c8a013c001004e 0xf8c0818569003e 0x167c14c88150a12) (w 0x15541308059013e 0xaf42d585890512 0x134402882e10b02 0x16c00d80b2803f)) (q (w 0x16dc040801f00aa 0x6e0008027001a 0x14015c5a5066d 0x7c02a805b0036) (w 0x9c00685b70102 0xbe429b40058002 0x14008862101b6 0x204173824d036a))) (q (q (w 0x400685b7004e 0x1642e9801e800b 0x9c040800500a6 0x162db8001001a) (w 0x3606084110c05 0x1c743a7847d024d 0xdcc21381a500fe 0xcc01485cb001a)) (q (w 0x41738791057a 0x1405381b5002e 0xbe43a7400d8b6e 0xebc193847d05fa) (w 0xa0c2b480a100de 0xaf42c4804d00c6 0xb0442182e7049a 0x11f404440118052)))) (q (q (q (w 0x41c00881fd030e 0xa41448555007a 0x460198025088a 0x6d400b800d0016) (w 0x42db8005014e 0x41c1308052801b 0xcc02282890aaa 0x3400585b7014e)) (q (w 0x3d405d4005800a 0x1b0435e862900ee 0x164134859f0cd2 0x36144855504c2) (w 0x19ca002c00501a5 0x7407f81e7040e 0x1cac39886bf013e 0x1c2200bc2890a3a))) (q (q (w 0x13c366401b8206 0x17ea00fc3110d7a 0x12ac3c58393017e 0xeac02483370332) (w 0x23c059838f015e 0x8c403883ad0062 0x16fc035805b00ea 0x2c2013c021057a)) (q (w 0x53419584f50032 0x192c36286bd0c4a 0x1e44144851d0cd2 0x84076802705ce) (w 0x1c161838a8033 0x1b2c3a9832b031e 0x6433080ad0e9a 0xdc03a80ed0002))))) (q (q (q (q (w 0x63a003c021000a 0x264032843710a6 0x1e44144851d029a 0x21f409a401985ce) (w 0x9c03a8018804f 0x1c01980290033 0x140da80ed0002 0x1e00580d30042)) (q (w 0x29c075800d0129 0x19404b40278b6e 0x3403e4029829a 0x64019403181d6) (w 0x3b400080270062 0x34c00380eb000a 0x1aea003c007010e 0x6636286bd05f2))) (q (q (w 0xe4425583e709d9 0x16fc24a84970996 0x9e118847b057a 0x1d3438982f90e45) (w 0x1440128019004e 0x84035801109a2 0xb9c1268005036a 0x20200cc0070002)) (q (w 0xac02540258a0a 0x36052800d00f2 0x32c023809d0029 0x1c4c05b87230656) (w 0x14400686610d96 0xa2428e80ed09a2 0xb9c12682e10ae2 0x9400c82c11086)))) (q (q (q (w 0x400280070b6e 0x10404e807a801b 0x44195814d0196 0x940068413003e) (w 0xa24160851d1086 0x1407680010b6e 0x1e00580d3000e 0x19404b8043031d)) (q (w 0xb9c28e8791029a 0x195407680010512 0x1403a872b0e62 0x20c070400d800e) (w 0x84a008c021005a 0x63c1e1802f075a 0x5dc3d780bd0022 0x2341b9808b006a))) (q (q (w 0x219c2e981db0ffe 0x1d400681610e62 0x4003872b000a 0x1d8c2a78072801b) (w 0x4607680290ffe 0x3fc24780170029 0x79c28e85bf049a 0xa2415e82e7003a)) (q (w 0x1cc435f872d0f52 0x4438387170e56 0x1c32a800d0016 0x3ea000c001000a) (w 0xd7c14185690312 0xaf42c482890a3a 0xb9c12682e10ae2 0x1615e85ab0036)))))) (q (q (q (w 0x24000c0030001 0x261538000800f 0x2006c2a30001 0x4c000400f801e) (w 0x4e15280008023 0x200ac6710001 0x5940f740178de2 0x241f280230dda)) (q (w 0x40078011000e 0x1dac37540198026 0x4376835f0032 0xf9c0b283908033) (w 0x1bb41f287f10046 0x40078011000e 0x28a003c0090026 0x52c0f3829d01fa))) (q (q (w 0xa0c1c883b5000a 0x1c37582f70016 0x163400c806700d2 0xd7c17085070ae2) (w 0x1be432786e70dda 0x400b8015007e 0x341a980038006 0xdcc00140058026)) (w 0x17c40004003800a 0x6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h55 h56 h59 h61 h95 h107 h112 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have good : Claims4 f s2577759 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1299 18),Z2351,(R (R Z3916 u8 8) u124 124)⟩,⟨Z341,Z1546,Z2761,Z4002⟩,⟨Z634,Z1875,Z3331,(R Z4100 u124 124)⟩,⟨Z830,(R u34 Z2119 34),Z3739,Z830⟩⟩,⟨⟨(R u1 Z104 1),Z1355,(R u63 Z2402 63),Z3940⟩,⟨(R u1 Z423 1),(R u34 (R u1 Z1669 1) 34),Z2932,(R Z4021 u23 23)⟩,⟨Z660,(R u34 Z1916 34),Z3489,(R Z4130 u121 121)⟩,⟨(R u82 Z914 82),(R u123 (R u107 Z2199 107) 123),Z3803,(R u82 Z914 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1452,(R u34 (R u18 Z2551 18) 34),(R Z3959 u124 124)⟩,⟨(R Z510 u66 66),(R u98 (R Z1745 u66 66) 98),(R (R Z3015 u121 121) u124 124),(R Z4042 u91 91)⟩,⟨Z721,(R Z1979 u55 55),Z3589,(R Z4149 u124 124)⟩,⟨Z1058,Z2276,Z3859,Z1058⟩⟩,⟨⟨Z288,Z1500,(R u56 Z2664 56),(R Z3979 u124 124)⟩,⟨Z612,(R u34 Z1811 34),(R (R Z3201 u61 61) u64 64),(R Z4063 u124 124)⟩,⟨Z777,(R u56 Z2025 56),Z3641,Z777⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R Z2326 u111 111) u125 125),Z3886,(R (R (R Z1180 u88 88) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1311,Z2363,Z3921⟩,⟨Z345,(R u63 (R u32 Z1560 32) 63),Z2788,(R Z4006 u115 115)⟩,⟨Z646,Z1887,Z3339,Z4106⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2131 34),Z3758,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1394,Z2446,(R Z3944 u91 91)⟩,⟨(R u65 Z443 65),(R u98 (R u65 Z1695 65) 98),(R (R Z2938 u59 59) u61 61),(R Z4026 u23 23)⟩,⟨Z666,(R u98 Z1932 98),Z3496,(R Z4134 u112 112)⟩,⟨(R (R Z938 u20 20) u23 23),(R u123 (R u107 Z2216 107) 123),Z3823,(R (R Z938 u20 20) u23 23)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1470 u61 61),(R u98 (R u82 Z2577 82) 98),(R Z3963 u23 23)⟩,⟨Z524,(R Z1768 u43 43),(R (R Z3092 u59 59) u64 64),(R (R Z4047 u91 91) u121 121)⟩,⟨Z745,Z1988,Z3596,(R Z4153 u115 115)⟩,⟨Z1070,Z2285,Z3868,Z1070⟩⟩,⟨⟨Z318,Z1507,(R (R Z2721 u55 55) u61 61),(R Z3983 u91 91)⟩,⟨Z616,(R u98 Z1829 98),(R (R Z3226 u125 125) u128 128),Z4083⟩,⟨Z784,(R (R Z2058 u112 112) u120 120),Z3661,Z784⟩,⟨Z1239,Z2330,(R Z3899 u8 8),Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1325 82),Z2375,Z3927⟩,⟨(R Z400 u88 88),(R u63 Z1572 63),(R Z2805 u120 120),(R Z4012 u121 121)⟩,⟨Z651,Z1894,Z3424,(R Z4111 u121 121)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2148 98),Z3764,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1401 32),(R Z2459 u64 64),Z3949⟩,⟨(R u65 Z452 65),(R u98 Z1731 98),Z2969,(R (R Z4031 u23 23) u121 121)⟩,⟨Z695,(R u98 Z1942 98),Z3521,(R (R Z4139 u112 112) u124 124)⟩,⟨(R u82 Z999 82),Z2236,Z3830,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1478,(R (R Z2615 u55 55) u59 59),Z3969⟩,⟨(R u107 Z542 107),(R u107 Z1781 107),Z3177,Z4053⟩,⟨Z751,(R (R Z2009 u111 111) u119 119),Z3615,(R Z4159 u121 121)⟩,⟨(R u82 Z1109 82),(R Z2301 u61 61),Z3876,(R u82 Z1109 82)⟩⟩,⟨⟨Z330,(R u32 Z1516 32),Z2736,Z3990⟩,⟨Z620,Z1852,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4089⟩,⟨(R u32 Z793 32),Z2070,Z3686,(R u32 Z793 32)⟩,⟨Z1248,Z2336,(R Z3905 u8 8),Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1334 82),(R u63 Z2390 63),Z3933⟩,⟨(R Z405 u88 88),(R (R u32 Z1629 32) u64 64),(R u56 (R u24 Z2878 24) 56),Z4016⟩,⟨Z656,Z1903,Z3463,Z4125⟩,⟨(R u82 Z907 82),(R u98 Z2157 98),Z3787,(R u82 Z907 82)⟩⟩,⟨⟨Z184,(R (R (R Z1442 u91 91) u96 96) u124 124),Z2511,Z3954⟩,⟨Z489,(R u98 Z1737 98),Z2989,(R Z4037 u91 91)⟩,⟨Z713,Z1955,Z3574,Z4143⟩,⟨(R (R Z1044 u22 22) u23 23),(R Z2245 u43 43),Z3848,(R (R Z1044 u22 22) u23 23)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1496 u95 95) u125 125),Z2647,Z3974⟩,⟨(R u107 Z551 107),(R u34 Z1800 34),Z3197,Z4058⟩,⟨(R (R Z773 u95 95) u111 111),(R u56 Z2014 56),Z3632,(R Z4166 u121 121)⟩,⟨(R (R Z1176 u88 88) u95 95),Z2311,Z3882,(R (R Z1176 u88 88) u95 95)⟩⟩,⟨⟨Z334,Z1534,(R (R Z2752 u119 119) u125 125),Z3997⟩,⟨Z630,Z1867,Z3321,Z4094⟩,⟨Z808,(R u107 Z2094 107),Z3726,Z808⟩,⟨Z1288,Z2342,(R Z3911 u8 8),Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1302 18),Z2354,(R Z3917 u8 8)⟩,⟨Z342,(R Z1547 u96 96),(R u56 Z2767 56),Z4003⟩,⟨Z637,Z1880,Z3333,Z4102⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2122 34),Z3745,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1363 u59 59),Z2436,Z3941⟩,⟨(R u1 Z426 1),(R u98 (R u65 Z1689 65) 98),(R (R Z2933 u59 59) u61 61),(R Z4022 u23 23)⟩,⟨Z663,(R u34 Z1917 34),Z3491,(R Z4131 u124 124)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u123 (R u107 Z2204 107) 123),Z3805,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1453,(R u34 (R u18 Z2557 18) 34),Z3960⟩,⟨Z512,Z1746,Z3085,(R Z4043 u91 91)⟩,⟨Z724,(R Z1982 u55 55),Z3591,(R Z4150 u124 124)⟩,⟨Z1063,Z2278,Z3860,Z1063⟩⟩,⟨⟨(R Z298 u66 66),(R u32 Z1501 32),(R Z2671 u20 20),Z3980⟩,⟨Z613,(R u34 Z1813 34),Z3223,Z4064⟩,⟨Z778,(R u56 Z2028 56),Z3642,Z778⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2327 u125 125),(R Z3895 u8 8),(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1316 82),Z2364,(R Z3922 u23 23)⟩,⟨Z346,(R u63 (R u32 Z1563 32) 63),Z2789,Z4007⟩,⟨Z647,Z1888,Z3341,Z4107⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2132 34),Z3760,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1395 32),Z2448,Z3945⟩,⟨(R u65 Z446 65),(R u34 Z1719 34),Z2965,(R Z4027 u23 23)⟩,⟨Z669,(R u98 Z1936 98),Z3498,(R (R Z4135 u112 112) u115 115)⟩,⟨(R (R Z940 u20 20) u23 23),(R (R u107 Z2218 107) u111 111),Z3826,(R (R Z940 u20 20) u23 23)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1471 u61 61),(R u98 (R u82 Z2586 82) 98),(R Z3964 u91 91)⟩,⟨Z529,(R Z1770 u43 43),(R (R Z3093 u59 59) u64 64),(R (R Z4048 u91 91) u124 124)⟩,⟨Z747,Z1997,Z3602,(R (R Z4155 u115 115) u121 121)⟩,⟨Z1072,(R Z2297 u61 61),Z3873,Z1072⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z1510,(R (R Z2722 u55 55) u61 61),(R Z3984 u91 91)⟩,⟨Z617,(R u98 Z1836 98),(R (R Z3227 u125 125) u128 128),Z4084⟩,⟨(R u32 Z787 32),(R (R Z2061 u112 112) u120 120),Z3663,(R u32 Z787 32)⟩,⟨Z1241,Z2331,(R (R Z3900 u8 8) u23 23),Z1241⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1328 82),(R Z2377 u112 112),Z3928⟩,⟨(R Z402 u88 88),(R u32 (R u24 Z1617 24) 32),(R u56 Z2871 56),(R Z4013 u124 124)⟩,⟨Z652,Z1898,Z3445,(R Z4112 u124 124)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R u98 Z2151 98),Z3773,(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22)⟩⟩,⟨⟨Z139,Z1404,(R Z2460 u64 64),Z3951⟩,⟨Z455,(R u98 Z1732 98),Z2977,(R (R Z4032 u23 23) u124 124)⟩,⟨Z702,(R u98 Z1943 98),Z3524,(R Z4140 u112 112)⟩,⟨(R Z1021 u88 88),Z2240,Z3833,(R Z1021 u88 88)⟩⟩,⟨⟨(R u65 Z233 65),Z1481,(R (R Z2616 u55 55) u59 59),Z3971⟩,⟨Z543,(R u107 Z1790 107),Z3194,Z4055⟩,⟨Z752,(R (R Z2010 u111 111) u119 119),Z3616,(R Z4160 u124 124)⟩,⟨(R u82 Z1119 82),(R Z2302 u61 61),Z3879,(R u82 Z1119 82)⟩⟩,⟨⟨Z331,(R Z1525 u22 22),(R (R Z2747 u119 119) u125 125),Z3992⟩,⟨Z621,Z1854,Z3317,Z4090⟩,⟨(R u32 Z796 32),Z2083,Z3688,(R u32 Z796 32)⟩,⟨Z1254,Z2338,(R Z3906 u8 8),Z1254⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1337,(R u63 Z2392 63),Z3935⟩,⟨Z406,(R u34 (R u1 Z1663 1) 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R (R Z4017 u23 23) u91 91)⟩,⟨Z657,Z1904,Z3465,Z4126⟩,⟨(R u82 Z909 82),(R u98 Z2160 98),Z3789,(R u82 Z909 82)⟩⟩,⟨⟨Z185,(R (R (R Z1443 u91 91) u96 96) u124 124),Z2513,(R Z3955 u115 115)⟩,⟨Z492,(R u98 Z1739 98),Z2991,(R Z4038 u91 91)⟩,⟨Z718,Z1958,Z3575,Z4144⟩,⟨(R (R Z1046 u22 22) u23 23),(R Z2247 u43 43),Z3849,(R (R Z1046 u22 22) u23 23)⟩⟩,⟨⟨Z244,(R (R Z1497 u95 95) u125 125),(R u56 Z2652 56),(R Z3975 u115 115)⟩,⟨(R u107 Z556 107),(R u34 Z1801 34),(R (R Z3198 u61 61) u64 64),(R Z4059 u115 115)⟩,⟨(R (R Z774 u95 95) u111 111),Z2016,Z3633,(R Z4167 u124 124)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z2320,Z3883,(R (R (R Z1177 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z335,Z1535,Z2753,Z3998⟩,⟨Z631,Z1868,Z3325,(R Z4097 u121 121)⟩,⟨Z814,(R u107 Z2103 107),Z3732,Z814⟩,⟨(R u18 Z1290 18),Z2343,(R (R Z3912 u8 8) u115 115),(R u18 Z1290 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1303 18),Z2361,Z3918⟩,⟨Z343,(R Z1548 u96 96),(R Z2778 u22 22),Z4004⟩,⟨Z643,Z1881,Z3335,Z4104⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2125 34),Z3749,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1364 u59 59),Z2437,Z3942⟩,⟨(R u65 Z437 65),(R u98 (R u65 Z1692 65) 98),(R (R Z2934 u59 59) u61 61),(R Z4024 u23 23)⟩,⟨Z664,(R u34 Z1918 34),Z3493,Z4132⟩,⟨Z917,(R u123 (R u107 Z2210 107) 123),Z3806,Z917⟩⟩,⟨⟨(R u1 Z211 1),Z1464,(R u34 (R u18 Z2560 18) 34),Z3961⟩,⟨Z513,Z1752,Z3087,(R (R Z4044 u91 91) u115 115)⟩,⟨Z725,(R Z1984 u55 55),Z3593,Z4151⟩,⟨Z1064,Z2280,Z3861,Z1064⟩⟩,⟨⟨Z300,(R u32 Z1503 32),(R (R (R Z2695 u115 115) u120 120) u124 124),(R Z3981 u23 23)⟩,⟨Z614,(R u98 Z1826 98),(R (R Z3224 u125 125) u128 128),Z4079⟩,⟨(R u32 Z780 32),Z2041,Z3644,(R u32 Z780 32)⟩,⟨Z1235,(R (R Z2328 u111 111) u125 125),(R Z3896 u8 8),Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1319 82),Z2365,(R Z3923 u91 91)⟩,⟨Z347,(R u63 Z1566 63),(R Z2800 u120 120),Z4008⟩,⟨Z648,Z1892,Z3384,(R Z4108 u115 115)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z2134 34),Z3762,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1398,(R Z2456 u64 64),Z3947⟩,⟨(R u65 Z449 65),(R u34 (R Z1729 u2 2) 34),Z2966,(R (R Z4028 u23 23) u115 115)⟩,⟨Z671,(R u98 Z1937 98),Z3500,(R Z4136 u112 112)⟩,⟨Z949,Z2223,Z3828,Z949⟩⟩,⟨⟨(R u65 Z227 65),(R Z1472 u61 61),(R u98 (R u82 Z2587 82) 98),Z3965⟩,⟨(R Z536 u43 43),(R u107 Z1777 107),(R (R Z3094 u59 59) u64 64),(R Z4049 u91 91)⟩,⟨Z748,(R (R Z2005 u111 111) u119 119),Z3613,(R (R Z4156 u115 115) u124 124)⟩,⟨Z1074,(R Z2299 u61 61),Z3874,Z1074⟩⟩,⟨⟨Z328,(R u32 Z1512 32),(R (R Z2724 u55 55) u61 61),Z3985⟩,⟨Z618,(R u98 Z1840 98),(R Z3228 u125 125),(R Z4086 u112 112)⟩,⟨(R u32 Z789 32),(R (R Z2063 u112 112) u120 120),Z3680,(R u32 Z789 32)⟩,⟨Z1242,Z2332,(R (R Z3901 u8 8) u91 91),Z1242⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1329 82),(R Z2381 u112 112),Z3930⟩,⟨(R Z403 u88 88),(R u32 (R u24 Z1620 24) 32),(R u56 (R u24 Z2872 24) 56),(R Z4014 u124 124)⟩,⟨Z653,Z1900,Z3456,Z4113⟩,⟨(R u82 Z902 82),(R u98 Z2152 98),Z3774,(R u82 Z902 82)⟩⟩,⟨⟨Z172,(R u32 Z1407 32),(R Z2461 u64 64),(R Z3952 u112 112)⟩,⟨Z469,(R u98 Z1735 98),Z2978,(R Z4033 u23 23)⟩,⟨Z707,(R u98 Z1944 98),Z3564,(R Z4141 u115 115)⟩,⟨Z1023,Z2241,Z3835,Z1023⟩⟩,⟨⟨(R u65 Z237 65),Z1490,(R (R Z2619 u55 55) u59 59),(R Z3972 u112 112)⟩,⟨(R u107 Z545 107),(R Z1795 u115 115),Z3195,(R Z4056 u112 112)⟩,⟨(R Z771 u95 95),Z2011,Z3619,Z4161⟩,⟨(R u82 Z1120 82),Z2307,Z3880,(R u82 Z1120 82)⟩⟩,⟨⟨Z332,Z1532,(R (R Z2748 u119 119) u125 125),Z3993⟩,⟨Z622,Z1860,Z3318,(R Z4091 u115 115)⟩,⟨Z804,(R Z2086 u43 43),Z3697,Z804⟩,⟨Z1267,Z2339,(R Z3908 u8 8),Z1267⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1344,(R u63 Z2396 63),(R Z3937 u121 121)⟩,⟨(R u1 Z420 1),(R u34 (R u1 Z1666 1) 34),Z2921,(R Z4018 u23 23)⟩,⟨Z658,(R u34 Z1906 34),Z3467,(R Z4127 u115 115)⟩,⟨(R u82 Z910 82),(R u98 Z2163 98),Z3800,(R u82 Z910 82)⟩⟩,⟨⟨Z194,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z2538 u115 115) u121 121),Z3956⟩,⟨Z497,(R u98 Z1740 98),Z3010,(R Z4040 u91 91)⟩,⟨Z719,Z1969,Z3577,(R Z4147 u121 121)⟩,⟨Z1051,(R u107 Z2253 107),Z3854,Z1051⟩⟩,⟨⟨Z275,(R Z1498 u125 125),(R u56 Z2653 56),Z3976⟩,⟨Z565,(R u34 Z1802 34),(R (R Z3199 u61 61) u64 64),Z4060⟩,⟨(R (R Z775 u95 95) u111 111),(R u56 Z2017 56),Z3635,(R (R Z775 u95 95) u111 111)⟩,⟨(R (R Z1178 u88 88) u119 119),(R (R Z2323 u111 111) u125 125),Z3884,(R (R Z1178 u88 88) u119 119)⟩⟩,⟨⟨Z336,Z1536,(R u56 Z2755 56),(R Z3999 u112 112)⟩,⟨Z632,Z1872,Z3327,(R Z4098 u121 121)⟩,⟨(R (R Z826 u96 96) u112 112),(R Z2115 u121 121),Z3733,(R (R Z826 u96 96) u112 112)⟩,⟨(R u18 Z1293 18),Z2344,(R Z3913 u8 8),(R u18 Z1293 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u18 Z1306 18),Z2362,Z3919⟩,⟨Z344,(R u63 (R u32 Z1557 32) 63),Z2787,(R Z4005 u115 115)⟩,⟨Z645,Z1886,Z3337,(R Z4105 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2128 34),Z3756,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1367 u59 59),Z2439,(R Z3943 u23 23)⟩,⟨(R u65 Z440 65),(R u98 (R u65 Z1694 65) 98),(R (R Z2935 u59 59) u61 61),(R (R Z4025 u23 23) u112 112)⟩,⟨Z665,(R u34 Z1922 34),Z3495,(R Z4133 u112 112)⟩,⟨Z937,(R u123 (R u107 Z2212 107) 123),Z3813,Z937⟩⟩,⟨⟨(R u1 Z212 1),(R Z1469 u61 61),(R u34 (R u18 Z2561 18) 34),Z3962⟩,⟨Z518,Z1765,Z3091,(R Z4045 u91 91)⟩,⟨Z735,Z1985,Z3595,Z4152⟩,⟨Z1065,Z2281,Z3866,Z1065⟩⟩,⟨⟨Z315,(R u32 Z1504 32),Z2700,(R Z3982 u23 23)⟩,⟨Z615,(R u98 Z1828 98),(R (R Z3225 u125 125) u128 128),Z4080⟩,⟨(R u32 Z783 32),Z2044,Z3649,(R u32 Z783 32)⟩,⟨Z1236,Z2329,(R Z3897 u8 8),Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1323 82),Z2374,Z3924⟩,⟨Z349,(R u63 Z1569 63),(R Z2802 u120 120),(R Z4011 u121 121)⟩,⟨Z650,Z1893,Z3385,Z4109⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2145 98),Z3763,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1400 32),(R Z2458 u64 64),Z3948⟩,⟨(R u65 Z450 65),(R u98 Z1730 98),Z2968,(R Z4029 u23 23)⟩,⟨Z694,(R u98 Z1938 98),Z3517,(R (R Z4138 u112 112) u121 121)⟩,⟨(R (R Z967 u91 91) u115 115),Z2235,Z3829,(R (R Z967 u91 91) u115 115)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1473 u61 61),Z2598,Z3968⟩,⟨Z539,Z1779,(R (R Z3096 u59 59) u64 64),Z4052⟩,⟨Z749,(R (R Z2008 u111 111) u119 119),Z3614,(R Z4157 u115 115)⟩,⟨(R u82 Z1107 82),(R Z2300 u61 61),Z3875,(R u82 Z1107 82)⟩⟩,⟨⟨Z329,(R u32 Z1513 32),(R (R Z2726 u55 55) u61 61),Z3986⟩,⟨Z619,Z1850,(R u63 Z3246 63),Z4088⟩,⟨Z790,Z2064,Z3684,Z790⟩,⟨Z1247,Z2333,(R Z3902 u8 8),Z1247⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1332 82),(R u63 Z2385 63),(R Z3931 u112 112)⟩,⟨(R Z404 u88 88),(R u32 (R u24 Z1623 24) 32),(R u56 (R u24 Z2875 24) 56),Z4015⟩,⟨Z654,Z1901,Z3460,(R Z4124 u112 112)⟩,⟨(R u82 Z906 82),(R u98 Z2154 98),Z3786,(R u82 Z906 82)⟩⟩,⟨⟨Z176,(R u32 Z1413 32),Z2499,Z3953⟩,⟨Z486,(R u98 Z1736 98),Z2981,(R Z4034 u91 91)⟩,⟨Z710,(R u98 Z1948 98),Z3572,(R Z4142 u115 115)⟩,⟨Z1043,Z2242,Z3837,Z1043⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1495 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3973⟩,⟨(R u107 Z547 107),Z1799,Z3196,Z4057⟩,⟨(R Z772 u111 111),Z2013,Z3620,(R (R Z4165 u121 121) u124 124)⟩,⟨Z1167,Z2309,Z3881,Z1167⟩⟩,⟨⟨Z333,Z1533,(R (R Z2750 u119 119) u125 125),Z3994⟩,⟨Z628,Z1866,Z3319,(R Z4092 u115 115)⟩,⟨Z805,(R u107 Z2091 107),Z3704,Z805⟩,⟨(R (R Z1285 u91 91) u121 121),Z2341,(R (R Z3909 u8 8) u112 112),(R (R Z1285 u91 91) u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1349,(R u63 Z2398 63),(R Z3938 u124 124)⟩,⟨(R u1 Z421 1),(R u34 (R u1 Z1668 1) 34),Z2922,(R Z4020 u23 23)⟩,⟨Z659,(R u34 Z1910 34),Z3488,Z4128⟩,⟨(R u82 Z912 82),Z2166,Z3801,(R u82 Z912 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1447,Z2541,(R Z3958 u121 121)⟩,⟨Z498,(R u98 Z1742 98),(R (R Z3013 u121 121) u124 124),(R (R Z4041 u91 91) u112 112)⟩,⟨Z720,Z1971,Z3579,(R Z4148 u121 121)⟩,⟨Z1057,(R u107 Z2258 107),Z3858,Z1057⟩⟩,⟨⟨Z287,(R (R Z1499 u95 95) u125 125),Z2655,(R Z3978 u121 121)⟩,⟨Z601,(R u34 Z1810 34),(R (R Z3200 u61 61) u64 64),(R Z4062 u121 121)⟩,⟨(R (R Z776 u95 95) u111 111),(R u56 Z2019 56),Z3639,(R (R Z776 u95 95) u111 111)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R Z2325 u111 111) u125 125),Z3885,(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z340,Z1545,(R u56 Z2756 56),(R Z4000 u112 112)⟩,⟨Z633,Z1874,Z3328,(R Z4099 u124 124)⟩,⟨(R (R Z827 u96 96) u112 112),Z2117,Z3735,(R (R Z827 u96 96) u112 112)⟩,⟨(R u18 Z1297 18),Z2345,(R (R Z3915 u8 8) u121 121),(R u18 Z1297 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
