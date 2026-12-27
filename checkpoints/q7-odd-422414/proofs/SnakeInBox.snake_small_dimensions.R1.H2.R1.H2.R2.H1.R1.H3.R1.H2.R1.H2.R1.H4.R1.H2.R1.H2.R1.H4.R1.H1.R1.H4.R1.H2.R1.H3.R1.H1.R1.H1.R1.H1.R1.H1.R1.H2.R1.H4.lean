import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2387277 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3539325) (lf 90119) (lf 90119)) (lf 123705863938201) (lf 125358554317000) (lf 13208337187768711561254)) (node (node (lf 15944059559947) (lf 14362001438) (lf 15944059559947) (lf 15944059559947)) (lf 15637881001) (lf 15906480269) (lf 1085497268139327664)) (node (node (lf 14161207443) (lf 136351656640566) (lf 14161207443) (lf 14161207443)) (lf 63225878470707) (lf 6241820755) (lf 3522841)) (node (node (lf 1269787) (lf 15369764960) (lf 1269787) (lf 1269787)) (lf 136902151184567) (lf 123709622395033) (lf 3359063))) (node (node (node (lf 2617434119) (lf 126453501706256) (lf 2617434119) (lf 2617434119)) (lf 1368227) (lf 1035941177416278150) (lf 132506789404873)) (node (node (lf 43432789794827) (lf 12885426211) (lf 43432789794827) (lf 43432789794827)) (lf 7315234829) (lf 113813011087502) (lf 68727329415221)) (node (node (lf 1237015) (lf 113262583201856) (lf 1237015) (lf 1237015)) (lf 4094074901) (lf 16443416725) (lf 3326245)) (node (node (lf 10403070090) (lf 131956831289446) (lf 10403070090) (lf 10403070090)) (lf 1414163272303001626) (lf 68725718605901) (lf 3408225))) (node (node (node (lf 40133852274697) (lf 15369175064) (lf 40133852274697) (lf 40133852274697)) (lf 1368103) (lf 14564335817) (lf 1859755)) (node (node (lf 82209907429036952849072136) (lf 1335410) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 792729753094504590) (lf 123709085573321) (lf 1121530463204868280)) (node (node (lf 100615582834823) (lf 16107044931) (lf 100615582834823) (lf 100615582834823)) (lf 1396146674501828630) (lf 118211594469526) (lf 3424567)) (node (lf 8117414155484147122316) (lf 105565801316524) (lf 1585320401323098192) (lf 3178861))) (node (node (node (lf 1812062219) (lf 10469720092) (lf 1812062219) (lf 1812062219)) (lf 1384489) (lf 6241755211) (lf 201218144911438)) (node (node (lf 7674638256168252833928) (lf 16107552880) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849705) (lf 8855446076609906966672) (lf 3482023)) (node (node (lf 119307280507029) (lf 14362124374) (lf 119307280507029) (lf 119307280507029)) (lf 66524816023607) (lf 66526963769369) (lf 3178821)) (node (lf 53328528793625) (lf 106115490054320) (lf 827491) (lf 3309941)))) (node (node (node (node (lf 1204359) (lf 9663922192) (lf 1204359) (lf 1204359)) (lf 106113677861009) (lf 56630687948871) (lf 127008828350631)) (node (node (lf 86321394720907) (lf 1875998) (lf 86321394720907) (lf 86321394720907)) (lf 1342096881098178570) (lf 5436465223) (lf 64329148555315)) (node (node (lf 7748434236364146507923) (lf 13825065018) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 92487031301390908245950482) (lf 7852466261) (lf 3490077)) (node (node (lf 32437539397643) (lf 136354475212896) (lf 32437539397643) (lf 32437539397643)) (lf 106115288703129) (lf 9150593986187708924056) (lf 3490135))) (node (node (node (lf 11208302727) (lf 9664692240) (lf 11208302727) (lf 11208302727)) (lf 368681) (lf 5973286983) (lf 136905372803273)) (node (node (lf 113809185431691) (lf 13825761358) (lf 113809185431691) (lf 113809185431691)) (lf 15906218155) (lf 62128917192783) (lf 134705476960436)) (node (node (lf 47830836387863) (lf 12885729344) (lf 47830836387863) (lf 47830836387863)) (lf 12685058227) (lf 1540279456911474710) (lf 3375401)) (node (node (lf 85835946946058649289785356) (lf 16107061360) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738222026805) (lf 68725987057741) (lf 3514795))) (node (node (node (lf 92919001325703) (lf 136349643374616) (lf 92919001325703) (lf 92919001325703)) (lf 10847144904496058220550) (lf 14564270217) (lf 1941613)) (node (node (lf 97317584773263) (lf 1335420) (lf 97317584773263) (lf 97317584773263)) (lf 1450033) (lf 123709085573265) (lf 1711436585662906428)) (node (node (lf 118209782145159) (lf 117661569302606) (lf 118209782145159) (lf 118209782145159)) (lf 101717107859607) (lf 48934106603545) (lf 3359035)) (node (lf 10551681742394114621454) (lf 1581121) (lf 123709890961569) (lf 3162479))) (node (node (node (lf 5033385995) (lf 131951865233436) (lf 5033385995) (lf 5033385995)) (lf 3288670217) (lf 7315529805) (lf 7584194609)) (node (node (lf 3422724115) (lf 12214288438) (lf 3422724115) (lf 3422724115)) (lf 106114751766673) (lf 63227757764691) (lf 3211529)) (node (node (lf 119309428007063) (lf 14362230870) (lf 119309428007063) (lf 119309428007063)) (lf 35737953542169) (lf 136903762043093) (lf 3293509)) (node (lf 18143888220177) (lf 869298094524989600) (lf 1876195) (lf 3408249)))) (node (node (node (node (lf 1335443) (lf 9664151568) (lf 1335443) (lf 1335443)) (lf 864779649611399312) (lf 127007486189767) (lf 127558852591782)) (node (node (lf 112710479126669) (lf 16643981342) (lf 112710479126669) (lf 112710479126669)) (lf 1417261) (lf 5302181903) (lf 1666395641519816754)) (node (node (lf 86321931657363) (lf 827450) (lf 86321931657363) (lf 86321931657363)) (lf 98968060313746) (lf 14832804051) (lf 3440927)) (node (node (lf 32437673615371) (lf 16107044965) (lf 32437673615371) (lf 32437673615371)) (lf 136902151184553) (lf 1558296054712582170) (lf 3391835))) (node (node (node (lf 13355835527) (lf 11678187544) (lf 13355835527) (lf 13355835527)) (lf 1482915) (lf 7047094345) (lf 9150666052578913616040)) (node (node (lf 113811198697611) (lf 1335386) (lf 113811198697611) (lf 113811198697611)) (lf 12684992653) (lf 53331750395921) (lf 1693419988130267192)) (node (node (lf 47830836371475) (lf 12885835840) (lf 47830836371475) (lf 47830836371475)) (lf 12416622741) (lf 119311441748119) (lf 3211569)) (node (node (lf 103914386137229) (lf 1015922) (lf 103914386137229) (lf 103914386137229)) (lf 68723570860085) (lf 123709890928797) (lf 3228003))) (node (node (node (lf 756688309946753158) (lf 10940022812) (lf 756688309946753158) (lf 756688309946753158)) (lf 127005875314855) (lf 50033081294923) (lf 16175177933)) (node (node (lf 114909770817677) (lf 1425475) (lf 114909770817677) (lf 114909770817677)) (lf 62126769446953) (lf 132505178579089) (lf 3195139)) (node (node (lf 1253401) (lf 15369617486) (lf 1253401) (lf 1253401)) (lf 101167352135830) (lf 66526426882121) (lf 3522875)) (node (lf 1288046537603203086) (lf 1441187618913452064) (lf 1013430876934635680) (lf 3342703))) (node (node (node (lf 13624254603) (lf 286750) (lf 13624254603) (lf 13624254603)) (lf 11879653543) (lf 14027432139) (lf 62129722695729)) (node (node (lf 3422773267) (lf 117659958689846) (lf 3422773267) (lf 3422773267)) (lf 132504104607913) (lf 63227757748243) (lf 3522833)) (node (node (lf 101715631349897) (lf 827482) (lf 101715631349897) (lf 101715631349897)) (lf 66524816023577) (lf 123709622509721) (lf 3342663)) (node (lf 53328528777233) (lf 811075) (lf 1892455) (lf 3539321)))) (node (node (node (node (lf 4764803079) (lf 117657408552976) (lf 4764803079) (lf 4764803079)) (lf 319523) (lf 118211393151111) (lf 66527500755017)) (node (node (lf 1171471) (lf 12214255651) (lf 1171471) (lf 1171471)) (lf 7315234859) (lf 114912858267791) (lf 68727597867123)) (node (node (lf 117108525670547) (lf 933946) (lf 117108525670547) (lf 117108525670547)) (lf 3557187605) (lf 16443449557) (lf 3178789)) (node (node (lf 50031738707979) (lf 16643981413) (lf 50031738707979) (lf 50031738707979)) (lf 9150418326558640242840) (lf 53332555817037) (lf 3539291))) (node (node (node (lf 7305658333200028598407) (lf 113259898847256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1482925) (lf 14027399367) (lf 1941707)) (node (node (lf 927837190347636870) (lf 15436374118) (lf 927837190347636870) (lf 927837190347636870)) (lf 97318524510375) (lf 101553901283135817486237712) (lf 136905574121688)) (node (node (lf 47832446984199) (lf 14362001475) (lf 47832446984199) (lf 47832446984199)) (lf 9002857885867424759956) (lf 972895731106496662) (lf 3309875)) (node (lf 6936696433977169445004) (lf 68723839311917) (lf 1843297) (lf 3359079))) (node (node (node (lf 1006739467) (lf 105563585773596) (lf 1006739467) (lf 1006739467)) (lf 127005875298439) (lf 13893197963) (lf 1080994217999302828)) (node (node (lf 7674566190327676371080) (lf 15033811040) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524526737) (lf 132506252353681) (lf 3326211)) (node (node (lf 84628054252200188107210760) (lf 136353267253326) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953558581) (lf 53332287332377) (lf 3440961)) (node (lf 35736342749213) (lf 106115557171361) (lf 1013430876934635680) (lf 3391859))) (node (node (node (lf 11476885643) (lf 475166) (lf 11476885643) (lf 11476885643)) (lf 12416589993) (lf 15906513101) (lf 132507057660081)) (node (node (lf 12013707411) (lf 15369420854) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 14228807826) (lf 3211543)) (node (node (lf 7969822190145161576596) (lf 933978) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107974297) (lf 136904298930389) (lf 3342667)) (node (lf 53330676293657) (lf 1745097) (lf 7047274567) (lf 3391869))))) (node (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (lf 106113677893777) (lf 1630279) (lf 128108608643271)) (node (node (lf 24740957921293) (lf 737310) (lf 24740957921293) (lf 24740957921293)) (lf 15637749897) (lf 8707854109071898132620) (lf 132506990543024)) (node (node (lf 12013756563) (lf 12214829110) (lf 12013756563) (lf 12013756563)) (lf 63225610002451) (lf 7852433491) (lf 3244315)) (node (node (lf 32437673631771) (lf 126458870415456) (lf 32437673631771) (lf 32437673631771)) (lf 101717107875993) (lf 136904298930329) (lf 3408215))) (node (node (node (lf 4764917767) (lf 131951059927056) (lf 4764917767) (lf 4764917767)) (lf 1400995) (lf 1035945575462789254) (lf 132506789404841)) (node (node (lf 43432789794823) (lf 12886237248) (lf 43432789794823) (lf 43432789794823)) (lf 11879686315) (lf 1712209) (lf 112434528969722038816768052)) (node (node (lf 17044108140563) (lf 117660629778496) (lf 17044108140563) (lf 17044108140563)) (lf 7852236853) (lf 1761367) (lf 3162407)) (node (node (lf 1286173) (lf 15435972710) (lf 1286173) (lf 1286173)) (lf 1414163272302936090) (lf 51133398229021) (lf 3440993))) (node (node (node (lf 40134926082057) (lf 126454038577176) (lf 40134926082057) (lf 40134926082057)) (lf 30239321546759) (lf 15638077641) (lf 15235375275)) (node (node (lf 97316511015053) (lf 16643981347) (lf 97316511015053) (lf 97316511015053)) (lf 96768768688270) (lf 132505178595529) (lf 68727329235005)) (node (node (lf 118207768879239) (lf 933955) (lf 118207768879239) (lf 118207768879239)) (lf 1396146674501730326) (lf 1777753) (lf 3506487)) (node (lf 8117414157133615890572) (lf 105565801316508) (lf 1585320401323098144) (lf 3244397))) (node (node (node (lf 2885804043) (lf 123155772080156) (lf 2885804043) (lf 2885804043)) (lf 3288670247) (lf 7315497035) (lf 1974385)) (node (node (lf 1204243) (lf 1425522) (lf 1204243) (lf 1204243)) (lf 106114751783057) (lf 8855446076609906933904) (lf 3514795)) (node (node (lf 119307817394327) (lf 15369683030) (lf 119307817394327) (lf 119307817394327)) (lf 31339772715033) (lf 66526426767385) (lf 3195205)) (node (lf 35736342749201) (lf 106115490054304) (lf 860261) (lf 3342709)))) (node (node (node (node (lf 1335431) (lf 10939924496) (lf 1335431) (lf 1335431)) (lf 123705863905425) (lf 56630687883271) (lf 127558852821190)) (node (node (lf 95118293049483) (lf 15435874334) (lf 95118293049483) (lf 95118293049483)) (lf 11745468587) (lf 5436465167) (lf 64329148424243)) (node (node (lf 1220629) (lf 14362001466) (lf 1220629) (lf 1220629)) (lf 92487031319405306755432466) (lf 6241820693) (lf 3522845)) (node (node (lf 50031738724379) (lf 15033401440) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184565) (lf 51133398212635) (lf 3539287))) (node (node (node (lf 13355786375) (lf 85772107743256) (lf 13355786375) (lf 13355786375)) (lf 10773348927599370633250) (lf 7047028807) (lf 136905372803241)) (node (node (lf 96216999387271) (lf 14362001443) (lf 96216999387271) (lf 96216999387271)) (lf 12685025453) (lf 53331750412305) (lf 2039929)) (node (node (lf 47830433718279) (lf 15369502784) (lf 47830433718279) (lf 47830433718279)) (lf 12148170901) (lf 1540279456911376406) (lf 3244331)) (node (node (lf 85837127663781805736280084) (lf 136355548954736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738222026797) (lf 68725987057693) (lf 3539297))) (node (node (node (lf 110511187370119) (lf 10201563160) (lf 110511187370119) (lf 110511187370119)) (lf 100617059377319) (lf 15638012041) (lf 68727060930637)) (node (node (lf 114909770817679) (lf 12215238710) (lf 114909770817679) (lf 114909770817679)) (lf 35737416605713) (lf 132505178595473) (lf 1711436585126035516)) (node (node (lf 819738705199775878) (lf 13825163342) (lf 819738705199775878) (lf 819738705199775878)) (lf 100617327796375) (lf 53332287348809) (lf 3391803)) (node (lf 1288047087694594070) (lf 35738222010417) (lf 123709890896033) (lf 3211631))) (node (node (node (lf 5033517067) (lf 10469916700) (lf 5033517067) (lf 5033517067)) (lf 7046832169) (lf 5436448781) (lf 7584161873)) (node (node (lf 1812127763) (lf 105565330604086) (lf 1812127763) (lf 1812127763)) (lf 132504104607917) (lf 63228026200147) (lf 3326221)) (node (node (lf 101715094446217) (lf 136353804124246) (lf 101715094446217) (lf 101715094446217)) (lf 66524816023605) (lf 119311441764505) (lf 3342661)) (node (lf 35736342732825) (lf 581699) (lf 1908965) (lf 3424633)))) (node (node (node (node (lf 89070240874630) (lf 105562780467216) (lf 89070240874630) (lf 89070240874630)) (lf 1008894837687255184) (lf 127008023060679) (lf 127008761233574)) (node (node (lf 112711552966797) (lf 1015838) (lf 112711552966797) (lf 112711552966797)) (lf 3288703019) (lf 12322785372643846045710) (lf 1666395641519685682)) (node (node (lf 99516071190675) (lf 1876026) (lf 99516071190675) (lf 99516071190675)) (lf 1482805) (lf 16443416787) (lf 3473695)) (node (node (lf 50029859659787) (lf 16108003440) (lf 50029859659787) (lf 50029859659787)) (lf 136902151184537) (lf 1558295504352788506) (lf 3440987))) (node (node (node (lf 11208417415) (lf 100065759117336) (lf 11208417415) (lf 11208417415)) (lf 1417385) (lf 5436416009) (lf 1941731)) (node (node (lf 113811198697607) (lf 15033172003) (lf 113811198697607) (lf 113811198697607)) (lf 15906349229) (lf 62128917192777) (lf 1693419988130136120)) (node (node (lf 30238650327047) (lf 136352327729216) (lf 30238650327047) (lf 30238650327047)) (lf 16443187381) (lf 119311441649815) (lf 3244337)) (node (node (lf 121506572181645) (lf 16644014200) (lf 121506572181645) (lf 121506572181645)) (lf 68723570860077) (lf 123709890863261) (lf 3260771))) (node (node (node (lf 900812294115631238) (lf 11678220316) (lf 900812294115631238) (lf 900812294115631238)) (lf 100617059360903) (lf 50033081278475) (lf 16175177901)) (node (node (lf 114910844559501) (lf 13825851470) (lf 114910844559501) (lf 114910844559501)) (lf 62126769446929) (lf 132506252353737) (lf 3227907)) (node (node (lf 48932092846103) (lf 126457662455886) (lf 48932092846103) (lf 48932092846103)) (lf 101167352037526) (lf 48934106505241) (lf 3350935)) (node (lf 1318945) (lf 1441187618913386528) (lf 123709823844512) (lf 3457393))) (node (node (node (lf 10403045515) (lf 1335326) (lf 10403045515) (lf 10403045515)) (lf 12416524455) (lf 14832738507) (lf 13577312604388730732592)) (node (node (lf 5570256915) (lf 12214550582) (lf 5570256915) (lf 5570256915)) (lf 132503030800529) (lf 63228026183699) (lf 3178773)) (node (node (lf 119309428007049) (lf 1876058) (lf 119309428007049) (lf 119309428007049)) (lf 66524279021593) (lf 136903762043081) (lf 3162443)) (node (lf 53330676293661) (lf 630857) (lf 7047274595) (lf 3187075)))) (node (node (node (node (lf 1543626759) (lf 9664413712) (lf 1543626759) (lf 1543626759)) (lf 352291) (lf 127007486173319) (lf 66527500754985)) (node (node (lf 17043571204107) (lf 12215148598) (lf 17043571204107) (lf 17043571204107)) (lf 4094042157) (lf 114363102478534) (lf 66528306159701)) (node (node (lf 99516339658901) (lf 16643981370) (lf 99516339658901) (lf 99516339658901)) (lf 7852171315) (lf 14564368533) (lf 3195173)) (node (node (lf 85231410240267290920763402) (lf 16644874360) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 9150449853405299277976) (lf 68725987057755) (lf 3244381))) (node (node (node (lf 13745036271623) (lf 117657945423896) (lf 13745036271623) (lf 13745036271623)) (lf 1876141) (lf 14564270279) (lf 1941675)) (node (node (lf 1187857) (lf 16107044899) (lf 1187857) (lf 1187857)) (lf 97318524510351) (lf 123709085573325) (lf 136905574121656)) (node (node (lf 84023517546404981246148614) (lf 737347) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1499191) (lf 118761685926038) (lf 3326259)) (node (lf 8117288054694580748428) (lf 68723839311901) (lf 53332555800657) (lf 3178857))) (node (node (node (lf 1812045835) (lf 10469531676) (lf 1812045835) (lf 1812045835)) (lf 6715398561535624495238) (lf 113263389532298) (lf 925799)) (node (node (lf 7674638247921714299016) (lf 1425509) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849709) (lf 8855446076609906966728) (lf 3350935)) (node (node (lf 84628054252200188107194376) (lf 13825441870) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 66524279136309) (lf 66526426865689) (lf 3506497)) (node (lf 53328528793629) (lf 106115557105825) (lf 1859683) (lf 3424627))) (node (node (node (lf 13624369291) (lf 12885426206) (lf 13624369291) (lf 13624369291)) (lf 11879653513) (lf 14027432077) (lf 132506789224625)) (node (node (lf 14161191059) (lf 126456051843126) (lf 14161191059) (lf 14161191059)) (lf 32439284441139) (lf 14363025554) (lf 3375385)) (node (node (lf 7969822186296669536392) (lf 16643981402) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614297269) (lf 123709622493337) (lf 3359055)) (node (lf 53330676293649) (lf 1876169) (lf 7047274535) (lf 3416479))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 83572547584016) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123705863938193) (lf 47834058006599) (lf 128108608643239)) (node (node (lf 42333143965709) (lf 15033171998) (lf 42333143965709) (lf 42333143965709)) (lf 8560118009301034123400) (lf 1695823) (lf 132506722107568)) (node (node (lf 14161240211) (lf 12885426234) (lf 14161240211) (lf 14161240211)) (lf 63225878437907) (lf 5704933397) (lf 3375389)) (node (node (lf 50029859676187) (lf 131956428636256) (lf 50029859676187) (lf 50029859676187)) (lf 136901614297257) (lf 136903761928345) (lf 3424599))) (node (node (node (lf 4765048839) (lf 9664610320) (lf 4765048839) (lf 4765048839)) (lf 1466531) (lf 1646665) (lf 136904835915977)) (node (node (lf 9961593089371192508422) (lf 1335363) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 12684992683) (lf 53331750412365) (lf 112434676557187076642734132)) (node (node (lf 17044108140551) (lf 12885639232) (lf 17044108140551) (lf 17044108140551)) (lf 7852171285) (lf 48934106587159) (lf 3309863)) (node (node (lf 33537319477275) (lf 136354877866086) (lf 33537319477275) (lf 33537319477275)) (lf 1414162721943142426) (lf 68725718605853) (lf 3473761))) (node (node (node (lf 9740205152083120300038) (lf 131951596797976) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 56628540153895) (lf 14027399305) (lf 1663147)) (node (node (lf 88520417992841) (lf 16644333688) (lf 88520417992841) (lf 88520417992841)) (lf 96768768655502) (lf 114912858284177) (lf 1711436585663037532)) (node (node (lf 118209782161559) (lf 16643981379) (lf 118209782161559) (lf 118209782161559)) (lf 1396146124410372118) (lf 53332287348821) (lf 3522871)) (node (lf 18144022454295) (lf 105565801250972) (lf 1585320401323032608) (lf 3309933))) (node (node (node (lf 5033287691) (lf 15369207836) (lf 5033287691) (lf 5033287691)) (lf 3825541159) (lf 5167996941) (lf 7584194665)) (node (node (lf 1543675923) (lf 16644423800) (lf 1543675923) (lf 1543675923)) (lf 132504104607919) (lf 8855446076609772716176) (lf 3547567)) (node (node (lf 101715094462601) (lf 126458199326806) (lf 101715094462601) (lf 101715094462601)) (lf 66524279136297) (lf 103972048106303450790821912) (lf 3227973)) (node (lf 53328528793617) (lf 106115489988768) (lf 893029) (lf 3252619)))) (node (node (node (node (lf 1204363) (lf 11678122000) (lf 1204363) (lf 1204363)) (lf 123708011454617) (lf 98531217785703672605851654) (lf 127558852821158)) (node (node (lf 112710479093899) (lf 16107044894) (lf 112710479093899) (lf 112710479093899)) (lf 11745452171) (lf 5302214727) (lf 63228563054643)) (node (node (lf 10182981059645284720658) (lf 737338) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 100617462112403) (lf 7852433429) (lf 3359007)) (node (node (lf 32437673615379) (lf 15435874405) (lf 32437673615379) (lf 32437673615379)) (lf 136901614280857) (lf 1558296054712647754) (lf 3211609))) (node (node (node (lf 10134610055) (lf 10200793112) (lf 10134610055) (lf 10134610055)) (lf 1384611) (lf 4899528713) (lf 8855486620552901755048)) (node (node (lf 113809185431687) (lf 14362632278) (lf 113809185431687) (lf 113809185431687)) (lf 11879686285) (lf 62127843434513) (lf 66528305946681)) (node (node (lf 47832447000599) (lf 126456722931776) (lf 47832447000599) (lf 47832447000599)) (lf 16443154611) (lf 1540278906820018198) (lf 3309867)) (node (node (lf 85837127663781805736280076) (lf 16107143280) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738222026781) (lf 105180088500219139439820828) (lf 3162467))) (node (node (node (lf 92919001391241) (lf 10469228572) (lf 92919001391241) (lf 92919001391241)) (lf 127005338443943) (lf 8560262142083443769480) (lf 68727060930605)) (node (node (lf 114910844559503) (lf 1425466) (lf 114910844559503) (lf 114910844559503)) (lf 62126769446957) (lf 132506252353741) (lf 3162371)) (node (node (lf 963853893275631750) (lf 123159127523406) (lf 963853893275631750) (lf 963853893275631750)) (lf 828762948696850582) (lf 66526963769431) (lf 3440955)) (node (lf 1288047087694594062) (lf 35738221944865) (lf 123709622460577) (lf 3244399))) (node (node (node (lf 9597722763) (lf 136349911810076) (lf 9597722763) (lf 9597722763)) (lf 7046897705) (lf 7315628109) (lf 7584161841)) (node (node (lf 3422740499) (lf 12214362166) (lf 3422740499) (lf 3422740499)) (lf 132503030833297) (lf 63228026216531) (lf 3244303)) (node (node (lf 119307280490633) (lf 14362312790) (lf 119307280490633) (lf 119307280490633)) (lf 35737953443865) (lf 123709622509769) (lf 3162439)) (node (lf 53328528777241) (lf 614467) (lf 1941733) (lf 3449251)))) (node (node (node (node (lf 1006706695) (lf 9664225296) (lf 1006706695) (lf 1006706695)) (lf 1008911880453062800) (lf 118210990497927) (lf 1908841)) (node (node (lf 918828891648401546) (lf 1425443) (lf 918828891648401546) (lf 918828891648401546)) (lf 4094009387) (lf 114912858300615) (lf 1666395090623021106)) (node (node (lf 117108257235091) (lf 15435874362) (lf 117108257235091) (lf 117108257235091)) (lf 3825639475) (lf 14295916693) (lf 3490079)) (node (node (lf 50031738740763) (lf 933989) (lf 50031738740763) (lf 50031738740763)) (lf 136901614182553) (lf 1810525) (lf 3473755))) (node (node (node (lf 13355901063) (lf 10201022488) (lf 13355901063) (lf 13355901063)) (lf 1482921) (lf 7047159881) (lf 15906660555)) (node (node (lf 783705509597364358) (lf 15033720928) (lf 783705509597364358) (lf 783705509597364358)) (lf 15906218125) (lf 53331750363153) (lf 1693419987324829752)) (node (node (lf 47830836371463) (lf 12885917760) (lf 47830836371463) (lf 47830836371463)) (lf 12685058197) (lf 118211661586583) (lf 3162419)) (node (lf 121508719730837) (lf 68723570860061) (lf 123160135106764) (lf 3309923))) (node (node (node (lf 900812294652502150) (lf 100066027552796) (lf 900812294652502150) (lf 900812294652502150)) (lf 127005875364007) (lf 12175202411205714526218) (lf 15906480301)) (node (node (lf 114910844690577) (lf 14362722390) (lf 114910844690577) (lf 114910844690577)) (lf 11216124826914660876304) (lf 123709085524113) (lf 3260675)) (node (node (lf 84628054252200188107210772) (lf 131955220676686) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 100617260679318) (lf 66526426882073) (lf 3375425)) (node (lf 18144022470681) (lf 1441187618644951072) (lf 123709823778976) (lf 3482023))) (node (node (node (lf 11476787339) (lf 1425438) (lf 11476787339) (lf 11476787339)) (lf 11342766217) (lf 15906480331) (lf 132507057856721)) (node (node (lf 5570453523) (lf 123157516910646) (lf 5570453523) (lf 5570453523)) (lf 132504104607889) (lf 118211795902611) (lf 3227925)) (node (node (lf 6789122479188201341064) (lf 15435874394) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 94300641405253634983526424) (lf 119311441666201) (lf 3195211)) (node (lf 35736342700049) (lf 11953940565911115726914) (lf 57731273482311) (lf 3219847)))) (node (node (node (node (lf 2617368583) (lf 123154966773776) (lf 2617368583) (lf 2617368583)) (lf 417827) (lf 127008023044231) (lf 108807456308923179341512744)) (node (node (lf 17043571204103) (lf 475171) (lf 17043571204103) (lf 17043571204103)) (lf 7315267629) (lf 114363102478478) (lf 66528306159669)) (node (node (lf 117108525703317) (lf 1015866) (lf 117108525703317) (lf 117108525703317)) (lf 4094107701) (lf 16443482325) (lf 3227941)) (node (node (lf 10470252690) (lf 1015909) (lf 10470252690) (lf 10470252690)) (lf 33539064487963) (lf 53332555816989) (lf 3318163))) (node (node (node (lf 40133315338247) (lf 10201284632) (lf 40133315338247) (lf 40133315338247)) (lf 1876149) (lf 15638012103) (lf 15906463915)) (node (node (lf 26939175854093) (lf 16107462768) (lf 26939175854093) (lf 26939175854093)) (lf 97318524477583) (lf 132505178595533) (lf 136905573990584)) (node (node (lf 100615582834835) (lf 15033172035) (lf 100615582834835) (lf 100615582834835)) (lf 31339772796951) (lf 972895731106496662) (lf 3359031)) (node (lf 8117414157133615939732) (lf 106115557138589) (lf 53332555800609) (lf 3211625))) (node (node (node (lf 2885787659) (lf 113260167282716) (lf 2885787659) (lf 2885787659)) (lf 8486285992611741450374) (lf 1679437) (lf 925775)) (node (node (lf 7674638256168252850316) (lf 1876142) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751783081) (lf 8265082710607389065360) (lf 3416479)) (node (node (lf 84122774184073) (lf 14362034262) (lf 84122774184073) (lf 84122774184073)) (lf 35737953558569) (lf 66526963769417) (lf 3522881)) (node (lf 18144022437905) (lf 106115288670369) (lf 13060754226330580041762) (lf 3506547))) (node (node (node (lf 13624500363) (lf 548894) (lf 13624500363) (lf 13624500363)) (lf 15637815465) (lf 15906611405) (lf 132506990739664)) (node (node (lf 10403111059) (lf 131953610063926) (lf 10403111059) (lf 10403111059)) (lf 63225610018867) (lf 1744981) (lf 3424537)) (node (node (lf 7969822190145161576584) (lf 1015898) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288719529) (lf 136903762026649) (lf 3211601)) (node (lf 88521223381137) (lf 1745101) (lf 6913024071) (lf 3441021))))) (node (node (node (node (node (lf 1138823) (lf 85771570872336) (lf 1138823) (lf 1138823)) (lf 123708011454621) (lf 56630687899719) (lf 128108608413863)) (node (node (lf 9887797121270329483274) (lf 827422) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1400875) (lf 5436465227) (lf 1085497268139327664)) (node (node (lf 14161436819) (lf 548922) (lf 14161436819) (lf 14161436819)) (lf 92484965266054652776169490) (lf 6241853525) (lf 3391773)) (node (node (lf 32437539397651) (lf 15033319520) (lf 32437539397651) (lf 32437539397651)) (lf 136901614297241) (lf 9150562459341049888920) (lf 3473751))) (node (node (node (lf 9597689991) (lf 136349106503696) (lf 9597689991) (lf 9597689991)) (lf 1859747) (lf 5436416071) (lf 136904835915945)) (node (node (lf 96216999387275) (lf 13825064995) (lf 96216999387275) (lf 96216999387275)) (lf 11611234445) (lf 53331750412361) (lf 136905641074869)) (node (node (lf 30238650343447) (lf 123158187999296) (lf 30238650343447) (lf 30238650343447)) (lf 12416622771) (lf 1540279456911474758) (lf 3326247)) (node (node (lf 51129505521691) (lf 15436054630) (lf 51129505521691) (lf 51129505521691)) (lf 1548349) (lf 68725987057749) (lf 3490145))) (node (node (node (lf 84122371432583) (lf 10201481240) (lf 84122371432583) (lf 84122371432583)) (lf 56628540137479) (lf 15638143177) (lf 129757540335786)) (node (node (lf 114908697059465) (lf 1015843) (lf 114908697059465) (lf 114908697059465)) (lf 96218677297294) (lf 132506252353743) (lf 1711436585663037500)) (node (node (lf 118209782145171) (lf 1015875) (lf 118209782145171) (lf 118209782145171)) (lf 101717107957911) (lf 66526426882133) (lf 3211577)) (node (lf 17044242358287) (lf 103915929829532) (lf 1585320401054597152) (lf 3342701))) (node (node (node (lf 2885902347) (lf 126454307012636) (lf 2885902347) (lf 2885902347)) (lf 3825606697) (lf 6241787981) (lf 7584194641)) (node (node (lf 1812111379) (lf 1425532) (lf 1812111379) (lf 1812111379)) (lf 132503030849681) (lf 1728595) (lf 3383707)) (node (node (lf 119307280507017) (lf 131955757547606) (lf 119307280507017) (lf 119307280507017)) (lf 66524279136281) (lf 123709622509781) (lf 3260741)) (node (lf 53330676293663) (lf 106115221553312) (lf 958565) (lf 3375481)))) (node (node (node (node (lf 1335435) (lf 100065222246416) (lf 1335435) (lf 1335435)) (lf 123708011454609) (lf 118211393167559) (lf 1044962122311188646)) (node (node (lf 95118293082253) (lf 933918) (lf 95118293082253) (lf 95118293082253)) (lf 783720904639398026) (lf 5302214671) (lf 1666395641519816786)) (node (node (lf 10182981059645553156114) (lf 15033172026) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 819754100241744018) (lf 14564368595) (lf 3408159)) (node (node (lf 50029859659795) (lf 15436914790) (lf 50029859659795) (lf 50029859659795)) (lf 106115288604825) (lf 1558296054712647706) (lf 3359067))) (node (node (node (lf 11208351879) (lf 10939990040) (lf 11208351879) (lf 11208351879)) (lf 1417379) (lf 5973352521) (lf 9150634525732254580904)) (node (node (lf 113811198713999) (lf 737315) (lf 113811198713999) (lf 113811198713999)) (lf 15906250925) (lf 62128917192781) (lf 1693419988130267224)) (node (node (lf 30238650327059) (lf 131954281152576) (lf 30238650327059) (lf 30238650327059)) (lf 12685090997) (lf 119311441748167) (lf 3326251)) (node (node (lf 103914386186389) (lf 16643981426) (lf 103914386186389) (lf 103914386186389)) (lf 68723839311931) (lf 105181121531399715324264476) (lf 3195235))) (node (node (node (lf 110511187435657) (lf 10469269532) (lf 110511187435657) (lf 110511187435657)) (lf 100616656707719) (lf 1663051) (lf 13429734148748914294828)) (node (node (lf 97316510998665) (lf 12886327360) (lf 97316510998665) (lf 97316510998665)) (lf 35737416572945) (lf 123709085556881) (lf 3187075)) (node (node (lf 963870385950048390) (lf 13825253454) (lf 963870385950048390) (lf 963870385950048390)) (lf 101167352135846) (lf 53332287348761) (lf 3506491)) (node (lf 1288047087694561294) (lf 1441187618913452080) (lf 123709823844560) (lf 3285391))) (node (node (node (lf 10403029131) (lf 10469998620) (lf 10403029131) (lf 10403029131)) (lf 89464347826477860678582280) (lf 7315496973) (lf 7583965233)) (node (node (lf 5570224147) (lf 113261912113206) (lf 5570224147) (lf 5570224147)) (lf 106114751733905) (lf 50033618214931) (lf 3457297)) (node (node (lf 119309428007061) (lf 15033172058) (lf 119309428007061) (lf 119309428007061)) (lf 66524816023593) (lf 136904298930391) (lf 3211591)) (node (lf 35736342732817) (lf 680003) (lf 2007269) (lf 3506553)))) (node (node (node (node (lf 2617319431) (lf 113259361976336) (lf 2617319431) (lf 2617319431)) (lf 1008911880453030032) (lf 127008023109831) (lf 66528037642343)) (node (node (lf 918828892453707914) (lf 1425571) (lf 918828892453707914) (lf 918828892453707914)) (lf 3020251149) (lf 114912858300559) (lf 2007157)) (node (node (lf 99516339626131) (lf 16107044922) (lf 99516339626131) (lf 99516339626131)) (lf 4094074931) (lf 14832836821) (lf 3522847)) (node (node (lf 50031738707987) (lf 1876082) (lf 50031738707987) (lf 50031738707987)) (lf 9150449853405433594024) (lf 53332555817045) (lf 3490139))) (node (node (node (lf 13356032135) (lf 105563317338136) (lf 13356032135) (lf 13356032135)) (lf 1876137) (lf 7047028745) (lf 15906660523)) (node (node (lf 927820697673220230) (lf 15435874339) (lf 927820697673220230) (lf 927820697673220230)) (lf 8707709976289488486540) (lf 62128917192721) (lf 136904835801273)) (node (node (lf 47832447049751) (lf 13825065027) (lf 47832447049751) (lf 47832447049751)) (lf 16443220149) (lf 118761685926086) (lf 3277107)) (node (lf 121508719730829) (lf 68723839311925) (lf 121510263619740) (lf 3342691))) (node (node (node (lf 1138699) (lf 10469457948) (lf 1138699) (lf 1138699)) (lf 127005338427527) (lf 13893214411) (lf 132507057627309)) (node (node (lf 6493974569610265067656) (lf 1425498) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751783085) (lf 132505178546321) (lf 3293443)) (node (node (lf 84628054252196339615170568) (lf 13825359950) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1515577) (lf 66526963769429) (lf 3408193)) (node (lf 18144022470673) (lf 106115557171377) (lf 123709555343520) (lf 3359091))) (node (node (node (lf 13624270987) (lf 12214255646) (lf 13624270987) (lf 13624270987)) (lf 15637749927) (lf 14832771277) (lf 132507057856689)) (node (node (lf 10134659219) (lf 12214640694) (lf 10134659219) (lf 10134659219)) (lf 8855301943827363070096) (lf 14363033811) (lf 3277077)) (node (node (lf 7969714099905612644488) (lf 16107044954) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288719541) (lf 136903762043033) (lf 3244363)) (node (lf 53328528744465) (lf 1679561) (lf 57731273482279) (lf 3375485)))) (node (node (node (node (lf 4764852231) (lf 15369109520) (lf 4764852231) (lf 4764852231)) (lf 811043) (lf 963883583378350214) (lf 136905372803303)) (node (node (lf 43432789811215) (lf 1335354) (lf 43432789811215) (lf 43432789811215)) (lf 7315365933) (lf 114363102445710) (lf 68727329415253)) (node (node (lf 954862087519248530) (lf 12885450816) (lf 954862087519248530) (lf 954862087519248530)) (lf 7852204085) (lf 14832803989) (lf 3309861)) (node (node (lf 10470252682) (lf 1876092) (lf 10470252682) (lf 10470252682)) (lf 1414163272303001642) (lf 68725718605909) (lf 3375457))) (node (node (node (lf 22541666230281) (lf 123155503644696) (lf 22541666230281) (lf 22541666230281)) (lf 1026919682631073954) (lf 13490512009) (lf 1859787)) (node (node (lf 82209907429036952849072140) (lf 933923) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 96768768688294) (lf 114912858316945) (lf 136904768684216)) (node (node (lf 118207768879251) (lf 15435874371) (lf 118207768879251) (lf 118207768879251)) (lf 1396146674501828646) (lf 118761685827734) (lf 3408183)) (node (lf 8117414157133615939724) (lf 106115557073053) (lf 53332287299617) (lf 3342697))) (node (node (node (lf 5033271307) (lf 117658213859356) (lf 5033271307) (lf 5033271307)) (lf 8486322021408760414342) (lf 5436448843) (lf 843855)) (node (node (lf 7674638256168252850312) (lf 15436464230) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524493969) (lf 8855378520966094717072) (lf 3449251)) (node (node (lf 101715094462613) (lf 123159664394326) (lf 101715094462613) (lf 101715094462613)) (lf 35737953558553) (lf 53332287234073) (lf 3547567)) (node (lf 35736342749209) (lf 869298094524989600) (lf 126459139874978) (lf 3539315))) (node (node (node (lf 7453250302387237781643) (lf 13825064990) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12416524425) (lf 14832738445) (lf 132506990739632)) (node (node (lf 12013723795) (lf 12214747190) (lf 12013723795) (lf 12013723795)) (lf 63225878454323) (lf 5973385299) (lf 3490073)) (node (node (lf 7969822190145161560200) (lf 15033213024) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288719513) (lf 136904298930377) (lf 3244369)) (node (lf 106113677893785) (lf 1876173) (lf 6913024039) (lf 3506557))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26d640682d3119d 0x26de32d865d12a5 0x196c46f80af1041 0x26ee22084009373) (w 0x26f625084390939 0x26fe46f865b11c1 0x1c323dcc8030f71 0x270e3aa89c19006)) (q (w 0x158442149c58396 0x27264018754938f 0x26ac4c285611089 0x27360ca81ca9397) (w 0x2bc4e7c4bf0939 0x1d76372875c93a3 0x271e4d289c71305 0x1c541ea86e30eb5))) (q (q (w 0x27563f687ea93a7 0x276635889d78eb2 0x65448749db87aa 0x277e2ba840093bb) (w 0x1fac4f0c7ed0f45 0x279635985c713c7 0x1aba4f3c1e70b8d 0x65448a46178c2e)) (q (w 0x27043cf49e992ea 0x27b640187e693d7 0x20823a4c8030e91 0x20224f7c9a1096e) (w 0x1c7a4f8c88d096e 0xfd411587690f3a 0x27b64f6873c93e7 0x18c24fac35706a1)))) (q (q (q (w 0xb424f49f784ee 0x27ee23889ba93f3 0x131420049fd893e 0x1b8c3f744c5897e) (w 0x1c5e372871693ff 0x2732500c4030941 0x4841a84a03826e 0x281e0a1853e940b)) (q (w 0x79c504c1950399 0x27f64fe84a09417 0x28360f381e31039 0x1cd2507c4c9093d) (w 0xc2438c87358fe6 0xd8419f4a118456 0x10f4303862e9427 0x285e1d783ce942b))) (q (q (w 0x286634284790cfd 0x10e421084bd0801 0x78409381ce9437 0xc3e193830e943b) (w 0xe7c50fc7490ea9 0x288e30f867e9443 0x1bd2512c4c70cf9 0x143c4fd46f58fca)) (q (w 0x1e6c3f2876493f7 0x28a62d68a2787ea 0x1afa515c2550c19 0x270c0e74a2d8aee) (w 0xe2411f4a2f87a6 0x1fe43fd87a09463 0x28d626385d69467 0x1fda51bc8ad0025))))) (q (q (q (q (w 0x1ea43d34a398dce 0x171451ec75b1477 0xe4c2c186c0947f 0x1b062f585ef1336) (w 0x175a520c2f107cd 0x1b7c3a04a4389a6 0x1c3651c870c8e83 0x1d5a522c9eb0b89)) (q (w 0xf4c523c7f90ff6 0x292e401878e9493 0x1b8c3a74a4d8f3e 0x29463fd874a949f) (w 0x293c3cb4a538e1e 0x22c64588012949f 0x4a52aca4b0fed 0x228c0094a579192))) (q (q (w 0x22d645a80129147 0x126a44fc89f0025 0xabc1f24a59882e 0x28c61c78a3094b7) (w 0xafa4efc56b13bd 0x340ce4a5d84aa 0x12ec200419d833e 0x1cf6401873c833f)) (q (w 0x1aca4ffc9ff0d65 0x1cf43aa4a5f93ae 0x1d0a531c34314c3 0x1c541a18a658dc6) (w 0x29a63f6878494cf 0x29b62958a6b8e22 0x1f9c537c8030f01 0x29ce3a0871094e3)))) (q (q (q (w 0x29d638a8a650689 0x1e2244dc89b0025 0xb5c1f249ff93fe 0x23c41b0896a94ef) (w 0x9541aa4a799246 0x23c42a6890094f7 0x29bc3cf4a7d91ea 0x1fe63fd87f894ff)) (q (w 0x1af238ac6e30e29 0x27243c04a818aee 0x249c1b089888f03 0x1fd438d49c991ea) (w 0x17123a3c22b0e8e 0x8fa371c6e30f4e 0x22b411f4a8385ae 0x1d841fa48ad92c6))) (q (q (w 0x267c464823e950b 0x223432e887e9193 0x2a2632e8920950f 0x1b6c3904a8b925e) (w 0xb7454146db8456 0x2a0e51e83d28e43 0x2a36110822506a9 0x1cfa547c2e507c1)) (q (w 0x2a4e1d08a9194a2 0x1e423bdc8030ef5 0x2a5e3c18a958ff6 0x131c4d64a998b1e) (w 0x187c4b24a9b92b6 0x188c3084a9d92ce 0x187c4704a9f849a 0xd5c35e4aa191be)))))) (q (q (q (q (q (w 0xcdc13e823e9547 0x2a9615586bd0d7e 0xd3a553c2eb07c9 0x2a94554c221044a) (w 0xf9c35585830d82 0x1b061bf820d07c6 0xcd428f81b5023d 0x126c03b80b4954b)) (q (w 0x11cc2004aab893e 0xd3a556c5d50936 0x29b40e74aaf8652 0x2ab625d8aac9563) (w 0x1c82552c0f71549 0x1c865548255155e 0xb1a554c2550c21 0x197c43f4aaf84aa))) (q (q (w 0x13b44ba4ab39116 0xeb44374ab59346 0xeb448c4ab7875e 0x13b44984ab990d6) (w 0x239a55ec9251577 0xafa55fc8530776 0x131c16d86830552 0x2b0e4e981ce9583)) (q (w 0x2b16559861f150d 0xdd64cc874706e9 0x4a3a3c8970025 0x197c4b24a8d951a) (w 0x22a40094ac79292 0x286616d8a189153 0x115c14586550c8d 0x2b2627a853a8cab)))) (q (q (q (w 0x88412e4acb8ad6 0x19fc221862e84bb 0xb741624acd8d06 0x60c4334acf8496) (w 0x2b4e48a8ad19116 0x2b562f585ef0d75 0x2b5e22084470d09 0x1284220847109c9)) (q (w 0x1b843e94ad9893e 0x23542a688e48dc3 0x262c2d2896e8fa7 0x11e432c4adb90c6) (w 0xff42724add8bda 0x106c24f4adf87f2 0x8cc11c839895c3 0x1d2e3a5839e95c7))) (q (q (w 0x1d343edc7ed0fb5 0x2b9e40187d695cb 0x8e41cb4ae98eaa 0x291c1e84aeb8466) (w 0x1fec39f4aed8d92 0x1f5a578c7d915df 0xa0422647d79472 0x2bce19783c69473)) (q (w 0x1fac36486df0ff9 0x1fae251849e8dbf 0x19fa57ac7f90fd1 0x287c1d04af785ca) (w 0x1fcc3664af987a2 0x8ac002871915f7 0x2bfe34d86b295fb 0x2242580c5610d65))))) (q (q (q (q (w 0x1fec3ec4b038d32 0x2c1622480528fb3 0x12581cb031125 0x108a366c6cf0d9a) (w 0xd424f46cf8872 0x2c2634c8692960f 0x1b3e25086cf0939 0x2c2e1108223058d)) (q (w 0x2c361af83611091 0xf82587ca1f0745 0x8d4588c2f1078e 0xd844674b138466) (w 0xd7c4744b159196 0x2c662618400962f 0x1b22372c6e50ea1 0xd9c58047518d32))) (q (q (w 0x89c2f485de9603 0x2c6e3a487f68bbf 0xcfa58ec5ab0d89 0xd8443d4a919522) (w 0x2c861808694963f 0x2c8e15282ab0585 0x225a592c2710585 0xe82585c0131616)) (q (w 0xdf41f04b278602 0x2cae324867c9653 0x1dca596c2c90d09 0x1a644ad47738fe6) (w 0x2cc626385ce965f 0xd0a599c44901c1 0xbe41a84b358482 0x2ce61b38932966f)))) (q (q (q (w 0x14ec20785670801 0x10ec2104b3b8a82 0x14fa59ec5410a76 0x14fa59fc56d081e) (w 0x143c28885cf092a 0x125659f8b3b0802 0x21625a0c4170941 0x145c2004b43876a)) (q (w 0xa1c36e874a968b 0xdc25046dd8e7e 0x2d1e11c82f68e97 0x18ba4fdc9fb0a7d) (w 0x2d2633e868304fa 0x2d2e2b3856d0801 0xd5c1b3835311d5 0x2d3e20c8540969b))) (q (q (w 0x1e425a8c57f0801 0x8cc1cd4aef95de 0x2d56288840096a7 0x1ae435f83330d51) (w 0x2d662aa86b296af 0x18b25adc6970d71 0x2d7635c86bd0502 0x67a5afc28d058d)) (q (w 0xacc52d419f8982 0x131c24d4a5b95ba 0x20be417801296c3 0x2d8e1f3832f07c9) (w 0x1b9e37387f70d95 0xfd40028afb0ec1 0x22c1df81b88ec3 0x14ec28885d28117))))))) (q (q (q (q (q (q (w 0x8b6116801295f7 0x2d5a5b2c4d30801 0x174a5b3c6b90bde 0x161c5b4c5d708ee) (w 0x174a5b5c3f707fa 0x217a5b6c5d50882 0x107a5b7c95d0316 0x2a0c2e14b718876)) (q (w 0x2dce25b85c69507 0x1af2503c9df140d 0x170a5bac6b90502 0x2de60e58b7793d6) (w 0x177a5bdc1290395 0xc341a84b7d8c12 0x2e063fd870e96ff 0x78c1d08a530399))) (q (q (w 0x133c2ea4b83875e 0x2bbc1a04b85841e 0x2bbe27683010b1e 0x114622884530ec1) (w 0x114e22184390c21 0x2dec5c3ca530745 0x15bc29d4b898306 0xd0453981ce9717)) (q (w 0x2e3e1dd83d0971b 0x137a52fca5f07a1 0xfe42e785d3040a 0x13644074b9187fa) (w 0x2e4e0fc81f511ea 0x1b9e2c686e70f1d 0x1525cac2f10cfd 0x1a125cbc02b087e)))) (q (q (q (w 0x29fc2e34b998c3e 0x7fc1f14b9b8a56 0x2e7e1d78902973b 0x27345c0cb810f21) (w 0x10025d0c1950b22 0x1a125d1c5810af6 0x1ad45d2c2c90c2a 0x2d425d3c37107aa)) (q (w 0x13345b24b518af2 0x2ea64f585c696cb 0x27c2558bab839a 0x2ebe0c181ca975b) (w 0x2ec640281d71055 0x38406e802700a9 0x2ed620b85409767 0xb1a5dbc59b0b21))) (q (q (w 0x29342e14b25964a 0x1ea43ee4bb98b1e 0x14a5ddc7970d1e 0x1d4c3bc4bbd84fe) (w 0x2efe00284550db2 0xf362e283cd0d95 0xd02532ca650f11 0x2f060e58a7394e6)) (q (w 0x1e163c289e10b85 0x27862948a6b039d 0x72a5d4cba90395 0x2f0e09b8a6d94da) (w 0x18325e2c1e110e9 0x171a5e3c2510c46 0xbbc1f34bc9894e 0x2f360f088309797))))) (q (q (q (q (w 0x20c23b5c76b07e9 0x291c3654bcf828a 0xebc0fc83d117a3 0x2f5625185c497a7) (w 0x233c5ebc3af1199 0x1e263d4878897b3 0xf9a5edc20b0bad 0x1d7c3a24a319462)) (q (w 0x2f761da88528e8b 0x2f7e29b80350a75 0x126a5f0c4a30935 0x1af25f1c49d0062) (w 0xd5c3584be5870e 0x2fa61da83a097cf 0x21d25f5c0350941 0x2fbe4678bed83ce))) (q (q (w 0xf8a5f8c4c717c5 0x1ffc3654bf3841a 0xd123d3c7a70f52 0x108429b4bf58e8a) (w 0x2f8c2114bf797be 0x27ac0e64be38936 0xe1435f4bf98b8a 0x2ff62b78b5c97f7)) (q (w 0x173a5ffc56f0b9d 0xcc12e4c018a86 0x1712601c34f06a2 0x79443a4c05949a) (w 0x302609b81ca980f 0x302e23e84790b9d 0x203441882f51461 0x79c0f281e1119e)))) (q (q (q (w 0x28c646e889703a6 0xd42606ca690a51 0x9cc35f4c0f8202 0x1832608c6270c1a) (w 0x1d941fa4c1384a2 0x183401b841e8ecb 0x305e30a8c158c16 0x184a60cc41b0c25)) (q (w 0x1ae24fbc60b13ee 0x113c5f14c1b8c3e 0x2f365e68874983b 0x225e44b8013027e) (w 0x67c60fc45717c5 0x74c2eb4c218802 0x309613b862c9847 0x6542c84c278d7e))) (q (q (w 0x1da63b483f49853 0x2fda615c9e30d5d 0xbd44064c2d8ade 0x30be0f381e5119e) (w 0xd023cbc7a90f2d 0x2540e04c31826e 0x2c541b88bce9867 0x275c1e84b15919e)) (q (w 0x30d61d383e0979f 0x30de2ea85170bad 0x1aba61cc6150cfd 0x128c2e34c3b8c2a) (w 0x30fe20b8536987b 0x19f2620cb1b0d91 0x83c4064c438c3e 0x73455f809f119e)))))) (q (q (q (q (q (w 0x1fec3fb870f0d92 0x163c3c787911006 0x74c4738853030a 0x1e4604f81cc8f1f) (w 0xc42401c3810d79 0x88412d4311844a 0x1aa62f786a884b7 0x97a147c223051d)) (q (w 0x17ac50a425f8442 0x26e64dc89b6942b 0x18c2316c5eb0c59 0x17b432c46318bd6) (w 0x18be2f5862e8cb3 0xa22187c225061d 0x178c30e42898436 0x11561f684548c3b))) (q (q (w 0x1a8a352c5e70d49 0x87418546a38bce 0xc2610e83088617 0x193a183c21d060d) (w 0x864124464f8bca 0x10361f5840c8493 0x2b2a2eec21f0bb9 0x8745084acb827e)) (q (w 0x1c861eb87209423 0x2d321bac8c306e9 0x16c45c84b4d86e2 0x2efe1f68bbe9723) (w 0x2ab2228c3ed08a1 0x7744e64aad87ee 0x1b5e36b8004988b 0x1236cc6d90009)))) (q (q (q (w 0x1b4c00246d18da2 0x1636a80048da7 0x8aa36ac7190455 0x1c7411547198e36) (w 0x8ae38f822a8e37 0xfd2137c72904dd 0x1d9c1fa471d8ec6 0x1c7e3e6866087eb)) (q (w 0x1982394c7cb0cc1 0x1f2433047638fa2 0x1c1e3fd87068cc3 0x1bba37ec7ed0df9) (w 0x1ea437f46ef8faa 0x1c263d487088dff 0x1c02378c75f0de1 0x1d7c38547018ebe))) (q (q (w 0x1d7e3f987ac8e17 0x1c8a3b3c7f30ed9 0x1fcc33047238fe6 0x1db63fa87ae8cc3) (w 0x1b423bac7f50ee9 0x1fd438c46d18fea 0x1c763fa871c8e33 0x1b4a3d4c7e50f61)) (q (w 0x1f9438d46d38fca 0x1d963f287648e37 0x123d6c7cf0f65 0x1f3c1fa40058f9e) (w 0x1b5e3ce86d687eb 0x1baa3b4c79d0ed1 0x1d4c39346eb8ea6 0x1cbe3a9872e8e4f))))) (q (q (q (q (w 0x1b6239dc7530e75 0x88400946d98ea6 0x8c611880128443 0x4a113c2270025) (w 0x89400942238446 0x8be1178012844b 0x4a3a9c8a50025 0x22e4009479d90e6)) (q (w 0x1ec646080128f5f 0x4a3d9c8bd0025 0x231400947c990a2 0x4e40580128f97) (w 0x8fa005c00b047d 0x4411f400f801e 0x17841f885dc8023 0x177613b8a14847f))) (q (q (w 0x2eb23e6c1d51711 0xffc55647cf83ca 0x15442a387688fa3 0x1f56201849a8a8f) (w 0x232a3f2ca510741 0x2fa23f6c8cf0702 0xd1c18747f38316 0x3c0058224861f)) (q (w 0x21d40ca8b7a868f 0x1fd60e982011062 0x214a3fdc3ad07a1 0x16542d9858f0316) (w 0x21461b88b8e9017 0xf52439c47d0d05 0x186c4f948a586e2 0x2f7436448b98c32)))) (q (q (q (w 0xf4a45ec5950b66 0x1b5c39c48c18eba 0x1acc5388528918b 0x1f963f2870e93e7) (w 0x164250ac3b90db5 0x16940c586cb14aa 0xefc1f24aad876a 0x2eb604f88749713)) (q (w 0x2f761d7837107a1 0x2fa620185db13ed 0x305a623cbd107a5 0x9641a94c178bb6) (w 0x133c10285d49893 0x1c340e64c4b8b66 0x275c35a470d8d96 0xb2430a8c4d87aa))) (q (q (w 0x1d1a627c6830cfa 0x314600780110016 0xf941c7838905d6 0x2dea629c8dd07c6) (w 0x81c4188853030a 0x230262ac1d3041a 0x192434187990592 0x65443a4c578b22)) (q (w 0x316e17c89f498b3 0x1a1432482c9188d 0x3032623c61f0cfa 0x30d2606c7110aaa) (w 0x5243a34c3586ae 0x1f5c3624c5d828e 0x13cc2284c5f8d1e 0x318e2c7859118c3)))))))) (q (q (q (q (q (q (q (w 0x14a2632ca550b1d 0x1554094858f152e 0x4b44f94c6789da 0xe2c1c88c5093e7) (w 0x2e042c74c6991ba 0x20c40c28b7b18d7 0x31b60e9820d10ea 0xed40c58c650d91)) (q (w 0x31c627688cd18df 0x234a639c8e50d32 0x235463acc3f0cba 0x238c2ca89bf18e6) (w 0xed44664c7791c2 0x145c63b4c798d92 0x235c2d888530a22 0x31de46e840111ce))) (q (q (w 0x21d2639cc7311c5 0x1c5c4668c7b939a 0x19240e986c51002 0x131c0908b490bae) (w 0x31cc46a8bf71676 0x214c28885170b2a 0x239434c88d70b62 0x237420088e711c6)) (q (w 0x31c446a4c7398ee 0x235c2d888530b2a 0x239c47188e50d32 0x21d2638c8dd0802) (w 0x292c2c8848f03a2 0x1b2440087f70e2e 0x1a6446683b50316 0x14ec4698c778242)))) (q (q (q (w 0x16546398c71187e 0x16c442985110a2e 0x239c47188e511ae 0x1fb2638c8dd0802) (w 0x1fcc3348301079e 0x1d7437287f70d96 0x62c2c787991496 0x13b41ab88cd076a)) (q (w 0x214c473859511c2 0x233c0e98b8e8fdb 0x232c26383810bae 0x1fcc32f830111a6) (w 0x163c3cc875d0dca 0x31ce1ab88cd0316 0x13b43f68c1b11be 0x214c473859511aa))) (q (q (w 0x1af447188d70b62 0x100428b851d18e2 0x1a2c2c747ed91ba 0x2d7263ec6c90fe6) (w 0x31d646e88e118ea 0xf7463fc6530d05 0x1a2c3644c8198d2 0x1d5c3a487f90fe6)) (q (w 0x320446783d10eaa 0xd5c4668c73076a 0x30b426385d703a6 0x1fb463a8c1b11be) (w 0x214c47385110b2a 0x1af447188d70b62 0x100428b851d18e2 0x1e041ea47ed91ba))))) (q (q (q (q (w 0x15541b881290a52 0x26d4467883110ea 0x74c10282070402 0x14a453581c88f03) (w 0x1284201852c8393 0x31ce1808bc098e3 0x16941dd8a490d91 0x31d60f78a498d32)) (q (w 0x82c3ae88511061 0x292436489b51002 0x1a6446785a50776 0x48429f485183a6) (w 0x30360948c0c9903 0x20c443a84ed18aa 0x4b42944c55841a 0x281617c8a049907))) (q (q (w 0x20344da81f507a9 0x1fc4469875d0992 0xdc434c86b30cba 0xd9c4f94c85919e) (w 0x14a4094887493e7 0x32263f38a6f190f 0xeec36fc6df0d65 0x1a3a645c6990b4a)) (q (w 0x7744f04c8d8d2e 0x1aba647c5550252 0x72260bc68f182e 0x2034094809f030a) (w 0x81c107885310ea 0x4c422841c983a6 0x164c246852d026a 0x1c3c3888a9514d2)))) (q (q (q (w 0x214c04f8185039a 0x82c100880d10ea 0x236c2aa85511062 0x149a228c1d3112a) (w 0x2a545348593091a 0x6140e6870f0e22 0x203443a8853013e 0x11440e9820b0402)) (q (w 0x1a6464486b288a3 0x193c3b487c49913 0x1872649c29f1923 0x325e38c8c958f7a) (w 0x149c64cc5fd0d1d 0x327603b87469937 0x2dea64fc09f191d 0x21444294ca183ba))) (q (q (w 0x20c42aa81c89947 0x322c47341c9841a 0x203464f88749917 0xdc46458853040a) (w 0x233c22888310aaa 0x31da0e4c4ed0392 0x214c228c8e70b4a 0x2f5c4734c77840e)) (q (w 0x72c4e0875507a2 0x2f5c0ca88cc97af 0x233c58a81d310ea 0x235429d812118ee) (w 0x239a0e4c8d30392 0x1e044298c5510a2 0x26fa3c0c8e109da 0x2cc43c088d5187e)))))) (q (q (q (q (q (w 0x239a0e4c5d30392 0x1c3c54a858f0b4a 0x21d404f8185039a 0x83c103880d10a6) (w 0x72427385d303a6 0x100427e87ed11ca 0x1e0646988e311ba 0x2c564708b911945)) (q (w 0x113c2ed86490c8d 0x164c34786c7050e 0x2a543ec87f90746 0x20343c8870f14a2) (w 0x6541d78b1509b2 0x74c47388cd0d32 0x1e0443a88cf11a6 0x72427385cf0ba6))) (q (q (w 0x100427e87ed11ca 0x31e23c0c8e311ba 0x239c34c85a518ca 0x81c4298875030a) (w 0x2f5e2318bbe962b 0x1b1c04d809d0246 0x1fe40e689cd0b26 0x1d5c41889c11496)) (q (w 0x214c1e982010eaa 0x1a644288195075e 0x74c44a88e7119a 0x12142e98875119e) (w 0x173c26489b5101a 0x1e0458a8b3111c2 0x100427e81c909ce 0x174c47188e511ba)))) (q (q (q (w 0x31ba0e4c8d70fda 0x1a6447347818b4a 0x197c46f8c17162b 0x1e0c53787d90fce) (w 0x13b46434c1791a6 0x150c4728c1711aa 0x2354276857b1062 0x237420081c90ace)) (q (w 0xe9c1f14c1791c6 0x1acc33283570d8e 0x31963f387f70d5e 0x2b9c2938be90d1d) (w 0x239c34c8c6514de 0x238c47288dd137e 0x32144734be991c2 0x305c26388e117d2))) (q (q (w 0x150c47188e509da 0x15ec418856711aa 0x175446e84010392 0x32225f4c8d70fda) (w 0x233c473837109da 0x1fe43634c1798aa 0xdc41d78a5e98df 0x2fa460b88d698ef)) (q (w 0x159c2bd88d51062 0x237420081c90a86 0xf9a0e4c8e311ca 0x13b446a4be98cf6) (w 0x31e630f8c14982f 0x2382642c4e70a75 0x32264698c878cba 0x31a41ee86530cfd))))) (q (q (q (q (w 0x21d40ca87909917 0xebc1e887551382 0x1afc1ab8c8b119e 0x237a645c1d30c3e) (w 0x23346458ca38cbe 0x136440685d311a6 0x15e43f685cf1912 0x32260e488dd0802)) (q (w 0xd5c645c6970d79 0x32244734ca58d92 0x72c52987f29913 0x329e0c281270602) (w 0x144c3c08c3f182d 0x232c1c086bd0d2e 0x20c44298875194e 0x74c2bc820d040e))) (q (q (w 0x16940c58c7c982f 0x311420b8c8098fb 0x1fd4418887511aa 0x1fe463e88530402) (w 0x1d5c4e087491496 0x26d41d783d30eaa 0x15e44df8c17119e 0x233440688e103a6)) (q (w 0x322459888e70992 0x1fb42e785d311c6 0x72446e84010af2 0xe0435f41c991ae) (w 0x6142d2858e8fdb 0x26d65b481c88feb 0x8044068c9f1061 0x16943c74c17840a)))) (q (q (q (w 0x1aba3c7c8530d32 0x14ea640c6b102a6 0x23543c784e708a2 0x29244678c5510ea) (w 0x16cc34188530592 0x238426685cf08fa 0x26d447381d30cba 0x239446b88d30392)) (q (w 0x1f6c3c9445191c6 0x26d65dd858c8f1f 0x19f262ac0310a81 0x1e4c4ea86af0c2a) (w 0x327e2668c869913 0x16343da859f0ed1 0x1a3c2468405047e 0x1f9c5378ae70a4e))) (q (q (w 0x2d2430a85f10d5e 0x11743288c890cfa 0x22f2202c4ed0d32 0x185446686af15ea) (w 0x11dc32e88e10cfa 0x175245ec69908fa 0x234c0e488bd193e 0x239c2a188e311ca)) (q (w 0x237462848bd88a2 0x327e0f98a8298a3 0x1e8429384890b81 0x329e3c98a9514d2) (w 0x12342e08a7f0a4d 0x329e653858d090e 0x21d2654c26d0c39 0x329a655c683185e))))))) (q (q (q (q (q (q (w 0xbb46284ca789da 0x32be0fc8830995b 0x13e2658c1f907a1 0x32ce29f85370202) (w 0x19fc1f4861517cd 0xfa60f38c2f119e 0x314e5f68c53119d 0x1b14364829f0c9d)) (q (w 0x73400d8c62996b 0x32de3e1864e98c7 0x32e620986210c15 0x1abc36286151655) (w 0x28c651888749977 0xefc4294cbd8ca6 0x79c0ed83e9119e 0x1ff44ea8a3110ea))) (q (q (w 0x314a1f4c699197a 0x1a641f486c9074e 0x65463189cc87d3 0x32f643a8c63919a) (w 0x1c5c525889511b6 0xfa42e287ab0f3e 0x1c5c5258c6287d3 0x21d465a88010fee)) (q (w 0x16fc25287650f86 0x318e44a88d111b6 0x1e7c38b8a4b1979 0xfa40e985c50f56) (w 0x236c473869918c6 0x157432e88e1112a 0x23942b088310aae 0x318e17a83e487d3)))) (q (q (q (w 0x13ac136871d1929 0x27542c686af0d66 0x32563fb87fd1496 0x32243b284eb0b19) (w 0x1b1465a86490f86 0x121c25384a5192a 0x129e34c865f0946 0x1f1c30e83f31969)) (q (w 0x9b418e86db0f7e 0x1b2435786b3053e 0x1e8c3fc89d50d8a 0x1a6425385c10f42) (w 0x225446888db11ce 0x197c32e88e111ca 0x8fc348426d87d2 0x9b42cd88e687d3))) (q (q (w 0xf54467426d91c6 0x1efe17a8684894f 0x32263578ca90d65 0x314264ac20307c9) (w 0x9b446b4ca9877a 0x32f61de800e84db 0x80c65fc2f507cd 0x225c0a18bcc9983)) (q (w 0x32d41f98c88912f 0x322651985c2979b 0x28f42e14cc38d92 0x1f1465a4cc587a2) (w 0x1341424cc78ed2 0x332e39282489993 0x3336309843d0c19 0x14fa64fc3ad193d))))) (q (q (q (q (w 0x29140e54ccf883a 0x305e60b887499a3 0x182a669cb650ba9 0x19f42eb86330876) (w 0x237c470862116ca 0x22f41fc865f0cba 0x13b43c08853182e 0x2374471869911ae)) (q (w 0x9b446c88e5090a 0x305e46688d511ce 0x5fa66ac6490d0d 0x2a961f1817d154a) (w 0x335e66985670ba5 0x173c26984cd0391 0xdc43288c4e99b3 0x17345a585711062))) (q (q (w 0x335c66c81d30a86 0x9b446c8c1711ba 0x10e46594cdb91ca 0x336c6434cdd87f2) (w 0x15b45214cdb919e 0x104c65948bd917a 0x11446518cdf87f2 0x305c24288bd0b92)) (q (w 0x336c643826d11b2 0x3386273869299b7 0x32ee3fc89d51975 0x6143c8870f0e22) (w 0x214c43a88d70b4a 0x2e140e98207101a 0x238c34c88dd19ae 0x72426688e511ce)))) (q (q (q (w 0x305c66d84510a86 0x338e242826d11b2 0x114467185c91179 0x9b446c8c17090a) (w 0x290c10385b688a3 0xfdc1fc856d19b2 0x236466d8c1708a2 0x32fa136cc8704da)) (q (w 0x233c40688310726 0x74c0f981f103da 0xd5c34b86ba88a3 0x1d743fc83d10d92) (w 0x128c2e287ab0f42 0x1cac14448bd988e 0x187c45e4c178e36 0x311e1c083e0917b))) (q (q (w 0xed466cc7a70b89 0xdc12d4cdb8b56 0xc42671c60d0c16 0x33961aa8353064e) (w 0x1afc46783931061 0x9e465684dc99cf 0x233a656c67f0cfa 0x4c42964ce98726)) (q (w 0x18a42004ceb89e2 0x15cc2b4840099db 0x33c6312860a99df 0x1702679c149199d) (w 0x305267ac5a70a8a 0x100267bc60b0876 0xf9a67cc5850afa 0x20c44678cfb8726)))))) (q (q (q (q (q (w 0x33fe28e8b5699fb 0x26ea680c61f1836 0x2d5a4ddc51708ee 0x19f2681c3f90c52) (w 0x18945ab4d058ca2 0x342613c8c509a0f 0xf42685c3930d7d 0xebc1e94d0d875e)) (q (w 0xfe42218b569a1f 0xe543298c509a23 0x2d5c35f86a7195a 0x238430f8c1b1a06) (w 0x237432f865d11be 0x187c5ab4d13890a 0x344c46f88e107fa 0x344e46e865f0cba))) (q (q (w 0x1aa268ac4a31731 0x344c4184d17866e 0x238c1368ca70a9e 0x236446b88e70b36) (w 0x194c6088c509a27 0x1a9c1fe8cad0c66 0x187c60d8b570d7e 0x235466f8c8711ba)) (q (w 0x328c13684851a26 0x323611f8c8c9823 0x233a656c62717f5 0x187c6514caf995e) (w 0x340c0e483fd16ae 0x30461368c1111ba 0x344e1fc83fd0391 0x34662c78c591199)))) (q (q (q (w 0x2a82608cc11190d 0x2ffa550c65f0cba 0x1aa268dc47108e6 0x164a68ec62d046a) (w 0x16c3b04d1f889e 0x124c05f803b085a 0x13ac2798bad0182 0x234446d8bb70b1a)) (q (w 0x2374677845d112a 0x23542bb883103ee 0x1bc413688e3194e 0x1e7c525877b0f56) (w 0x150c46b859b0b82 0x13ac630405b9822 0x30401d80411a32 0x1bc4525805b091e))) (q (q (w 0x20343d5879f03ee 0x128c26882c90b82 0x236c328867d0cfe 0x1974470861f112a) (w 0x15dc41888dd19de 0x166c2a18ca711aa 0x304413688e311ae 0x16e30283528077)) (q (w 0x239a05fc3af1505 0x29342c8403b8076 0x16e35b805a885b 0x1a12249caa104d9) (w 0xec46c46f18946 0x2d94682403b9946 0x2d446898c870ef7 0x3044136803b11ba))))) (q (q (q (q (w 0x128c341403b8926 0x9b62e185c1185e 0x72a249c3af1179 0x5046244aa1824e) (w 0x30461df8ca8975b 0x233c2a781f90b8d 0x30be1c383811062 0x170436284a31655)) (q (w 0x2cae2cd879f0fee 0x3144634838d195d 0x2d6e5ad86c49893 0x34225f7c39317dd) (w 0x318633e86850ca6 0xa3a3eac44f0fa9 0x1a0c32382a300ea 0x12742ef89bf0ca2))) (q (q (w 0x31f2147c45714b2 0x282443a4c7d876a 0x27f404c88cd190f 0x1eac20b81f70e2e) (w 0x12fc2e089bf101a 0x20c414784a3097a 0x237467785770ad2 0x328e01d88d30a86)) (q (w 0x1b143b7869f0e39 0x196c33384af081a 0x9b44704ca9884e 0x126c31c88751952) (w 0x14a42e084030046 0x29a43d087f70a4e 0x163c3c98a951496 0x234c46888db18b2)))) (q (q (q (w 0x1632136c8cd09da 0x29bc52585270faa 0x4b41ce83068fab 0x1a842fe88310d2a) (w 0x1b14365840d0afa 0x118c3b887390802 0x1b6436b845d07e6 0x8c0758069177e)) (q (w 0x149c294858d0b1e 0x29bc5258ae70ff2 0x15f62e0879f0f42 0x10020e2c1c510e9) (w 0x150c1364caf8ca2 0x128c220857c9a13 0x328c46a84ed1a12 0xec44a88d111ba))) (q (q (w 0x15f646b88e30a86 0x239a651c4170c15 0x2f8a2bec8d90afa 0x1032684c49b0876) (w 0x1b645df877107e6 0x8c03483f381d6 0x14a4293858d0b1e 0x1e7c5378a4b0ee3)) (q (w 0x2646434d198b82 0x31645db4c87893a 0x292c643844f1a43 0x170c3d5879f0e2e) (w 0x3142691c03b11a6 0x1af413e82ab066e 0x233c1c983e307ce 0x74c5e28bed1062))))))))) (q (q (q (q (q (q (q (q (w 0xe92691c8cd1a46 0x1a2c22a8d2580d6 0x117c5428cc70ee6 0x21d40ca8ba10b1e) (w 0xec46888db0242 0x139c62c858e9a4f 0x10bc6938c598a76 0x2a543fc879f0b8a)) (q (w 0x321c38789c114a2 0x126c207840109fa 0x349e46e803b11a6 0x233c4298c1118a5) (w 0x2f145f684511062 0x196c3158d2703a6 0x234c52c88df137e 0x96a228c8cd0076))) (q (q (w 0x127c309802d18ba 0x304620b86270a7e 0x3144629c6a70d79 0x343a62ec2eb18d2) (w 0x1d7462e88cf17da 0x10041648d210f32 0x26fc681862b0d06 0x18fc31c84591822)) (q (w 0x23744668451089e 0x234c14788e711c6 0x1c6439844518076 0x27e429f473185aa) (w 0x114469149f98832 0x31844df445191ce 0x2d5c3538513187e 0x237422886b90d7e)))) (q (q (q (w 0x1282228c03b11a6 0x144c2004c118152 0x2b4054874698c3 0x163444b8c048e8f) (w 0x1d1c250844f08b2 0x144c27a8c1b15be 0x105c2738cb30a7e 0x225e25188d9187e)) (q (w 0x233462c812118f5 0x1eac3cf87171496 0x33f2602c4a30b8a 0x30140e98bc503f6) (w 0x234c265880d0cf6 0x7ec6734c598076 0x203462c8c05178a 0x114444b89bf0996))) (q (q (w 0x15f446c803b11a6 0x2a143b9845488a3 0x100c0e2852c8ee7 0x23c40641c58936) (w 0x47446781b903f6 0x2dd442983931892 0x1a5c1d381a50d7a 0x344436286cb0802)) (q (w 0x74c0c088dd11ce 0x18ac30f825c912f 0xb4409c8afc98b3 0x233c46586730522) (w 0xe4c1c388e118a2 0x2dd460d8615071a 0x1a5c35086b90d7a 0x117c29686c501d6))))) (q (q (q (q (w 0x126c3b9840308c6 0x153c22780691062 0x16342c7854b0a8a 0x292c3ea86e10ff2) (w 0x1e7c3d287a114de 0x234c44a88d111b6 0x2fbc35e40eb89da 0x1af209cc68f0d2e)) (q (w 0x19cc34b83cd19d2 0x187c470864b0d8a 0x192c5ad42918c2a 0x1db43b482910e52) (w 0x1fdc09c823f0f6a 0x1e4c52586e10fb6 0x17c446888db0f2a 0x20c42a585c519ea))) (q (q (w 0x342a1e6c5c10a9e 0x233c37087f90522 0x1dcc5f687870f06 0x163c2278069038a) (w 0x153c41883cd0b1a 0x33d42e285c10a96 0x13b446988d111b6 0x153c13640eb81d6)) (q (w 0x1d9434f8c5e838b 0x1ca411f86670966 0x11543bb87750f52 0x16342c7845f00d2) (w 0x129a136c8d111b6 0x1a5c35e83570726 0xa46333866f0d8a 0x1ca460d876d1919)))) (q (q (q (w 0x32a2253c5f111c2 0x16fc29385290046 0x1f6c3fb84a70522 0x1e4c525875d14d2) (w 0x714418826d0f32 0xec46888db01d6 0x3ae47385f109da 0x149c294802307e5)) (q (w 0x23c0dc41c580d2 0x233c55f811d03fa 0x2dd41c6839318a2 0x1b2c34b83a70d7a) (w 0x118c20084e50d8a 0x153c3b9883108ba 0x198c0e2854b0a8a 0x163c253818100d2))) (q (q (w 0x292c57387f90b1a 0x23743cf87a114de 0x236444a88d111b6 0x71647385f109da) (w 0x5fc09080c718e1 0x2fbc35e852102f2 0x2b9c253866309ca 0x100444b87f714de)) (q (w 0x1a43b9845d08c6 0x16342c78831089e 0xf340e9854b0a9e 0x71467a85c50b82) (w 0x236c46e88e71a22 0x13b446988d911a2 0x238c07584a311c6 0x15f401d845111aa)))))) (q (q (q (q (q (w 0x31fc62440eb91b2 0x233c35e8b7518ba 0x17f44da8bed0d2e 0x1e4c53485c30a4e) (w 0x13b42c68a950f42 0xee416786da838b 0xe4c46783d107aa 0x1df435e84b906ae)) (q (w 0x1dac38e86970d42 0x225446888db198e 0x194c176868284db 0x1af45ba838d18a2) (w 0x11a440686c50d2e 0xec2e2826d0962 0x30bc19f88ca84db 0x1a5c34486bd06ae))) (q (q (w 0x1b143248caa8523 0x16fc09c85ff0522 0x152c2a7883104da 0x1f6c3d087f7038a) (w 0x292c27e875d0e8a 0x10043cc8793152a 0x2f8c22784570b1a 0x234c46e88e71a06)) (q (w 0x26fc47184ed0076 0x4e646a88df0cb6 0x118c365839d1199 0x17f420386950ee6) (w 0x100427e88d111b6 0x237446984c3097a 0xe4c5ec41c580d2 0x1b1436586970d7a)))) (q (q (q (w 0x153c3b9883108c6 0x1a40e285270a96 0x2b9c3fc858d0b1e 0x1e7c3d08a6f1496) (w 0x13f427688d111b6 0x234c26184bd0802 0xe4c5f441c591ba 0x7ec41888cf1a16)) (q (w 0x239a136c1d303ee 0x203413685c5038a 0x26fc09c84a30996 0x235447180eb11be) (w 0x15f401d88d308a2 0x153c64140eb91b2 0x71604c8a008273 0x127a075c0eb11ad))) (q (q (w 0x105c52c89f9193a 0xa460e7887484db 0x108c01a802b02f5 0x150409082908057) (w 0x1c5c525858d09ce 0x2f142e187ab0f3e 0x115c04c89df1062 0x105c52c849f089e)) (q (w 0x150c01d88d311ba 0x149c011840c8523 0x2c54357439d8a52 0x1e7c3f385c10cd6) (w 0x23541e6c4ed0faa 0x239446c85430522 0x238c01d88d301d6 0x9b4080853e87e7))))) (q (q (q (q (w 0xf32136cc3f082e 0xfcc13688d50fa6 0x234c07588e511b2 0x1b12136c8e30076) (w 0xf3634c86af0cca 0x239a1f9c4ed0ee1 0x1e8c3fc89d5079a 0x23942a185c10f42)) (q (w 0x114625188e111c6 0x13d43a3863f0941 0x337c65989f715be 0x129e46e8c3f082e) (w 0x23543e984ed1a31 0x9b42518451094e 0x234c44a88d10be2 0x235c07588d90076))) (q (q (w 0x9b64df88e111c6 0x1f0447386991799 0x1fe44ea86610f76 0x128c2e087a10f46) (w 0x198c01d85430522 0x118c65a42918be2 0x26d43ed87fd0d8a 0x1f043b6823f0d1e)) (q (w 0x239c34c86610e52 0x30fc27384518076 0xec46985f10522 0xa4633188e311ae) (w 0x1e8a253cc3b1655 0x170c2bec7a11976 0x277c4188bc50b7f 0x1a642a188dd051e)))) (q (q (q (w 0xce4628467391c6 0x1a445ca82eb05f2 0x17cc1ab88cf0cfe 0x19241d383af0c2a) (w 0x1b1436486af0d66 0x146c57387f913aa 0x1e7c3d087a30a32 0x110425e85c10802)) (q (w 0x239c34c86730946 0xec46988dd119a 0x237c472854311c6 0xfe42078cb28ce7) (w 0x1c5c5188c868d13 0x18e432986c51002 0x234c46e8b490c92 0x239c34c88cd0076))) (q (q (w 0x301234fc8e311ca 0x1a7c265880d180e 0x1a24339803b11a6 0x234c47282910ce6) (w 0x129a148c8d70076 0x2b9c64d44a78fce 0x13b434c84a714de 0x198c22888e70ce7)) (q (w 0xa4446a87d309da 0x239446c88d704da 0xf32075c8e301d6 0x1e843d187f913aa) (w 0x19b41ea426d8b82 0x2cdc34842918d6a 0x114651986c8879b 0x1dba34fc9e30b85))))))) (q (q (q (q (q (q (w 0xb4436d46a18e3a 0x2bd435742cd859a 0x9b4333866b0d8a 0x4dc0e7426d8d32) (w 0x1dc627687d48dc3 0x12723bac3151421 0xe041f1477d889e 0x1da43f086a28f0f)) (q (w 0x1e962398b448f2b 0x1e523d4c0990939 0x1272191c3230a12 0xc8c362450988b2) (w 0x115c4e743238d96 0x296423a867c8f2b 0x126a3ddc4bd0c3e 0x12f458c47d388ae))) (q (q (w 0x22561fb8c1e8fc3 0x1b2a44bc2790d09 0xb2468748db99aa 0x273e15983e491bf) (w 0x2e524f1c44f0941 0x11cc5aa4a018c46 0x29bc52583f29463 0x1faa57ac5c30f3e)) (q (w 0x143c27c47eb8806 0x14fc0808c3e962b 0x9c43084b19882e 0x41407e8bb49657) (w 0x182c22389f6966f 0x2dd63c487dc96b7 0x2e5631383950d7d 0x96a5e2c41119e1)))) (q (q (q (w 0x166c46b4bcd84e2 0x3ae47388d901d6 0x149a46cc4ed0a51 0x2e844664bd989da) (w 0x235443a8be98252 0x18fc5ad89be97db 0x3ac689819f0936 0x1efc46e803b11a6)) (q (w 0x21d45f681df119e 0x20c446b849b089e 0x2d2c2ca84470876 0x17540e48b511746) (w 0x344c0cf85d71896 0x81446e803b11a6 0x1a6452f4bef81d6 0x10ec22b81c8980b))) (q (q (w 0x344c0cf849d093e 0x237401d88d301d6 0x4a427689e0980f 0x30be1478b4a983f) (w 0x344c0cf8c1f11aa 0x237401d88d301d6 0x301c04c88e30a86 0x301e43a883111ae)) (q (w 0x173c2ea81d30402 0x234c0758d13033e 0x6e261dc8dd0076 0x16545f64c49877a) (w 0x2d2c5d1883111ae 0x175c21d849b089e 0x67c61d85b30392 0xec46980eb1a26))))) (q (q (q (q (w 0x77443a4bed91ba 0x175c5d1883117da 0xec4698d13033e 0x16cc5f7880d11ba) (w 0x14b25f6c0eb1876 0x2352628c58d152e 0x127c227840f17d2 0x234c689819f093a)) (q (w 0x3ac0e488dd0076 0x13e429c4be99062 0x103c5558009005a 0x113c2018b609557) (w 0x341c2c6852d137e 0x1c444728a9514d2 0x13b40e78c8f0e1e 0x67c55588d50252))) (q (q (w 0xec46980eb1a26 0x21d446b880d11ba 0x20c45f488e30132 0x74c2e4820110ea) (w 0x16cc0e488d717da 0x2fbc0758c3b0b2a 0x105c5a489be8393 0x3ac689819f0ade)) (q (w 0x203646e803b11a6 0x1e0c54a87f510e9 0x203446a84ed17b2 0xfdc3e8847d0806) (w 0x175c2ea85430b6e 0x234c0758d13033e 0x239c46b88dd0076 0x1f4a406c1c910a6)))) (q (q (q (w 0x67c6174875882e 0xec46980eb1a26 0x160c6034aab91ba 0x2afc364869911ca) (w 0x31b43ea88cf0fee 0x150c55588d509da 0x234c0758d13033e 0x235c2d288dd0076)) (q (w 0x74c0e4885311ce 0x67c14747d5901a 0x234c46e80eb1a26 0x173c0e485b70076) (w 0x2374689819f0faa 0xa3e075803b11a6 0x62c555ca4f0745 0x191c46682871016))) (q (q (w 0x21444728b570c06 0x2f8c24d8c0b11c2 0x173c2db847307ee 0x2374689819f0faa) (w 0x233c55f803b11a6 0x169440684ed18da 0x235442988e711ae 0x202e0e480eb051e)) (q (w 0x2394428c2c91491 0x233c4058d010d06 0x23545f184ed18da 0xfdc6058473051e) (w 0x74c3ea85cf0b6e 0x67c46b85a5101a 0xec46980eb1a26 0x239c0e4885311ba)))))) (q (q (q (q (q (w 0x1474200403b91c6 0x7260938b8c81d7 0xa3e200847d0cf9 0x2d423eac61f0c15) (w 0xe4435f480b8976 0xf8c28e8d16901b 0x1e9c2e148cd8d7a 0x234e28c86a88f4f)) (q (w 0xcdc35d48d78d76 0x16ac0f88cc291bb 0x111c13e863091cf 0x2fa60c5858e957f) (w 0x2fb601981010441 0x14fa5f7c1d910ed 0x166c05f4c078832 0x30be2b8853e817f))) (q (q (w 0x343a61dc3711201 0x23ba62ec59b147e 0xed43654c5f893e 0x31b614382c298d3) (w 0x106429f850f13f9 0x2f446874c7b969e 0x15841b88cc497a3 0x6340c886d898ff)) (q (w 0xdac1db83d09907 0xf4418f86c8990f 0x2c3c6874c8d876e 0x64c36b4c9b875e) (w 0x16c42004c9d831e 0x32ae2e78ca98b66 0xf4264fc59d193d 0x274265dc3a906d2)))) (q (q (q (w 0x3c44d49d188ae 0x1a82662c8f90022 0xfcc1ce85a10b3e 0xfce2768a4b14de) (w 0x19f2350c6990d1d 0x23ec21d860b0c66 0x110432e88fd0cbe 0xaf45e64cd5888e)) (q (w 0x126c4774bcd805e 0x110447d860b0c7e 0x339e21d844719aa 0x111c24d86390cf9) (w 0x335447784410876 0x3356673865b11fa 0x16fe34c859b0b7d 0x3312673c59d1771))) (q (q (w 0xacc1c78cc58016 0xf941de868307ce 0x203c475885505ea 0x7940f381db1066) (w 0x21dc0e988f903c2 0x33ba678c5bf19d3 0x23ec478861f1a0a 0x150c47c865f194e)) (q (w 0x33f60f0887699eb 0x166c3398ca707e5 0x23aa1f9c699094e 0x7dc0fc880f0f7e) (w 0xfcc47889df1066 0x275435786150862 0x15f436285c10ffa 0x23b447c859b0b7e))))) (q (q (q (q (w 0x1a642a188f71132 0x163424688ee87e7 0x29bc525877117b2 0x129e27686c50fee) (w 0x307c04c809f18bd 0x2154102880f10ee 0x23c40e984a70b4a 0x2e8c5a585d51066)) (q (w 0x145c34c83f311ea 0x192432884011206 0x23fc66a854311f2 0x20cc45288ea894f) (w 0x17542b8820703a6 0x166c2d288f510aa 0x43c0ab457d8b2a 0x48463e83730086))) (q (q (w 0x150466383070e36 0x139c27984eb062e 0x1bd411f868f0d22 0x1f043e1875f0e6a) (w 0x15c422e8833196a 0x226447688f91696 0x1b1414f854311ee 0x23d2021c6990d92)) (q (w 0x1fe42be804319e2 0x1c043728a4b15ce 0x1fc43f387e90eba 0x185416485f10d5e) (w 0x1a6433e86831692 0x150c47c86ab094e 0x240c47f866319aa 0x33d43e988ee8087)))) (q (q (q (w 0x33bc2b788f50b36 0x23fc47c80431202 0x33a42e140439206 0x329c47787710f3e) (w 0x23ba0abc9030b36 0x23ec44a83178cbe 0x15e45a8877b0c3e 0x150c47c815711ea)) (q (w 0x55e02188f111fe 0x664477848d0b25 0x1ed45e686d7093e 0x176c11f80ed0c26) (w 0x14a434786930046 0x29bc5258ae717b2 0x18542f886af0fce 0x1a6433e86831692))) (q (q (w 0x13b40ab8901094e 0x240c474804311e2 0x150c44c88ed11f2 0x10e47988ff19aa) (w 0x7940abc59b15e9 0x15a42bc88f111ea 0x21dc20089f7101e 0x23cc22b863f015e)) (q (w 0x23fc24d849f1206 0x197447d88cb11de 0x23e402188fd0cb6 0x33542a1889911da) (w 0xdce05788ca8087 0x1f3a253c0ab0589 0x23cc43b857d832a 0x203c26688f511d2)))))))) (q (q (q (q (q (q (q (w 0x10c32e88fd09a2 0xebc3a845bf8a86 0x17342e388f48ce7 0x1fbc1f28a3b03a6) (w 0xd5c1cc86b3065e 0x1efe48084a30a86 0x23d42cd84510b8d 0xf840e985cd074e)) (q (w 0x240434c87bf07ce 0x19fa228c4a30a86 0x329a3dfc60b0c66 0x23d447887c18b36) (w 0x150c47c8ba313be 0x23f417284508f87 0x31da228c8cb0cba 0x1a6422888eb1726))) (q (q (w 0x197447e85431202 0xb9c26e44519066 0x114430f85790f7e 0x23fc4798a9f0f86) (w 0x1214021890311d2 0x197447e865f11f6 0x33542df84011196 0xb9c16145bf91f2)) (q (w 0x1c5c62288e88f7f 0x23fc27685290f16 0x15ec47888330252 0x13240cf880f0ace) (w 0x23bc47c80430a86 0x1702452c8770b7e 0x23a42cd8195085a 0x128c2a1844f1206)))) (q (q (q (w 0x1c5c50488e8885b 0x203c0f285c70f56 0x2e4e47784a30996 0x2645c9837309c9) (w 0x33542a1842d0942 0x21dc2df88ef0086 0xdce1fe88a511ea 0x27f2216c6790585)) (q (w 0x1c5c4748a090132 0x203c0f28b730f56 0x100425e84bf11fa 0x10c66a854311f2) (w 0xdcc43b85bf11de 0x10e47988a511ea 0xb0a1b9c6990d5d 0x2c425045bf85b6))) (q (q (w 0x22960f288768cf3 0x2e4e592825f058d 0x23aa2e0c59b0b81 0x1a6463286b306e2) (w 0x15ec47e89011066 0x23d426385cd1016 0x150c47c84a30b82 0x23aa5e6c7e70f3e)) (q (w 0x2f76480883317ba 0x15e42bd820703a6 0x21da62fc5170baa 0x31962cd858f032a) (w 0x13b45e68c5f11ea 0x31f442a8a6f0eba 0x2a543fc878b0dca 0x100c2a18bd90f06))))) (q (q (q (q (w 0x13b46324bcd8086 0x23c45ec8783152a 0x319602184030a86 0x17540e98a0910ed) (w 0x16cc0cf849d0132 0x100422b8c6511ea 0x1fe463e8855179a 0x1e0c38b86e5152a)) (q (w 0x105c4788bd90f16 0x33542a188f911f6 0x23a448180430806 0x2d22632c8f311fe) (w 0x131c44a86510ade 0x2d2c5e688f098ef 0x335447c8c770802 0x23cc47f88e91206))) (q (q (w 0x319432d88fd0be2 0x2d2432483f298ef 0xfce4808cd511f2 0xebc30a8af711d5) (w 0x1fe44ea86c90d5e 0x2e4c3d087a30c76 0xfcc25184990b82 0x33bc20c89010d32)) (q (w 0x23e42008bcd11e2 0x23a40218cd50a86 0x196c47e85f111fe 0x23d42cd8c651196) (w 0xfce48188f318ee 0x127432382bb0d05 0xfcc22b84bd0ca2 0x196c2ef88fd1196)))) (q (q (q (w 0x2efa1f9cc650be2 0xdc1634af780ca 0x2ac60948ab0979b 0x31962bc877b16a1) (w 0x1eac3ae8d0f1205 0x23ac47481fb0b8e 0x134416482e5101e 0x1944621867f0946)) (q (w 0x319447a88cb0a86 0x23f432f88fb0c3e 0x23e41f988ef0cba 0x329e17382c498ef) (w 0x18dc1634cb589ba 0xc401b8cb51886 0x31dc677841f182a 0x335447c861f18ca))) (q (q (w 0x23f432f88fb0086 0xfcc47788cb0cba 0x1d7468788e8982b 0x12ac0fd85c70f56) (w 0xb9417388eb101e 0x240c3428c778592 0x232c32e88fd0a86 0x183265ac3f311de)) (q (w 0x1f0c2288cc7849a 0x23a447f88f30c66 0x232c32f88fb0cfe 0x197447e8903182a) (w 0x137417383f311de 0x197447e8cd5196a 0x16e41f988ef1196 0x23fc22888f28f87)))))) (q (q (q (q (q (w 0x2ac5b888e913be 0x30544658043058a 0xfcc47788f91206 0x240c63b85b909ba) (w 0x181c2a188cb19aa 0x23ec3e186230086 0x23bc32e88fd0cbe 0x18ec3414cb587e6)) (q (w 0x181c65a82bf19d3 0x150c48187c318ee 0x23f432f88fb0086 0xfcc47788cb0cba) (w 0x32d632886828f87 0x240a678c65d11fa 0x232c6788c7798ee 0x30aa67ac65d11fa))) (q (q (w 0x240c47f85c10d32 0x240433f861511e6 0x194467a8c770946 0x23f44658c150f86) (w 0x150c1f988ef0cba 0x2d340fa8c048f87 0x15c429983af1066 0x23c430388eb101e)) (q (w 0x10143bd82e505ce 0x23e41fe84cd19e2 0x33542a188f711da 0x232c32f88fb0086) (w 0x1f0c47a8c151202 0x23a4481865d11fa 0xfcc47788f311fe 0xb842288c5e880b)))) (q (q (q (w 0x1e04162875d10aa 0x13b401880370f16 0x2e8c478841f17b2 0x1a6420284011696) (w 0x240c47488ff11e6 0x100c66a854311f2 0x305448088cb0086 0x197447e87c311ea)) (q (w 0x1632021c3f311de 0x10162e183f3949a 0x11462c98a970a4d 0x1752293c8f91989) (w 0x79c43b47c38992 0xbbc1c783e6949b 0x2d360ed8876952f 0x30561de838907c5))) (q (q (w 0x232a5c4c2e91711 0x9ec5cb4c2b85c6 0xb125cbc0d901ba 0xef42934c5f815e) (w 0x9dc12f4c77877e 0x335612682be998b 0x252678c47d1691 0x33d60dd81bd0562)) (q (w 0x34161c4838f0a4d 0x2132683c1850399 0x2b424f4d1383e2 0x33fc35c4d198832) (w 0x2d5c68e8b5c99ff 0x14dc5f6853e96af 0x8cc16d8acc9a3b 0x348e33d82c29a43))))) (q (q (q (q (w 0xf4a693c47109b9 0x298c1ea4b0f961e 0x34a658a853e94c7 0x127a695c0ff0449) (w 0x9541a949fb93f6 0x88c11082c69a5b 0x298e1af8a629a5f 0x182c309827704b5)) (q (w 0x34c630d8afc84b7 0xf4a699caf307c9 0x14fa69ac3ad03de 0x34de20c8b4f0a1e) (w 0x184a548ca910741 0x105c12d4d39882e 0x34ee180869284b7 0xcfa69ecad51335))) (q (q (w 0x328c4c74d3f8602 0x2ed26a0c5e90bd6 0x27ee20b8b4113f6 0x184a6a1c4170c21) (w 0x1df26a2c02f0062 0x187c306477d8946 0x1a642b086de9a8f 0x35262d8819e8dbf)) (q (w 0x2b5c6574d4b8bae 0x353621e8422995f 0x2d4435e851d0b9d 0x10ec2114d4f8802) (w 0x2040418afc9aa3 0x354e314867c8107 0x204a6aac1370a51 0x355e493887b03ca)))) (q (q (q (w 0x356643f818310b9 0x60c4344d5b9212 0x170a6aec917111a 0x4dc5c64d5f8b56) (w 0x358e36b872c9ac3 0x359641282e31261 0x265c007800b0f61 0xb7416b800a9acf)) (q (w 0xb7416b83469ad3 0x35b644480109ad7 0x3c0058223057d 0x35be007800b0442) (w 0x244c007800b113d 0x3c005879c9ae3 0x35c26b6cd6d1112 0x446b74d718022))) (q (q (w 0x3c00888a29adf 0x1e026b9c92b0016 0x35de2768d758d32 0xe234fc69f0d65) (w 0x333420f4d798836 0x9e413982be9af7 0x12e02581769afb 0x25526bfc28b058d)) (q (w 0x21ba6c0c4ab096e 0xb1a6c1c59b0b3a 0x194c5664d8584a6 0x169448e4d878476) (w 0x21b42b0882a9b13 0x25ec2b0883c9b17 0x363e5b286849b1b 0x3646487859d10ad))))))) (q (q (q (q (q (q (w 0x16cc2ea847b0385 0x365612983549b27 0x25f26cbc4f50801 0x360e6c188610b56) (w 0x269a597cb2f12ad 0x1a6434e88c71172 0x1a644bc4d998bc6 0x174c5b485b69b37)) (q (w 0x1e163c288d89b3b 0x367e1fb83f90b6d 0x2db256dcd8315b5 0xe441f34b6d9b3e) (w 0x14ec5ef814a9b07 0x2ac053879c9b43 0x133c26a84009b47 0xb401982c49b4b))) (q (q (w 0x35b26d4cd2b1b4f 0x191a6d5c2e105b6 0x111c6124dad8bbe 0x309a612c6bb0d7a) (w 0x3094354851907f2 0x13841fb84e2984f 0x138e1fe84dc89c3 0xb0a6d7c04f02ed)) (q (w 0x18ac44b4db18132 0x36ce5b285ce912f 0x34aa6dac4d70801 0xd3c1a980b10166) (w 0x1fe43c14db7858a 0x32cc00484209b73 0x111c3184dbb89f2 0x1ade35b82811b7b)))) (q (q (q (w 0x222a6dfc59b1105 0x2234543865b176a 0x370e313860c9b83 0x12724f9c55513e5) (w 0xf126e2c4c9015e 0xd3a1e1c3c30472 0x13b462843c58702 0x246c2aa88349b8f)) (q (w 0x24042aa88329b93 0x1c01b8d1c9b97 0x373e22186309b9b 0x37462a68555107d) (w 0x3744424854f1311 0x257c2b0883a9ba3 0x37562b0882c9ba7 0x375e16e837d07cd))) (q (q (w 0x376619681070621 0x348e2218d230c59 0x376e1fc83fd09bd 0x37466e88dd312d5) (w 0x1e726e9c32d069d 0x1f5c3634ddd828e 0x14dc21e8bf69bbf 0x211c2a789869bc3)) (q (w 0x1d603a82be9bc7 0xd4c1a780ff0621 0xafc12a8acc9bcb 0x379e11982a50566) (w 0x35b26f4c44500a5 0xb126f5c3bf077a 0x2e8c521407580ea 0xe2c6b64ded87ee))))) (q (q (q (q (w 0x14646574def8722 0x1a52657c6bf0d76 0x37c627688d916ea 0x9de13e82770589) (w 0x348e6a68d23093d 0x2fca6f9c1d51541 0x1cbc3bc4df58726 0x37de21f80528ef3)) (q (w 0x283440481fb1109 0xba41778526941b 0x17542b3819e9bf3 0x37f65a585d69bf7) (w 0x42c17c86970671 0x1fe40d583a10d92 0xce61da870714a2 0x34123a3c0af0e8d))) (q (q (w 0x28346ab4d0586fe 0x30560ff8c14941b 0xd1a6abc209152d 0x130c6a943478022) (w 0x354e14585be8987 0x33726cac1491b29 0xfec6814cdd8882 0x1f461fe87d09a07)) (q (w 0x30923b9c3ed0ee5 0x8cc6c34c2595aa 0x22e62f188b89b0f 0x1a2234dc69b1b31) (w 0x8ec6904d998ae6 0x31fe0fc8c7e9a43 0x292691cb251a45 0x21ba052c6d30dda)))) (q (q (q (w 0x35c2376c98b03b6 0xb462a4d719226 0x37fe1298ce498ab 0x27fa700c3bb15d9) (w 0x33124ffcbd90d32 0x20a2701c0370c0e 0x2172702c95b0956 0xf82703c8070956)) (q (w 0xddc6b74e0986ee 0x2d444014e0b86fa 0x383e6cf8db29c1b 0xb0a708c14d06a1) (w 0x2412e4e138c8a 0x17b433f425d8622 0x108429f4e158bd6 0x386601683529c2f))) (q (q (w 0x114270dc2551849 0x387624e8403089e 0x18c63068ccd0c61 0x164470fca550ea1) (w 0x388e34c88e69c43 0x2532712c0af093d 0x1e72256c81d095a 0xd3a713c0b30162)) (q (w 0x37ac1f14e29861a 0x38b61da87509c57 0x3c717c0111a5d 0x38c616b82dd1ad2) (w 0x35a400780110f5d 0xddc719c2dd05ae 0x1f2a71ac98f125a 0x266c005800f0022)))))) (q (q (q (q (w 0x35ee6bd86129c6f 0x38e600384590d9d 0x261c4b788d912bd 0x38f63248dac9c77) (w 0x38fe4b4869912d9 0xb1403a802d016d 0x390e07e814a9c83 0x2a3a722c28b057d)) (q (w 0x29543644e47874e 0x112c02a4a558fea 0x132c26382129c93 0x120624080969c97) (w 0xd42594c2f11651 0x13b43474e4d828a 0x39462d98b4a9c9f 0x382a633c5a518cd))) (q (q (w 0x441134e0b8bd2 0x394e2f4800b001e 0x88272ac2550c61 0x144c3544e578022) (w 0x26b434c89a89cb3 0x21b42d2897a9cb7 0x21ac2d289789cbb 0x372e6e588f09cbf)) (q (w 0x6b2730c51d16ad 0x532731c0690102 0x1cc3ce4e658a66 0x2d12733c02d01fa) (w 0x150629d85410876 0x37725a2c55511b1 0xbc70c4ddd9b2a 0x110c22086be9c33)))) (q (q (w 0x15bc2c1814c8887 0x39ae0a2882c9cd3 0xd3a736c14706a1 0x1f5c3a84e6f84aa) (w 0x170c51987509ce3 0x39d626386849ce7 0x1afa73bc2dd19a9 0x189c469c6bb11a6)) (q (w 0x9ec5524e798722 0x2a9610683e70ba6 0x394a73dc3010681 0x1d4273ec37b070a) (w 0x20ba73fc3d3148e 0x2c420800f0022 0x2c1114e819082 0xe838022))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(21,569517707961641409315949715604),(29,174),(33,14564114486),(37,65289410570967669760229511),(45,75264229494205337832972438),(58,96768768655499),(65,16616688715103144019930474951534026758),(69,58337054090517623562469515),(82,193138594659002634868287946758),(95,309514329630174497402702397472),(117,1103507267864068296),(156,12618009843415447429145),(171,170160293181954607343761458004165266784288),(206,1278107),(207,1026944424327389391),(226,113813010046991),(228,16926990841650492131713038),(272,91819019944070),(273,94018043199622),(274,98416089710726),(275,124804368777350),(277,14905419600110310195234),(278,92918531571846),(279,95117554827398),(280,99515601338502),(287,23757373539),(292,1324114368224616454),(301,69823804979453883109982342),(302,8486313020257289437351),(303,1035927981128999046),(310,37783396492999085485949016),(311,124523196595302106745061384),(315,128104850071694),(324,163830185680906),(327,72846340947973834312122568),(328,931027628072796158036596424736),(358,123616834470152191827386402),(387,11289668611578937106450),(388,11289920813158069854226),(389,11289920815357093109778),(391,101716839293074),(392,12081062034),(395,113261912318006),(401,517249969341432039186687935647780430217282),(412,69289822828910869351608530264234631194),(419,1026919683100868776),(441,13872514559911175979096),(442,614054529363309102598229131288),(462,846849518089030855946956030024),(481,12886450332),(482,1121502422369714342),(486,111832427540413526741770338),(500,13652184952592550117426),(505,1589821252104241226),(506,14794739153262386675778),(514,29319845736440270149992480),(518,12027736546106405347334),(534,8892398111550401233038),(545,136903225057464),(552,27506309415048039130251290),(553,127007620407462),(554,1486230763086635018),(576,1067447680156934282),(585,5050916748228279694518374927654944),(586,68917073721254765286482070),(595,792729752825897095),(598,8265069165717538734161),(609,1121528814205788361),(610,1026937277300465809),(624,1080987069898670224),(625,8265100726655300206736),(644,114363101986955),(659,819754099772031030),(672,8412710711340798935190),(675,122408203798455938494070850),(702,29319808829436374502596625),(735,1085463729074946190),(736,12987070831177367224400),(750,136355079839911),(751,1884387),(779,13872496542763753201752),(782,13282160193960348811304),(790,1080992019110232232),(791,1117020816129196200),(792,9150666051479267508390),(807,1639371844329504812),(810,1017927328997957805),(812,131957301805228),(816,213862528630862),(825,114852565094406981989965883),(828,932356186829086859),(836,118761685901513),(845,569488992394374353920775962668),(847,36574286124867380446691360),(848,13651153631026661310546),(849,13724918087124272185396),(850,13724936103172250435636),(852,16443408564),(859,131957033476281),(864,1121520015226888345),(870,14351864145614343323654),(871,8486466158039661658246),(872,14499438098204019736582),(873,14647012050793696149510),(874,14315123789751604543522),(875,14942159955973048975366),(876,15089733908562725388294),(877,15089887040847405711394),(878,1400713496383414322),(879,309521584070576447955929595929),(880,10551929453568162258958),(881,1932097572630560800),(882,3547451),(883,37782916774058281973399612),(885,3350797),(886,1008892086759727135),(887,3481873),(888,132506721845329),(890,3252501),(894,3449113),(895,3514649),(896,3547417),(899,3416349),(900,3514653),(901,3547421),(902,309517654212945806846964482062),(906,3514655),(907,3547423),(908,14499591230488700059682),(909,14647165183078376472610),(910,14499591248083033849922),(911,217710819328078),(912,69823878667341090608521391),(913,3186983),(915,3350823),(916,215511796072526),(919,3350827),(920,277328793864097631546246447120),(922,3186995),(925,3350835),(926,3383607),(928,3449143),(930,3547447),(931,113809252556943),(932,3383611),(933,932356184748441735),(936,14020088512500852293692),(937,80273610948675),(942,3547457),(943,3187043),(944,2028448957264014187361744988487686),(945,224307889094734),(946,14647165200672710262850),(947,3187015),(948,14942313105852063088706),(949,15052993570294320398402),(950,3219811),(952,1022601344229814078840305811543),(953,30226244894692669982834698),(954,282280554205729115229634494482),(956,2711851),(957,8892375604000980631757),(958,113808983597131),(960,4612208486017445355549),(962,284755528881373903497283764246),(963,1121502422705299616),(964,3514711),(967,3039579),(968,10551893412126692425745),(970,113813211979918),(971,3514715),(974,80273610948638),(978,1026942225639629000),(979,37782916796576830268604448),(980,114363102478351),(982,3285347),(983,1035908187906162790),(984,80273610948722),(985,1080944184179867760),(988,3383655),(989,9187564043225576104141),(991,1085463728873414798),(992,37783175050993312446734415),(993,1013430876330262673),(996,702641815480746012),(997,1116972981198831736),(998,26296350451642499535708185),(999,3579064710499651502097),(1000,1013423729370775712),(1001,114363102503110),(1002,1121528813870399686),(1003,3121523),(1004,3416435),(1005,3449203),(1008,1085492868750647503),(1010,1292566082363998234),(1013,113808983597127),(1014,1121523865061171383),(1017,11585118278274758623261),(1018,12765709898993713274909),(1020,3416445),(1021,11806208973589243494429),(1025,1121530462130938039),(1029,9187505493132019638479),(1030,1121523865061171369),(1047,684627416971264024),(1064,438268557303517604303000043549),(1081,1085489020191482032),(1082,1040449725382910157),(1098,1035945575999725773),(1099,1121528812326559913),(1101,819735405792378934),(1103,80273610948666),(1105,864771402066083904),(1106,819708462119526417),(1108,927821796849270862),(1110,963869287847886934),(1112,80273610948698),(1114,1008886590141939808),(1116,2454431560583041301546289728946210),(1118,5050916748228279694518374927663136),(1120,1950094376806252576),(1122,11326598117525976858630),(1124,98967590600828),(1126,9187473962985214902432),(1129,136904768422068),(1131,1121523865128206516),(1132,12618090910408166268950),(1133,940907276197746886020248076348),(1134,1121523863249158325),(1135,11806713413031996907552),(1139,37783211944479808718872593),(1242,35063091961364546388115530),(1243,15436726385),(1244,126453434687504),(1245,125359158403281),(1246,113813011112078),(1247,16108011694),(1248,3383583),(1249,2629919),(1250,1445673074652561430),(1251,9150621011629736509529),(1252,9150593972441799458873),(1253,9150666047626010296409),(1254,10551947470165694996502),(1255,1067459226371465376),(1256,113813212225681),(1257,1292568830941724704),(1258,3449209),(1259,3088705),(1260,1445722008624889912),(1261,36574286156377732283760672),(1262,1008859099196284955),(1263,1026940026482163865),(1264,26599578134303431016497166),(1265,113812742193227),(1266,36574286124865180886564896),(1267,12986944725439260139551),(1268,126450682552347),(1269,2892063),(1270,3088695),(1271,8855473062466563088465),(1272,1080943081916342302),(1273,4464634531228745654297),(1274,100617260548153),(1275,74962256293719262832951494),(1276,972895730972352647),(1277,8523422700980246069390),(1278,8412692695292820635790),(1279,309521584070549424160954171448),(1280,1085497268072095913),(1281,86441553801713007995387935),(1282,101167351095319),(1283,8412683683694915035271),(1284,10551947470165694996494),(1285,86441775180659589822799886),(1286,123158188392481),(1287,1013423728900579470),(1288,282280554095039643588122443794),(1289,11437526296992653131814),(1290,1012672734756945604285477224482),(1291,11806479192865622130736),(1292,1085495067303862445),(1293,72846267160992591470190726),(1294,10551974489564368805902),(1295,2629947),(1296,1445688469694595114),(1297,1121528814205984944),(1298,1085497268139466959),(1299,12876277769596593307714),(1300,2028478672963555933725056765018140),(1301,1044962122311065775),(1302,1121523864993988761),(1303,19647258394216945615552526),(1304,1026942225236975816),(1305,3121505),(1306,1085491219751624864),(1307,963850593868234838),(1308,65289669010057027776749704),(1309,3514721),(1310,2892097),(1311,1445708812874547232),(1312,1085473625417785504),(1313,1085491219751575712),(1314,1292586425543950368),(1315,3121473),(1316,309521584070549411513952895005),(1317,3383643),(1318,819708462857895969),(1319,2842939),(1320,3416379),(1321,2580767),(1322,309520072064724675183499272221),(1323,80273610948732),(1324,1040449725382910154),(1325,1080994216724144288),(1326,1040432131049119914),(1327,36574286084320138514333728),(1328,2629943),(1329,19647073926779507122053142),(1330,2810167),(1331,1292563883072208918),(1332,3449175),(1333,2810143),(1334,26599578080260235488083990),(1335,3383639),(1336,3088727),(1337,1292563883072307222),(1338,1292563332980850710),(1339,869298093920985248),(1340,9150548936445525671993),(1341,1040432131183337622),(1342,9150593984536427307062),(1343,2892119),(1344,1121530462063755417),(1345,29319845722916825407553568),(1346,14315123807345938333762),(1347,16107814942),(1348,113262583488576),(1349,131955221332032),(1350,824241204979908742),(1351,1085473625686343855),(1352,18136064262251954405949466),(1353,1400652473420890138),(1354,3416411),(1355,869287647553724561),(1356,1544785255830536218),(1357,1013424823445880910),(1358,9187528005075795230806),(1359,1085494517078286505),(1360,10551785325735635533849),(1361,136905573990457),(1362,8302007716804031750297),(1363,1085473625686253728),(1364,1044962120432017583),(1365,1562782060006162458),(1366,4612172457219889520669),(1367,1040432130981970062),(1368,26599578080260235488075790),(1369,15436726302),(1370,126450683011155),(1371,85766269542459),(1372,85769557909565),(1373,864741162073350208),(1374,105558955417664),(1375,1117024664621359281),(1376,8892344067255361183910),(1377,19647110820264355939139598),(1378,136904835711006),(1379,126458200178774),(1380,972895731307430035),(1381,118211795427475),(1382,74962293209726508034556072),(1383,869295345141883022),(1384,1035913683047768091),(1385,126454307012635),(1386,16711983288),(1387,132505715417264),(1388,72543814295617704243101838),(1389,15033663581),(1390,131957301846188),(1391,1080987070167130256),(1392,1040445877024571527),(1393,1116994424628682904),(1394,3039547),(1395,3383667),(1396,3039553),(1397,1116998273120780461),(1398,37783211921949166198521888),(1399,2332704912893443004169322554933270),(1400,3039543),(1401,103916265373852),(1402,156546838408199490898281799097936335093792),(1403,23576857725373137717157894),(1404,19647258443769736931311642),(1405,8302007728900605739158),(1406,2028404384168011861222355525255174),(1407,13872496542212319518776),(1408,13872496542762679066649),(1409,136347294523422),(1410,977373487780929670),(1411,936862532081139847),(1412,13651153631026661179442),(1413,80273879416966),(1414,1116976274834137143),(1415,19647258443765338347929626),(1416,72844901903755158689751196),(1417,1085473625417785500),(1418,14564352146),(1419,819690870202114073),(1420,1040450275608486035),(1421,3121467),(1422,14020088509751603503133),(1423,864757652734271518),(1424,13651108582383788974135),(1425,103915594293390),(1426,96218677321870),(1427,11585073225236054728730),(1428,1085473625686335657),(1429,1044962120431968425),(1430,132506722107441),(1431,113257818792014),(1432,1085491220020134095),(1433,65591900464948588764602508),(1434,1396207697464320022),(1435,1040449725315375251),(1436,9150449786876590481433),(1437,68917073721256414755258518),(1438,8486470663288824971398),(1439,1013428127551529110),(1440,1040449725315760270),(1441,7084252354570109820987),(1442,103367622207080622914215958),(1443,8855301946026721869968),(1444,74962293209726508034818248),(1445,1026944424662982860),(1446,819708462119526429),(1447,968389382498336903),(1448,1121521666642092236),(1449,9150449853405299318936),(1450,1026942225236984008),(1451,75264487744119319828267208),(1452,13872496542762007986201),(1453,74962256293719262833090758),(1454,75264635363109006095352008),(1455,96218408665227),(1456,1085491219147604166),(1457,106115020226720),(1458,1085492869623087313),(1459,136904768684244),(1460,123709555318944),(1461,9150598488137598763160),(1462,123708548317340),(1463,963856087936098331),(1464,977398780709625990),(1465,12987016787981636993041),(1466,3039575),(1467,1292586425544015904),(1468,29319845722898681519357974),(1469,10551929440923711389721),(1470,15235342503),(1471,828762948898046099),(1472,2842911),(1473,309504657042854804172140847118),(1474,1013430876196315281),(1475,1292566082363932698),(1476,869289846577012881),(1477,1121520016703504534),(1478,16926990841650492131688462),(1479,11806479192865420607517),(1480,8855450584058294812829),(1481,8486322025257252274310),(1482,1121523315305160857),(1483,62871485144761566481203340),(1484,1121528813870252208),(1485,29319698144468883111936022),(1486,869298094524833945),(1487,819690870403457078),(1488,27808651491856696322809878),(1489,1026944424662892697),(1490,132505110650929),(1491,7626978365443625745080110658355225),(1492,29319698112917294823981078),(1493,29319698112917294823981070),(1494,1040432681274515591),(1495,10551803340134145040406),(1496,5756068777307792465944),(1497,515043509127709532471063355532),(1498,1040449725517127830),(1499,12765709902292852490266),(1500,29319845736440270149648410),(1501,1562812850090295378),(1502,900821639964467334),(1503,23576857725373137717116934),(1504,16926990841650492131721238),(1505,26599578080272879938953242),(1506,1121523315976560841),(1507,1085494518957400233),(1508,12986944725439193096224),(1509,869295894494970001),(1510,896312544523829383),(1511,1697892797673570336),(1512,309517654212968340240143351840),(1513,309517654397557380915957006361),(1514,1585381974309830688),(1515,32946106614362808659296262),(1516,12618090910408166268998),(1517,1013428677374058641),(1518,6490985149463174725240367836741664),(1519,118761685926023),(1520,113813011087441),(1521,8486466158589753508040),(1522,1121530462130856089),(1523,1693455172837998696),(1524,12765561280206010277917),(1525,932356183674699911),(1526,116009685147786),(1527,819690869933482013),(1528,1085491219147604103),(1529,1013416031648415897),(1530,1950088878576943126),(1531,8486475169637500305608),(1532,29319845686869884500393998),(1533,1121523865061089449),(1534,616567892894588977933727752392),(1535,1121520017039089872),(1536,123709823778905),(1537,8486331036855090659496),(1538,309521584070535900715876286496),(1539,972895730904776839),(1540,10551929453568162258970),(1541,130307229155533),(1542,10588976081698453446681),(1543,950360688727310483),(1544,932356186828841099),(1545,1044962122311065769),(1546,106115020071065),(1547,30225064149931420949954570),(1548,1040455772629418119),(1549,1121530463808970968),(1550,8486466158589753491531),(1551,284753715345052483775252078606),(1552,69521647356566367232450760),(1553,123709555343393),(1554,9187577558973266985127),(1555,75264487744119317680521383),(1556,12765561280205473407007),(1557,869294795520090166),(1558,75264118786712700272099528),(1559,1013428126947156118),(1560,11437373169657520209951),(1561,4462635249165255837419295248351370),(1562,106114683740217),(1563,123709354016928),(1564,132506990280809),(1565,9150404751430072582169),(1566,1585381974309797920),(1567,1040450275608510671),(1568,1418702609883824188),(1569,1121528814205984976),(1570,86441553675596823252877329),(1571,1121502422705299632),(1572,58337349238422802915295372),(1573,123708816728209),(1574,36573843362462369216593952),(1575,596758433233301074223644999712),(1576,27808651550416138681237526),(1577,1121515068766748853),(1578,118211594018951),(1579,40047212384116887434380128643958702106),(1580,9187564044322335940742),(1581,100615380738099),(1582,309514329630138468605683433504),(1583,932341891634348177),(1584,1103507267192979656),(1585,1085473625686147217),(1586,9187564043776204480729),(1587,2535600816705940878192147867844633),(1588,14020088505352482938909),(1589,1292583676697788442),(1590,96768768458795),(1591,1878069771875745852),(1592,103370795438902506085302294),(1593,284744042757759830836367278102),(1594,309521584070549411513952870417),(1595,7121294492848293650486),(1596,75264524642109967228846280),(1597,8412683685340961161351),(1598,940939013525403965817992208413),(1599,4464548965583463874585),(1600,13872496542763148582935),(1601,123615100291544634567647238),(1602,118761685434451),(1603,11806479223652350337056),(1604,1715924790516842528),(1605,136903694680181),(1606,114859759342597481028821024),(1607,36573216146123571549315086),(1608,277331515718236839119298248748),(1609,277331515718236839119298248765),(1610,869298093987963025),(1611,2271889873848535090615370251567138),(1612,13651113095330674655303),(1613,37781330205425513064038426),(1614,122407096840658888262115334),(1615,29319808829428677921341469),(1616,10551929440373620023313),(1617,1044962122311327951),(1618,114857140314784724117061689),(1619,1085463728604979342),(1620,1026944424931295389),(1621,8412728726288929980573),(1622,1121523315305275561),(1623,75264524669134864467296432),(1624,11806353092076122865689),(1625,118761685942470),(1626,132505111470256),(1627,1783487032405360684),(1628,1085494518957662409),(1629,11806208973589042167833),(1630,68915893012521213693763723),(1631,1085473625417711761),(1632,1085473625417687185),(1633,37783211944482009621430304),(1634,1049465169229701254),(1635,1044962122311000233),(1636,70124486732194071539032209),(1637,1819510327235371014),(1638,127008761258150),(1639,1040450275608019079),(1640,29319845686869884500394006),(1641,8892357587952868163744),(1642,1040428282691272873),(1643,8892357587952868188320),(1644,37782916796576829731733536),(1645,37782916796570231252451357),(1646,14430118089),(1647,127008090284233),(1648,1666447868389384242),(1649,8560329705972183711912),(1650,100616455241874),(1651,29319808829438021958082586),(1652,132505111232683),(1653,12618090908207934595091),(1654,9187564044325960188108),(1655,1121521666105204940),(1656,614091105752709613889171071176),(1657,1040450275608289415),(1658,544755278406032920444406988938),(1659,8560329705974532849870),(1660,1121521666105114777),(1661,1121502421899804825),(1662,819708462119526425),(1663,1121523865866707160),(1664,9187564043226448634072),(1665,136905372664009),(1666,869296444452053046),(1667,10551947455322220896270),(1668,8486479672687237652682),(1669,1121523865061171353),(1670,11806479192865622130720),(1671,11806479192865622065184),(1672,1121521666038046921),(1673,702614870398582801),(1674,1121528813869989969),(1675,16443408573),(1676,968388282986668167),(1677,1121520016703463627),(1678,972895730300936330),(1679,1558357077607989274),(1680,9150670557827942441133),(1681,576949579437753854169768378502),(1682,11584893080700599877643),(1683,8265082710607321956496),(1684,968389931650171026),(1685,98416425255046),(1686,1040432681274695830),(1687,788210208669253766),(1688,164714113796514690470278985388312387207174),(1689,7121276475151517745308),(1690,11806208973588706598929),(1691,968391031765778567),(1692,1040455773166624934),(1693,13651113095329265180727),(1694,15369437304),(1695,11437499272096421175334),(1696,125908511481958),(1697,1044962121573064870),(1698,127008760782983),(1699,1121528813870399654),(1700,8412728729037776216221),(1701,68917073748281311054004381),(1702,1049465171377447046),(1703,75264044999732556740493496),(1704,1035947225669755014),(1705,132502896615566),(1706,12617969311018801094687),(1707,106114214731921),(1708,927827290380263451),(1709,113260167282715),(1710,131951865233435),(1711,12987070831177165439005),(1712,26296202859679909463449614),(1713,11031450212346624032774),(1714,797233348962942992),(1715,810742502202163314),(1716,8412584591307564245127),(1717,68915892971992665942253714),(1718,98967590600734),(1719,8412526042313250930856),(1720,98967590600762),(1721,864790096045736000),(1722,37783396492986989851140125),(1723,37783396492986990186684445),(1724,69823103782471361639809159),(1725,8523413693231168536710),(1726,101716571013289),(1727,96218878623886),(1728,1080977166776803345),(1729,1121502421899878560),(1730,824254950485901447),(1731,1117025214175510701),(1732,51133398073373),(1733,9150287705671201398812),(1734,1116976276981891161),(1735,8892375604000980631728),(1736,1008892084679827514),(1737,8301958174457740894356),(1738,968374537145409671),(1739,8412683687543608770707),(1740,136903627759817),(1741,68727597867098),(1742,1013428677642551452),(1743,14832705692),(1744,7969961829223346929810),(1745,788210208870621214),(1746,1026944424327389329),(1747,96768768532615),(1748,806241102067851402),(1749,1085466478122491934),(1750,129757808771242),(1751,65289410570967669760229521),(1752,96768768688143),(1753,8892357587952868196564),(1754,8892357580805304320145),(1755,7637780809464317075622),(1756,3121495),(1757,69521204589671502350762184),(1758,1117024664621359272),(1759,68725987057694),(1760,1080982122162995230),(1761,1121523315976249510),(1762,1013423729169260689),(1763,34760011924705551143452694),(1764,1116976276444995642),(1765,9150548930945954291766),(1766,118761685573767),(1767,1117024664621293736),(1768,1117015867252736089),(1769,1103483076057931942),(1770,684613670324084766),(1771,869295345141883040),(1772,16443400371),(1773,1080981022584717456),(1774,64986515114354246910296094),(1775,1670904189016703036),(1776,8597218685024632193230),(1777,1008889887065841751),(1778,101167352152230),(1779,614091105678746976315996758189),(1780,941344690761965702),(1781,869298643206905886),(1782,8892357587951592669337),(1783,1121502422503882782),(1784,34760233285634986286137366),(1785,10551785325185745502233),(1786,1121520015226929305),(1787,896308694488260742),(1788,7121262966551994310710),(1789,68917073743778261719703712),(1790,8412728725739174199456),(1791,824254949143756935),(1792,37783211921949165929889821),(1793,128106460790951),(1794,927820696397815889),(1795,7600761199081552486428),(1796,869298094457921712),(1797,68613661539609205741576364),(1798,75264635309063060177035447),(1799,72846193360507696974471324),(1800,64684320575458384507191430),(1801,111612242813070),(1802,16175112368),(1803,69521204589668203077222534),(1804,101167351849095),(1805,75264635363083714307678375),(1806,4219253764885110406635521900691482),(1807,12802603403636021887036),(1808,309521584070553929408976486426),(1809,309521584070576445756906119185),(1810,936862535235526801),(1811,932341339932188702),(1812,828762948898177171),(1813,7121271967153038532638),(1814,114852565094406981989916701),(1815,564555066033151200969620537478),(1816,8412584591307564245134),(1817,69521647212432485109850214),(1818,69520060747404500412448832),(1819,1116991675178483832),(1820,1035945575932084363),(1821,12618581870388051640342),(1822,126457394577517),(1823,117655865303126),(1824,7600851288121161212048),(1825,819740354534367366),(1826,96768768712870),(1827,1085473625417834557),(1828,1049431082355728518),(1829,8892272009660383592600),(1830,968375087236792473),(1831,13651113095330339184727),(1832,8412728729038313152669),(1833,124806650757288),(1834,74962256293718160435437736),(1835,68915413320611904489603206),(1836,16443400372),(1837,131949516464240),(1838,1116978477884440669),(1839,85770296508509),(1840,616568195126043881590753001672),(1841,703177750375228977241928114187),(1842,8006783227888810475654),(1843,85222285762590),(1844,9187491977930661314694),(1845,968374535332282392),(1846,968375087236792467),(1847,1040432681274720431),(1848,13688047119174080364604),(1849,309521584070576447957808676896),(1850,1085495068646301872),(1851,1040437628540108969),(1852,1121523313761747113),(1853,11437499272096421175318),(1854,1121521114201645228),(1855,309521584070553915114385702944),(1856,810742502202212376),(1857,8412526040113959207050)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387277,get4 s2387277 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387277 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44007800b1151 0x60c4304e8592a2 0x3a260e68a091d0f 0x1c42671c61f19c5) (w 0x3a363488e8b8fb6 0x35ba743c1951d0d 0xa1c15f4e8f9c2a 0x2d545ef4e918482)) (q (w 0x4dc093883a96ab 0x4400588b49d27 0x1bc04a4e95801e 0xea74bc1c3037a) (w 0x6545504e9985ca 0x62c0ca884c9d37 0x3a7e0c288569d3b 0x20d443c81291215))) (q (q (w 0x20cc09488f09d43 0x78440e4ea39d26 0x3c0094ea583ba 0x3a564c08e949d4f) (w 0x3c008800b0f5d 0x446b34ea9931e 0x3aae26586849acf 0x37ca756c1370685)) (q (w 0x77c1e84df38306 0x19c1444eaf86be 0x2032758c39f0742 0x10d430e4eb38c4e) (w 0x34ee2768d3a9d6b 0xc24351873b0fc5 0x31c02946a38636 0x17ac35c40c7888a)))) (q (q (q (w 0x16cc5d145ef8bde 0x210c0ef888a8e77 0x3ae617183e49d6f 0x29561dd85a514a9) (w 0x2d4a75dc2e907c9 0x2aac2c84b538472 0x56e087815a9557 0x3af64788ea318e5)) (q (w 0x74c1038d0f1245 0x10ec34285d70592 0x282221ecb61087a 0x25743aa88811382) (w 0x74c24e8099087a 0x16dc5b0843b0bae 0x2d84200843b1b66 0x193a21ec96316ca))) (q (q (w 0xedc50a47c58f8a 0x16a42d3876a942b 0x3afe2cd895c8b4f 0x30625e4c55d1791) (w 0x841244c1984ae 0xd941ad86da9d83 0x3b162278c289d87 0x2b82763c1210395)) (q (w 0xa341614ae1815a 0x3b2e2cd85c49d93 0x3b3605982530589 0x117c217829d1921) (w 0x17142e186cb09fe 0x1e5c51d87f70b1e 0xe8c555874f0e92 0xebc2cd81951936))))) (q (q (q (q (w 0x131c5964ecf83ce 0x3b460c886cc965b 0x1af2769c61f0d75 0x9346e14ed58b06) (w 0x32de38d8cb69b87 0x2eda76bc4d90d05 0x3b66227895d032a 0x131c5f183f90879)) (q (w 0x3b6e26c8684887b 0x369276ec4c90bad 0x3b7e2eb85d30b62 0x217c770cc4b1746) (w 0x16545984ee39032 0x38fc6028aed0a86 0x3b8c4af4ee592d2 0x74c0f381e303b2))) (q (q (w 0xf447518ee392c6 0x1d243a087551cf6 0x20ea773c8f10e9a 0x2572771c1df1dc6) (w 0xebc77383a1032a 0x220447889690602 0x1d2c3674ee79246 0x380c35d474b958e)) (q (w 0x252436384a10d2e 0x288c4b3865d0cd2 0xb0c31d86450e96 0xf4c04c82c9058a) (w 0x1c543aa87f71412 0x6541d0874f0e92 0x220477183af12ba 0x29e41ab89690602)))) (q (q (q (w 0x23c4491890b1dce 0x26471883e48e97 0x3a8c5048c1503fe 0x29e61df88ac9293) (w 0x25264b189491399 0x7341d1809918d9 0xefc1c788ac98db 0x7fc60a83e507ce)) (q (w 0x3ba604c82c49dcf 0x31b2775c241057d 0x2efa636c7170dca 0x4cc247806508be) (w 0x28245db85c5025e 0x1c543cb8a3b139a 0x166c0ca83a10e9e 0x13ac21787729ddb))) (q (q (w 0x1714035848708be 0xe945db858f0b86 0x27045288a950f3e 0xed442f89490e1e) (w 0x25842cd8eed074e 0x65447883011156 0xf9c5918af29293 0x26410683e51dce)) (q (w 0xb5c4564eed9d46 0x3b9e7738c1505ba 0x30a4365864b177d 0x26c60a885f0b4a) (w 0x28240978ea30266 0x1c543cb87f7139a 0x6541d0874f0e92 0x2064456865d12ba)))))) (q (q (q (q (q (w 0xb7417182d712ce 0x3bbe47888ab05ca 0x1c544e68eed1411 0x25241d0895f0e9e) (w 0x242c4788301032a 0x29e61de8a789ddb 0x22047778eed12b9 0x242c47889690602)) (q (w 0xd5c10383e29ddb 0x6544a48ebd12be 0xed442f895d1dce 0x25a44408eed074e) (w 0xa9477549499216 0xf9c1ab8af3067e 0x25243a54ebd87ca 0x3bae52981d09293))) (q (q (w 0x305442f4eed8746 0x22b40ee81d71076 0xb7417182d71032 0x3af40c18a929ddf) (w 0xf941d3890b10be 0x35f436e8e7a9527 0x2a4c7738a791d46 0x242c47889690602)) (q (w 0xf9c1ab83e5074e 0x25240e988811dde 0x12dc76546dd8e96 0x23c66d285d68e97) (w 0x2e8a4a4c1330d99 0x10bc3b04a938976 0x16428680e50036 0x170c2e286c908d6)))) (q (q (q (w 0x6b40d581cd0396 0x1c2438a8a3b0fee 0x16ac1d0874f0e92 0x325202cc3b50306) (w 0x166c66840e585c6 0xc9c547446b832a 0x11143424c958652 0x2e8c2e94ebd8896)) (q (w 0x3bbe088814e9d97 0x5e40ba80291609 0x3312778c32f066a 0x196c4b24ef3805e) (w 0x3bde0cf85ce9deb 0x1b52352c5030d49 0x16642e247238e46 0x36c66d88a089df3))) (q (q (w 0x338277dc7b7047d 0x18a46c74ce18d2e 0x1b7636e896c9b1f 0x15e666985790ba5) (w 0x174c2ea857b1b49 0x1d543a48b269dfb 0x2fce1c48bf29dff 0x310a5eacbd50d05)) (q (w 0x1b1c4f386490946 0x3b4c35f86970a86 0x3c064b28967153a 0x259c54e8caf1445) (w 0x127254ec96512c6 0x11f42004f0388ae 0x3b42782c68315ae 0x3c1e36a8ed1831a))))) (q (q (q (q (w 0xf8a4a4c12f1291 0x2d442eb4f098716 0x16c42d9819f1e17 0x175c2d98b509e1b) (w 0x1d7c11f4f0f8baa 0x1b7636e88d49e23 0x1a52789c1e71101 0x1f8c11f86910d4a)) (q (w 0x1b5436d875f0d4b 0x1a963db86a48fc7 0x1f0a78acea31101 0x145c7824f17841e) (w 0x3c661c98ed49e0b 0x39fc40082c918d9 0xebc2cd81950ea2 0x25ac485895d03ce))) (q (q (w 0x220446a895f12d2 0xe144564e7f92da 0x1e342b24f1b86f6 0x195c67645658e3a) (w 0x36d232bc6830d0a 0x195e32b878d89a2 0x33b6365864917a9 0x1d5c3ad87f91476)) (q (w 0xe7c07887749b6b 0x3b45df47758746 0xe84234806b013a 0x28244e68c290d96) (w 0x166c0ca8c5d1d9e 0x28ec780865f12ba 0x27043a48a4b0ff2 0x20643aa87570eb6)))) (q (q (q (w 0xb6c17383d31e36 0x22ac4b089390592 0x242c4b683af12be 0x22ae33186dd1cfe) (w 0xebc4af8ebf1b69 0x3b6471e86ca9b6b 0x31b414387991002 0x25742cd81951d9e)) (q (w 0xebc4af89611272 0xf441ab8a9d0be2 0x25b41d788ab1b6a 0x198c46a8e7f1216) (w 0x1d2c4ae48ab9102 0x2a764af82d91032 0x2a7415f82551de9 0xf44145875b1476))) (q (q (w 0x25b41d783571e36 0x1b7446a8e7f1216 0x273254ec8ab12ce 0x34b44ae8c6d8242) (w 0x1b74485865b12ca 0x2641438aae9b6b 0x36d64e08db49c7b 0x25b41d783d30eaa)) (q (w 0x3afc3654e7f9216 0x39fc6da87f70cd2 0x25b41d7895f153a 0x22ac4b388d51216) (w 0x2a7604780dc9157 0x36a2455c8ab1101 0x954696834f00ea 0x22ae45589229b53))))))) (q (q (q (q (q (q (w 0x3096612832d184d 0x257c4918f131155 0x282471e83a29157 0x28141d04db5832a) (w 0x27043a489cd1c7b 0x39fe0ca83d30eaa 0x304a75fc13d146d 0x135c3424c138502)) (q (w 0x161435f44d78c42 0x28d22c2c3870c4a 0xdc441d82011746 0x258c26388951dca) (w 0x248c48583af1156 0xca4197834e8c43 0x2dbc2d28e209d9f 0x25a421e844f12ba))) (q (q (w 0x131c310889510be 0x248c48583af1156 0x259a310c96d158e 0x25ac4b286210cb6) (w 0x242c6da88808c43 0x1d543a489c10dba 0xb241ab8da896df 0xebc68783d11b6b)) (q (w 0x38845b7895c9c43 0x25b41d7862116df 0x235436e89231216 0x340c655885e8c43) (w 0x22544ae8b5118fa 0x1d2452587f9098e 0x343c3aa8757158e 0x258e4b4896d12c6)))) (q (q (q (w 0x225434186390879 0xb244b68ac7098e 0x248c455862112c6 0x25b41d78b6f1216) (w 0x10f636e89231216 0x259c32d8b6f12c9 0x242c4b683af087a 0x10f646a86dd1246)) (q (w 0x3792310c07708b5 0x2d442e948ab8496 0x2dbe1058efc92c7 0x10f4710cee31101) (w 0x3bc41a6443d9246 0x19fa76cc329046a 0x3aec4564caf995e 0x10f41bb837d14f2))) (q (q (w 0xbbc53c4ebb8dba 0x10f475d83e307ce 0x187c1728c0294f3 0x1a644374ebb8702) (w 0x23141854ee390d6 0x26cc2cd897a918b 0x3bc627686929dcb 0x14b277ec0b30589)) (q (w 0xea1f5c3eb07de 0x2641208f01858a 0x3c44624f138592 0x18ac34248c5843a) (w 0x3c7616783d49e37 0xa0c0bd4f1f86ba 0x4dc5398c089e43 0x2c960588b2494e7))))) (q (q (q (q (w 0x288a791c59b0d91 0xb1a792c2b30556 0x112c0294f278166 0x205c25488228897) (w 0x13b43fa4d819b02 0x2de60c28b789e53 0x252a313c6270c21 0x170c2e3859b0956)) (q (w 0x3cb62cd87849e57 0x132c31582f30d09 0x3cc616c82c29e5f 0x30ee5868c3b1065) (w 0x2c365868b39106d 0x148c751812d1059 0xb7c12582c49673 0x3a0e0078e829e67))) (q (q (w 0x1be279ac38d0d79 0x103279bc13b0da2 0x100c5ec4f398ede 0x2de62ce8b789e77) (w 0x203a6b3c9971acd 0xd3a79ec82706c2 0x166c40d4f3f8442 0x36fc4494f419052)) (q (w 0x3d0e2ca81c09b7f 0x3d1643483bb1359 0x3d1e434818512ed 0x1aba7a4c2511bc9) (w 0x1afa7a5c5e70bc6 0x4dc4794f4d8c3e 0x11a4649495d92ba 0x1e2a649c6c50d92)))) (q (q (q (w 0xbb454e4bf597ea 0x2b412c8d78953b 0x35a6bcc0470282 0x447534f4f809a) (w 0x240d04ea78016 0xe9c15b4f51800e 0x3d4e0ca88e8856f 0x3cfa7aac0910375)) (q (w 0x1be409d4f3f844a 0x3d6604480d89eaf 0x66e36987030335 0x1c0e0f981fb100d) (w 0x5da7adc13d0f39 0x3cd27aec5170a3e 0xd8471b4f5f8d4e 0x4740bf4e378a4e))) (q (q (w 0x2c00887c89ec3 0x443d94f63801e 0x1a527b2c00f0016 0x6ea7b3c30109da) (w 0x1b227b4c3c10562 0x66436b4f6b9002 0x101c6754197832e 0x165c2cc8773177e)) (q (w 0x666276858f0b26 0x3cea675c1db10b1 0xacc33f4f6d8a86 0x3dc61518e829edf) (w 0x341a7b9c1db10ad 0x201a7bac59d148a 0xf927bbc1db03ca 0x1bb44494f798412)))))) (q (q (q (q (q (w 0x247450488928ddb 0x32fe1048cbe9ef7 0x344e7bb8d131011 0x20da7bec1d710c5) (w 0x20b27bfc1e703c2 0x22c27c0c1e703f2 0x3e0e008800f0016 0x3e160f081db1055)) (q (w 0x3e1441681ed1099 0x3d964c98f6483db 0x3e1641c856112b1 0x3e1e4bd81951235) (w 0x246a7c1c9731f05 0x15844024f898ac2 0x17147c284ab104e 0x207c7534f8b8b86))) (q (q (w 0x212c2b089b29f1b 0x3e267c488349f1f 0x3e4641c8d5b16f5 0x256a7c9c5ab10d9) (w 0x38127cac85d0b56 0x3e5e2e385c30b36 0x3e3a7ccc54f1059 0x25b27cdcf8b0b36)) (q (w 0x26ca7cec84b0a9e 0x3e6c7cb4f939f26 0xbbc1018d829f37 0x7940fb882c9f3f) (w 0x20240f088049f43 0xdf45204fa19f42 0x3e8e7678de49483 0x25b44b58e3f0d91)))) (q (q (q (w 0x166c5bb89cc9c7f 0x3e9e69e83469f4b 0x3ea610182e907bd 0x3e0a7d5c3bd1acd) (w 0x252a7d6c3bf077a 0x318a7d2c9091f4a 0x29ac4e64c638406 0x55c4d14faf91b2)) (q (w 0x25d44d388b7127e 0x25dc79689a882af 0x80c53c4fb1935a 0x25f46c68f2a94f3) (w 0x3cae7c58f9b1e82 0x3e927a0cf7b12f9 0x3ea27bdc95b1f0a 0x6544be4f8b877e))) (q (q (w 0x80c5c44f9b923a 0x3ea61fe85889f4b 0x3ece0a38149044d 0x32f27dac3bd1c11) (w 0x12ac4124cbd877e 0x1644364fb792ae 0x251446189991366 0x3bd44b34fb99236)) (q (w 0x304622c8c109deb 0x35045ad8cdf13ed 0x3d224fbc5f1082e 0x105c29f4b5b846a) (w 0x3c0058e569e93 0x3eee6c8890c9caf 0x3ef660a83bf1ec9 0x2dc601a853316e1))))) (q (q (q (q (w 0x3ddc40f8c151d4d 0x6144864ea783ca 0x2dfa7dfc8571eef 0x309c6f24b7f827a) (w 0x76c7dc4c2795aa 0x9746f24fb990da 0x2734430425d9806 0x21947b14fc1975e)) (q (w 0x1a642a688e69ec7 0x268c433882112ca 0x8cc58848e7934e 0x3f0e22c8f3e9623) (w 0x381670285ab1c0d 0x3f1641a854f1215 0x3dbe1758f6f07c9 0x35c06e844500a9))) (q (q (w 0x3f1e63e897a80ab 0x246c4d9886d135e 0x3f2e3cf8f2a9f93 0x3922553c3bf154d) (w 0xad42404e498506 0x31e01380c6856b 0x10f2240c33b1671 0x263c7194a7994f2)) (q (w 0x1dee1ff877a9673 0x2a92719c2351cf1 0x18ac75d4aa5871e 0x2b3670a8acc9cf3) (w 0x3242688c3fb1a21 0x179465b4c918bca 0x3aee1978ed8996f 0x3b826c7c3f91b1d)))) (q (q (q (w 0x76c02c4ed983fa 0x195e11d865680b3 0x32ba612cad51849 0xfec6f64caf9c2a) (w 0x34462208d109bdb 0x195a770ce151e09 0x76c5bc465785da 0x3c160ed8f7496f3)) (q (w 0x4c3e58e2314ad 0x170a711c7b10f92 0x138a702c5c71c0a 0x396c5ac44e387f2) (w 0x3dd642289ab12ce 0x315662a80311a51 0x339a694c2a91d05 0x1b941d04ce78316))) (q (q (w 0x197c4a64fcd8f32 0x3f4614c839e9f9f 0x210a7e9cc1f12f9 0x25d44d3886718ce) (w 0x30dc2c34c6795a6 0x2dac26f85878bae 0x30de63e897696d7 0x3f5648685a510ad)) (q (w 0x220c40d81dd1079 0x3f660ee88069faf 0x21a25d8cbb11059 0x2eba7edc88d03aa) (w 0x2e8c2eb4fdd83aa 0x3f861de83de9fbf 0x3f665d881d51fb1 0x3f8e2e9857b19a5)))))))) (q (q (q (q (q (q (q (w 0xca419b8e790d75 0x10244ba4e798702 0x24e27f2c52b11b2 0x2ccc5d943eb87d6) (w 0xb7401d49398bae 0x8d4455803a9667 0x3f3c4c14bb386fa 0x26ac32d89a49fcf)) (q (w 0x261432d89829fd3 0x197432d81569fd7 0x21a471689169fdb 0x1fe47f689a9135a) (w 0x3fbe56d85c30f42 0x223442281291f61 0x3bd46e881d31fda 0x243a7f8cfeb1f63))) (q (q (w 0x3bd27f9c90b0a9a 0x153477a4fef9fde 0x35dc4314fef9fde 0x257c4c3896f121e) (w 0x2e746bbcfef1316 0x25527f7c1d31fe2 0x3fd64db89a10cbe 0x3dd27f7cfef1fd1)) (q (w 0x170c3d18fed13aa 0x3fc27f6cdd115b6 0x37c27f7cfef06fe 0x2464487890d0a9a) (w 0x1c5c7444ff19216 0x36042e28a870f56 0x25327fbcadb03a6 0x3fee4c28ff98cba)))) (q (q (q (w 0x22427f8cff11fee 0x2e747f889891f72 0xbe4113814d0162 0xd3c70c8e290242) (w 0xb5c1ee8e531a5a 0x2abc15f80990192 0x95431885db0c82 0x3ee65d9803b1fde)) (q (w 0x1f9c53788d91219 0x3a842aa86990c2e 0x247448c8917122a 0x185e48d88351216) (w 0x268c4458c6712c9 0x1fe461b490b8cb6 0x32843878a51152a 0x21146ae888d10d2))) (q (q (w 0x26a44d689671046 0x38b442549659216 0x185a61bc82b108e 0x81c30bcfe912ca) (w 0x25967dc820f041a 0xd3c70c80ff0299 0x2abc15f83dd1a5a 0xec12a8e550c82)) (q (w 0x2ecc7dc820d12ca 0x319e0e98d7692cb 0xef41df8fb11d29 0x319e7f48c6703fe) (w 0x319c6aec2551f45 0x25941ec8bb30076 0x319e6d4803a9767 0x81c106820f0c2e))))) (q (q (q (q (w 0x25941ec83db1766 0x38543298d6e92cb 0x2a3c1728377159a 0x2ece4b28b290076) (w 0x1a0c30984991af5 0x35bc15486411a8a 0xddc15f82c51c2a 0xec547825505ca)) (q (w 0x2ca64b28b291766 0x21747ca87f918d1 0x381432f87a11212 0x197c4ad4bb391ce) (w 0x3f9c4738bb318d3 0x26cc7c987a691cf 0x73c55947a79312 0xf1a5d9c8010e2e))) (q (q (w 0x3b8a702c2b31d9e 0x3e4e36586c70b56 0x122432f8ab11085 0x28ec7c885c70916) (w 0x3e4c40087ff0e2e 0x243a558cab3158e 0x20fc44288630f9a 0x18f43678ab112be)) (q (w 0x1f3632482c3050e 0x1f340578ab11fcd 0x1f36109864903a6 0x212c0948b7912f9) (w 0x262c4b6886f1126 0x1e9c70282530f9a 0xe9c0e98acd0c92 0x2c4c6e8803b07b6)))) (q (q (q (w 0x1f364b28b2907b2 0xef41df88ab1add 0x35741ed8e150f9a 0x259459483d90076) (w 0x2ac671188b48f9b 0x1d41a68e19027a 0x1b3a563c3a7058a 0x2ac2702c2c30c7a)) (q (w 0x239c70280b116fe 0xe9c3d38ac704a6 0x2b3415983c70c92 0x60c77647a79aba) (w 0x4f43ce889f0f92 0xa1c04c8e190242 0xafc1628075069a 0x3af402948e7874e))) (q (q (w 0x2b1e0588bb29563 0x28de04c8e3f146e 0x388e45a80b11fcd 0x26cc3e58ac70d95) (w 0x26451b8e230a9a 0x4f431d82c315b6 0x94c558817b0242 0xcd43d3854311ce)) (q (w 0x192415983c7192a 0x8240ff8b13159a 0xf6c01d8d5d0f9a 0x74c59483a707b2) (w 0x353434247a792ca 0x386405b8b611c96 0xafc16280750c7a 0xfe456b8e0e8f9b)))))) (q (q (q (q (q (w 0x392c34288e78c5e 0x16947714a379c2a 0x1b1c6cd86cb0d8e 0x27c32f8820958f) (w 0x2dc0068e109b37 0x94c51b863b0586 0xacc1e38c950f9a 0xf646ae8b13159a)) (q (w 0x83c01d82e51652 0x25943d38207041a 0x38d432d8f6487b3 0xb5c16e83c906ee) (w 0x1c841bb83e28f4f 0xb7472a85e91ca6 0x3df444247cd85ae 0x35dc4b2cd13103a))) (q (q (w 0x2ca617187cd1fd2 0x3bd47f581ed1fd9 0xd5c1bf82a514ba 0x2d8c1f283e7078e) (w 0x196c59c4a5d9652 0x2ce61de8f651653 0xb7452e87a707c6 0x3ef26aec7cd05ae)) (q (w 0x35ba594cc151652 0x39546bbc65b131e 0xefc1be8e0b1eca 0x35745b183e507ce) (w 0x29761ec803b14ba 0xec3e682e30c2d 0x1e9c1f18b3907b2 0xec3e682d705ba)))) (q (q (q (w 0x2c471c461787b2 0x175c6f4817e8f4f 0x16046108ff49673 0x3aec0a08b390af6) (w 0xb741e3823d066a 0xdfc1f182d705c6 0x1f3416e8a5d1652 0x185c1bf83e30076)) (q (w 0x3f6c60f461787b2 0x211404c888d12ee 0x196c59189a912ce 0x37242aa8c369653) (w 0x196c7ba4c219c7e 0x165461087fd13aa 0xe9c59485430ba6 0x2ca448589a09653))) (q (q (w 0x35dc7b2490b878e 0x242c7f44b2986fa 0xec52e8b29077e 0xdfc1ab83e516c6) (w 0x242e1ec861707ce 0x395412a8641057d 0x185c1f3837d1216 0x3a3a30bc3d90076)) (q (w 0x290401d82e516c6 0xf946f3803a9217 0x185c485823b05d6 0x92c6db43d987b2) (w 0x262c2a6896c8c2f 0x2ca62cd85c294bb 0xb7416b83bd1ec9 0x29da610c3e707c6))))) (q (q (q (q (w 0x3f6c4224a77877e 0x35760ea8862986f 0x9766f2827104b9 0x3f726bbc59b12e9) (w 0x210c4458ad31c7a 0x37264338915041a 0x357c4f78209138d 0x219c6e4898319b6)) (q (w 0x218a4f7c1d3122a 0xa1c1d14cdb9b16 0xaec24e4d8b8586 0x196c48a42bb9b5a) (w 0x113c3234dc9922e 0x27bc2c882870c92 0x1b945258a3b0746 0x20043fb87ff0e2e))) (q (q (w 0x1a641da85a50d92 0x268c433897515a2 0x27be6e485df0cb6 0x3f0c6d68a5b0939) (w 0x365415e82b91fea 0xf1c1948e6d1806 0xf9c7d182ab04e2 0x1152138c3d907c6)) (q (w 0xa5c14484650ef2 0x6b41d1859100be 0x1fdc38586e51496 0x16940c586c91002) (w 0x21a41da865f12ee 0x74c4f78e5b1342 0x269a138cdc904e2 0x2b464d689ef8cb6)))) (q (q (q (w 0x2cec4c1427184e2 0xafc27386df0692 0xa2c32a87810b4a 0x210c4ba8699076a) (w 0x263c48a88671d52 0x379e2ef83571346 0x1b7c1a48b3b1309 0x1e042d282bf09ce)) (q (w 0x379a6f4c28b0caa 0xdfc1bb83c91c6a 0xb5c6f44de786fa 0x21147b28977076a) (w 0x264c72d891710d2 0x3fd46f3865b1352 0xddc1ab83d9137e 0x177c138837d06fe))) (q (q (w 0x8d4455427195a2 0xefc16b83e09157 0x37a62cd826c9bcf 0x260c4e38e0b92ea) (w 0x7fc707c65b1346 0x196c7544e11840e 0xef412e82dd1c47 0x38441f183e7077e)) (q (w 0x29dc01d4e3584e2 0x196c53b8ea89c7b 0x38d41bb837d137e 0x2f5a708c2711c22) (w 0x30a4362801b0136 0x292c3fc8c451412 0x1e7c3d084f30e2e 0x170c32f8bb90f56))))))) (q (q (q (q (q (q (w 0x21144bb859b032a 0x26144e58823111a 0x74c103820303fe 0x245c4d088bb1352) (w 0x30841de825c988b 0x97662283e307ce 0xb0c4bb80991411 0x23843f8828b0e2e)) (q (w 0xf744e5888d0d66 0xdfc1ab81d3040e 0x38f41be83771eca 0x9741bb837d1eca) (w 0x9c47088e5b122e 0x2d6a12ecfe915a2 0xed43f2427186fa 0x242442e8d59175e))) (q (q (w 0x2c432e8a8712b6 0x38640908d2b05f2 0xafc1ee8d2d069e 0x95472a8641155e) (w 0x97413881d30076 0x22343878a0886ff 0x16940c58de50672 0x25dc04c872107ba)) (q (w 0x39543208aaf057e 0x245c434803b04aa 0x9c41bf8993135a 0xe82138c1d304ba) (w 0x1f961da837f8306 0x238642381d510d5 0x133c6d28b4b15f5 0x26b432e895a899f)))) (q (q (q (w 0xafc1528af295f7 0x9543e683e707ca 0x9c612e82710076 0x30861be82dd1b51) (w 0x31167fc865d1ef5 0x35666c081951751 0x245c4c289cb12ee 0x3ecc0588a87188a)) (q (w 0x81c0ff8d2d0242 0x1f341ee82e303a6 0x9c43208aaf057e 0xf6412a8c211caa) (w 0x321212ec03b04ba 0x169471642718a86 0x8d41be8b108f9b 0x1ec43e68a569397))) (q (q (w 0x1f24458889f0f96 0x48405380af1766 0x39b472683510426 0x32541bb82530132) (w 0x18ec6b782bf0586 0x2b340e98e150ca6 0xf6401d82e51396 0x31a44d34b1184ba)) (q (w 0x2a547e48ac7188b 0x2acc0e7870f14a2 0xd441d381211766 0xddc7048a370132) (w 0x18ec6b782c3192a 0x1924588820d1b0e 0xb9470a89cb159a 0x28de0e9825d0076))))) (q (q (q (q (w 0x35ba1bec37d1155 0x385451b86531f6a 0xec172837d159a 0x273c4854a3784ba) (w 0xb941be8acd146e 0x2da1bec25d0076 0x32c3208d391a8a 0x34a4152868307ca)) (q (w 0x30846d483771ade 0x95415f82c500ea 0xec1728e1506fa 0x202212ec3d904ba) (w 0x3f645d8884d03d2 0xdf67f9891a83d3 0x3d921ecc2dd07cd 0x3a1c441490b9c46))) (q (q (w 0x7945b949cf9d3a 0x2b3617783de946f 0x2c463a589eb1411 0x3b225b9c24b00e9) (w 0xa9c02a4bb1814e 0x3e0443d40558586 0x7dc40942a79efe 0x24b432d892e83ef)) (q (w 0x12741578adc9767 0x116405882c31b5a 0x196c3d74add851a 0x383c4d347af8f66) (w 0x166c63f4c218cb6 0x26b44228977075e 0x16e46e48bb31842 0x196c4454c2184ba)))) (q (q (q (w 0x34a60f3888c98d3 0x268a6a2c1451519 0x361e32d89a71c16 0x32262cd8c891e45) (w 0x396c1d789771a52 0x37245d98d87135a 0x41c6724d8784ba 0xde40084e0986aa)) (q (w 0x41c2008e4d0caa 0x103c4c78a8d1596 0x177c7fa865b15ba 0x14ec704824b0a7e) (w 0x10f461081450a86 0xec12e8d870a9a 0x163c0ca888c951b 0x166c79187f71496))) (q (q (w 0x245c72d83af12ee 0x139c546892f135a 0x153421e81450a76 0x308412e8d870a86) (w 0x30862ce8784951b 0x14226c3c1451d7d 0x7dc41b45098152 0x153429d843c83ef)) (q (w 0x33ac43d4e0b8a86 0x383e22b848299d7 0x361e07e8d87105d 0x16442c785030ee5) (w 0x3e244e68d8c8a07 0x38460908145105a 0x6e2417cd45105d 0x1e7c61e4d4583fa)))))) (q (q (q (q (q (w 0x164c2018a4b093e 0x1146367844f08a2 0x1e8c3ae89d50521 0x19ac62642918f56) (w 0xa4614885c70cde 0x8b411881510735 0x2132116c82f1e7e 0x7ce67581f303ce)) (q (w 0x21fa335c1e70f39 0x222a417c92103ce 0x228a61ec92d03ce 0x2c140ba466b8cd6) (w 0x1b946c54b0582f2 0x6c0328d30989b 0x282c4e685910d6a 0xea438b8a4b13aa))) (q (q (w 0x1eac3cf87a30756 0xdc40ca85c318fe 0x164c346860099d7 0xa1c2278403074a) (w 0x128c161849d093e 0xf542e382c91e26 0x1b9452587b91476 0x1fc43f387ef0eba)) (q (w 0x56a300c0990d6a 0x27943d5869d0e02 0x26c02284b90b8e 0x1dfc37486f70db2) (w 0x1d9438e83f50ed6 0x6c300861b0c32 0xdc40ca8a0b139a 0x11667585970b32)))) (q (q (q (w 0x2b2c4ef86890801 0x12e65468fe882b7 0x255a300c1e71121 0x143c70b44098812) (w 0x1efa346c4f907f2 0x13406d46e9814e 0x14ac20489a28eff 0x1a3459e440991b2)) (q (w 0x1ee61b78f1c8d1b 0x255c45381950331 0x20820ccc65f1212 0x66448a81570afa) (w 0x3d2c2048ab3026a 0x1e8c5378a4b13aa 0x15343d38f970f3e 0x191a0abc057087a))) (q (q (w 0x1164058849d085a 0x366c0e74199851a 0x2acc3d58f7b0e2e 0x197c7c244099f2e) (w 0x4840a28409138e 0x1ba40ab81990d1a 0x9742ef803b051a 0x55e00684b90b72)) (q (w 0x223a216c2e116e5 0xebc64449c79412 0x269c546c69913cb 0x1ec45468a5696e7) (w 0x1aba546c8a3113e 0x29bc4ea8bd90bf2 0x166c2e1879f0f46 0x245448c891d0d32))))) (q (q (q (q (w 0x27944904d318a9a 0x1a3a4f2c95b165e 0x1e7c0ca8ae71606 0x2f826c5c5c31772) (w 0x164c2e38be1889e 0x1c3c4e08a950f3e 0x65422880991412 0x100c2fe8d8b1b7e)) (q (w 0x2642284d8b89da 0x166c6df8f41032a 0x29bc38b879f0b86 0x27946c58bd90f16) (w 0x13b4698854d0cbe 0x24b2228c25d087a 0x34c42a6845116e6 0x2bda228c25d087a))) (q (q (w 0x282461486cb08c6 0x292c3fc89cd026a 0x1e7c3d0888f0e2e 0x166c1d785c30f56) (w 0x268c45f89b10cbe 0x38c69884511262 0x55c21e854d151a 0xd5c1e6445184ba)) (q (w 0xf3635786b30be6 0x1e7c3d18ae713aa 0x166c34c85c315ef 0x2dce48a8919123a) (w 0x273400d80651e6d 0x251c7a08c2919d6 0x1a645818935118e 0x38c291833b15ee)))) (q (q (q (w 0x292c3d58717028e 0x1e8c4ea8f4b0f3e 0x19cc4d34af78b86 0x1e843fc8af7125a) (w 0x19ce0a38b730b86 0x2b2c0ad87e11e05 0x3d0402280991096 0x267c4ce80e30cc6)) (q (w 0x1ad2022c947118e 0xe841b883ab0d36 0x164c0ad868b1096 0x251c4cf844f08ae) (w 0x1b6c1b786b495ef 0xf4a34dc69d0d36 0x1dac34d83ab0596 0x12740578829096a))) (q (q (w 0x251c463899d15ee 0x1e7c2e383cd0946 0x2a543ec89d50eaa 0x1c3c38889c114a2) (w 0x27946df8195008a 0x166c4d389350cbe 0x19cc2cb859d0b32 0x1160a3825d16e6)) (q (w 0x2b2c0ad87e11969 0xb2463f8957108e 0x2fc1d7865f0b36 0x24c44d189971362) (w 0x51c12e8b73008a 0xec0ab822d0972 0x1a02022c45104ba 0xde46b882db0ca6))))))))) (q (q (q (q (q (q (q (q (w 0xf364898f891436 0x1a642cec3af15d9 0x19546b946738b36 0x20dc490837902b6) (w 0x28640ad46559256 0x3e3c1bc88c912b6 0x158432a8673133e 0x19cc4d3465586ae)) (q (w 0x97432a865f125a 0x236a32ac3570bbe 0x359c3ab82db0ff2 0x166c1d7837907a2) (w 0x265c4d888471436 0x12e412e86551262 0x51c2a1853f0ac2 0x92c2ee83cd06ae))) (q (q (w 0x13d40838e091cda 0x1142a18e0b0a7e 0x974228822d028e 0x55e25c803b02ae) (w 0x22c432f81991295 0xec1e6c5df12ea 0x92c15f44518972 0x194c69045dd85c2)) (q (w 0xd1c17086168cab 0x7f40294617861a 0xfe4287817902f6 0xd34084824b09ee) (w 0x330c56d81110c2e 0xd5c1b8883d027a 0x25f434c83af180a 0x24344b989250b72)))) (q (q (q (w 0x195421e854d12f2 0xec228865f1296 0x55c4ba825d0972 0xf361e684b88213) (w 0x30141ab861706a1 0x197c4a5814712e6 0x24344be83af12f2 0x19445a44617924a)) (q (w 0x1a24565815b1436 0x185c2a18d8d0a7e 0x51c32f86551296 0x974084803b079a) (w 0x55c4ba89730972 0x20943bf88468213 0x245432f890882af 0x19ce0fe81788c2f))) (q (q (w 0x126a34dc107181d 0x27047e5477f8fc2 0x236e3468e11028a 0x269a50cca8d1161) (w 0x279432f892d017e 0xec16182c91a62 0x3421e84511c72 0x974084807900e6)) (q (w 0x51420483cc88a3 0x1ba40cc868d0242 0x1e400684510076 0xf3608485df0972) (w 0xec374819911b5 0xf342a68561087a 0x42412e800d00f2 0x297a1e6c4b90bbe))))) (q (q (q (q (w 0x243434c83af13ea 0x114492897912fa 0x97450c810301fa 0x8b2022c3cd0212) (w 0x10f46c38e0b020a 0xf34022854d0ac2 0x2482022c10904ba 0x116a084c92d0cbe)) (q (w 0x7e4402422d892e 0x132c28441f983f6 0x28341738bb0879b 0x1a02204c5b904ba) (w 0x127c0ad8e051a9a 0x56e05784cb0f2a 0xb9c495865f1242 0xa9c33585b9141a))) (q (q (w 0x11401d8c3d0812 0x2aca228c25d0972 0x11440f3888902b6 0x16e450682e7054e) (w 0x12e401d84090cd6 0x204a022c25d008a 0x56e381885903e2 0x23920f8c04f0845)) (q (w 0x197c4ac4409808a 0x1b3c2768d1e88a3 0x6643e5468192d6 0x10244d284510bbe) (w 0x1a020ccc0450972 0x1c543cb8a0b0132 0x153c1ba4409832a 0xf445dc829d04ce)))) (q (q (q (w 0x166c6878c8d0d96 0x22440ca81e7075e 0x10243ad87ff1366 0xcec4b584ed1236) (w 0x26bc12e89331122 0xe821bac04512f6 0x1d6c3a783d118b6 0x163c13885c28813)) (q (w 0x10243cb8a3b04e3 0x6544d983af0b36 0x79c1ba81471236 0x66412e89331122) (w 0x2694228804512f6 0x77c41c4199808a 0x34dc27c8b4e86eb 0x2462a44518012))) (q (q (w 0x1a3632c8dac8d03 0x2cea374c077093d 0x34e2381cb3f1b2e 0x105c58c8d1d044e) (w 0x21743f289088f97 0x304c5ad48db90fe 0x25ae574868e91cb 0x285a4f2cae5164d)) (q (w 0x115c5a54a0b8eba 0x2d243288b4a9433 0x2cc42b68a1914b2 0x12062408f148adb) (w 0x27e452c84590f95 0x27b64f68e7a9437 0x313a546ce6116b9 0x1a645764ae586e2)))))) (q (q (q (q (q (w 0x105429c4af78776 0xd5c34b8aec9633 0x33da5a4c6bf0d72 0x30fc5fe4b4f8c3e) (w 0x15bc2f785110a3a 0xf945718af296b7 0xb0c01d4b7387ce 0x31565b18398981f)) (q (w 0x3472586cb0d11d5 0x19744d64c5b9c06 0xc4016853e98ff 0x242432e89169987) (w 0x78c0ec880699d7 0x33de0ca858e900f 0x33da68ec09f1051 0xea68fc9cd1702))) (q (q (w 0x3a944424d2185b6 0x3a52698cfa1107e 0x316c15f4d379d4e 0x20be417894c98b7) (w 0xea6c3c1e71249 0x1e5c2044d8b85ce 0x361e6c388829b2f 0x2182702c3bd1e11)) (q (w 0x21ea708c88303b2 0x385e42c883703aa 0x2712711c1df1055 0x20724e2ceaf024e) (w 0x7e60fc883f03ea 0x25ba178c2f11b05 0x194c6b64e2d9b0e 0x38d634286830c56)))) (q (q (q (w 0x38e62558a450f21 0x25d2439c47710e5 0x33c271ec94b0cbe 0x381474a4cf188ee) (w 0x3e0a702c2f1154e 0x18ac5fd4e3f8c56 0x398626a85d697f7 0x2082187c0ff061d)) (q (w 0xe1c7264e8f85a6 0x2d762f78b5c9d4f 0x388a75dc2071e1d 0xe3c1ec4e2383b2) (w 0x3af60ca887a87b3 0x2f6a75fca951851 0x78c40b4bdb89aa 0x281a764c92110fe))) (q (q (w 0x7644424ee3882a 0x3bd60f9892710c6 0x135a533ca670395 0x4fc0bb44d785ce) (w 0xdac36a4f098222 0x7e40fb89269e27 0x7e60eb801283ef 0x34c2730c20f1cc1)) (q (w 0xe8278ac1d31d72 0x30ec1ea4f1d9d3a 0x20b40f5884c9e6f 0x333a70bce171c46) (w 0x79c43c4ccf9b4e 0x129e12b84a69eeb 0x189a7bdc5710bad 0x95c3094627849a))))) (q (q (q (q (w 0x145c5fb441d883a 0x78c3c84f7d8a22 0x2d7628e8b5c9f23 0x20227c9c15f0371) (w 0x26227cac84d03de 0x293447a46018c02 0x201e4038f94949b 0x3e560e985d709b2)) (q (w 0x2fde5fb8f7d1b75 0x1fca597cb2f12b1 0x337a6ddc7cd1636 0x1d427becca91ca2) (w 0x2fe258dc3a11636 0x17125fcc48f090e 0x1c5c3cf81cd0916 0x2fe42c887991496))) (q (q (w 0x36540a3822297f3 0xbe457c4f9786aa 0x954696835506ae 0x2be60168d8486ab) (w 0x72a6c2c2e511c5 0x2b0401d4fa18e2e 0x2386470888e9583 0x314a7d8c62b1019)) (q (w 0x235c7d84fb58716 0x235e11a862b0722 0x1206751848110ed 0x14da751c1dd1025) (w 0x29ac2964fb19462 0x3ee61038aa694d7 0x97a7dec2c10075 0x2fa27e1c2c3005e)))) (q (q (q (w 0xe2c6b74fc9949e 0x3bcc1614fcb8722 0x273474f4ef3857e 0x21cc2db4e9f8396) (w 0x27c0e74fd99b66 0x27ae4f58a1c9fb7 0x1f2a340c02d0d01 0xccc72c4fdd9986)) (q (w 0x6ea72ccc1b1e9a 0x157c3b54fed8112 0x359447145598ab2 0x28244e18d0c9fdf) (w 0x13045ad819e9fe3 0xd5c1648c6696b7 0x1af2633c3d307a2 0x39127f9c37b1ba6))) (q (q (w 0x270c0e64ff785b2 0x175a7fcc1831a6a 0xc347364ffd9dc2 0x2b260a38ac89fff) (w 0x3182603c149180d 0x318635f86bd0c52 0x2092252c4a51df1 0x60c0e64ef985a6)) (q (w 0x400e09186d8a003 0x2092802c2791155 0x374c769500785ce 0x340a64dd386f6) (w 0x3cc3b05009800e 0x39c3b040f38a02 0xacc0df45018a16 0x188c1c18cc8837f))))))) (q (q (q (q (q (q (w 0xabc5cc425184a2 0x194c511450b9886 0x55407381ca8ec3 0x1e3406c40e78246) (w 0x223a664c15d023a 0xb8c471500b83ce 0x35c0b283e6a01b 0x403e41289311aca)) (q (w 0x35c7c582ef1acd 0x5760ae815f0236 0x224039900f11c5 0x359a807c825108e) (w 0x682808c38f0712 0x403e43580fd201e 0x23c809d01107cd 0x3d3a80ac86b201a))) (q (q (w 0xefc1de8d6705de 0x21ac80a815d0372 0x359c08d8c4882bb 0x30e80980c305de) (w 0x23c1df8f931f15 0x21ac807815d0186 0x7940ed8847104a 0x24c40e9888f03c2)) (q (w 0x2f2c6b340c3a016 0x5765c490110236 0x5d40dc804d1f55 0x5765c4901102ba) (w 0x6c4177cacd1acd 0x359a0d8d0110236 0x5d402680cf1fc2 0x2e24808815d0362)))) (q (q (q (w 0x7940ed882510d6 0x402c49881d3111e 0x30546b340cf8186 0x5768088175009a) (w 0x5740d7811b05dd 0x26ec070415da022 0x3e940ae41b182ee 0x7940ed882510d6)) (q (w 0x30c805893103a6 0x223a061c88f019e 0x30e061884703c2 0x32a2067ceb911c5) (w 0x70a0aec5d31cc2 0x19744ab42ef81a6 0x2e2677085d4959b 0x33a624c2f509b2))) (q (q (w 0x112480680e1036e 0x2d445a585870baa 0x261c62581d302ba 0x2b32067c9970186) (w 0x31244d480cf0992 0x30c4c3899702ba 0xb7447140cf83a6 0x9720dbcd6702bb)) (q (w 0x77444744498fda 0x238442380cf104a 0x11f46c28682819f 0x265c2eb85d51746) (w 0x33c061898703a6 0x21ac0eb888e91c3 0x20942bd85d31952 0x37b447084d916ca))))) (q (q (q (q (w 0x30c4c381d3132e 0xb5c471457b819e 0x25e2624c3e511c3 0x5741f34d85832a) (w 0x75c7f7415d83a6 0x359c1de8f4f90d6 0xf9c1f182ab02ba 0x57644783c903a6)) (q (w 0x364c41281d710d5 0x40440e983d705d2 0x30c4c389971746 0x2dba7c9c0cf02de) (w 0x21ac0eb88250362 0x3e4c1f282b1077e 0x74c4cb816f02e6 0x404444780c3130e))) (q (q (w 0x2b327c9c0cf02ba 0x21ac0eb88251dba 0x223c0e98fab877e 0x5748088f931892) (w 0x33c061898703a6 0x40420aec57b1352 0xf92470c0cf11c2 0x40440b488e11f56)) (q (w 0x33c061898703a6 0x574447857b1352 0x223c1e48f4e82bb 0x15ee0e9815d07ce) (w 0xaac2bd8c15036d 0x74c0ae83e707c6 0x78c44740cf819e 0x57641280cf1262)))) (q (q (q (w 0x21aa0dbc0a91eb1 0x265c44781d91db2 0x33c49880c3130e 0x77c44740c382ba) (w 0x33c49880c3108e 0x33e1bc8d668187 0x9720aec717039d 0x11c4116457b8d82)) (q (w 0x23862cd858c845b 0x892624c8d91249 0x3d667938f4f8162 0x228a7c9c1dd106d) (w 0x29c45ac4fab8292 0x184a5a2cb450d32 0x1a645ac4fe184aa 0x402e53581d09fdf))) (q (q (w 0x14aa806c30114e5 0x13b42c9500f94ca 0x2dd65ba852ca027 0x164a4f2c9e51a75) (w 0x319460d50159702 0x2c71750178c3e 0x354e6a98e2f801e 0x127406d80710569)) (q (w 0x1004621889481b7 0xea15ac4c30fc2 0x3f0c15f4c439de6 0x154c51385ae9f87) (w 0x4066557803a944f 0x1afa80dc2550075 0xb1c01d4897912e 0x407e058803aa03b)))))) (q (q (q (q (q (w 0x408614f82990745 0x2a42586cc3b1619 0x3f445150238602 0x409e515803aa04b) (w 0x249a814c6290d09 0x3bba815c2a703be 0xa140bf817d0066 0xbcc1ca804d145a)) (q (w 0x2822142c62b17f6 0x1a0a1cac195202a 0x13b42c74bfb9a42 0x3f0474f890c9ddf) (w 0x49c0ef8a629d3f 0x27160ef89c494c7 0xa227e0c28b1d05 0x11843bcc4550ef2))) (q (q (w 0x33dc2c9829500d6 0x1b943cb83a50742 0x65434a87df0fba 0x3cc61458f30a05b) (w 0x2172817c1df16f5 0x1d405b503183b2 0xea819cacf0496 0x132c34150359a5a)) (q (w 0x2ac02380dea06f 0x38867108922a073 0x7544af857b1075 0x220442f86dd03b6) (w 0x23522bdce2114f2 0x22040f189231dce 0x220246ac57b1032 0x206446a885f03ae)))) (q (q (q (w 0x77444048d58af6 0x15ec40c88d51076 0x37b46548fe28af7 0x20ee31186849033) (w 0x40da46ac1110375 0x147c08f495f85ce 0x237619788dc823f 0xb12018c031083d)) (q (w 0x12dc2e2441f849a 0x2f6e2c08bda94f3 0x325a710c2571e4d 0x10e4018426b84d6) (w 0x93441d82c50c1e 0x80440c40318c46 0xb2430a89da8c1f 0x1cda40cc6830cfa))) (q (q (w 0x1ab469d47ad8f5a 0x1d1409b8d551cf6 0x1e4c3ed8a690f32 0x3c9c01d49db89da) (w 0x15142a5876a992f 0x1d543f38ba69dcf 0xf8c13c8f70974f 0x29fc46c4fe387ca)) (q (w 0x2e4a53fc54f0b8e 0xc8457e503b850e 0x55413480150536 0x73c0ac83d501ce) (w 0xb2c1678f1281cf 0x2a12134c3d307a2 0x1e9214dc4b1096a 0x127424f83218876))))) (q (q (q (q (w 0x175419085d69e27 0x2fda190c49d093e 0x1425ffcbff0ade 0x9cc062802702e2) (w 0x1afc2268611093e 0x15fc31284110bae 0x146642858e804f 0xc1c1ce85f50d29)) (q (w 0x327436887390ede 0x4d46aa81950326 0x10ac27685290262 0x76444640c597b2) (w 0x39c1e8417190d2 0xb1c05382f681cf 0x5243d9439d80ea 0x13b4606442b828e))) (q (q (w 0x15fe1d78aaa889b 0x3b722face111249 0x175426480af1e26 0xd8448247398992) (w 0x2f0c47f476f9236 0x1ce401d4aab911e 0x223c06186e08e73 0x65448b4bc391fe)) (q (w 0x3dfc4934c0d92ee 0xd5c1f089c8990b 0x3dfe52987e49c23 0x40f62958a651cf5) (w 0x3bae3f281831dd5 0x40fe73d8a611a19 0x20d448c812d14fd 0x1392820c90d121e)))) (q (q (q (w 0x124429544418882 0xad632882b489cb 0x6545d08be119a1 0x410e4fd896897c3) (w 0x8aa822c1210132 0x33e47a650478752 0xd7c1b08847135e 0x410a824c99706ae)) (q (w 0x410e4cb8121026e 0x2092825c1370a59 0x7f46d7504d81ca 0x413e12a88fe9b5f) (w 0x3d22828cb9109b5 0x2b0a829c1210a86 0x72282ac35f024e 0x8b282bc35f03be))) (q (q (w 0xde47c1422d80ee 0x35417750598706 0xbbe4dd8ee081ab 0x210a770c2db068d) (w 0x416e445898303c2 0x40ae41f902b1109 0x291c791505d854e 0x8144b14a4787a6)) (q (w 0x248a4b1cca91896 0x532624c9311892 0x14a282fccef19f2 0x2b6255ac65f156a) (w 0xf4a830c49f0b9a 0x2212831c92f1e8a 0x12b44c250659b7e 0x14cc21144ad9b02)))))))) (q (q (q (q (q (q (q (w 0x419e1728e148847 0x2646c08a45039d 0x3bc26c0cb5f0162 0x400444950698d32) (w 0x347a835c91d10de 0x23c2836c4ed0b36 0xb8c1f348f18bde 0x4182107c20f20df)) (q (w 0x348a732c1631cca 0x39942248b571b32 0xcc12a82bd05c6 0x34b4612507184ba) (w 0x9741c0835306a2 0x255412a89b6984b 0x21fc6ac894c936f 0x190457c894b1cd2))) (q (q (w 0x74c223862d0c26 0x1e1c2a18b710d76 0x35ac7678ff3065a 0xe0456a82e305ba) (w 0x9741e280ff0242 0xcb47d183e0865b 0x9741c08909136e 0x3774440432d984a)) (q (w 0x386c19b8c26888f 0xe046d483e11f46 0x35444fe462d84ba 0xe0456a8d230892) (w 0x39b4838444984ba 0xcdc35387870892 0x386c15c82bd184e 0x2b54019834b04aa)))) (q (q (q (w 0x39921a5c25d0702 0x3d3a224d061006a 0x1e1c7f98449005a 0xf147d18de501fe) (w 0xb8c12e83810696 0x3fe612832d0c5a 0xcb62508471093d 0xea1a5cf7f175d)) (q (w 0x13b468f40ff81fe 0xbe4090834a8893 0x11c61c083c506a6 0xdde1bb8ecf07c5) (w 0xf9c73c82eb1d09 0xbae1c08a410f0e 0x18b667b868b1e45 0x294454a87f90742))) (q (q (w 0x166c50481950e1e 0xd440908cd0936f 0x354c6748c950946 0x6544db80990586) (w 0x255c4a5859b10fe 0x256c1c0894d1c2a 0x311c1d382eb03a6 0xec48482e504ba)) (q (w 0x18ac6574a4181fe 0xb9412e83811482 0x32d2520c0ff0076 0x200c7068c258b9a) (w 0xb946238e15066e 0x3fc12e82eb0076 0x1dc6d64c279482 0xacc1528b23016e))))) (q (q (q (q (w 0x11c41298c271ade 0x81c42e89cb10fe 0x36a4107895b03a6 0x9741c082eb188e) (w 0x3fc01d82e51c2a 0x972175ca411212 0x38941094a418702 0x200c0b184231c96)) (q (w 0xef412983510c52 0x3b3c64a88dd066e 0x29046d483e7151e 0x36b2211c25d05ca) (w 0x2c8c1598683092e 0x38542118d6f054a 0xb945208da9151e 0x239a211ca411156))) (q (q (w 0x39d470a86511c1a 0x35bc19b84c70d06 0x81c34182b31396 0xf9c6d48423098e) (w 0x38541758a41151e 0x3fe07f803b05ca 0x21fa175c2530075 0xe0c1a6437586ea)) (q (w 0x742127c141049e 0x204a211c78b0e2e 0x201c42c887b03ae 0x1dee1fe877a91cf) (w 0x9a4e5c1411eb5 0xfec6c740278982 0x2dfe1bc8b7e9483 0x3b8a128c2f304a1)))) (q (q (q (w 0x82c39c4c2787ee 0x32d60ef90548e73 0x33fa177ce1505dd 0x131c2b64cff8bde) (w 0x35460f28e388adb 0x305a678c3f719e1 0x41c29d4c178436 0x363e0ec8ff89ab3)) (q (w 0xa12135c5e304d5 0xfbc079428583fa 0xc6170803081e7 0x2d5a1fcc3f920a1) (w 0x8cc02a4b578bde 0x17be2f78a8c80ab 0x140a546c1fd1991 0x181432345038bce))) (q (q (w 0x1dc6d6867f1993 0xa2c15f86530b7e 0x1aac0224dad85b6 0xfee1fd8c26808b) (w 0xfe21ffc3ff19e1 0xb6402a43f987fa 0x309e16e903280ab 0x33c61c783890015)) (q (w 0xea657c61f195d 0x2c7c43b4ddd87b2 0x38361648ee8963f 0x38e660a81ff1fc5) (w 0x174a725c3670d3d 0x4a441e4e65840e 0xb5c59183e49dc7 0x209465088469dd3)))))) (q (q (q (q (q (w 0x41a44484f4f911e 0x75c4304f5b9106 0x3dde7438f769eff 0xd3a6ebcdd70075) (w 0x1aac69e8fa71cae 0x224a7d3c25d0702 0x19043094d1d9a3a 0x3fe616b803a9fc7)) (q (w 0xddc19b8e1b0075 0xe041f382ab1f4e 0xdde6eb825d0f0e 0x375e07f84851fe9) (w 0x26b4446901b08e1 0x74c12e8869122e 0x19746eb8377040e 0x3f8c57c437781fe))) (q (q (w 0x39bc6968d2b006a 0x375c12e838104aa 0x19744c244718076 0x19746c0888c9c37) (w 0x1b424185951c36 0x18cc31f8b5f20be 0x3fcc0e98b710c26 0xb8c6b5878709c2)) (q (w 0x48401d8da90e42 0x3fc24283c506a6 0x9741c086ab1a7a 0x11c4006800706ee) (w 0xdde6eb901b1bae 0x191c22d84d11a4d 0x194c1458dad0d06 0x12144698fa70c52)))) (q (q (q (w 0x36a42ef88d701fe 0xe0401d837705ca 0x12147f343c584ba 0xec1728da901fe) (w 0x116e12e838106ee 0x1f221e2c2390789 0x217a238ca571abe 0x11c4736896d1abe)) (q (w 0x111c0e789c10f3e 0xec17283e703a6 0x386404c845b06ee 0x9741c083510242) (w 0x2ad46dc86ca888f 0x212c7e989b088e3 0x111c56d84711126 0x29c06586830c92))) (q (q (w 0x4842a181630426 0x325419b83511006 0xe9c6d480ff078e 0xb941f381d3151e) (w 0xddc12e83810076 0x3e9a065c099078a 0x32c66083bd184e 0x2a3c07f84851c32)) (q (w 0x9741c083770076 0x3a7c56240cb878a 0x2b6c2e187ab0e2e 0xd4440181210a86) (w 0x32541de88dd066e 0x32c1618acf1d06 0x34f407f8485078a 0xf9c0e98a8f0d56))))) (q (q (q (q (w 0xe041bb803b05ca 0xc42065c45b04ba 0x31820b1c377192a 0x5345ff8c2d099a) (w 0x340b183511cd2 0x83c5208da9016e 0x34f407f848505ca 0x32c36083770d56)) (q (w 0x3fe12e83811c32 0xf9c1558e791f4d 0x9741c0878705e2 0x3a641bb414d86ee) (w 0xddc07f85be82c7 0x9740b18c47054a 0x81c1e3803b078b 0x5340b18c470652))) (q (q (w 0x1a12223c25d0196 0x5341bb87ed0b9a 0x116e12e81630196 0xb0c40185cd19d1) (w 0x31647d380ff066e 0x5341bb845b0c56 0xcc0b18c470196 0xe042238351069e)) (q (w 0xf14601403384ba 0x111c65780330466 0x9741c0837702c6 0x3e742cd883c8067) (w 0x148c2e385c50a9e 0x7b46ae883e8197 0x30f41ec905a81ff 0x7320a6c98303a6)))) (q (q (q (w 0x23ca0b1c58f1702 0x70a12ec83d024e 0x1be0d0819d00de 0x246a0cecf690379) (w 0x29da19bc83506e2 0x317443d437783fe 0xe0644188791126 0x21fc4a581951211)) (q (w 0x74c6c182a6878b 0xa9c6c1902a854f 0xa2c7e142a783a6 0x3a247df81cc888f) (w 0x11c603981a088b7 0x2da268c12714cd 0x24ca270c009001a 0x2c7c44845bf8c02))) (q (q (w 0x18063b788e88b9b 0x23f449783611355 0x1b0632e89aa8c53 0xd84686472192b2) (w 0x1e1e093846a8edf 0x21ec44682d31011 0x3c221c0c3810fdb 0x166c4ad480393be)) (q (w 0x2ad612f82c492db 0x2adc42b83bb1239 0x1b423881c0956f 0x1be03781bc958b) (w 0x2b3e4258ba71359 0x3b824b6c96d1295 0x197c4d24b5f85c2 0x3d6416349a592b2))))))) (q (q (q (q (q (w 0x34c460a896496e3 0x2f461d78bd09703 0x2efa601c76d0f79 0x309e01180ed00d2) (w 0x4f4695828d16e1 0x2dc66968e6f04aa 0x249c82e854f1e59 0x479c4c47906e)) (q (w 0x14b42a987730e3a 0x2a54534859311b2 0x1c3c388859f0b42 0x60ca89cd1a3e) (w 0x31661a28a650a59 0x319401380eb0b9d 0x187c263877b202e 0x325617c8a7a81d7))) (q (q (w 0x349e2ed85df0d2a 0xe941d783011361 0x397c4d84d3d8746 0x342e67c8d0a9abb) (w 0xa3e28b89bb051d 0x10f621e80330db9 0x218c49381ef1039 0x145c5ae415b82b6)) (q (w 0x74c1ec8a0c96bb 0x35ae1708f1a9abf 0x1b521cec28d0739 0x99c3658c8d053a) (w 0x305a6c0c3d307a2 0xe7c0338d838526 0xc60b40678742 0xc7c2f387751422)))) (q (q (q (w 0x20b41b888908007 0x1dd66af8d30863f 0x258a508c46d1451 0x1e92514cf0f09aa) (w 0x371476e8b6f17b6 0x369426c83f89abf 0x312c6fe8b4b0992 0xaee15d803a9897)) (q (w 0x173c605847310e6 0x302c2b788949817 0x119402f8bbe9817 0x1a540d6859109e6) (w 0x91c38487970fb6 0x2a443a7874d0bfe 0xc0474e83b50fe6 0x220c35e835710f2))) (q (q (w 0x1004655851d109a 0x74c449888f1a06 0x2d442e78a350b2a 0x21c444488771816) (w 0x38d202fc88b090a 0x3ffc71342479b56 0x353a232cbe3093a 0x91c1bd846508ae)) (q (w 0x17e01d805f1112 0x14440cf86e914b1 0x2e3a123c417187e 0x119643d884d1c2e) (w 0xa3e30f828f1a01 0x319c3aa8771150d 0x160c4dd88811c2e 0x220c2ca85430ade))))) (q (q (q (q (w 0x2134019887b0776 0xa3c44788931952 0x1fe463e46e99112 0x1d543ab87491496) (w 0x37941ab838708ca 0xec12a8ff310f2 0x1ba44478033109a 0x22244498ca91106)) (q (w 0x20b41b884648dd3 0x51481a446590f6 0x8fc3d683068ee3 0x35d42c7868f01e2) (w 0x224444184ed1eb6 0x3c43b8888081e3 0xcec2f8835706d6 0x1d443fb8ae71496))) (q (q (w 0xcc43d83bb1122 0x201c76d888c81e3 0xf4430a82c90cda 0x3c4183c6b1079e) (w 0x1ff43ae89d508ca 0xeec58187511002 0x224c426803310f6 0x1654374888f1122)) (q (w 0x13da078c8891952 0x1444518819f14b2 0x19b62b78c3e89ef 0x3a745f48a4f164d) (w 0x22042768879076a 0x36ea336c84d0cda 0x1dc643c86e98602 0x13dc33687ad9122)))) (q (q (q (w 0x32a442688830b2a 0x224c078888f10ee 0x27ca336ca871112 0xa3c3d64a3189da) (w 0x3c443b888f0cda 0x32a442688931106 0x196c44640f19112 0x220c3b888768cdb)) (q (w 0x2244654884d1126 0x5ea3b8c88f1112 0x18bc141842d1396 0x3e5452482c91cea) (w 0xd5c2008ba30a3e 0x2754232830707fe 0x1ff401d888d0eba 0x1d44559865b1002))) (q (q (w 0x1dc4019887b0776 0x220c2ca88911606 0x2224654884d1126 0xc1e078888b111e) (w 0x222a1ddc3871da9 0x1196078842d8cda 0x3c455984c700bd 0x3a3a02fc465060e)) (q (w 0xb9410840f18cb6 0x119632f8838860f 0x219a0fcc1f90f91 0xf7a336c85d0cbe) (w 0xcc40bb47718712 0x7641ea47ad82fa 0x61474e88569397 0x149f)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,93546610469670235823323798616962924418709379711442966),(1,52174572158750040278247486625748975656),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(19,1121523315909451977),(21,569517707961641409315949715604),(24,72846304045474638944657577),(25,1581239),(29,174),(33,14564114486),(34,1035928528602734689),(37,65289410570967669760229511),(40,104580053358461655569883162),(42,52896887902249042893193350),(44,2535548817783202240660741470543901),(45,75264229494205337832972438),(47,123709890822174),(51,777456570030584208179836887080),(55,8117414157133615890578),(58,96768768655499),(65,16616688715103144019930474951534026758),(69,58337054090517623562469515),(82,193138594659002634868287946758),(95,309514329630174497402702397472),(97,933921),(98,33801038947253415467010962254603651053070863032347),(99,114910240563337),(101,12987192428367037726752),(103,6826119560573618430066),(106,66498631664601462463430801),(109,586846450401634976841080094856),(114,869298093920854161),(115,239478555724302879372056982676053456799775627191435274),(117,9187564043226448666831),(120,1035907086716248113),(121,2028471242300489109506482273075206),(127,1008892088638775327),(132,126457663193152),(143,995394484165582994),(156,12618009843415447429145),(166,8486511176441534398497),(171,515036255314420323076102357008),(173,1008911880117420065),(174,1950076232918024206),(177,27808651527870649867649038),(184,1080949679992610849),(203,122407096840672632358789126),(204,1117019163707097185),(205,1338782645162543749576811622776838),(206,66498004439264813470924948),(207,1026944424327389391),(216,37887480728195765903539943364824760456),(219,62871780292669494613074056),(223,71636972158769917806723212),(226,113813010046991),(228,16926990841650492131713038),(244,85772108693537),(246,85772108308513),(248,69521130730605173451858054),(249,105563586043937),(251,1008911879848984609),(252,47153494062834282639138847),(263,1013416031379906705),(272,91819019944070),(273,94018043199622),(274,98416089710726),(275,124804368777350),(277,14905419600110310195234),(278,14027415695),(279,95117554827398),(280,99515601338502),(287,23757373539),(291,571997215223593968314986651787),(292,1324114368224616454),(295,824256599686324359),(296,8892371075658583056529),(301,69823804979453883109982342),(302,819738701105192983),(303,1035927981128999046),(308,7870367244415686452791706793541649),(309,277330306866150144393750085666),(310,37783396492999085485949016),(311,124523196595302106745061384),(312,7140264899977870736787841149567002),(315,128104850071694),(322,75264524574524632911257745),(324,163830185680906),(327,9187564043226448634056),(328,36574175444400737622622240),(333,117269494288329120636485649),(339,9187487451792253583393),(346,75264524628592571142758605),(347,8707655931444491026493),(349,8707899145068306055345),(358,123616834470152191827386402),(373,12282290311),(375,132505983983792),(376,1121528811319795872),(387,72844311567401956903420048),(388,11289920813158069854226),(389,11289920815357093109778),(391,12416606359),(392,12081062034),(395,113261912318006),(399,1116976274834137118),(400,8412728721890816032910),(401,517249969341432039186687935647780430217282),(406,113813212414094),(411,1116976274834145337),(412,69289822828910869351608530264234631194),(419,1026919683100868776),(421,37781108803955435071840278),(426,4685689757393953241241532473016346),(441,13872514559911175979096),(442,927825091357057057),(443,869290946961055897),(446,1117015867252219962),(447,11584825526706189361181),(448,72542633375173732974460958),(458,27506087995559712257204238),(462,72542633514826559015665803),(477,1121530462734835865),(481,12886450332),(482,13825064987),(486,132505043869835),(492,869290946692645017),(500,13652184952592550117426),(501,188030850195478),(505,1589821252104241226),(506,14794739153262386675778),(508,8855410050012112601245),(509,118210990121095),(511,1117025214175879373),(514,29319845736440270149992480),(516,1059731987518848873676346228762),(518,12027736546106405347334),(526,1040455773166362759),(527,1040428282691264654),(529,1544751716363321358),(533,8855405529915917942896),(534,16108011550),(542,1753174),(544,8855446081008154804368),(545,136903225057464),(547,8486322025807343886504),(548,284754017687187866718277197846),(549,1049431081818857606),(550,86744892187379471762055193),(552,118211392749703),(553,127007620407462),(554,1486230763086635018),(557,1288115257482665998),(562,113259899052056),(565,309514329630138465305336471574),(568,10403070095),(576,117659959230487),(585,5050916748228279694518374927654944),(586,68917073721254765286482070),(594,12986944727088460570656),(595,1040428282691068039),(598,1080987069696835665),(604,9150666050926625734753),(609,1121528814205788361),(610,1026937277300465809),(615,68917073721255861844885649),(616,16926990787607296603275289),(619,1085494517279613073),(624,113259563843727),(625,1008923428546789520),(626,12617969311018599497743),(635,69823878811473872749715656),(640,16617236399593237087901235419493253126),(641,7018003428641322255550518705471498),(644,114363102011531),(645,1121528813870252205),(659,819754099772031030),(672,8412710711340798935190),(675,122408203798455938494070850),(684,123314123386405014953541657),(690,2434136767347830231678982132613144),(694,74962293173694961699971279),(700,9187564041576979857568),(701,14362001441),(702,29319808829436374502596625),(703,309512818472836928721450778650),(706,1121523314298642585),(707,74961702814824861019668632),(718,37783211921949166131413024),(723,123315045737123898500644930),(735,1117015865776078881),(736,12987070831177367224400),(742,1116998272918429726),(750,1085468127255675049),(751,1884387),(759,9187559539076595646664),(762,105563585986593),(768,1116998272918437945),(775,1085492869622636697),(779,15436726330),(782,13282160193960348811304),(784,113263389532303),(787,1121523314097250473),(788,9150666030035837517881),(790,517286689366230118061172669833153459150879),(791,1117020816129196200),(792,9150666051479267508390),(807,1639371844329504812),(810,1117025214175502509),(811,1121528812594897041),(812,131957301805228),(816,213862528630862),(821,7084207325725359611937),(822,126457662898204),(825,65288783368158364753363089),(828,932356186829086859),(832,14429577351),(836,118761685901513),(838,8855473095458623422634),(845,116010826260627),(847,36574286124867380446691360),(848,13651153631026661310546),(849,36272091640008663909163026),(850,1010270902270517682980363075634),(852,16443408564),(859,131957033476281),(864,136355548954703),(870,14351864145614343323654),(871,8486466158039661658246),(872,14499438098204019736582),(873,14647012050793696149510),(874,14315123789751604543522),(875,14942159955973048975366),(876,15089733908562725388294),(877,15089887040847405711394),(878,14362787926),(879,309521584070576447955929595929),(880,10551929453568162258958),(881,1932097572630560800),(882,3547451),(883,37782916774058281973399612),(884,37783396492986988307603485),(885,3350797),(886,123155772309537),(887,3481873),(888,132506721845329),(890,3252501),(894,3449113),(895,3514649),(896,3547417),(897,68917073721254765286047891),(899,3416349),(900,3514653),(901,3547421),(902,309517654212945806846964482062),(906,3514655),(907,3547423),(908,14499591230488700059682),(909,14647165183078376472610),(910,14499591248083033849922),(911,217710819328078),(912,136355549659256),(913,10884029392041627942946),(915,3350823),(916,215511796072526),(919,3350827),(920,277328793864097631546246447120),(922,3186995),(924,1026944423991386257),(925,8412728729038312677529),(926,3383607),(928,3449143),(930,3547447),(931,113809252556943),(932,3383611),(933,106390084321065885076029457),(936,14020088512500852293692),(937,80273610948675),(942,3547457),(943,3187043),(944,1121528813869990061),(945,224307889094734),(946,14647165200672710262850),(947,3187015),(948,14942313105852063088706),(949,15052993570294320398402),(950,3219811),(951,96718677800160054364004384),(952,7121289988699447361689),(953,30226244894692669982834698),(954,1008902535140999201),(956,2878034390305009393674),(957,132506722246861),(958,113808983597131),(959,8892357580805170086086),(960,4612208486017445355549),(962,284755528881373903497283764246),(963,2535541388330094307793960826036249),(964,3514711),(966,1085492868750647441),(967,3039579),(968,10551893412126692425745),(970,113813211979918),(971,3514715),(974,80273610948638),(978,1026942225639629000),(979,1035945575932354699),(980,114363102478351),(982,7969808679346279465096),(983,1080990364205138054),(984,80273610948722),(985,1080944184179867760),(988,11806461178465904492561),(989,9187564043225576104141),(991,1085463728873414798),(992,37783175050993312446734415),(993,1013430876330262673),(994,1819515829424324652),(996,702641815480746012),(997,8523368657784717525126),(998,114852565094406981922807837),(999,3579064710499651502097),(1000,1013423729370775712),(1001,114363102503110),(1002,1121528813870399686),(1003,3121523),(1004,3416435),(1005,3449203),(1008,1085492868750647503),(1009,503638508511097501600358499547805483597858),(1010,11585118260681968443421),(1013,113808983597127),(1014,1080969473349263390),(1017,11585118278274758623261),(1018,12765709898993713274909),(1020,3416445),(1021,11806208973589243494429),(1025,564565645203929936007949082760),(1027,85771571175457),(1029,9187505493132019638479),(1030,1121523865061171369),(1036,596758433233301089616807788576),(1047,1008919579114192929),(1053,1085494517749383337),(1064,438268557303517604303000043549),(1081,132505983885488),(1082,1040449725382910157),(1098,1035945575999725773),(1099,9187564043775399035049),(1101,819735405792378934),(1103,80273610948666),(1105,864771402066083904),(1106,819708462119526417),(1108,927821796849270862),(1109,101167352111273),(1110,963869287847886934),(1112,80273610948698),(1114,1008886590141939808),(1116,2454431560583041301546289728946210),(1118,5050916748228279694518374927663136),(1120,1950094376806252576),(1122,282270278373146871828672757766),(1124,98967590600828),(1126,9187473962985214902432),(1129,136904768422068),(1130,66496823744058005826723980),(1131,136905372475561),(1132,12618090910408166268950),(1133,11585483105583132950578),(1134,136904768463029),(1135,11806713413031996907552),(1136,12765709902292852555850),(1138,127008761110697),(1139,105563586428961),(1144,9187491977384999256209),(1157,1080990366487117992),(1180,557135888315051691075982991500),(1188,117570471175457090184601610),(1198,963870381855465495),(1199,1085497266461335697),(1201,9187505493130878361745),(1202,123155772473377),(1205,1445719259778662482),(1206,113256207982670),(1234,136354878570616),(1242,35063091961364546388115530),(1243,2535585955985303143781221217329166),(1244,126453434687504),(1245,125359158403281),(1246,113813011112078),(1247,16108011694),(1248,3383583),(1249,2629919),(1250,2398346975798534291481),(1251,10552051070551122509838),(1252,9150593972441799458873),(1253,11806208971939439173661),(1254,10551947470165694996502),(1255,10469466139),(1256,113813212225681),(1257,1292568830941724704),(1258,3449209),(1259,3088705),(1260,1445722008624889912),(1261,859166961513258265664530341919),(1262,1008859099196284955),(1263,1026940026482163865),(1264,26599578134303431016497166),(1265,113812742193227),(1266,287236849089221411937397956634),(1267,12986944725439260139551),(1268,126450682552347),(1269,13023838195441448722446),(1270,13909362977973501091862),(1271,15436054641),(1272,1080943081916342302),(1273,4464634531228745654297),(1274,100617260548153),(1275,9150666051479267893455),(1276,972895730972352647),(1277,8523422700980246069390),(1278,8412692695292820635790),(1279,309521584070549424160954171448),(1280,1085497268072095913),(1281,86441553801713007995387935),(1282,101167351095319),(1283,8412683683694915035271),(1284,10551947470165694996494),(1285,15975443353523980795952),(1286,123158188392481),(1287,1013423728900579470),(1288,2211030263823540322784191168659484),(1289,11437526296992653131814),(1290,123617277192009961460531234),(1291,11806479192865622130736),(1292,8412728726839155613899),(1293,1040450275608494287),(1294,10551974489564368805902),(1295,2629947),(1296,1445688469694595114),(1297,1121528814205984944),(1298,1085497268139466959),(1299,168796671290074395025922142542957067337753),(1300,9187505493128194007185),(1301,1044962122311065775),(1302,1121523864993988761),(1303,19647258394216945615552526),(1304,36574286205931623916429337),(1305,3121505),(1306,1085491219751624864),(1307,12987016787981636984849),(1308,65289669010057027776749704),(1309,3514721),(1310,2892097),(1311,1445708812874547232),(1312,1121528813467541680),(1313,1085491219751575712),(1314,1292586425543950368),(1315,309520072249192106574746091552),(1316,309521584070549411513952895005),(1317,3383643),(1318,1008906376451637281),(1319,85768014127131),(1320,3416379),(1321,2580767),(1322,37783211917454912755327005),(1323,80273610948732),(1324,1040449725382910154),(1325,1080994216724144288),(1326,1008923972597653593),(1327,36574286084320138514333728),(1328,2629943),(1329,2398324453952576544793),(1330,2810167),(1331,16926990787607296603275286),(1332,3449175),(1333,1292580927314640918),(1334,26599578080260235488083990),(1335,3383639),(1336,3088727),(1337,26296202859679909463449626),(1338,1292563332980850710),(1339,869290946961080477),(1340,12987016787981905428497),(1341,1040432131183337622),(1342,9150593984536427307062),(1343,284755528844462396549617623062),(1344,1121530462063755417),(1345,29319845722916825407553568),(1346,14315123807345938333762),(1347,16107814942),(1348,113262583488576),(1349,131955221332032),(1350,4888625262593950509262858871750796),(1351,1085473625686343855),(1353,8412728726838752960665),(1354,3416411),(1355,869287647553724561),(1356,1544785255830536218),(1357,1013424823445880910),(1358,72845455256526777952116878),(1359,1085494517078286505),(1360,10551785325735635533849),(1361,136905573990457),(1362,1013428676367556761),(1363,1085473624679514269),(1364,1044962120432017583),(1365,55010331046479033889194010),(1366,4612172457219889520669),(1367,1040432130981970062),(1368,8892123369431062618246),(1369,15436726302),(1370,69519950035413760782483590),(1371,10469515325),(1372,85769557909565),(1373,864741162073350208),(1374,105558955417664),(1375,1117024664621359281),(1376,1085491219147366566),(1377,19647110820264355939139598),(1378,66497856761722834556936331),(1379,14020228126288726818876),(1380,972895731307700371),(1381,118211795427475),(1382,13825359985),(1383,8356867785704587415743947642249248),(1384,16108011644),(1385,126454307012635),(1386,16711983288),(1387,132505715417264),(1388,72543814295617704243101838),(1389,15033663581),(1390,1080990368299081867),(1391,1080987070167130256),(1392,1040445877024596103),(1393,1116994424628682904),(1394,596758433233301074223644803097),(1395,3383667),(1396,3039553),(1397,1116998273120780461),(1398,37783211921949166198521888),(1399,2332704912893443004169322554933270),(1400,3039543),(1401,103916265373852),(1402,156546838408199490898281799097936335093792),(1403,309521584070553915114117136413),(1404,824254950485975175),(1405,16107815036),(1406,2028404384168011861222355525255174),(1407,13872496542212319518776),(1408,13872496542762679066649),(1409,136347294523422),(1410,455612715245090992391564951686),(1411,936862532081139847),(1412,13651153631026661179442),(1413,80273879416966),(1414,1116998272919207993),(1415,19647258443765338347929626),(1416,2535581004225145997741678519263246),(1417,1085473625417785500),(1418,14564352146),(1419,819690870202114073),(1420,7969961829224621981831),(1421,309521584070553912365539541018),(1422,14020088509751603503133),(1423,864791192133902366),(1424,13651108582383788974135),(1425,103915594293390),(1426,932341341543014539),(1427,11585073225236054728730),(1428,12987070831177367224352),(1429,1044962120431968425),(1430,1085495068646301745),(1431,136353267228750),(1432,1085491220020134095),(1433,12953460905),(1434,1396207697464320022),(1435,1040449725315375251),(1436,4564077006535383658608659358941318),(1437,68917073721256414755258518),(1438,8486470663288824971398),(1439,1013428127551529110),(1440,1040449725315760270),(1441,7084252354570109820987),(1442,309521584070549423609117614102),(1443,8855301946026721869968),(1444,616564265231213465769741877280),(1445,1026944424662982860),(1446,819708462119526429),(1447,75264524642109967430238414),(1448,1121521666642092236),(1449,1116998273120706712),(1450,68916926151810173283926151),(1451,9187559539076260069576),(1452,13872496542762007986201),(1453,616566683526024983688425119951),(1454,9187559539076595622088),(1455,8892357563211104788655),(1456,1085491219147604166),(1457,106115020226720),(1458,1085492869623087313),(1459,136904768684244),(1460,123709555318944),(1461,5030631860934444735308793803636880),(1462,123708548317340),(1463,1026944424863801489),(1464,69823103863554299089068166),(1465,74960522079071360662077592),(1466,1670883296013762582),(1467,1292586425544015904),(1468,3579078226246335963158),(1469,10551929440923711389721),(1470,15235342503),(1471,100617461899411),(1472,1008912431550955553),(1473,309504657042854804172140847118),(1474,1013430876196315281),(1475,1292566082363932698),(1476,8892344072755133939872),(1477,1121520016703504534),(1478,16926990841650492131688462),(1479,11806479192865420607517),(1480,8855450584058294812829),(1481,8486322025257252274310),(1482,1121523315305160857),(1483,62871485144761566481203340),(1484,1121528813870252208),(1485,29319698144468883111936022),(1486,869298094524833945),(1487,819690870403457078),(1488,27808651491856696322809878),(1489,1026944424662892697),(1490,132505110650929),(1491,1020135437826175646525613670425),(1492,29319698112917294823981078),(1493,29319698112917294823981070),(1494,1040432681274515591),(1495,10551803340134145040406),(1496,96768768483467),(1497,131956831944768),(1498,1040449725517127830),(1499,12765709902292852490266),(1500,29319845736440270149648410),(1501,1562812850090295378),(1502,900821639964467334),(1503,23576857725373137717116934),(1504,16926990841650492131721238),(1505,1288129556637212686),(1506,1121523315976560841),(1507,1085494518957400233),(1508,12987052816778052313120),(1509,869295894494970001),(1510,896312544523829383),(1511,1697892797673570336),(1512,37782916774043986778521632),(1513,309517654397557380915957006361),(1514,106394364519677170971017248),(1515,32946106614362808659296262),(1516,12618090910408166268998),(1517,123708548259985),(1518,6490985149463174725240367836741664),(1519,118761685926023),(1520,4198949041531298524770264944992278),(1521,8486466158589753508040),(1522,1121530462130856089),(1523,1693455172837998696),(1525,932356183674699911),(1526,116009685147786),(1527,819690869933482013),(1528,1085491219147604103),(1529,1013416031648391321),(1530,1544764912113598486),(1531,8486497688185728516296),(1532,29319845736435318991872026),(1533,132506990543021),(1534,616567892894588977933727752392),(1535,75264118786712700137881800),(1536,123709823778905),(1537,2957667),(1538,309521584070535900715876286496),(1539,972895730905047175),(1540,10551929453568162258970),(1542,131948911779867),(1543,11812552846),(1544,113812742217867),(1545,1040455771153162409),(1546,106115020071065),(1547,3689583026114675408906),(1548,1040455772629491847),(1549,1121530463808970968),(1550,8486466158589753491531),(1551,284753715345052483775252078606),(1552,284755528844466903997535723542),(1553,123709555343393),(1554,8892344072754932613281),(1555,193141618486423395508387274775),(1556,12765561280205473407007),(1557,869294795520090166),(1558,75264118786712700272099528),(1559,1013428126947156118),(1560,11437373169657520209951),(1561,4462635249165255837419295248351370),(1562,106114683740217),(1563,1080949682677350433),(1564,132506990280809),(1565,1116992773347090489),(1566,1035933474257379361),(1567,1040450275608510671),(1568,1418702609883824188),(1569,1049465169229775018),(1570,15436726396),(1571,4543735166136853110328072344174614),(1572,12618536822296612962326),(1573,8412728725735952588945),(1574,130872714015405558066536474),(1575,596758433233301074223644999712),(1576,27808651550416138681237526),(1577,1121515068766748853),(1578,614076596982460081380659560600),(1579,40047212384116887434380128643958702106),(1580,26297162157928486757777430),(1581,576945348234166101674483335306),(1582,309514329630138468605683433504),(1583,932341891634348177),(1584,75264524628593670587252920),(1585,1085473625686122641),(1586,9187564043776204480729),(1587,11806956639297712128032),(1588,15435964446),(1589,1292583676697788442),(1590,10552217703737335218207),(1591,1878069771875745852),(1592,103370795438902506085302294),(1593,284744042757759830836367278102),(1594,309521584070549411513952870417),(1595,7121294492848293650486),(1596,75264524642109967228846280),(1597,8412683685340961161351),(1598,940939013525403965817992208413),(1599,16107143247),(1600,13872496542763148582935),(1601,123615100291544634567647238),(1602,8265006119717513207839),(1603,11806479223652350337056),(1604,37783211944481459865616416),(1605,136903694680181),(1606,114859759342597481028821024),(1607,36573216146123571549315086),(1608,33853944717761840547381292),(1609,63140865388219903148654454255768895554),(1610,1040432130981806131),(1611,113810863341703),(1612,13651113095330674655303),(1613,37781330205425513064038426),(1614,122407096840658888262115334),(1615,29319808829428677921341469),(1616,10551929440373620023313),(1617,1044962122311327951),(1618,114857140314784724117061689),(1619,1085463728604979342),(1620,1026944424931295389),(1621,8412728726288929980573),(1622,1121523315305275561),(1623,1121528813870055600),(1624,11806353092076122865689),(1625,118761685942470),(1626,2398324453952106733582),(1627,33853944681719847509622818),(1628,1085494518957662409),(1629,11806208973589042167833),(1630,8412584596254762442891),(1631,1085473625417654417),(1632,1085473625417687185),(1633,118761685377159),(1634,1049465169229701254),(1635,1044962122311000233),(1636,8707912668511236079783),(1637,1819510327235371014),(1638,127008761258150),(1639,8523368657782637453447),(1640,29319845686869884500394006),(1641,8892357587952868163744),(1642,1040428282691272873),(1643,8892357587952868188320),(1644,37782916796576829731733536),(1645,9150593952648576835612),(1646,14430118089),(1647,127008090284233),(1648,1666466566462398514),(1649,75264524642109965081100456),(1650,100616455241874),(1651,29319808829438023770046493),(1652,132505111232683),(1653,16107814970),(1654,7708187232019566117512123920121888),(1655,1121521666105204940),(1656,8412584594056007590023),(1657,1040450275608289415),(1658,544755278406032920444406988938),(1659,12765561280206010277919),(1660,1121521666105114777),(1661,1121502421899804825),(1662,819708462119526425),(1663,136904768725208),(1664,9187564043226448634072),(1665,136905372664009),(1666,869296444452053046),(1667,10551947455322220896270),(1668,8486479672687237652682),(1669,9187523509178924015769),(1670,11806479192865622130720),(1671,11806479192865622065184),(1672,16711819465),(1673,85771571437601),(1674,1121528813869989969),(1675,16443408573),(1676,968388282986668167),(1677,1121520016703463627),(1678,79173159346191),(1679,27808651527885493341773846),(1680,16174686381),(1681,576949579437753854169768378502),(1682,11584893080700599877643),(1683,111834013960417611940257874),(1684,1080925489730166817),(1685,98416425255046),(1686,1040432681274695830),(1687,788210208669253766),(1688,123155504037921),(1689,7121276475151517745308),(1690,11806208973588706598929),(1691,4543737650481146651058823999266847),(1692,1040455773166624934),(1693,111829918476942290041921591),(1694,11584848044704661848090),(1695,11437499272096421175334),(1696,125908511481958),(1697,1044962121573064870),(1698,56825306493165181198278796),(1699,1121528813870399654),(1700,8412728729037776216221),(1701,68917073748281311054004381),(1702,1049465171377447046),(1704,3579082724898160984081),(1705,8892357563210836279438),(1706,12617969311018801094687),(1707,106114214731921),(1708,972895729025728659),(1709,113260167282715),(1710,10469916765),(1711,68917073685208373128274065),(1712,26296202859679909463449614),(1713,11031450212346624032774),(1714,797233348962942992),(1715,98967590600818),(1716,8412584591307564245127),(1717,1121528812326477993),(1718,98967590600734),(1719,8412526042313250930856),(1720,98967590600762),(1721,864790096045736000),(1722,37783396492986989851140125),(1723,1035896640617848925),(1724,8523328107792261324935),(1725,8523413693231168536710),(1726,101716571013289),(1727,96218878623886),(1728,64475265903537215234865257122017591328),(1729,3689583028863454478346),(1730,62676122460187),(1731,105559626563617),(1732,51133398073373),(1733,16174686353),(1734,1116976276981891161),(1735,19647221500728248306376718),(1736,1008892084679827514),(1737,8301958174457740894356),(1738,968374537145409671),(1739,859185701154617269142688104474),(1740,136903627759817),(1741,1035907084434268175),(1742,1013428677642551452),(1743,14832705692),(1744,7969961829223346929810),(1745,788210208870621214),(1746,1026944424327389329),(1747,96768768532615),(1748,1040432681274704047),(1750,132502896615563),(1751,65289410557456870878118033),(1752,708154901664426648692720926751),(1753,8892357587952868196564),(1754,1040432130981044273),(1755,7637780809464317075622),(1758,1117024664621359272),(1759,6510321694),(1760,1080982122162995230),(1761,1121523315976298665),(1762,1013423729169260689),(1763,34760011924705551143452694),(1764,16108011578),(1765,9150548930945954291766),(1766,118761685573767),(1767,1117024664621293736),(1768,1117015867252736089),(1769,9187564043223428407462),(1770,684613670324084766),(1772,16443400371),(1773,1080981022584717456),(1774,106114214789273),(1775,1670904189016703036),(1776,8597218685024632193230),(1777,1008889887065841751),(1778,101167352152230),(1779,869295894897729693),(1780,37783396492999085485940824),(1781,869298643206905886),(1782,1085491218744606873),(1783,1121502422503882782),(1784,34760233285634986286137366),(1785,10551803352778528759833),(1786,1121520015226929305),(1787,896308694488260742),(1788,7121262966551994310710),(1789,68917073743778261719703712),(1790,8412728725739174199456),(1791,824254949143756935),(1792,37783211921949165929889821),(1793,128106460790951),(1794,75264524610566624271114336),(1795,7600761199081552486428),(1796,116010759012502),(1797,7748497284557959864409),(1798,96218407903247),(1799,8707854109072032374924),(1800,74961665804228828026634297),(1801,111612242813070),(1802,16175112368),(1803,105563586494497),(1804,101167351849095),(1805,131956428505167),(1806,4219253764885110406635521900691482),(1807,12802603403636021887036),(1808,1040445325121503367),(1809,702645109115854879),(1810,936862535235526801),(1811,932341339932188702),(1812,828762948898177171),(1813,7121271967153038532638),(1814,123158187950113),(1815,8412526041763293757582),(1816,8412584591307564245134),(1817,136904701386921),(1818,9187564030578843320350),(1819,74960116241692341310070841),(1820,8412584595705207955609),(1821,12618581870388051640342),(1822,15436726362),(1823,9187564044322738634842),(1824,7600851288121161212048),(1825,819740354534367366),(1826,96768768712870),(1827,1085473625417834557),(1828,128103306305670),(1829,299616551934913580619228512281),(1830,968375087236792473),(1831,13651113095330339184727),(1832,8412728729038313152669),(1833,124806650757288),(1834,74962256293718160435437736),(1835,1026919682631073959),(1836,1121528813870317779),(1837,131949516464240),(1838,1116978477884440669),(1840,1013428676904624273),(1841,703177750375228977241928114187),(1842,1013430876934512797),(1843,85222285762590),(1845,968374535332282392),(1846,968375087236792467),(1847,1040432681274720431),(1848,13688047119174080364604),(1849,309521584070576447957808676896),(1850,1085495068646301872),(1851,1040437628540108969),(1853,11437499272096421175318),(1854,1121521114201645228),(1855,3732416480631746550397719739105311),(1856,810742502202212376),(1857,1026919682631098536),(1858,927840490828922958),(1859,85765866643483),(1861,3039519),(1862,1292596872448065586),(1864,96768767647783),(1865,963853886832238615),(1866,1008905284121591904),(1867,544755279439118145865691332752),(1868,16174817457),(1869,86441553675610017862246425),(1871,1288115257482666006),(1872,117657945194519),(1873,7084198277837396107289),(1874,1008885483583037465),(1875,1121514516997619865),(1876,1035926881885814886),(1877,1085495067438088337),(1878,11437373169657520111647),(1879,11806208974138932191257),(1880,11585897383967863488556),(1881,1121523315305357481),(1882,13282160193960348950568),(1883,1035911484024561697),(1884,869298093920878737),(1885,9187505493131415527581),(1886,864741160529649691),(1887,15384998938672229736479),(1888,1324114368224616471),(1889,123617129618052973334986786),(1890,12766061180315008196639),(1891,1288112508703596570),(1892,927847086018904097),(1893,8412728728487684472985),(1894,932345739992227975),(1895,103916131229862),(1896,117570471193471488694116358),(1897,1121530463808970936),(1898,1121530462734844057),(1899,1085497267669303441),(1900,1026944420635943057),(1902,1013428677307007121),(1903,8412728726285708402833),(1905,684596627222290455),(1906,136347495702621),(1907,123314123386405015691821122),(1908,869290946961080462),(1909,37781108803954885181751310),(1910,18136064199188363872485390),(1911,12765664863547799822362),(1912,13651113095329869389874),(1913,8597218666330316988586),(1914,123158188490785),(1915,8412728728488490205391),(1916,648581026087968817),(1917,27381252195),(1918,932341891634348167),(1919,11843327642267988451354),(1920,11812520078),(1921,114363102503054),(1922,3579078221848289452046),(1923,16616688732437931716369072554770653190),(1924,65289927079803932852248712),(1925,9187505493131415617696),(1926,75264044999739703767072925),(1927,9187505493131415257245),(1928,26106183779),(1929,8412710712440176369806),(1930,8265010643115799937057),(1931,1013430876330533009),(1932,1121530462734917785),(1934,11585257889863274291250),(1935,11806208971389213605905),(1936,70427898814747242390536340),(1937,14020088509750865256508),(1938,1121528813870096557),(1939,932341341542989959),(1940,104576695600647841765384221),(1941,106394622638973023098249248),(1942,309519770017737215563647942678),(1943,1121528812259319953),(1944,96218878451854),(1945,824254950418817166),(1946,1121530462130839705),(1947,96723215973969593341706272),(1948,14462706763836066160646),(1949,12618469225971206258775),(1950,9150404794861318774800),(1951,828762946549137542),(1952,157238484533262),(1953,6936682921528617173085),(1954,1080949679992610877),(1955,1080949679992332315),(1956,1040450275608486038),(1957,206716307021912),(1958,1121528813870317752),(1959,10552222236477712162842),(1960,1269895),(1961,819705163584626715),(1962,66498483964537087903039633),(1963,118477903405421912725274630),(1966,8154420235271450837128),(1967,1121515068766724249),(1968,65289853400915678606860424),(1969,810742502202245148),(1970,1080962878159519856),(1971,111829881506892948957519927),(1973,1945623766286172220),(1974,12618550336945597931607),(1975,1085495066498539680),(1976,1026919682966642856),(1977,702614872076328991),(1978,53330676498465),(1979,85763987578907),(1980,869298093987930257),(1981,1013428127618302105),(1982,8523422706478744264861),(1983,702611022107893777),(1984,83569393803297),(1985,98967590600794),(1986,9150512885652569923662),(1987,136347495161883),(1988,1116976276981882938),(1989,869295894763380881),(1990,810742502202146832),(1991,1116976278793887833),(1992,10551893430268634284049),(1993,7084234306634415071249),(1995,64986515114354248252702858),(1996,684600475647664158),(1997,8321753115),(1998,963853891463290969),(1999,1121502421430018193),(2000,1950076232918056982),(2001,103916198355110),(2002,106114483200145),(2004,9150593986187239162008),(2005,64986847178252377344000064),(2006,869298643206905946),(2007,284753715345052498618726211606),(2008,68916926151810173216817350),(2009,1022435325195247754),(2010,1121515068766822581),(2011,927820695726727249),(2012,1085491218207842461),(2013,123155772055610),(2014,96768433111182),(2015,85765799534619),(2016,1026919682832425128),(2017,8486322025807343861928),(2018,963853889651286074),(2019,7708172398804647232075067671666717),(2020,11621863147636018077725),(2021,75264044855604722401665196),(2022,1562782060006227994),(2023,123159127580768),(2024,11585046203638290464813),(2026,85770296336442),(2027,83572548124705),(2028,72846193360507696974266524),(2029,10551893412126692392977),(2030,8523368657784717566090),(2031,8412728721890614706329),(2032,1040455772025577647),(2033,127006881964198),(2034,103371643597287042329468950),(2035,126458871267424),(2036,136355549855864),(2037,131956832206944),(2038,66496823744058005491163275),(2039,113643639274792352479641625),(2040,309512515282083774287235506190),(2041,1121515066753458342),(2042,16108011726),(2043,96218878623889),(2044,12953460909),(2045,131956429406304),(2046,8892344074954157195424),(2048,10551803340134145040398),(2049,1012654900665982928595003195398),(2050,100617193644201),(2051,1085464828720332816),(2052,117657945956491),(2053,26297162157915291007500302),(2054,284752505349182113926925770778),(2055,1400667868462891030),(2056,869296444452053106),(2057,12765664862997775466522),(2058,1292583126337929242),(2059,9187577559523090268385),(2060,127005875323022),(2061,15503646887),(2062,11409866894),(2063,13892706443),(2064,1414190210337841178),(2065,34758831188952601950732314),(2066,7084247865269100265536),(2067,127558852821175),(2068,1121528812326690992),(2070,284755831075894781111074963487),(2071,10551929459065653248025),(2072,7600761162795520892959),(2074,127005942538390),(2075,1085497266461343889),(2076,62870636662092568835793031),(2077,8486322025255373160491),(2078,284752808613717738307371589654),(2079,309519768837001462063827255318),(2080,67705454100474793426346016),(2081,69823103674365173534285847),(2082,69823878730350247194845199),(2083,1000285777286429109445917474850),(2084,72846303946340462097801271),(2085,12617964804669589348383),(2086,7121289985399637032976),(2087,1040427732398129206),(2089,1040449725314834455),(2091,2398324455051618361358),(2092,833266547921461338),(2093,1035951069798907937),(2094,123158188458017),(2097,96722920871102612439957536),(2098,15033147422),(2099,132506520658095),(2100,111830250545370408986271794),(2101,1288115263656689678),(2102,2535585955985303265378411156332566),(2103,869295894897623185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387277 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72a548ce871f7d 0x15545d34be998d6 0x39ec61a8b269817 0x1c443a0870f14a2) (w 0x23ac0f1880e986b 0x24940f1881a98d7 0x36ae7a988f29a9f 0x36e6434865b10cd)) (q (w 0x341e68386e110a9 0x1bca6ddcb4b19bd 0x104087840d0ece 0x5540ac85050632) (w 0x323c38880f50dfa 0x562020c555039e 0x10438880190dfa 0x155409381c9039e))) (q (q (w 0x150c594401986ce 0x215207ac0510083 0x2c242ed83011456 0x105c55443198d1e) (w 0x103632d88670076 0xdc442a803310b1 0xdd4490450586ce 0x14ac24489e686eb)) (q (w 0x27043cf871114d2 0x1416282882a8913 0x1bf651184791731 0x40a215ac3fd0569) (w 0x22123b3c4010fc2 0x7224f3c8f514e6 0x10cc2804aa98132 0x4fc0a188a2991f)))) (q (q (q (w 0x310662083a29baf 0x2232141c2830895 0x112e497882303c6 0x3e4a635cc6b10ed) (w 0x397e49588130c1e 0x78c402881f0c1d 0x33da72fce5f03be 0x19e2734c4ed13b6)) (q (w 0x1f2c20b8e7988b2 0x3a2634c8d3a9d0f 0x20dc82e8a7f1249 0xcc49381210282) (w 0x2ecc12c8ce49d1f 0x128c26584c91d1e 0x24c445180ad093e 0x329c01d42598066))) (q (q (w 0x106c01b8bb31d1f 0x248c45180ad04b2 0x6542c940ad8066 0x3af274ec4ed04b3) (w 0xde47b84ebd8066 0xbe40a0824f069a 0x1b9465083a5106e 0xa1c019892b0e2e)) (q (w 0x94c3228f26849f 0xc421a6c0331146 0xde41a94edb846a 0x20dc0a08edb1ee2) (w 0xe943a787151942 0x2414409892b05f2 0x3c9c14380b3058a 0x3b6e01988a304a6))))) (q (q (q (q (w 0x33da770c59b1269 0x2fc44938ee11576 0x2eca55dc03305ee 0x2aec13c82e11cde) (w 0x2cc16289051db6 0x228c1298f270516 0x93c3cc834d0066 0x2414409892510f6)) (q (w 0x2cc12982c51e4e 0x2492127c0331146 0x241412780331d7a 0x248c056803b0066) (w 0x40bc42340ad8066 0x2582127c88f12d2 0x17844b889951c9e 0x41a4414434d8bce))) (q (q (w 0x220a2f3c81b104e 0x2ea44c349619a9e 0x77c4484abb911e 0x40bc4224bf19092) (w 0x3fc26a7c88d181a 0x4a45614e4f86ae 0x14741dd82109d7b 0x3b864e189cc9db7)) (q (w 0x246ff4f1b9a1a 0x37fc3228bea9bff 0x2fae05982531e4e 0x212c4498f9b16f5) (w 0x3d665f5803a9ea7 0xada583c02d160d 0xade1ea83d10592 0x216233cc6790075)))) (q (q (q (w 0x21927adc9311e52 0x17c4958f6983b2 0x2f6c2eb85d3099e 0x385c2b888e703a6) (w 0x3da44444bdb9dea 0x2bc01d4f699256 0x3e5639c88e69f27 0x3e9e7b48e171dea)) (q (w 0x357c01d4fbf8066 0x201c42e886503a6 0x21341e48ef51c46 0xec12a8866900f) (w 0x199c2e24e238cb6 0x8d45a34fd38d96 0x3ffe0a28d2c968f 0x18c630682810c61))) (q (q (w 0xa413a804504bd 0x219c743885ca053 0x1b1a815c65b0cba 0x37fa1e7c3cf0ce2) (w 0x377c18c46718282 0x214c34c86150cca 0x40aa6efc65b10ce 0x21744338f490286)) (q (w 0x40ce32e865b10a6 0x150c66d854d10be 0x2b6c136886310da 0x40ca66dc86d10c6) (w 0x3140cd50338ae2 0xc6403480ed0046 0x23645ec83150b1e 0x218477884ed0b1a)))))) (q (q (q (q (q (w 0x292c573903310be 0x214c36287f714de 0x141430a865d0cca 0x216c42786b30d5e) (w 0x309c2c740238d32 0x13b42c688d917b2 0x213c42f88611de2 0x159c0cf8a5880d3)) (q (w 0x1a3c2738c3f1432 0x192c03489f70bb6 0x1fe432e86c510ba 0x1fa45378a4b15ce) (w 0x21946dc80230fce 0x21b434c8cdb0cc6 0x1a65278be88047 0x132442681e910c2))) (q (q (w 0x30fc50d812109ce 0x197442e90331e92 0x2162062c65b10ce 0x1fdc01986c9156e) (w 0x33dc4ed8a4b10aa 0x31442f869910ae 0x8c4368cdb0a86 0xd5c577419b90c2)) (q (w 0x66e0cd884c8633 0x217c0cd84ed10c1 0x8c2a18cdb018a 0x40ac55f82be8047) (w 0x388c2068beb0c82 0x217433189f710a6 0x31632d88670cba 0x1f9c73d90530d65)))) (q (q (q (w 0x1a443ef8ae70e8a 0x31442a88570602 0x40cc4fb85050bb6 0x198c32e885d10da) (w 0x20aa062c65b10ce 0x30c20cdc5051fde 0x834426885906c2 0x2b9c3a287e70336)) (q (w 0x3a24430440d8fbe 0x2a4c0cd450590be 0x10343f385d30baa 0x2194180850515ce) (w 0x1b9478e419b90be 0x3432206cef10fbe 0x39bc1ab880713b2 0x13b46ef840d05f2))) (q (q (w 0x219c32e88530d32 0x218401988590cb6 0x21540198859156e 0x197442e88570336) (w 0x8c2ca80c510be 0x8e436869919b6 0x3162ea8a930ba5 0x66e334866f19b1)) (q (w 0x351a206ca3d1a19 0x1002282ce571ca6 0x15bc2eb484f865a 0x18ae315889690a7) (w 0x213e20b8d41109d 0x216e1de83bf0021 0x35ec004803519c9 0x163242fc6411fc6))))) (q (q (q (q (w 0x29dc6b848658f2e 0x72c04e8ed0912f 0x81462549d9839e 0x81477c8930949f) (w 0x32ec7834a93840e 0x29ec82188fe957f 0x72c0e681210132 0x19743aa89571382)) (q (w 0x2d425f5c93107a6 0x223a5c2c5d3170a 0x645554c27832a 0x2e265c48a348033) (w 0x5fa625cffd0ba9 0x50c7a44cd98366 0x150c2a689691d0e 0xf4c4984cdb91c6))) (q (q (w 0x377e7ed888e9b73 0x388e3f28a532001 0x82c4c385ab0b89 0x255c245809f104a) (w 0x40046f99043108e 0x1d3c38a8a3b175e 0xa1c12a83a311fe 0x74c47182c3058a)) (q (w 0x97a768c183076a 0x132c04b8d1902ae 0xa3416280bb13a2 0x25e47182c30516) (w 0x8520abcc7b04bd 0x9dc1398b131cea 0x30244b4809702ae 0xb144cb833b1be6)))) (q (q (q (w 0x197c4ab865b1352 0x2ebc0908ed11346 0xa1c1d1874f0e2a 0xed40c188e30586) (w 0x21ac0e989191362 0xc344fa4097911e 0x24c43d88d6707a2 0x23fc01982530496)) (q (w 0x1d545d78121012e 0x1d24146828b0e2a 0xb1414383a30e9e 0xed40e988e30586) (w 0x26c4435888f0306 0x357476240979232 0x1d5424e8a4b12f2 0x24c410a83d3098e))) (q (q (w 0x196c4d482e505ce 0x238c4d1865f12ae 0x223c0e982c9076a 0x26a20abc9b110d6) (w 0x255c5f58791200e 0xe8447f904305f2 0x27043a48aaf175e 0xf4c64d8755050e)) (q (w 0x60c1da88e30792 0x357419c424b8592 0x410c5d7870f0673 0x23fc4d4865d12ae) (w 0xb9471883dd07b6 0x55c12589310066 0x74c4718997012e 0x21ac44781831362))))))) (q (q (q (q (q (q (w 0xce46b340979232 0xb7416b83dd07b6 0x238c16483d31262 0x26c443583b503a6) (w 0x30401f884682af 0x199c334820d182e 0x1b2c4c3829700ba 0x26546ae8a79035a)) (q (w 0xfe43589b103a6 0xa24327872f0f8d 0xa5c02e80850183 0x3574125c1ad0d96) (w 0x2bc412803f0673 0x1c4c37787f90e0e 0x29441d189c10f3e 0x40041da81830e1e))) (q (q (w 0xcc47f82fb11c6 0x26c443580991c46 0x1bac3e3403f83a6 0x17423780870c9e) (w 0x6b4365824b052e 0xfc4ab865d1aba 0x29441d187f90e0e 0x26c41da81830e1e)) (q (w 0x223c0e980992002 0x15c05b403f90d6 0x197416a82890176 0xce2043c29312ae) (w 0x21c057882505a6 0x99c38d872b0e66 0xf4c1e88293062a 0xafc017803f1262)))) (q (q (q (w 0x1d541d1828702ae 0x27043838a510ff2 0x2648008e230e1e 0x22fc4478183012e) (w 0xed40e988e3132a 0xbe4d8891910d6 0xfe16482e51b71 0xa5c02e80850ef1)) (q (w 0x2a540d683a30b22 0x246202ec70714a2 0x3b46b140859b0a 0xe8c1d090210512) (w 0x38c14687b0810f 0x360416486cd0586 0x21c3a4875507a6 0x73404c809b013a))) (q (q (w 0x4842048dff0e2a 0x24644ca8943117e 0x25e4d886cb11c6 0xf441e982cf0005) (w 0x29443aa83a12042 0x25c0e5870f1382 0x26c436586c91232 0x24646c2800391fe)) (q (w 0x24c204bc1d3111e 0x238c16482e51936 0x158436185c282af 0x211c10389871602) (w 0x3f2c80883e5135e 0x21ac0198a8f11fe 0xe9c1d783b51262 0x29444ea879f0746))))) (q (q (q (q (w 0x265c38787111382 0x734447429791c6 0xbee04c829705ab 0x2094161863b1dad) (w 0x223c0e687910132 0x255c32e89a902ae 0xe8c3a7871511c6 0xce610680c4862b)) (q (w 0x25a21edc207005d 0x175425d8b4b1e9e 0x265c78b83390ba6 0xd8c121826e87bb) (w 0xf437a871b021a 0xc942818777177e 0x25a4731845509de 0x30fc2c8858f0356))) (q (q (w 0x25e441284fd10d6 0x67c4dd8ca909ee 0x265445f84c10992 0xf62ca8485132e) (w 0x175a121c09905a9 0xf44d1426f9e26 0x1934334864b0cca 0x9bc26389a90cb6)) (q (w 0x16543658c410486 0xcc47f899707ba 0x1e5c38a870907b6 0xe8c3a487f70e9e) (w 0x64447403d862a 0x150c04c89690cb6 0x13042eb826f1bfa 0x12146c98e971952)))) (q (q (q (w 0xe2c19889af159a 0x40444d48d67108e 0xb5c17282dd1aca 0xf941f18eb910d6) (w 0xf6c01e83a7076a 0x265c1e4803311fe 0x2e8c586401991c6 0x35746338f0f0ba2)) (q (w 0x268c26489d10b2a 0x19a432d88250d96 0xf44471899705a6 0x131c190403d9262) (w 0xf64cb803d1352 0x6c04d812315f9 0x7340e58cbb0596 0x8144478847104a))) (q (q (w 0x250c45f802f0402 0x90c01e42d5932a 0xd8437e89ae807b 0xc566d488ff2092) (w 0x197432f89a91346 0x99c16a803d12ae 0x1d543fb83d106ae 0xe8c3a787490e2a)) (q (w 0x24c464d83af0592 0xc5200cc8e30032 0x26a44d183d106ae 0x1d2432e865f0eaa) (w 0x326c1d782c90746 0x1e44412403d91c6 0xbc10182d5911e 0xb5616a8956862b)))))) (q (q (q (q (q (w 0x216c13982fb0589 0xf9c1f28997154e 0x2f5217dc8e302ae 0x21ac1e385ab0566) (w 0x2ec425387b105f6 0xc541f28b6305aa 0x28ec4d489a302ae 0x1d3c32e865f0e2a)) (q (w 0x644c388e30746 0x55e4ab803d1262 0x223c423878712f1 0xcc47f83e503fe) (w 0x39647180e51f6e 0x394172865d1351 0x55c1d383b510d6 0x238c4ab803d1262))) (q (q (w 0x25e201ec019130e 0x410c0e540e58b36 0x1c5c0abc88f0486 0x39416ac5c50f56) (w 0x196c4d1803311fe 0xb946b289a9096e 0xf400c898711c6 0x1fdc7e942fb8792)) (q (w 0xe8c3a787491476 0x238c25b904c862b 0xe9c1da886b05aa 0x23fc00c8987062a) (w 0x261c072803d0066 0x1d841cc42d58032 0x8e41198de706ee 0xcc4718243052e)))) (q (q (q (w 0xc5616a89a905f6 0xddc1548a230731 0xaa601982391bce 0x934154829702ad) (w 0xf418a82c50586 0xbec01988ff11c6 0x90a01ec2d51352 0xf1c3a78b230e2a)) (q (w 0xed41f28b630746 0x238c01e886b005e 0xa947e1403d85f6 0xf945b183c70466) (w 0x55e01988e3005e 0x238c154c233088d 0x134442342d58066 0x2a3c71c8357111e))) (q (q (w 0xcc47f88e3132e 0x223c5508846862b 0x359c13983e703fe 0xb0c1208315077a) (w 0xb5414b8243058a 0xcc47f88e302ae 0x26a20abc03d05f6 0x268c0ab82978cb6)) (q (w 0x3940cd403d807a 0xa7465b41579352 0x1714365845f05ab 0x99c5db859b191a) (w 0x55c331897907a2 0x1e5c51d87550fee 0xebc1d1874f0e92 0x261c01e89311936))))) (q (q (q (q (w 0x238a01ec8bf0032 0xf44d8403f807e 0x55e1b889ae807b 0xbee2b08cdb108d) (w 0xc564d4865b1345 0x33a190c38706a1 0x23fc69680cf8706 0x4840948137108e)) (q (w 0xf448c432591c6 0xa1c00c891886c7 0x23fc1458aae8033 0x2eac09b83250132) (w 0x111e4c388e31576 0x26c222ac32714f5 0x400c2ac44d1875e 0x13de04c8bc289df))) (q (q (w 0x17460618d0d1231 0x7fc1ec464b86c2 0x255c71288248c9b 0x128c47184a9096e) (w 0x94c12a80448953 0x1bbe701849e8dd7 0xc237ac685058a 0xa1c1b140318c6e)) (q (w 0x2640e383638586 0x1c4e44780c311c6 0x223c06180850399 0x1c4c4e689788e5f) (w 0x223c061872f1232 0x1cbe6c2803c8e27 0x238c16182870079 0x1d2c4d847338186)))) (q (q (q (w 0x65439980af104a 0x26a444780c311c6 0x27043cf89791232 0x34544d747338e26) (w 0x2ca42cd82fb0b8a 0x1ccc4d889790186 0x1c4e38989c10f3e 0x166c5fc81951231)) (q (w 0x1c4c4ab89b112f2 0x1cba389c88f0186 0x2464143888f0186 0x1c3c3fc80028e67) (w 0xb0c0578243104a 0x65401e83af050e 0x24c44bc89190b36 0x223c061833b0066))) (q (q (w 0x268c4d8865f12ae 0x1cba001c8e30e26 0x30c47182c3050e 0x1bc42e2472f911e) (w 0x2704143879f1de6 0x166c0ca8a09007a 0x2464397809912f2 0x26a44d8888f0186)) (q (w 0x238c38989a30cb6 0xd8c47140038006 0x343c48c43638186 0xb2417289311362) (w 0x1bc600188e30186 0x30c0e689c10eaa 0xebc48c4713911e 0x6ac08581788e5f)))))))) (q (q (q (q (q (q (q (w 0x30c43582150b56 0x238c17382e50b72 0x1ab435142158006 0x1b1c19e80ed0a0e) (w 0x246404383a10d96 0x24c44a188bf0e5e 0x1d2404d809d05ca 0x27040e587570ff2)) (q (w 0xb9c41286f10eaa 0x30c389800311c6 0xe82043c9b1111e 0x1cac36980ed09a2) (w 0x250c45f803d0512 0x30c4e081cb0e92 0x46c0bd4289911e 0x2e4c4d88029042a))) (q (q (w 0x1d8c18485f10676 0x3b400286d90e6e 0xa1c1d582c70742 0x22fc48c803d0512) (w 0x359c18986631286 0x27404c82db05c2 0x2094389809f0136 0x1c1c3a4854305ce)) (q (w 0x27040e581210eae 0x24c404383d50eaa 0xc16488e305ca 0x14ea002c88f0186) (w 0x13bc4d7845d18c2 0x14423824f0ac2 0x265c4ca8943117e 0x2094389809b013a)))) (q (q (q (w 0x72c090854305ce 0x21c1ea87551382 0xb2447182e51262 0x1644780c30006) (w 0x158447f837b135d 0x171210ac88f024e 0x155c14d86d90b4e 0x26bc4a4812f0aba)) (q (w 0x211c067838d11fe 0x72c00289b1042a 0x1d543ad89c11476 0x250c45f808707aa) (w 0x24c416480c3132a 0xb6c1708d6705ca 0x2094389809b013a 0x223c00188e305ce))) (q (q (w 0x30c5948978800b 0x1eac3ae86f0810f 0x1600289b1010e 0x2eac55d84472089) (w 0x223c2dc80c3132e 0x196c4d1865d12ae 0x29b2043c0051352 0x20944b482d9064a)) (q (w 0x12a425b8403082e 0x223c06188e3010e 0x268c32e89570006 0x21e00289a90cb6) (w 0x200416c83251f41 0x286c191882512d2 0x12bc25984b70b76 0x26544a184a30cce))))) (q (q (q (q (w 0x150c001888f0186 0x255c04382fb1362 0x196c4d188e30cba 0x3342001c0051352) (w 0x26c444780c301ca 0xe1c5b840038006 0x4dc14588ff1c42 0x3d244b48de3064a)) (q (w 0xbec4d780030242 0x255c4d180870a86 0x144d4865d0cb6 0xe44785b911c6) (w 0xe0018085111d 0x1e7c29587eb0b8d 0x1638889c114d2 0x313c2a18fb10b9d))) (q (q (w 0x19dc4d7864706c2 0x1f5415c88ff0cf6 0x32e43098fe10c16 0xb9449880c3132e) (w 0x238c4b48003130e 0x14fc0908dde810b 0x2b944d740878186 0x2d2c2b78847099a)) (q (w 0x270404385430ae2 0x24644ab8d0f0eaa 0x18fc3198b611362 0xc4c380c3132e) (w 0xb9449882c9010a 0x238c4b482e7104a 0x23fc7ff8846810b 0xd5c471836106e2)))) (q (q (q (w 0x26bc2b78f4c810f 0xc4c38357010e 0x33e04f8ff0810f 0x25e448c80e5911e) (w 0x105c4ab80871362 0xb9c4988825010a 0x25a406188e305ca 0x85613e8b2a810b)) (q (w 0x2d2c127c4bb0fa5 0x8547b88e211d0e 0x19744ab8417168e 0xc4c388e3132e) (w 0x85604289a912d2 0x364c6dd8ca91d2d 0x359c1de83e30662 0x85416b820705ba))) (q (q (w 0x261c4718997149e 0x1f2a13ec9690006 0x174c26f824716aa 0x1f42123cb4b1bfa) (w 0xb8c1238acd082e 0x238c0018987132e 0x91e04289a912d2 0x255c6e28a191db9)) (q (w 0x2db412382150cba 0x238c4cb827d005e 0x26a44b48003130e 0x30945a54085810a) (w 0xc4c38085132e 0x21c072421592d2 0x24641ed89791262 0x2cc44ab89b10186)))))) (q (q (q (q (q (w 0x8542e784d9104a 0x261c4cb896919ae 0x192c49840878006 0x359c4008b630eba) (w 0x23fc3248653158e 0x8b412a8b7d0c8e 0x641b182bf19aa 0xbc0c583b50bae)) (q (w 0x144443585371232 0x337c20089af1952 0x21cc1778d0112f2 0x261c0618997010e) (w 0x2144b488e30006 0x3a1c4ab40879362 0x333c04389a90cba 0x216471808512d2))) (q (q (w 0x255c20b819f0fa5 0x2145a585670cba 0x265c4b480871352 0x2aaa042c003130e) (w 0x28bc0ca812106aa 0x100c04c888f05a6 0x115c3e9849d104a 0x19744ab819f13a2)) (q (w 0x246447180c3075e 0xff44d8808512f2 0x21e4cb8003130e 0x100c44781951555) (w 0x30c4cb819f0fa6 0xc4c3897907fa 0x856501888e81cb 0x24c401980e51599)))) (q (q (q (w 0x150c0428919010e 0x32ac0178b68810f 0xfdc0018987132e 0x261c1fe8997033e) (w 0x21e56680870006 0x1d540ca89c11941 0x343c4128847111e 0xbc54982050402)) (q (w 0x246400189870186 0x3b7441240e59362 0x1d5c32e895700ba 0x1af40c583570ba2) (w 0x1004654851d10d6 0x174c2eb85951a22 0x246406183af01ca 0xc4c3899716a2))) (q (q (w 0x8b466440e59362 0xa2c77482bf045b 0x296c1c58d6705ae 0x174c2eb8cff119a) (w 0x39449883db1d66 0x261c4cb8b5112f2 0x21c04288e30006 0x299c44740e59352)) (q (w 0x62c7ae8121048f 0xafc4358d9d0482 0x359c1cc828b06ee 0xcc47f80c3018e) (w 0x2d8c1ab85d70ba6 0x9f6001898711c6 0x9cc6be86410c61 0x184424c84de8513))))) (q (q (q (q (w 0x9f415e82e308a6 0x373c4d480871232 0xf6c2eb88e30512 0x9f60728003130e) (w 0x211c120812d048d 0x3ba400c9011058e 0x238c061827d184e 0x23fc4d88919010a)) (q (w 0xc4c383db0066 0x2cd4163424786ae 0x211c27b812d06ce 0x17459c870f0e7e) (w 0x376c00c84851c42 0xcd44358d9d0316 0xb741d38d67077a 0xf8c1078d6505ae))) (q (q (w 0x175c2ca824707ce 0x21447180c30ba6 0x26c407289af1232 0xc4c383db0792) (w 0xf72123c03311fe 0x145c242805d0e1e 0x2db40c5840116d6 0x359c1de886b1aba)) (q (w 0x359416b82dd074e 0x238c1f383e3041e 0x265c5d183c90186 0xf7213ec003130e) (w 0x174200870f0a2e 0x21ac6ae8b6d076a 0x261c4d880c3132e 0x3afa144c4850006)))) (q (q (q (w 0x126c387888f089e 0x32a4137843b0486 0xa2474b85951376 0xc4c380c3132e) (w 0xcc46b282e3159a 0x35f46b38b63065e 0x26c447180c30032 0xf6c13e8ae30792)) (q (w 0x39404285231232 0x21c4cb82471746 0xcc00189871352 0x21e4bc8919184e) (w 0x1d544e08243058d 0x238c061825518ce 0x1d544e082148487 0x90c47f864b042b))) (q (q (w 0xebc4bc8c270032 0x30c4d880871262 0x24640428003130e 0xf42043c0e5135e) (w 0x183c423835f042a 0x265c47f83c312f2 0x21400189870186 0x24c41d38919010e)) (q (w 0x183c7928b5281cb 0x3e8c76783c30782 0x238c4cb80e504aa 0x3960018987010e) (w 0x188c5008e750061 0xef46b383e71afa 0x2142918fb9040e 0x3941728003130e))))))) (q (q (q (q (q (q (w 0xf1c018c08711c6 0x90e0178b62842b 0xafc33f822d0d05 0x85414586531646) (w 0x39417280310486 0x191a018c08711c6 0x181426684c70c42 0x2f0a072c67f0d06)) (q (w 0x41241e887551382 0x26447f80e50ca2 0x30c15f82c304aa 0x24644d883b5010a) (w 0xbc1f2893110d6 0xc40018987010e 0x62c4bc421591c6 0x30c4d882150032))) (q (q (w 0x21ac48c8003130e 0x62c125803c842b 0x1fe44d889791aba 0x2ae41e987570e0e) (w 0xb941738931104a 0x238c43582150592 0x246404386630186 0x1ac23180c0807b)) (q (w 0x292c5e885910532 0x3d3a060cd0f0eaa 0xc4c389970c1e 0x343c3aa89c105ce) (w 0xb2447182e51262 0x24640428c270186 0x25e404389b1007a 0x8b65218ca8842b)))) (q (q (q (w 0x39415f424385de 0x604145865306c6 0x146c26c81bd1d2e 0x334c2ea85d307fa) (w 0x21c47189970486 0xf40188003130e 0x3b846874031842a 0x246406189b112f2)) (q (w 0x223c09482071262 0x183c42380850062 0x261c0438997007a 0x413c15f40858006) (w 0x211c0618019138a 0x26c41d7888f0c1e 0x238c04380850592 0x81c4988919132e))) (q (q (w 0xc4c3803d0062 0x6648c888f1b0a 0xf8a018c20d1fbd 0x353201ec38b11ba) (w 0x18f424d83db1bfa 0x1a0c0598ef30ca2 0x265c17286f51cea 0x255c263833b11c6)) (q (w 0x26a400189870cbe 0x21600c89a30cb6 0x271a043c6ef058d 0x1d544e080870132) (w 0x1a0c33e803f12f2 0x131c19d80c311c6 0xc4c3865f12ae 0x644d1865b1352))))) (q (q (q (q (w 0x85633b8ef2810f 0x32d46ae860f108d 0x2f444cb8099111e 0xcec10a86850592) (w 0x197c4ab84c711c6 0x196c4d48003130e 0x21c32480191346 0x24c44d883af0e66)) (q (w 0x2160618919010a 0xb1c24f80371725 0xcec4718733010a 0x261c32f8957098e) (w 0x268c32d89a90006 0x197c4ab40378032 0x21e00c8314810b 0x268c32f889512ad))) (q (q (w 0x92e2b782478032 0xc4c3899716a2 0x211c100802e84fb 0xcc49880c3174e) (w 0x21c2a1803711fe 0x26bc00189870baa 0x4a4447428984fa 0x275435a85f90a56)) (q (w 0x211c1b885d10eb2 0x15b44b482471746 0xa24537865f12ae 0x265c043827d135e) (w 0x644d18003130e 0xdc47f80331262 0x223a123c5431362 0x25a404c83711d7a)))) (q (q (q (w 0x2e8c5a5826f108e 0x265c32f83ff12ae 0x24c400c89a30186 0x172401b88ff0066) (w 0xbbc1648003130e 0x3c2a13ec9af048e 0x17244cb827d0496 0xa5c0018987048e)) (q (w 0x212123c0191346 0x261c1238087098e 0x21600c89a30006 0x23fc019872f1261) (w 0x55a043c9b1006e 0x183c2d888470ece 0x26c449885d1132e 0xcc043803f10e6))) (q (q (w 0x2cc4061803711fe 0x644d1865f12ae 0xbc0018987010a 0x268c32f8957146a) (w 0xc4c380850032 0xb9c04b8824805f 0x1fe436586490d06 0x1654043802f0eae)) (q (w 0x255c2638b31146a 0xc4c388e30cbe 0xcc49880191346 0x2144d8803711fe) (w 0xe00c89a3052e 0x85a00cc0732049 0x40240dc8ac51efa 0x24ac1bc8ecf0662)))))) (q (q (q (q (q (w 0xcc7378a7b04aa 0x24ba017c06d014e 0x35cc16d80378cba 0x1fe463e8859005e) (w 0x7443878a51152a 0xc49a8925032a 0x228c43d80b11242 0x39bc6be8121120a)) (q (w 0x6412a82bf0132 0xbe0198a7b155e 0x33dc15582ad1e85 0xdec54a80111eb6) (w 0x2d140e889330e1e 0xc49a8925032a 0xd5c019892b157a 0x31240ca8422807f))) (q (q (w 0xfc41b4085924a 0x4f407b887b1246 0x26400c802f028e 0x95455782bf1afa) (w 0x4847378033120a 0x32ac473402f94f6 0x12642a18c470002 0x249424280af199a)) (q (w 0x3f8c0018085126a 0x26442f8abd0c82 0x17c4494891f1256 0x3e5c4918121120a) (w 0x4f441b887b04aa 0x29ec017828d1146 0x100c4ff40018066 0xcc7f18935124a)))) (q (q (q (w 0xdec49985550006 0x416282791d06 0x228c491813d106e 0xbc145828d1f2e) (w 0x29ec01982551256 0x73a000ce6f06ae 0xb9c248881303ba 0x1c5c537892f0a56)) (q (w 0x1ad43f887e70cba 0x39f449089330aaa 0x20dc49180ad0c2a 0x35fc308861310f6) (w 0xd401681411b2a 0x400380091b4e 0x29ec737812106ae 0x2be2000c2550066))) (q (q (w 0x339445180ad10be 0x35f2017c03304aa 0x37941cd8c130c82 0x412a8033061a) (w 0x4024017408782a2 0x54412a808719ca 0x4a4042402f8d56 0x35cc6bf809910f6)) (q (w 0x9541868de5070a 0x24cc4918001120a 0x2a22042c033005e 0x374c497839d015a) (w 0x21418882350472 0x412a802f1266 0x4a401f402f8066 0x35fc15f809910f6))))) (q (q (q (q (w 0x35cc08180f90516 0x3fcc6568de50622 0xbc2a185551266 0x248c000890504aa) (w 0x13b4816402f8066 0x197443d8925007f 0xe1c49786310bb6 0x24ac1868de516be)) (q (w 0x417c890504aa 0x21601988cf0006 0x6e438b81d31fb5 0x3bac34888590fbe) (w 0x24cc49a85db0d32 0x26400c806d1026 0xb9c6e989211af6 0xe745b8887b155e))) (q (q (w 0xca41958121051a 0x3394112823906f2 0x95480280850622 0x248c00082f9120a) (w 0xbc41b86710006 0x3f0200cc033119e 0x36a415f83270706 0x24ac01788370032)) (q (w 0xcc467800104aa 0xc3c35b8d588033 0x8e416d8de50622 0x1dc33b8646805f) (w 0xd1c1868231073a 0x24ac515841d005e 0x401400082550066 0x1a64746402f955e)))) (q (q (q (w 0x7744998935039e 0x29c41b8dd31026 0x4846958145073a 0xc9c6728e1910f6) (w 0x9544958347061a 0xcc001800105f2 0x2ed454440858132 0xc44497830f020e)) (q (w 0x21411c82db1bca 0x954557802f0bb6 0xbe80280330002 0x3dc41868fab19c9) (w 0x24ac802802f051a 0xbe00082550066 0xa2c1a386411825 0xbc6d482bf064e))) (q (q (w 0x95449580010032 0x2ecc000c033119e 0x6943a840198cc6 0x1974422402f834e) (w 0x2d94043c839010b 0x20d204bc841033e 0xec1728837075e 0x1fe436286490d06)) (q (w 0x1dec30a86af0fd2 0x25c4208b4b0a86 0x21d442140c38ace 0x211432e865b1072) (w 0x21045a580970186 0x196c42140978ace 0x21045a5845714b2 0xffc2b640c39072))))))))) (q (q (q (q (q (q (q (q (w 0x3e4061884481f3 0x20e40cf845714b2 0x159c4208b4b0ade 0x3e674c88368187) (w 0x1fc43ae88351a1e 0xc42586990d5e 0x21242a18cd703a6 0xb243bd86150ade)) (q (w 0x2d945a586510d06 0x1d420abc8410ace 0x1abc3f487f9012e 0x165442580030d32) (w 0x150c3bd861502ae 0x15bc42488411696 0x315a04bc0c3010a 0xebc2d28aad0316))) (q (q (w 0x20dc586859c8187 0x20f4374882b040e 0x2cc451a859503a6 0x11944198849012e) (w 0x20d442580031086 0x55c34c800282af 0x2cb20abc8491096 0x22ac1e986890c5e)) (q (w 0x20041ab803b0eba 0xc34c875115da 0x212404b8a3503a6 0x55c0198837075e) (w 0x11942ca88351096 0x2cc423241579086 0x55e421809702ae 0x20b20c5c4651085)))) (q (q (q (w 0x6960e987171fb6 0x292c3fc8c7d1069 0x2e3c3aa87570e92 0x97c5608e80834f) (w 0x69c41b80331f6a 0x27e428e86bd06ae 0x18ac51a81d31662 0x20c20d3c097098e)) (q (w 0x346c24e80c9060e 0xc0d384011fb2 0x340c654883d1056 0x62c5988a35098e) (w 0x212c04b884102ae 0x55e2638a1a8193 0x173c29b85111965 0xb2452480f8834f))) (q (q (w 0x3e211ac68501f3 0x1ba441a40f983a6 0xd5c6d482479066 0x1ff401d89d50d62) (w 0x3e434186490d8a 0x212434c82350c2a 0x20ac41e80031a02 0x74c0d384131952)) (q (w 0x21042e785d70b2a 0x69e04b80c91096 0x8d64258033048d 0x38041ab8da91619) (w 0x74c34c8235106e 0x212400180f90b4a 0x3e6418884b0192 0x2e0c11ac2f91cdd))))) (q (q (q (q (w 0x6540678357161a 0x20b404f803b106a 0x3e44158e65106e 0x55c41c81d30b96) (w 0x136440280970192 0x2eba07cc84b034e 0x1c5c0008e6b03de 0x1f3437488011066)) (q (w 0xed441a41ef8242 0x14ec0f78834848f 0x335c2d885111056 0x25c064884901f2) (w 0x1364402884116ca 0x3e64258003034e 0x16940d282471ed5 0x20b40678834834b))) (q (q (w 0x6944158e65106e 0x201406481571072 0x74c42581a709b2 0x2e2c09080970ba6) (w 0x340472c83570d2e 0x210407c8f4d1836 0x32641e80970192 0x210c01d8e871071)) (q (w 0x40b2067c65b0cba 0x20cc2ed883d0602 0x2f7c679841d09ce 0x197406788430076) (w 0x32442280970cb6 0x32641a8003105a 0x33e1d78ca51a19 0x368207cc65b1089)))) (q (q (q (w 0x3a441cf41a589f2 0x1d1437281a79a7e 0xb9c75541ef8602 0x16f4292858e848f) (w 0x9f62cd857e8497 0xa262cb85991509 0x12fc1968091172d 0xae67c0883e852f)) (q (w 0xaf6407809f11dd 0xbee41f812d1c75 0xc1e2d88b651e1d 0x14ea184c1270191) (w 0x160c49c430f9bb2 0x2e2a188c8f11b4a 0x131c5c4431589ce 0xc96263849c8647))) (q (q (w 0x40da194cc350395 0xc24749432b85ea 0x26246af88268613 0x7540ed81d71092) (w 0xcb6436899b03a6 0x19744908f691f29 0x24ca198cef51c2e 0x45cc88eb0dd2)) (q (w 0x1ce408488cf05ce 0x3da449284d9126a 0x216477a8e1711ce 0xcf4198892e867b) (w 0x40c449043318006 0x37b402f8b6e867b 0x29bc27286e086c7 0x4dc3d5879f0e2e)))))) (q (q (q (q (q (w 0x321453b80fe8707 0xae441b439b83a6 0xf0e6f78e2a8573 0x24b21edc2e319f5) (w 0x21e21eec82103c6 0xffe43d8893142e 0x24ba198c3311209 0x77c40244139a9e)) (q (w 0x78c416441d9012 0x29520fac41d03ea 0x4084441d89da 0x6541d783a08847) (w 0xc041ac80668877 0x122c5cd444784ce 0x153c24481cf0922 0xb6c72244538252))) (q (q (w 0x12ac5228fda8953 0x13466ea88908967 0xf4a272cf3d1025 0x15dc18744ef8526) (w 0xe1c5408ea7028a 0x13de1728cae861f 0x2bda28bcf8f1315 0x13d45b3451b86c2)) (q (w 0x3f243f945258a76 0xb2462687aa8aff 0x39ea2ceca830b86 0x217a2ddc7550e7a) (w 0x15344bd45c984aa 0x45c0e045cb92de 0x17e61ab8e468ba3 0xc22302ca7503a1)))) (q (q (q (w 0x19744844611841a 0x23f432e88ee8c43 0x11362268b7a8c47 0x1b1a315c3f71f51) (w 0x18c634c87511422 0x341231ec8a511e9 0xf64465464b9f4a 0x1a265a688f48cef)) (q (w 0x20cc47a8b6f101d 0x21dc0ea81db03ae 0x2152351c85511f2 0x136431146898d12) (w 0x175c0eb880f0992 0x21dc42a81d30d12 0x203c10788ca8d6f 0x1a2442a887703ae))) (q (q (w 0x5cc6fc81b08da7 0x1b4c1c4816902de 0x203c35b8ba308fe 0x21dc0ea81d71066) (w 0x74c47c86a30d12 0x2fbc475417390aa 0x17620b9c85502e6 0x23aa0eacba319b2)) (q (w 0x23aa23fca4d1856 0x46c6fc8689949a 0x2440ea847e8d47 0x74c47c80d901be) (w 0xf9c47541d582e6 0x34e06981d3149a 0x34c5d18f611b49 0x5cc0e988f908f6))))) (q (q (q (q (w 0x1a241de8df881a7 0x23e40bf89bb01aa 0x3b64351817303a6 0x23e40ea80d301ae) (w 0x31da069c17303a6 0x293447583df1aae 0x5cc76c80d3019a 0x226a066c8f903a6)) (q (w 0x35603980fd005a 0x7560e9804302fd 0x293223fc0a71195 0x37e4351c8eb1db2) (w 0x33447c808901c2 0x74c0b981d50236 0x226c05588ca819b 0x34c0ea8111019a))) (q (q (w 0x6c40e140cd82e6 0xe241c78df918ee 0x5a40b981d311f2 0xcbc29340d382de) (w 0x3840e181b184f2 0x28a46d285b315d6 0xff40b981d311f2 0x23ac066816f149a)) (q (w 0x1ade5d18a4c83ab 0x75647588f903aa 0x23ac0ea80910d6d 0x34a0eac17311f2) (w 0x5cc0ea8d05011e 0x341435140d3819a 0x3340b988f9011e 0x70c19783c083ab)))) (q (q (q (w 0x23e451485b115d6 0xf022d8c17303a6 0x16c452642ab8556 0x3340af81d50792) (w 0x35c06a81b88783 0xe241c78df918ee 0x3560af817303a6 0x351457581b101c1)) (q (w 0x293407e8a291b4a 0x5cc0e988f91136 0x35447583c102be 0xb423f80cd03aa) (w 0x3646d28a4c81fb 0x35447583c101fa 0x75406681d311f2 0xe5c13c80e081ab))) (q (q (w 0xf245268a291b4a 0x1eb40ea80cd11f2 0x74c06a8177023a 0x3de2070c17301a6) (w 0x23ac1c78df918ee 0x34c06a87ad01c2 0x3360b981d3019a 0x5ca069cc770d11)) (q (w 0x5ca06ac8f91db2 0x354066804d01a6 0x59461583de81a7 0x74c06a8a4d11d6) (w 0x5e2070c0cd01a6 0x293447580430c96 0x74c0b980e101aa 0x5ac6fc83de81c3))))))) (q (q (q (q (q (q (w 0x3840b981d30236 0x3540698a4d11d6 0x19dc63b40cd819a 0x5cc0e980d387c6) (w 0x79476588f481ab 0xefc0e1809310ee 0x74c47c80d51a0a 0x31ac066880f02e6)) (q (w 0x3346354093819a 0x34141bb88ca81ab 0x137c222817f01c3 0x33406a817303a6) (w 0x24c23b88f91376 0x5fc5538d0481fb 0x3f430784dd088a 0x354066817303a6))) (q (q (w 0x24c23b88f91376 0x352431e880e81fb 0x3340b988f901fa 0x16cc01840fd8126) (w 0x24c06a80fd0c7a 0x334407817311f2 0x6d407083e28063 0x23d463581d30ba6)) (q (w 0x334407887703ca 0x34a049c1730062 0x74c635809302de 0xc60b98031019a) (w 0x135440781dd10ed 0x23e42e985d71952 0xc4419817303a6 0x33f447a40938086)))) (q (q (q (w 0xc601888330126 0x10c049c2051dbd 0xc45ee40cd91f2 0x81c6fd8e6481a7) (w 0x16cc2608dfc81ab 0x35610380d51952 0x2645258ec51379 0x23a40698ff10eaa)) (q (w 0x32a448188f310ee 0x23ac01888f90b2a 0x3d2424040e1961a 0x36ac0e540fd8242) (w 0x1d544e080fd81fa 0xb4c32d8f3711f6 0x2cc447588fd10ee 0x33440780311cca))) (q (q (w 0x81c2eb416b8086 0x5ac65480e10982 0x174a070c8f90086 0x196c47e416b9a96) (w 0x2cc418b417391f6 0xb243248bd08363 0x38452084c311d2 0x1654654865f11de)) (q (w 0x80447589030362 0x10c01888f9040e 0x174a0d8c17311f6 0x23e40b981b1045a) (w 0x9c07041b18086 0x23e42eb8cab0402 0x240a0dac1b10086 0xc47a683571a1a))))) (q (q (q (q (w 0x754069890283ab 0x282447940d391d6 0x23a406987551382 0x10c0188f7d1cca) (w 0x21dc06682bd0362 0x23bc32e88fd0c1e 0x34c47441d591f2 0x183c0d880431cca)) (q (w 0x34e47c865d11fa 0x34044798dcb183d 0x3f6c4e0875501a6 0x20cc0ea86dd0902) (w 0x10c01888f90c1e 0x33415e880f0362 0x21dc477865d11fa 0x34c26381b481a7))) (q (q (w 0x5ac10080fc836b 0x10c43b803111f2 0x3f64e080d30362 0x23a20d8c6690d8d) (w 0x23ac16983d3173e 0x3340b5880f040e 0x6d447e80fd0eaa 0xc447c804301a6)) (q (w 0x1d5a069c003019b 0x202c0b540fd98de 0x5aa0dac2071d76 0x38410080c50e76) (w 0xb6c67140e191f2 0x1ac20eac2331446 0x3d72116c361179e 0xaf628f8179177a)))) (q (q (q (w 0xf061a08ec1067d 0x28321f1cc3d1305 0xe3c007447f9702 0x76c3e444d58712) (w 0x3ae401d44dd916a 0x22d40f280128b63 0x18f678a803a8b67 0x35b2325c1431169)) (q (w 0x7b4442466987b2 0x13b454c88d88cef 0x21840ed896e8d13 0x1ade1ab8d0c8d47) (w 0x27ca369c2e70df9 0xe346b846ef8d32 0x1c4e7388e888de3 0x1f720d3c301034d))) (q (q (w 0x1240ba46e38dc6 0x23641808bf48093 0x1412395c5430086 0xb6c7a68c1b0666) (w 0x170c17d472f85c2 0x4e217dc7891476 0x3b944c4473389da 0x1cee1b083d08e6f)) (q (w 0x1d8e63c8b4f1a05 0x1d9e55b8b431269 0x1d743bbc7f7019d 0x1dee51289508ef3) (w 0x267a3c3c1371111 0x1dec4c947b1875e 0x17b42f5865b0cbe 0x8f411b8ea90ef7)))))) (q (q (q (q (q (w 0x17ac2f490270476 0x1ec40ca90228f93 0x1ec64b989130006 0x8f41ab8ad51c6d) (w 0x35cc3d8823b046e 0x23e411d823d046e 0x18344c747b18f92 0x9042f585e90ef6)) (q (w 0x1cf469f477b8f62 0x1dee3bd88888f63 0x25ca3e4ca3d07a9 0xb9c40f81fb18ba) (w 0x19f470a84a30592 0x26046b985ed0bd6 0x8ec11b88c90ef6 0x17b601d8913047a))) (q (q (w 0x1dee276878718b1 0x1e1e1b0854d0521 0x12e43e5c1491bfd 0x1f460a484508973) (w 0x3aa42f6865b1325 0x1f5611e823b046e 0x25446a0877b1159 0x23e4180865d12e6)) (q (w 0x904201803b1456 0x17ac2f4860d0c16 0x8dc48985ed1326 0x1f542f8823d0476) (w 0x1f5683385ed8006 0x22b412084030ef5 0x2544651860d0c16 0x196c32e8973131e)))) (q (q (q (w 0x17a401d87d51326 0x8dc11e823b0bd6 0xcc47c80030602 0x22d211bc9130bda) (w 0x389c01d423b8cd6 0x13ee08084fa847b 0x17a62948a710d69 0x1e721f9c3f30b89)) (q (w 0x4042988c0708b2 0x301c3ce867909f6 0x13ec29a81010a62 0x4043a384a08bd7) (w 0xd5c1648ac28bdb 0x7d4305cf3f057e 0x2fb411188a3016a 0x40409080990cf2))) (q (q (w 0x5142988c070066 0x17b625085eb0bda 0x322306c1952029 0x19e650681f51d46) (w 0x34ba306c60d1399 0x301c2f6803b08b2 0x2d23bdc1010a62 0x2fb411188a30c16)) (q (w 0x19e43bd809900ee 0x17ac01981010242 0x17b40a28531180e 0x14c46038b0a80ef) (w 0x1dc08087470202 0x182e2eb905c8bd7 0x1dc05483492039 0x17b42f5807d0bd6))))) (q (q (q (q (w 0x3cfc22c85ec80ef 0x4042988c0700ee 0x1ec0dd407789f6 0x1834487407180e2) (w 0x239472a407b92de 0x2a60fe8fec80fb 0x13ea1a4c0792031 0x26ca03bc0770a6a)) (q (w 0x2adc48245eb94ba 0x196c4ba45ed8ece 0x113c1f9467992ee 0xd458384a10946) (w 0x1d9e2cd83f3805a 0x33423bdc2e51c25 0x40fa3eac07b1522 0x224c416887906be))) (q (q (w 0x2b6c3ea887b10ee 0x6843bd821719ea 0x1c69884e70242 0x404227814b005a) (w 0x220c6df83f28343 0x68401d43f3910a 0x27e425084a315be 0x40403b814b005a)) (q (w 0x32cc288851507fa 0x13ec29885350006 0x1dee0ff81ba8343 0x295c44f859b17c1) (w 0x1f5601d8e79116a 0x22c43f5ce790075 0x1fac3ce47d58faa 0x1b43bd47d58faa)))) (q (q (q (w 0x1b622c84a100e6 0x1b42d9c5b30f39 0x50c3ea8a0d12ca 0x145408081210342) (w 0x14c429a8cb30a22 0x347c44f406d89f6 0x22d44588a570b36 0x139c09081430f3a)) (q (w 0x25da0d0c4fb0202 0x4846e4865b0c1a 0x269c3b389828ef7 0x3464265877b12ea) (w 0xb4250844f00da 0x6840a583f30a6a 0x139c27d810100ee 0x34e4321901c87e7))) (q (q (w 0xb42508bed07e6 0x40403b81a10296 0x3f320d0c4fb0a6a 0x6541808cf7074e) (w 0x295c2cd889f00de 0x1e7445a88b109ba 0x74c28a84e70286 0x32cc28881a10062)) (q (w 0x13ec00185310a6a 0x325a0d0c10100ee 0x78441a43f38c8a 0x78441e44dd90f2) (w 0xfcc25045159106 0x4040d0814b005a 0x13ec29a8bed00ee 0x13ec29a806d1822)))))))) (q (q (q (q (q (w 0x25f4306891c80db 0x23cc30688e880ef 0x74c0388ef48343 0x74c1ca889e80e3) (w 0x126c458844f1bfa 0x13ec29a84e70fa6 0x1b4016879d0132 0x1a321f9c2370202)) (q (w 0xfcc26384bb092e 0xb47ee8223045e 0x1b427d85310202 0x128432282c680db) (w 0x14d45f6806d0076 0x14440cf406d89f6 0x8dc10683390bae 0x14d43f5806c8203))) (q (q (w 0xd5c1a7406d89f6 0x14cc2b589fc8447 0x38c401d43f3846e 0x7fc03983e7182a) (w 0x37740074497846e 0x7fc0dc83bd077e 0x125c11b89df011a 0x52c0a7816102d2)) (q (w 0xf9a046c033000e 0x52c0b281ff04f6 0x32f20a7c033000e 0x53c5ce8161846e) (w 0xcc003814b02ca 0x5fc04584d4829f 0x1c0a581ff029e 0x22e11b808d0066)))) (q (q (q (w 0x53e0ff8ff907bd 0xf7c0a78b33001d 0x22c08d815f03fe 0x8dc01980070296) (w 0x52c0ff8ddc8117 0x22c0b08033000e 0x9d413d8fbc8117 0x5840d784d502fe)) (q (w 0x1e403981ff077e 0x13545ce414f846e 0xec11b82c305ae 0x22c0398079029e) (w 0xcc003814b011a 0x1e611b8a4e80e7 0x22e11b83771add 0x17aa046c143045d))) (q (q (w 0x52e35886b50d32 0x10020a7c20716d1 0x8dc4ef415f846e 0x59611b8b3a82c3) (w 0x67a0b4c2370929 0x8dc503417f846e 0x6be11b8b4a833f 0x27f2117c23716c9)) (q (w 0x8dc5fe4275846e 0x100611b8b5084f7 0x4224ac2371745 0x8dc0074011846e) (w 0x2e11b800a801f 0x33ba24bc2371a01 0x8dc66b44fb846e 0x14ce11b89ba8a63))))) (q (q (q (q (w 0x319229ac23719f1 0x8dc655468d846e 0x1dee11b880a8ecf 0x27ea3eac23718f5) (w 0x8dc1a34805846e 0x202e11b8d68868f 0x36ca40fc2371b49 0x8dc3f04825846e)) (q (w 0x1e9611b87a48fc3 0x1502415c2371add 0x8dc5aa4541846e 0x210611b8f0c9063) (w 0x3c3a423c23716dd 0x8dc76c486b846e 0x21d611b8e8290e7 0x1dfa267c237099d))) (q (q (w 0x8dc381477f846e 0x15b611b856c8e07 0x3942444c2371431 0x8dc654489b846e) (w 0x22b611b8d52914b 0x1e3245fc237202d 0x8dc717478d846e 0x233e11b8a8c9197)) (q (w 0x3182471c2371f95 0x8dc30748e5846e 0x23e611b8dfc8c1f 0x3dc239cc2370e71) (w 0x8dc26248ff846e 0x244e11b8962898b 0x33c248cc2371cad 0x8dc6854923846e)))) (q (q (q (w 0x3ae11b80ea9257 0xad2498c2371451 0x8dc13742b5846e 0xa3e11b828e84df) (w 0x3bda282c2370a09 0x8dc42d4939846e 0x31611b80c490b7 0x2e1219cc2370671)) (q (w 0x8dc2bc4943846e 0x254611b8f7c8af3 0x90a1b1c23706c5 0x8dc1884243846e) (w 0x255e11b8f0a8623 0xc1a4b1c23716b5 0x8dc0494307846e 0x35611b80d48127))) (q (w 0x6d20b5c23702d5 0x8dc40141b5846e 0x135611b84d49007 0x56211bc2370e5d) (w 0x1cbe2338155191e 0x20b40018b451125 0x12d3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15503646784),(1,114),(2,710640149700285549333606301718),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(12,105565398114368),(17,9150287690829002579996),(19,1121523315909451977),(21,569517707961641409315949715604),(23,114852565094406978030247963),(24,12214255649),(25,1581239),(27,131954280882240),(29,174),(30,1121523863517569184),(31,284755831075917299109211815967),(32,12987485177736650776608),(33,14564114486),(34,1035928528602734689),(36,55616823422429918951276679),(37,65289410570967669760229511),(40,104580053358461655569883162),(42,52896887902249042893193350),(44,2535548817783202240660741470543901),(45,75264229494205337832972438),(46,69287875487300939246086660282072121361),(47,123709890822174),(51,777456570030584208179836887080),(52,47151501575752748586229782),(54,14161666199),(55,8117414157133615890578),(56,67707963380147953391984673),(57,869281049879920779),(58,96768768655499),(59,4575161866133491146774),(60,123709487816849),(61,67703388042617239539802134),(62,9150666051479267631279),(65,16616688715103144019930474951534026758),(66,131951596527640),(67,131955221004312),(69,58337312417002146078367897),(70,7932879158553416450186),(73,123709554925713),(75,1013429227599626264),(82,193138594659002634868287946758),(84,66496713050082214595928203),(86,7896138809285666750528),(95,309514329630174497402702397472),(96,20771459291823392190458139155609419802),(97,4888575735318684794046332956573725),(98,1013430876330262681),(99,114910240563337),(100,123709487775768),(101,12987192428367037726752),(102,1013409982253522998),(103,7708108006276379231926934898696224),(105,123707273224246),(106,1013428127551463581),(109,586846450401634976841080094856),(112,9150598484287764537398),(114,596758434082319724361089867919),(115,239478555724302879372056982676053456799775627191435274),(117,1121528813870391503),(120,1035907086716248113),(121,2028471242300489109506482273075206),(122,58493050060618718108806181376839909402),(124,131951596724248),(126,1445724207648178236),(127,1008892088638775327),(128,8302007726701180100761),(132,126457663193152),(143,995394484165582994),(156,12618009843415447429145),(165,931005871208527255603281461304),(166,8486511176441534398497),(167,1013428677173059741),(171,8892371098751481864399),(173,1008911880117420065),(174,1950076232918024206),(175,14228750536),(176,119311441690777),(177,27808651527870649867649038),(178,8302003222551797006486),(180,8302003220902328230038),(181,1013428677307007133),(184,1080949679992610849),(185,131956831862838),(191,123709286916303),(197,126457662865432),(203,122407096840672632358789126),(204,1117019163707097185),(205,37783101264017565484982304),(206,66498004439264813470924948),(207,968386083359498375),(208,55009150391789777202700310),(210,7969961830322858557586),(211,6369444191570174390306302847287351),(215,123709622509772),(216,14020088509751938744369),(218,1121520016166494365),(219,62871780292669494613074056),(223,71636972158769917806723212),(226,113813010046991),(228,16926990841650492131713038),(234,75264524664630714949877933),(244,85772108693537),(246,85772108308513),(247,1072109273214080734491128037431),(248,69521130730605173451858054),(249,105563586043937),(250,83572547919905),(251,1008911879848984609),(252,47153494062834282639138847),(263,1013416031379906705),(266,72846525437937515333279914),(272,91819019944070),(273,100617260679225),(274,98416089710726),(275,124804368777350),(277,14905419600110310195234),(278,36574286156377732552253472),(279,132506252378321),(280,99515601338502),(282,1040432681274695731),(283,9187564043225642967215),(285,8265006116423945207841),(286,113809252540446),(287,23757373539),(289,8892344074952009580701),(291,1085495067438080145),(292,1324114368224616454),(293,856683826994317094600625569815),(295,123708951339206),(296,8892371075658583056529),(300,12765556771658043711519),(301,69823804979453883109982342),(302,819738701105192983),(303,1035927981128999046),(308,7870367244415686452791706793541649),(309,277330306866150144393750085666),(310,37783396492999085485949016),(311,8302030243050049241230),(312,7140264899977870736787841149567002),(314,977397681265098894),(315,128104850071694),(317,75264635363109005894017224),(318,309514329630111447007919161370),(321,128102769434758),(322,75264524574524632911257745),(324,117269494288334069109948482),(327,1121528813870358728),(328,36574175444400737622622240),(331,62569475050789542951002254),(333,117269494288329120636485649),(339,9187487451792253583393),(340,1035927981665935533),(341,105565801316529),(346,1121528812729393357),(347,792352958149339777467081490464),(348,1008911879848075288),(349,8707899145068306055345),(350,4482947376886669760739649415938182),(358,123616834470152191827386402),(362,33853944681719847845167138),(373,12282290311),(375,132505983983792),(376,1121528811319795872),(381,8701708381787306036197144228454432),(387,9187564039927443488925),(388,1013393482733314071),(389,11289920815357093109778),(391,136903627563161),(392,616562149463684912947823517836),(394,1121520016703012947),(395,113261912318006),(396,3752530530693246216296961308573718),(399,1116976274834137118),(400,1121496924475826326),(401,1085491219147391136),(402,1085491219147604110),(404,3914940843157395123115444261830678),(405,1085497266461483153),(406,74961038556369229336289311),(408,105563585773601),(411,1116976274834145337),(412,1013430876330533017),(414,7600923335263932129311),(419,98968060395688),(420,1040432129639563403),(421,37781108803955435071840278),(422,24832032869),(426,4685689757393953241241532473016346),(433,8892344041415361306654),(441,13872514559911175979096),(442,927847086555775009),(443,869290946961055897),(446,1117015867252219962),(447,11584825526706189361181),(448,72542633375173732974460958),(449,106690950599804599530684447),(458,27506087995559712257204238),(461,67706303038051334840655903),(462,72542633514826559015665803),(477,1121530462734835865),(480,93702598165047054264844328),(481,75262753488934623635546142),(482,13825064987),(486,132505043869835),(487,7708107968795989421022639869624376),(492,869290946692645017),(493,9187347839653445312657),(494,8486367044206531452959),(497,1035951072483262497),(500,13652184952592550117426),(501,188030850195478),(505,8006855315719552426126),(506,14794739153262386675778),(508,8855410050012112601245),(509,118210990121095),(511,1441257437633314846),(512,136904298930380),(514,29319845736440270149992480),(516,1059731987518848873676346228762),(518,13023964301730452537376),(521,10552618579635750174807),(526,309520072913274905323253260317),(527,1040428282691264654),(529,113262584062016),(533,8855405529915917942896),(534,16108011550),(541,94905288935630121780789279),(542,1753174),(544,8855446081008154804368),(545,136903225057464),(547,6368961371981203987926392372650033),(548,284754017687187866718277197846),(549,1080969473349779489),(550,299616249482075199291347124249),(552,118211392749703),(553,29319661214943689786515481),(554,8523229028602338467990),(557,1288115257482665998),(562,113259899052056),(565,309514329630138465305336471574),(568,10403070095),(575,123157450194977),(576,117659959230487),(580,710606902247952746125117874198),(585,5050916748228279694518374927654944),(586,123709622419609),(587,1121528813870358744),(594,12986944727088460570656),(595,1040428282691068039),(596,132502896615590),(598,1080987069696835665),(601,29319845682366284872990737),(604,74962256289208513494114401),(609,1121528814205788361),(610,116562259992721),(615,8302003221998886633617),(616,1116976276981882910),(618,869296444452053131),(619,1085494517279613073),(622,83569393745953),(624,113259563843727),(625,1008923428546789520),(626,9150449851753615007760),(631,11806208974138261200928),(635,9187564043224099520687),(637,136903762043084),(640,16617236399593237087901235419493253126),(641,7018003428641322255550518705471498),(642,9187564043223227007144),(644,114363102011531),(645,1121528813870252205),(650,83569394008097),(651,1117015863091757145),(653,309521584070553915114050027549),(658,9187523502582592094355),(659,819754099772031030),(664,1085491220020125856),(665,14832836817),(666,136903761952921),(672,995413729243398294),(675,122408203798455938494070850),(684,123314123386405014953541657),(690,2434136767347830231678982132613144),(694,9150670551779957727439),(700,1121528813467697312),(701,14362001441),(702,29319808829436374502596625),(703,37782326473739374294351901),(706,1121523314298642585),(707,74961702814824861019668632),(718,29079742750146929419105613692732178458),(723,123315045737123898500644930),(728,106115489857681),(729,8264798949741574537249),(733,11843327641718031310870),(735,1117015865776078881),(736,12987070831177367224400),(740,8523359645636050149547),(741,1117015858930720855),(742,1116998272918429726),(744,66497856869814173953056908),(750,1085468127255675049),(751,1884387),(755,111834788547995332696752144),(756,36573843362474465589395478),(757,1117015867252506713),(758,12886179901),(759,9187559539076595646664),(762,105563585986593),(764,1085473624812920889),(768,1116998272918437945),(770,16624574865262352122691598),(773,7969930294128874291233),(774,27506087995559712257204246),(775,132506251927705),(776,8301904116411758010391),(779,15436726330),(782,13282160193960348811304),(784,13825351738),(785,131955221250102),(787,1121523314097250473),(788,9150666030035837517881),(789,1117015867454496920),(790,517286689366230118061172669833153459150879),(791,1117020816129196200),(792,4237311749011185027091816076414821594164592668),(798,1008912432020783137),(805,67707778687504694805348448),(806,869290946692620441),(807,1639371844329504812),(810,1117025214175502509),(811,1121528812594897041),(812,131957301805228),(816,213862528630862),(820,58337312412496896646651934),(821,7084207325725359611937),(822,126457662898204),(824,100617059246215),(825,65288783368158364753363089),(827,1008892088638775326),(828,16108011610),(832,14429577351),(836,34760011924706101771321366),(838,1121528813937500377),(845,116010826260627),(847,36574286124867380446691360),(848,13651153631026661310546),(849,1008892084478025759),(850,1010270902270517682980363075634),(852,16443408564),(859,11806749441829015871520),(864,136355548954703),(870,14351864145614343323654),(871,8486466158039661658246),(872,14499438098204019736582),(873,9187564043224904753297),(874,14315123789751604543522),(875,14942159955973048975366),(876,15089733908562725388294),(877,15089887040847405711394),(878,14362787926),(879,309521584070576447955929595929),(880,10551929453568162258958),(881,1670888794243072032),(882,3547451),(883,37782916774058281973399612),(884,37783396492986988307603485),(885,824254950284402785),(886,123155772309537),(887,37783396492984790827851801),(888,9187311809207695777850),(890,72845455409661261185933454),(894,1121528813870227632),(895,3514649),(896,3547417),(897,8302003220902327795859),(899,3416349),(900,3514653),(901,3547421),(902,309517654212945806846964482062),(905,2535600816705977789725482202652727),(906,3514655),(907,3547423),(908,14499591230488700059682),(909,14647165183078376472610),(910,14499591248083033849922),(911,217710819328078),(912,136355549659256),(913,10884029392041627942946),(915,3350823),(916,215511796072526),(917,537320987417808517285672173590),(919,209530010150096005081521412084636491548285924710367238),(920,277328793864097631546246447120),(921,103367400765086945107173401),(922,3186995),(923,136354475212893),(924,123708950913169),(925,11806461178467179749408),(926,3383607),(928,3449143),(930,3547447),(931,113809252556943),(932,3383611),(933,106390084321065885076029457),(936,14020088512500852293692),(937,80273610948675),(942,3547457),(943,3187043),(944,1121528813869990061),(945,9187564043226314358990),(946,14647165200672710262850),(947,1013428677374443677),(948,14942313105852063088706),(949,15052993570294320398402),(950,3219811),(951,96718677800160054364004384),(952,7121289988699447361689),(953,30226244894692669982834698),(954,1008902535140999201),(955,8357145113593232685493246939848736),(956,8783303496237146274366720655712288),(957,1121520016837714127),(958,113808983597131),(959,1085484072322023622),(960,4612208486017445355549),(962,284755528881373903497283764246),(963,36574175444400187866800160),(964,3514711),(966,132505379938449),(967,3039579),(968,10551893412126692425745),(970,113813211979918),(971,3514715),(974,80273610948638),(978,121510599155912),(979,1035945575932354699),(980,114363102478351),(982,7969808679346279465096),(983,1080990364205138054),(984,15237528551280588808230),(985,1080944184179867760),(988,11806461178465904492561),(989,9187564043225576104141),(991,1085463728873414798),(992,37783175050993312446734415),(993,1013430876330262673),(994,1819515829424324652),(996,1589806406348177440),(997,118209782341767),(998,114852565094406981922807837),(999,3579064710499651502097),(1000,118211393020039),(1001,114363102503110),(1002,968387729405624455),(1003,3121523),(1004,3416435),(1005,3449203),(1008,132505379938511),(1009,503638508511097501600358499547805483597858),(1010,11585118260681968443421),(1013,13893157003),(1014,1080969473349263390),(1017,11585118278274758623261),(1018,12765709898993713274909),(1020,3416445),(1021,11806208973589243494429),(1025,64987289796530653948436616),(1026,1040449725315334286),(1027,702604427185627164),(1029,869293696008708231),(1030,1121523865061171369),(1036,596758433233301089616807788576),(1039,123709286916241),(1042,1085491220020134100),(1045,810744701695393960),(1047,1008919579114192929),(1048,8154433776310325674119),(1053,1085494517749383337),(1056,9187491980133442781341),(1059,123709823328401),(1063,69823399137573463825432678),(1064,438268557303517604303000043549),(1065,1121520016703488160),(1069,869298643206906003),(1071,8523359645636050116774),(1074,1932094823784398922),(1077,1121520016233332893),(1081,123705595469969),(1082,98967590625448),(1092,1013429227600077003),(1098,1035945575999725773),(1099,58337312412494697623429178),(1101,1013431426757615773),(1103,80273610948666),(1105,864771402066083904),(1106,123709890822301),(1108,927821796849270862),(1109,101167352111273),(1110,1085466477988216974),(1112,80273610948698),(1114,1008886590141939808),(1116,2454431560583041301546289728946210),(1118,5050916748228279694518374927663136),(1119,1121530463808970977),(1120,1950094376806252576),(1122,282270278373146871828672757766),(1124,98967590600828),(1125,810744151738220686),(1126,9187473962985214902432),(1127,596734554919356978718689050764),(1129,136904768422068),(1130,66496823744058005826723980),(1131,136905372475561),(1132,12618090910408166268950),(1133,11585483105583132950578),(1134,136904768463029),(1135,11806713413031996907552),(1136,12765709902292852555850),(1137,9187347845152077373612),(1138,9187564034978970435768),(1139,105563586428961),(1144,9187491977384999256209),(1148,1013428127618662560),(1151,98967926169768),(1157,1080990366487117992),(1161,1121520015696437393),(1164,98967590600871),(1169,869296444452053127),(1173,1121523864255864985),(1176,1121520013012082833),(1180,1013430876934668495),(1185,9187491979582747443345),(1188,117570471175457090184601610),(1192,1040455223813529757),(1195,1121520016233693344),(1198,963870381855465495),(1199,1085497266461335697),(1200,105562780680225),(1201,75264487721597473333584079),(1202,123155772473377),(1204,45943645667297144955191318),(1205,1445719259778662482),(1206,113256207982670),(1234,136354878570616),(1242,35063091961364546388115530),(1243,2535585955985303143781221217329166),(1244,126453434687504),(1247,16108011694),(1248,3383583),(1249,2629919),(1252,9150593972441799458873),(1253,11806208971939439173661),(1254,10551947470165694996502),(1255,10469466139),(1256,113813212225681),(1257,1292568830941724704),(1258,3449209),(1259,3088705),(1260,7890565457472423925014783756255249),(1261,859166961513258265664530341919),(1262,1008859099196284955),(1264,26599578134303431016497166),(1265,113812742193227),(1266,287236849089221411937397956634),(1267,554652147266809534891753209882),(1268,126450682552347),(1269,13023838195441448722446),(1270,13909362977973501091862),(1271,15436054641),(1272,1080943081916342302),(1275,9150666051479267893455),(1276,972895730972352647),(1280,1085497268072095913),(1281,86441553801713007995387935),(1282,101167351095319),(1284,10551947470165694996494),(1285,15975443353523980795952),(1286,123158188392481),(1287,1013423728900579470),(1289,11437526296992653131814),(1290,123617277192009961460531234),(1293,1040450275608494287),(1294,10551974489564368805902),(1295,2629947),(1296,1445688469694595114),(1297,1121528814205984944),(1299,168796671290074395025922142542957067337753),(1302,1121523864993988761),(1303,19647258394216945615552526),(1304,36574286205931623916429337),(1305,3121505),(1306,1085491219751624864),(1307,12987016787981636984849),(1308,65289669010057027776749704),(1309,3514721),(1311,1445708812874547232),(1315,309520072249192106574746091552),(1316,309521584070549411513952895005),(1317,3383643),(1320,3416379),(1321,2580767),(1322,37783211917454912755327005),(1323,80273610948732),(1324,1040449725382910154),(1326,1008923972597653593),(1327,36574286084320138514333728),(1328,2629943),(1329,2398324453952576544793),(1330,2810167),(1332,3449175),(1333,1292580927314640918),(1335,3383639),(1337,26296202859679909463449626),(1339,869290946961080477),(1340,12987016787981905428497),(1341,1040432131183337622),(1342,9150593984536427307062),(1343,284755528844462396549617623062),(1344,1121530462063755417),(1346,14315123807345938333762),(1347,16107814942),(1348,113262583488576),(1349,131955221332032),(1351,1085473625686343855),(1352,10469236763),(1354,3416411),(1355,869287647553724561),(1357,1013424823445880910),(1358,72845455256526777952116878),(1359,1085494517078286505),(1361,136905573990457),(1362,1013428676367556761),(1364,43221164334284717909336089),(1367,1040432130981970062),(1368,8892123369431062618246),(1369,15436726302),(1370,69519950035413760782483590),(1375,29231147873723330936595397665455919958160799113222),(1377,19647110820264355939139598),(1380,972895731307700371),(1381,118211795427475),(1383,8356867785704587415743947642249248),(1384,16108011644),(1385,126454307012635),(1387,132505715417264),(1388,72543814295617704243101838),(1389,15033663581),(1390,1080990368299081867),(1392,1040445877024596103),(1393,1116994424628682904),(1395,3383667),(1396,3039553),(1398,37783211921949166198521888),(1399,2332704912893443004169322554933270),(1400,3039543),(1401,103916265373852),(1402,156546838408199490898281799097936335093792),(1405,16107815036),(1407,13872496542212319518776),(1408,13872496542762679066649),(1409,136347294523422),(1410,455612715245090992391564951686),(1412,13651153631026661179442),(1413,80273879416966),(1415,19647258443765338347929626),(1416,2535581004225145997741678519263246),(1417,1085473625417785500),(1418,14564352146),(1419,819690870202114073),(1420,7969961829224621981831),(1421,309521584070553912365539541018),(1422,14020088509751603503133),(1423,864791192133902366),(1424,13651108582383788974135),(1426,932341341543014539),(1427,11585073225236054728730),(1428,12987070831177367224352),(1431,136353267228750),(1432,1085491220020134095),(1435,1040449725315375251),(1436,4564077006535383658608659358941318),(1438,8486470663288824971398),(1439,1013428127551529110),(1440,1040449725315760270),(1442,309521584070549423609117614102),(1443,1080969475833340048),(1444,616564265231213465769741877280),(1451,9187559539076260069576),(1452,13872496542762007986201),(1454,9187559539076595622088),(1457,106115020226720),(1459,136904768684244),(1460,123709555318944),(1462,123708548317340),(1464,69823103863554299089068166),(1465,74960522079071360662077592),(1466,1670883296013762582),(1467,1292586425544015904),(1468,3579078226246335963158),(1471,100617461899411),(1475,1292566082363932698),(1477,1121520016703504534),(1478,16926990841650492131688462),(1479,11806479192865420607517),(1480,8855450584058294812829),(1481,8486322025257252274310),(1482,1121523315305160857),(1484,1121528813870252208),(1486,869298094524833945),(1488,27808651491856696322809878),(1490,132505110650929),(1492,29319698112917294823981078),(1493,29319698112917294823981070),(1494,1040432681274515591),(1495,10551803340134145040406),(1496,96768768483467),(1497,131956831944768),(1498,1040449725517127830),(1499,12765709902292852490266),(1500,29319845736440270149648410),(1501,1562812850090295378),(1503,23576857725373137717116934),(1504,16926990841650492131721238),(1506,1121523315976560841),(1507,1085494518957400233),(1508,12987052816778052313120),(1509,869295894494970001),(1510,896312544523829383),(1512,37782916774043986778521632),(1513,309517654397557380915957006361),(1515,32946106614362808659296262),(1516,12618090910408166268998),(1517,968379483471134753),(1519,118761685926023),(1521,8486466158589753508040),(1522,1121530462130856089),(1523,1693455172837998696),(1524,27808651527870649867649046),(1528,1116976278525190177),(1529,1013416031648391321),(1531,8486497688185728516296),(1532,29319845736435318991872026),(1533,132506990543021),(1535,75264118786712700137881800),(1536,123709823778905),(1537,2957667),(1538,309521584070535900715876286496),(1540,10551929453568162258970),(1541,1020135437826175645975857856537),(1542,131948911779867),(1543,11812552846),(1546,106115020071065),(1547,3689583026114675408906),(1548,1040455772629491847),(1549,1121530463808970968),(1550,8486466158589753491531),(1551,284753715345052483775252078606),(1552,284755528844466903997535723542),(1553,123709555343393),(1556,12765561280205473407007),(1558,75264118786712700272099528),(1559,1013428126947156118),(1560,11437373169657520209951),(1561,4462635249165255837419295248351370),(1562,710635919714376543991970873366),(1563,1080949682677350433),(1564,132506990280809),(1565,1116992773347090489),(1567,1040450275608510671),(1568,37783211921946417352228890),(1569,1049465169229775018),(1570,15436726396),(1573,1085491219214500000),(1576,27808651550416138681237526),(1577,1121515068766748853),(1578,614076596982460081380659560600),(1581,576945348234166101674483335306),(1582,309514329630138468605683433504),(1583,932341891634348177),(1585,1085473625686122641),(1588,15435964446),(1590,10552217703737335218207),(1592,103370795438902506085302294),(1593,284744042757759830836367278102),(1594,309521584070549411513952870417),(1598,940939013525403965817992208413),(1599,16107143247),(1600,13872496542763148582935),(1601,123615100291544634567647238),(1603,11806479223652350337056),(1604,37783211944481459865616416),(1605,136903694680181),(1606,114859759342597481028821024),(1608,33853944717761840547381292),(1609,63140865388219903148654454255768895554),(1610,1040432130981806131),(1612,13651113095330674655303),(1613,37781330205425513064038426),(1614,122407096840658888262115334),(1615,29319808829428677921341469),(1616,10551929440373620023313),(1619,1085463728604979342),(1624,11806353092076122865689),(1626,2398324453952106733582),(1627,33853944681719847509622818),(1629,11806208973589042167833),(1631,1085473625417654417),(1632,1085473625417687185),(1633,118761685377159),(1634,1049465169229701254),(1635,1044962122311000233),(1637,1819510327235371014),(1640,29319845686869884500394006),(1646,14430118089),(1647,127008090284233),(1648,1666466566462398514),(1650,100616455241874),(1651,29319808829438023770046493),(1652,132505111232683),(1653,16107814970),(1654,7708187232019566117512123920121888),(1658,544755278406032920444406988938),(1659,12765561280206010277919),(1663,136904768725208),(1665,136905372664009),(1666,869296444452053046),(1667,708156714351824009264122552334),(1668,8486479672687237652682),(1670,11806479192865622130720),(1671,11806479192865622065184),(1672,16711819465),(1673,85771571437601),(1675,16443408573),(1676,968388282986668167),(1678,79173159346191),(1679,27808651527885493341773846),(1680,16174686381),(1681,576949579437753854169768378502),(1682,11584893080700599877643),(1683,111834013960417611940257874),(1684,1080925489730166817),(1686,1040432681274695830),(1688,123155504037921),(1689,7121276475151517745308),(1690,11806208973588706598929),(1691,4543737650481146651058823999266847),(1692,1040455773166624934),(1693,111829918476942290041921591),(1694,11584848044704661848090),(1695,11437499272096421175334),(1697,1044962121573064870),(1699,1121528813870399654),(1704,3579082724898160984081),(1706,12617969311018801094687),(1709,113260167282715),(1712,26296202859679909463449614),(1717,1121528812326477993),(1718,98967590600734),(1720,98967590600762),(1722,37783396492986989851140125),(1723,1035896640617848925),(1724,8523328107792261324935),(1727,96218878623886),(1728,64475265903537215234865257122017591328),(1729,3689583028863454478346),(1731,105559626563617),(1732,51133398073373),(1733,16174686353),(1734,1116976276981891161),(1735,19647221500728248306376718),(1736,1008892084679827514),(1739,859185701154617269142688104474),(1740,136903627759817),(1741,1035907084434268175),(1742,1013428677642551452),(1743,14832705692),(1745,788210208870621214),(1748,1040432681274704047),(1749,100059182260251),(1750,132502896615563),(1751,65289410557456870878118033),(1752,708154901664426648692720926751),(1754,1040432130981044273),(1755,7637780809464317075622),(1758,1117024664621359272),(1759,6510321694),(1760,1080982122162995230),(1761,1121523315976298665),(1762,1013423729169260689),(1763,34760011924705551143452694),(1764,16108011578),(1766,118761685573767),(1768,1117015867252736089),(1769,9187564043223428407462),(1771,7932964726946336424000),(1773,1080981022584717456),(1774,106114214789273),(1776,8597218685024632193230),(1778,101167352152230),(1779,869295894897729693),(1780,37783396492999085485940824),(1781,869298643206905886),(1782,1085491218744606873),(1783,1121502422503882782),(1784,34760233285634986286137366),(1786,1121520015226929305),(1787,896308694488260742),(1791,100617059221639),(1792,37783211921949165929889821),(1794,75264524610566624271114336),(1795,7600761199081552486428),(1796,116010759012502),(1797,7748497284557959864409),(1798,96218407903247),(1799,8707854109072032374924),(1800,74961665804228828026634297),(1801,111612242813070),(1803,105563586494497),(1805,131956428505167),(1806,4219253764885110406635521900691482),(1807,12802603403636021887036),(1809,37781108803955435071840270),(1810,936862535235526801),(1811,932341339932188702),(1812,828762948898177171),(1814,123158187950113),(1817,136904701386921),(1818,9187564030578843320350),(1822,15436726362),(1823,9187564044322738634842),(1824,7600851288121161212048),(1825,819740354534367366),(1828,128103306305670),(1829,299616551934913580619228512281),(1830,968375087236792473),(1831,458075596825053846703043764238),(1833,124806650757288),(1836,1121528813870317779),(1837,131949516464240),(1838,1116978477884440669),(1839,72846082531392026856136735),(1840,1013428676904624273),(1842,1013430876934512797),(1843,85222285762590),(1844,299616249518986732075724759071),(1846,968375087236792467),(1847,1040432681274720431),(1849,309521584070576447957808676896),(1850,1085495068646301872),(1851,1040437628540108969),(1852,113812742463627),(1853,11437499272096421175318),(1854,1121521114201645228),(1855,3732416480631746550397719739105311),(1856,810742502202212376),(1858,927840490828922958),(1859,8523368657784717828230),(1860,916113412467674390415538610231),(1861,3039519),(1863,132502292406414),(1866,1008905284121591904),(1868,16174817457),(1869,86441553675610017862246425),(1870,104576326557677776622018591),(1871,1288115257482666006),(1872,117657945194519),(1874,1008885483583037465),(1876,1035926881885814886),(1878,11437373169657520111647),(1879,11806208974138932191257),(1880,11585897383967863488556),(1882,13282160193960348950568),(1883,1035911484024561697),(1884,869298093920878737),(1889,123617129618052973334986786),(1891,1288112508703596570),(1892,927847086018904097),(1894,932345739992227975),(1897,1121530463808970936),(1898,1121530462734844057),(1901,5050877131127955068161976922505360),(1902,1013428677307007121),(1905,684596627222290455),(1906,136347495702621),(1907,123314123386405015691821122),(1909,37781108803954885181751310),(1910,18136064199188363872485390),(1911,12765664863547799822362),(1913,8597218666330316988586),(1914,123158188490785),(1917,27381252195),(1918,932341891634348167),(1919,11843327642267988451354),(1920,11812520078),(1921,114363102503054),(1922,3579078221848289452046),(1924,65289927079803932852248712),(1928,26106183779),(1930,8265010643115799937057),(1931,1013430876330533009),(1932,1121530462734917785),(1933,309512515282083774287235506198),(1935,11806208971389213605905),(1936,70427898814747242390536340),(1937,14020088509750865256508),(1938,1121528813870096557),(1939,932341341542989959),(1940,104576695600647841765384221),(1941,106394622638973023098249248),(1942,309519770017737215563647942678),(1943,1121528812259319953),(1944,96218878451854),(1945,824254950418817166),(1946,1121530462130839705),(1948,14462706763836066160646),(1949,12618469225971206258775),(1951,828762946549137542),(1952,157238484533262),(1954,1080949679992610877),(1955,1080949679992332315),(1956,1040450275608486038),(1957,206716307021912),(1958,1121528813870317752),(1960,1269895),(1961,1288113064633884704),(1962,66498483964537087903039633),(1963,118477903405421912725274630),(1964,13893034119),(1967,1121515068766724249),(1969,810742502202245148),(1970,1080962878159519856),(1971,111829881506892948957519927),(1974,12618550336945597931607),(1975,1085495066498539680),(1977,702614872076328991),(1978,53330676498465),(1979,85763987578907),(1980,869298093987930257),(1981,1013428127618302105),(1983,702611022107893777),(1985,98967590600794),(1986,9150512885652569923662),(1987,136347495161883),(1988,1116976276981882938),(1989,869295894763380881),(1990,810742502202146832),(1992,10551893430268634284049),(1993,13892722831),(1995,64986515114354248252702858),(1996,684600475647664158),(1997,8321753115),(1998,963853891463290969),(1999,1121502421430018193),(2003,113812339654689),(2006,869298643206905946),(2007,284753715345052498618726211606),(2009,1022435325195247754),(2010,1121515068766822581),(2013,123155772055610),(2015,113811735674913),(2017,8486322025807343861928),(2018,963853889651286074),(2019,7708172398804647232075067671666717),(2023,123159127580768),(2024,11585046203638290464813),(2026,85770296336442),(2027,83572548124705),(2029,10551893412126692392977),(2032,1040455772025577647),(2034,103371643597287042329468950),(2035,126458871267424),(2036,136355549855864),(2037,131956832206944),(2039,113643639274792352479641625),(2040,309512515282083774287235506190),(2041,1121515066753458342),(2042,16108011726),(2043,96218878623889),(2045,131956429406304),(2048,10551803340134145040398),(2050,100617193644201),(2053,26297162157915291007500302),(2054,284752505349182113926925770778),(2055,1400667868462891030),(2057,12765664862997775466522),(2060,127005875323022),(2061,15503646887),(2063,13892706443),(2064,1414190210337841178),(2065,34758831188952601950732314),(2067,127558852821175),(2068,1035919732711039073),(2070,284755831075894781111074963487),(2071,10551929459065653248025),(2074,127005942538390),(2076,62870636662092568835793031),(2077,8486322025255373160491),(2078,284752808613717738307371589654),(2079,309519768837001462063827255318),(2080,67705454100474793426346016),(2083,1000285777286429109445917474850),(2085,12617964804669589348383),(2091,2398324455051618361358),(2092,833266547921461338),(2093,1035951069798907937),(2094,123158188458017),(2097,96722920871102612439957536),(2098,15033147422),(2101,1288115263656689678),(2102,2535585955985303265378411156332566),(2103,869295894897623185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387277 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ec1ff83af0361 0x6c643c87fd0eb2 0xcc19c848112d1 0x223434c85230362) (w 0x3540d843ff950e 0x419442683ff1102 0x2a1c2ca86990b4a 0xf4a0d8c883111a)) (q (w 0x29fa1ffc87b0fda 0x220641688810902 0x7fc1bb8c150cd1 0xfbc1f886a08cd3) (w 0x1a0c23a81608d43 0x3d2223aca1b14b2 0x13ec4b4cc3f00da 0x22a3ddc7bb12e7))) (q (q (w 0x25e6172864d182a 0x241a4c0c2e71895 0x1d8447149879a1a 0x2c8227bc2e509ee) (w 0x9624c7c3ef07e2 0x238212cc3ef07da 0x21f2470c3ef07da 0x1e5c49d825984b2)) (q (w 0x241c001898f0fba 0x264e2b78968931f 0x9624cac0b30fa9 0x93c0d749978f2e) (w 0x266e32e8936849f 0x33a4cfc2e10589 0x78c40a40418082 0xdfa40ac87d072a)))) (q (q (q (w 0x2a8c4c3437f875a 0x1a5c34c875d128a 0x10144da87990a86 0xfb44a3859b11c2) (w 0x79c00183ef07e2 0x24f4019891f10fa 0x238649d898f11da 0x14ce4b4853314b1)) (q (w 0x3ecc35a83571a59 0x350c2a18e790c2a 0x95469c841712d2 0xf5470681ce927b) (w 0x9d24c3c75d0e2e 0x9d620b89690ace 0x1f722b3c88914b1 0x24ec00186a1132e))) (q (q (w 0x1a864a28907128e 0xfac34a81211929 0x9643c98a690fb6 0x3f8432e8937082e) (w 0x263c47683ef07e2 0x20521f5c8d10006 0x247c1f783ed1b8a 0x23844c788ed0066)) (q (w 0x2abc4cd809911a2 0x23b41f586410c7e 0x234a1f5c8d1131e 0x12a430f8dd31cfa) (w 0x24ec1f589411a8e 0x23b412a89070d42 0xe521f5c8d1131e 0x264057887d03ea))))) (q (q (q (q (w 0xcc48f83ef07da 0xfb6468898f11da 0x1d4c33e8e6d1a45 0x116431c864506f6) (w 0x35ac1f6849d115a 0xbe44a083bb098e 0x1a3c34a865b0d2e 0x3d6412c87930fb6)) (q (w 0xfbc1f8865f126e 0x23b435088d111c2 0xfac49f8907131e 0x73212cc93b0006) (w 0x267a050c0a10326 0xde443a43eb849a 0x72c4e183d087db 0x254c7c8882087df))) (q (q (w 0x1a864e981cc87e3 0x1ad4359869d04d5 0x1d4e353815e8d3b 0x296434084cb0169) (w 0x132c68c46819682 0x25345da8982902b 0x20864c2865d0cb6 0x16d62da85110a81)) (q (w 0xb0c41e83571551 0x21f614583771bce 0x238c1f08e331f59 0x273c32d897510fa) (w 0xc041948c0d032a 0x22265c381ca90fb 0x20dc40981dd10f5 0x27c41c0481383ea)))) (q (q (q (w 0x23460ca88888703 0x2fc1ea8b171069 0x238659487ab0eba 0x166c5948a330d89) (w 0x7ec3e48a7891db 0x7ae0f587fa83f7 0x219a3e4c28d0075 0x263445b888b00b2)) (q (w 0x22de12c8983134e 0x2d9a483c54d0b8d 0x171a48fcb9909c6 0x8241ed49378a9e) (w 0x2edc24385c087b7 0x17067148de4890f 0x112c0f388731309 0x5e249dc92f111a))) (q (q (w 0x15c41008f0904fe 0x3d14386427f8222 0x1c364d6888d02e2 0x6b4646846f196d) (w 0x1c1c7a288bb0e1a 0x2e3c133870f0ff2 0x1d548318869135a 0xf2444681cd1382)) (q (w 0x1d54831870d053a 0x22341e481cd1382 0xa8436b87c484cf 0x3bc00d846300ca) (w 0x1fd42c881ad0d96 0x292c38387f90396 0x16943aa87571382 0x77c42240ef84b2)))))) (q (q (q (q (q (w 0x49c0ef903e8543 0xf6442d446f86be 0xfba383c1ff173a 0x24ec150470d86ae) (w 0x1fd609f85408f8b 0x3d9249fc7070075 0xe26383838f0712 0x22922ddc5bb0ff5)) (q (w 0x28fc68645818b02 0x160406247078b36 0x16061d789ac818b 0x3c0a062c0c502d5) (w 0x1e444aa87030976 0x10ac60680791046 0x22345048099001a 0x102438a8977122e))) (q (q (w 0xcc497800d0856 0x1e4648b888d181a 0x101c4d5855117b1 0x1b340818a850642) (w 0x167c2d08065033a 0x4441008b7f0b2a 0x28247779013026a 0x1e243cb89cd0826)) (q (w 0x22ec07184090e2a 0xec1aa89a11322 0xc4bb888d181a 0xcc4978917075e) (w 0x804062419d84b2 0x1e440ce8966818b 0xcc4978917075e 0x1d542778c16833b)))) (q (q (q (w 0x2704035836d06d2 0x23441f7860d108a 0x674090813d0396 0x26443c8896709da) (w 0x223460683af0006 0x25dc019892f122e 0x14a42a48a26833b 0x347c3068a6908c2)) (q (w 0x13b420981290e22 0x245c44689771322 0x26b2190c259108a 0x21cc225419d833a) (w 0x22340ce81df108a 0x34ea0cec033125e 0x26c5df44078fb2 0x744809809d013e))) (q (q (w 0x4dc4bb88bb181a 0x1e2c3c18717152a 0x259c22e84ed1aaa 0x38c2a18571092a) (w 0x67447e888d12ee 0x38e43988230006 0x2bbc2258357127d 0x13b443985951a3e)) (q (w 0x23f409b89770006 0x22346068917033a 0x102607182010ba6 0x14c1fb844511f1) (w 0x4fc13fcf0904fe 0x21cc071840912ce 0x245a071c0090402 0x255404f81c90602))))) (q (q (q (q (w 0x26ac2ea83670976 0x7742b781af1136 0x5ac4a88ff48403 0x23f400182010ba6) (w 0x38c4228823033a 0x347c48b4201911a 0x67447e83090b2a 0x38c422882303ba)) (q (w 0x8044b384ed111a 0x33d2204c9770006 0x12ec0bf81810232 0x255438b85d51942) (w 0x307c46c809f0f16 0x259c20485d30a86 0x3441181dd0402 0xc24422800312ee))) (q (q (w 0x67447e888d01c6 0x1026606888c8403 0x165424787c312a9 0x102434481d12026) (w 0x1e2c3c18717152a 0x2234184854311b2 0x38c0ce88fd0402 0x80404989770006)) (q (w 0x24c03c89668127 0x303463940938402 0x1c040734201922e 0x1e2c04d875d0e2e) (w 0x39e12c88d9183e 0x81c497835f0401 0x2114184809303a6 0xc0ce88fd01c6)))) (q (q (q (w 0x31f448b4093911a 0x29444348977135a 0x72c38787f9152a 0x38e44680931e8e) (w 0xf6c4d586e9122d 0x24bc41189ad0076 0x38c0b88c3703ae 0x2234049886912ee)) (q (w 0x15fc18a89aa81c7 0x245c2d283010dd2 0x259c0908977135a 0x38c0498869026e) (w 0x1ea413340e3911a 0x3d1c38184bb08ae 0xcc4978171111a 0x21a44bb89ad0b4a))) (q (q (w 0x38c47e800d0856 0x1a6c59e419d8126 0xec686835506ae 0x22ec004826701de) (w 0x3d140b8888d1e8e 0x26b42d28033125e 0x34215886912ee 0x23f40498917033a)) (q (w 0xeec4d5419d81c6 0x4a434b8e5b108a 0x259c2768be914aa 0x25dc4d685a5033a) (w 0x5c44468f4710d2 0x38c47e8033125e 0x2f40d640938126 0x38e16b82a8817b))))))) (q (q (q (q (q (q (w 0x1b5a0cec2590a8d 0x96436c426784b2 0x102612c8764862b 0x1da21fac25907e9) (w 0x964542441384b2 0x12ee12c876a8857 0x1b32294c2590e39 0x964368454784b2)) (q (w 0x1b3612c8c9c8d37 0x320a368c25915e9 0x96404146d784b2 0x1b6612c88b88107) (w 0x169a381c2591921 0x96402c45a784b2 0x1c7612c894880b3 0x23123b2c2591925))) (q (q (w 0x9640cb476984b2 0x156612c8558832f 0x1592280c2590a01 0x964773456584b2) (w 0xa6e12c829a8ed7 0x2afa052c2590149 0x9644ec479184b2 0xa2612c82888f53)) (q (w 0x1cba318c2590c61 0x27040e6425984b2 0x22e6694892e8e5f 0x62462c0b10f65) (w 0x68c7bb40198066 0x1ce0068072927f 0x12ca07fc0ff0ced 0x131c4b144b383ca)))) (q (q (q (w 0xc1e18385788cef 0x22a229c1e108a5 0xcc705408b8c9a 0x25060198b728c9b) (w 0x39a17dc52305f5 0xd5c1ea40e783ba 0x25a458a8bb4928b 0x283472f88e6928f)) (q (w 0xcc80282f69293 0x4dc5358c0892a7 0x23d453c880e92c7 0x151c215496791fa) (w 0xc0e1a08aff0606 0xea4c6c0ab0075 0x9546e9498f85c6 0x6142768be8932f))) (q (q (w 0x266e437897d15b6 0x1c9e25d87270491 0x121454d826f0ba9 0x187c11b891e933f) (w 0x9540578ca6923f 0x10ec41e49a18076 0x2ac65349a39096 0xb60168dfe8157)) (q (w 0x26a6569865f1ab5 0x26be0848617161e 0x94c7ac885f0c2d 0x20f47f78f529363) (w 0x10f409089cd12f6 0x22447f78892936b 0x26d621e89b5105a 0x326c2a18fe50789))))) (q (q (q (q (w 0x232c7a9885f1fe6 0x27544da8f59200a 0x1d543ac89c114de 0x26c41438d7f07aa) (w 0x50416282c9087a 0xb1c6ff81210292 0x343a4dac253005a 0x217c62283af1442)) (q (w 0xa1c7ac834f05f2 0xb1c4d889b506ae 0xb141648dff0292 0x108a1a7c253005a) (w 0xcc1a780ad815a 0x37fc0a48009000e 0x1c01980ac869f 0x197415040ad8012))) (q (q (w 0xcc1ba80ad150e 0xd3c4098ca7141e 0x5240a080350066 0xc129802d1bfe) (w 0xd60a487d4805b 0x5c2056c02d0075 0x526497888d0f8a 0xf4a129c099058d)) (q (w 0x49c10042a19dfe 0x201421e434f86be 0x80453984238242 0x80660689170602) (w 0x245a3e2c063182d 0x13d43d947d58b02 0x274429d815f00ae 0x15dc6cc8995014a)))) (q (q (q (w 0x6c21e8121025e 0x1c540e68c090396 0x22ec3ea8b270e9e 0x21142428c0d122e) (w 0xcec31480bb069e 0x2e2c41040578792 0x164c35284e704fa 0x197c050848f062a)) (q (w 0x4840e6801b0602 0x255213ec1cb025e 0xb2c411827d00ae 0x1e5c4bb88bb0526) (w 0x10f439d874d0fb6 0xf2419d86291812 0x1d243aa83d106b2 0x2c9c3a787150076))) (q (q (w 0x15e60689170542 0x1cc413ec09b0e39 0xd741ac80570daa 0x1d540e681cb07a2) (w 0xa843a787490e2a 0x245c45d8991164e 0x245c2c08057981a 0xecc81086ca862b)) (q (w 0x542cc8500869f 0x5542e185c70866 0x1d0c37f8a3b02b2 0x7241a08bc100c2) (w 0x9620e4c12703c2 0x170c2e380150326 0x28ec0ac81cb143a 0x49c0f086ff0e2a)))))) (q (q (q (q (q (w 0x16643458bb8802b 0x151c1fa830b0326 0x43c37986f70e6a 0x10dc00b80e90a1a) (w 0xc6c0f0815902aa 0x10c41818768802f 0x171c0c9801d0b32 0x1eac0e58a1d0b86)) (q (w 0x5c37d87011382 0x2c0435a83430636 0x72400a87ef0e86 0x562b081e1024e) (w 0x5e4ac83671071 0x331a074cb631055 0xa0473b8a010c6e 0xb941f38b630732))) (q (q (w 0x43e32f803b1086 0x2d8c34282810731 0x151c36a415587ce 0x556172815482b3) (w 0x28020e4c1d316c5 0x2acc631885b0c76 0xafc6d180af150e 0x37aa12cc2e3058a)) (q (w 0x2a1c5598c63049a 0x93402a80e88503 0xa04057815104ae 0x38d40aa405585c6) (w 0x196c44684cb16c6 0x964140805520b6 0x34c407f803305c6 0x5442dc81d320ba)))) (q (q (q (w 0x3a0202ac03b03c2 0xf647c640e996c6 0x74c0f28c1514ee 0x19a401d85b91a62) (w 0x5562dc8d310076 0x7961df83bd1f19 0x344a12cc1ef0075 0x13b45ba415582aa)) (q (w 0xa062ed80031ece 0xc0e2dc81551419 0xf342658ae10cd5 0x1f742de88648617) (w 0x184c2ed8f671be2 0x4840a1857b09da 0xe41808d87089e 0x11c12b80310942))) (q (q (w 0x15415c8f590836 0xec43c888f0b72 0x92c5ec431b8606 0x3d9c3ee87890f2e) (w 0x1962125c5db0502 0x60412586471e62 0x361c03f857b0062 0x11642018417155e)) (q (w 0x1e7473c828d0112 0x7cc44788790636 0xc0c3ca830b0076 0x1a4c36189348497) (w 0x2a543ec83a11dde 0x1e2c3c183010dca 0x13b40c0852d120a 0x4dc6c3807f0006))))) (q (q (q (q (w 0x15ec146808908b2 0x100c20d84170cd6 0x1fe0f381f30606 0x176c180803f0af5) (w 0xe430989050286 0x361c02382570006 0xc403f8e790cd6 0xae412581e70032)) (q (w 0xec24285b900aa 0x1d1c181830b1172 0x2ec433540398606 0xc0c32e88b905ce) (w 0x16e401c882f0076 0xec45c82e7094e 0xc0c01c882f0cba 0x3dd448240398b72))) (q (q (w 0x224c0f3893480ff 0xa14353850483e7 0x17dc348424b9836 0x6545fc892084af) (w 0x19744bb4281875e 0x49c5e042859296 0x311432f8d768573 0x31fc4b6430b92da)) (q (w 0xae218dc2850b36 0x1154696439986ce 0xfd61808398879b 0x197c4ba830b17f1) (w 0x2c9c50f873a8837 0x2f2438e82888863 0x267438a8a3b0142 0xcfa219c59b118e)))) (q (q (q (w 0xf8415f83570482 0x2c9c1d283a7050e 0xcfe18087430e9e 0x246c7c48e4b1069) (w 0x122c38e81ce87c3 0x28ec25285c50856 0x9ac358442b8e2a 0x10ac3ad87ef07aa)) (q (w 0xbce179883a8857 0x241221bc2370075 0x3d5a22ac925032a 0x273405184a58d36) (w 0x2832050c0a11412 0x192a051c2d905ae 0x11c3d642d9827e 0x3dcc43c44a78286))) (q (q (w 0x21608780848a03 0xea087c5b90c79 0xe6c01d450da0de 0xb8c15380e88b03) (w 0x15401d8d3103a6 0x16e41e485810b72 0x3e2a074c055105a 0xf7a153c03315c6)) (q (w 0x2f2c74083bd131e 0x34c407482a703a6 0x160602a85b903da 0x21401d8c5f1071) (w 0xef41eb8e8104e6 0xcc0e98581021e 0x7b407482a700aa 0x2c6a042c5b91a62)))))))) (q (q (q (q (q (q (q (w 0x212c0ca83010b36 0x20fa074c3a7106a 0x1ba4011410f8192 0x14dc30382be83db) (w 0x2fdc28e85110d72 0xc444a18edd1cc2 0x8cc15282b10ade 0xcbc17183c71282)) (q (w 0x74c03c820f1d72 0x3bb40ca881a8467 0xafc16282870132 0xf9c1398811074e) (w 0x208a0f2c1e505ba 0x7941f282e50cba 0xc40ee8127102e 0x43c06a81d30066))) (q (q (w 0x79611981e9010a 0x3541f282e5150d 0x2a1c1218530854f 0x7941538deb05ba) (w 0x74c11981e901aa 0x260c057841e83cb 0x8ce32e865b129a 0x8fc21a8c030c39)) (q (w 0x1ac435982330be6 0x1cf43ec87e70d22 0x1a641808e7b0e7e 0x26241b3898b0006) (w 0x243c08782611f3e 0x3154660423385c6 0xb0a153c0331c0a 0x25cc5a089f70c86)))) (q (q (q (w 0x25344c180af052e 0xa9c4c2865d0cb6 0x221417181270466 0x74c0f28d3101fe) (w 0x21408780330062 0x337c7fa40858076 0x174c06a860f114a 0x8c43441e58ae2)) (q (w 0x1ba4408402390de 0x75c413881b1052 0x17c26f86770046 0x174c2eb8b691b3e) (w 0xc404281e50ae2 0xea119c1d30066 0x2ce40fc84d51b5a 0x14445b488310fea))) (q (q (w 0x7942eb822f0a3e 0x174c1198ded00be 0x2142b88aa503a6 0x2ec404641f98006) (w 0x83c75c82e315e6 0xec2b885d7099e 0x15c42eb881f1596 0x21cc0e9808503f2)) (q (w 0xea046c08503f2 0x2a5c04241f9814e 0xa6465b420f83a6 0x22e045803a845f) (w 0x212119c3db0075 0xef404542979ef2 0x22e4c78085052e 0x3a5214bc82b0075))))) (q (q (q (q (w 0xa9e7b18d6d03b6 0x2534158c0af1e61 0xea188c65d0076 0x74c2d842b18562) (w 0x69e0d3803a877b 0xc3a882591001 0x224437685010b56 0xc41ab839307ae)) (q (w 0xef41d380850066 0x22c426808d110a 0x1d443eb8690883f 0x1432267c8911606) (w 0xa9a20fc41f03a6 0x83e046808b041e 0xcc01d8dad18b5 0x1a0c33f878d0ad6))) (q (q (w 0xacc15282e9010a 0x8a153c3bd041e 0x22c04281db0466 0x2612045c2a7083e) (w 0x83c153808b0622 0x21a2045c003011a 0x22a0edc88d03b6 0x76c4c2408b8392)) (q (w 0x22e4c7808a8393 0x76e40283f312d1 0x22c4b28c150109 0x124005420f811a) (w 0x2c12024c1431246 0x16ca119c1d30eea 0x2594042813f00e6 0x37aa153c08d0116)))) (q (q (q (w 0x25941df838f1a6e 0x22c119808485d3 0x12a119c2a7011a 0x14fa025c5750286) (w 0xea188c575087e 0xc44029838f0466 0x14e153808b010a 0x14c0ba82e907c9)) (q (w 0x234045820f054e 0xea119c1d3010a 0x8cc74a80a38146 0xa9c0298175071e) (w 0x234107808503a6 0xea029c08b02aa 0xf94029820f1016 0x83c0298049077e))) (q (q (w 0x22c04281d312ca 0x150c3594049811a 0x2c00785b280a7 0xefc05183de82eb) (w 0x44410781d302ea 0x22c04289650092 0x74c6ee4233811a 0xea119c233010a)) (q (w 0x8cc1c7817506ee 0x259404280490222 0x126046808b041e 0x2c22042c2bf0075) (w 0x35a045c58f0f1e 0x362046c0df08f6 0x28e206bc091131a 0x23c0af800b082a)))))) (q (q (q (q (q (w 0x330c06c408f8122 0x2832107c1d3008e 0x1240e9820f0bae 0x83e02481d30c16) (w 0x8ce02481d30c15 0x176445281b30095 0x5dc08e808e8097 0x283402384a702fa)) (q (w 0x83c11981430096 0x3bd2025c04903a6 0x1240e9804b0bae 0x1fe03f890e8097) (w 0x3bd4506804701ad 0x1240e9857102c2 0x1e4409404b8096 0x35e82e808f9c2e))) (q (q (w 0x174a025c0490096 0x28344738571114a 0x111402481d31026 0x1e470b41b38096) (w 0x6cc023820fa0ba 0x12404740478092 0xb1c13c88fe811f 0x13e458c41b3858a)) (q (w 0x2408e85d3114a 0x23c2b8814302ee 0x174a119c04703a6 0x1eb40bb8233023e) (w 0x74c04781430ae2 0x2a004c0470012 0x129c0be82790146 0x330c1fd815f011a)))) (q (q (q (w 0x11c0a18177023a 0x1245068ef520ba 0xea005c00903a6 0x19740a4404785be) (w 0x1314047c82f011b 0x2834005856b0f1a 0x124025800920ba 0x2e0f9898a8013)) (q (w 0x25a2025c4c50939 0x3374452411f8a86 0x21e20bbc1af0ba6 0xcf20bec85703b2) (w 0x5c40d7ca870cba 0x136402480790662 0x183c32e844a82e3 0x5c4764881311ce))) (q (q (w 0x235427c41718092 0x7ce1fe847708f6 0x2b2408e80a90475 0x74c0f9815f0b6a) (w 0x5145068ef50012 0xd22054c04920ba 0x2a4082823b08e2 0x5c421c80090842)) (q (w 0x232054c52f0092 0x14ec046c56b0f1a 0x283482e81450152 0x2a60248171105e) (w 0x20bc506808d20b9 0x1d42119c049011b 0x1b943fb843b20ca 0x1a6434987df15ce))))) (q (q (q (q (w 0x14ec00184e70602 0x294421d4279875e 0x39ec01c873f110a 0x4fc00183610602) (w 0x1fc82e82790242 0x12400580311c5a 0x136c329824a84f3 0x288a153c47902be)) (q (w 0xfe4199806f0556 0x28b467f86b9023a 0x3bd482e81d316ce 0x24ea16fc04902e2) (w 0x4fc16f861f0cba 0x9e42df82a7105e 0x2421080a90466 0x417477a8a0d0872))) (q (q (w 0x13e2153c1710092 0x136c1fe81f3020a 0x16fc153853b1cb2 0x3bd482e81d304f2) (w 0x8cc21c80090842 0x2a60b880490152 0x12432e88b91041 0x1240b8808c83e7)) (q (w 0x27241d39022811b 0xb0472c806f0482 0xb9c01880030a22 0x2abc46781950f1a) (w 0x14fc29b8885130a 0xec01c828d014e 0x74c32e865f07c6 0x20bc716807f20ba)))) (q (q (q (w 0x8ec044808d0152 0x5c45068ef50012 0x4fc29f406f8092 0x4174054808d00de) (w 0xda037c04902e2 0x20bc0378a0d0f1a 0x42201bc04902e2 0x2b2c01c408d8092)) (q (w 0x12482e8927011a 0xde0b8806f006e 0x25a41f1865b1171 0x196c4c2406f8092) (w 0x5844b483e300de 0x417450684bf0996 0x239a037c0370092 0x1bc2648813018a))) (q (q (w 0x14da01bc049006e 0x1b659f840f00da 0x74c4098f7b1419 0xdc611406f8092) (w 0xd5c72689c8811b 0x1a1413b862e8153 0x52401d82e7015e 0xf8c01b806f0cb6)) (q (w 0x8ea0b8c049011a 0xfdc02781b71006 0x74c0468ef502e2 0xdc03780090092) (w 0x5c64e8803a809f 0x1bc2ba856b02be 0x1bc107804f006e 0x24ca027c0370092))))))) (q (q (q (q (q (q (w 0x12406b406f97e2 0xdc0e98f7a836f 0x197c1f141b7836e 0x6dc119c82f041f) (w 0x8ca027c04f0092 0xe3400841b78092 0x44456581790cae 0x8ea13bc577027e)) (q (w 0x3cbc13b82798a12 0x3bd40048d990bde 0x214c82e8577141a 0x20ba13bc04903a6) (w 0x214c1f182770cbe 0x3d5213bc04903a6 0x2b2c29d815f020a 0x9e4153c13f0222))) (q (q (w 0x3bd400481b71b32 0x9dc82e8577141a 0x13c02481d310a6 0x180c292404f806e) (w 0x2e453d83970c8e 0x4415582a501ba 0x41408381b9065e 0x14ec29f8179009a)) (q (w 0xdc00481d31e12 0x44409f800d009e 0xb9c177404d8092 0x14cc417865d0292) (w 0x13405cc03b0092 0x24423e84730a66 0x13c56588a502be 0x41e2ba8dae809b)))) (q (q (q (w 0x20bc0bcc65103e5 0x18541b941b78092 0x275417386870016 0xc4593874d03e6) (w 0xc0db803b14f6 0xe9c03f85bf105e 0x6040828103166e 0x70c2a185710aee)) (q (w 0x13404882a70376 0x1240e9810702be 0x13c565813f006e 0x15c413f404d8222) (w 0x1240e9804d141a 0x4fc5ed813f0012 0xa3c70d404d8092 0xc40538aae8207))) (q (q (w 0x310418082870076 0x40c2df86991636 0x38b450681e7032a 0x20bc004804d0476) (w 0x2c03f83af0b2a 0x13c4b4800319be 0x2212053c049011a 0x13c02680a70072)) (q (w 0x249a053c049011a 0x23402680a70072 0x23a01cc04f0092 0x13c4b48049011a) (w 0x40e32e882e814f 0x2a743418471037d 0x362c06e410585da 0x3a06ec1bb08e2))))) (q (q (q (q (w 0x41406e811b05e6 0x22401b81d3014e 0x3bd4004804d0476 0xe4024808d141a) (w 0x7e411d400f809e 0x15c45068009009a 0x120a01cc049001e 0x283477a808900e2)) (q (w 0x1c43d280b880e3 0x59c0b68b1502f2 0xe442780d9105e 0x283411d815f0112) (w 0x15c42b585751dea 0x1240e9804d001e 0x13c2f880370012 0x1ac2004c04901ae))) (q (q (w 0x2c9401d400f879e 0x13940f185cc806f 0x1260bb88f88073 0x3ca026cec30d61) (w 0x35542e38427003e 0x35840308137207a 0x1d0c51d878914e6 0x171a027c3011862)) (q (w 0x169c3b5852b084e 0x741a240618b52 0x4dc4e0873d0dc2 0x3314406825e80e3) (w 0xd02044c0331b9a 0x12c4398408d8e8a 0x2e61808344814f 0xdb468681eb0b5d)))) (q (q (q (w 0x102465d86db0f36 0x270423087550976 0x4a430689cd1a3e 0x1d5427788d081af) (w 0x273406b89c10756 0x25fc459892720ba 0x258a06bc8850252 0x13b40ca860d091a)) (q (w 0x3a2206cc97b12b2 0xea06eca031d16 0x17f481640f38c4e 0x104c3da410592c6) (w 0x4461d78c04820f 0x178c0d0889d0029 0x11342f4858b032a 0x59e27687851842))) (q (q (w 0xbec49b8467009d 0x243473d87431476 0x59c457897111e6 0x59e2068b28809f) (w 0x1fc446c8fef12f9 0x2d14486416d8f16 0x32645ec41779ea6 0x166c27686990da2)) (q (w 0x2ca43cf8ae714de 0x73c24585c682f3 0xea0d0c4890706 0x35ac01d41b79cde) (w 0x2434796891c8377 0x7ae16d82a8837f 0x3d920dfc1bf121d 0x7ce74285050cba)))))) (q (q (q (q (q (w 0x1c92071c03301c5 0x25ba0fcc24904ce 0xf2c223424993ba 0x447542779cf6) (w 0x1d5403886d684f3 0xc041668d0f0542 0x6145f4427f875e 0x26641448be8830b)) (q (w 0x152c09b84ed032a 0x10f453e85cb0a9a 0x1b9413b8d0e854b 0x91a13bc75d0e8a) (w 0xc5c47d42478c3e 0x2e609b80b8854f 0x24241be87c11239 0x2282160c43d121a))) (q (q (w 0x1a640bc8c89075e 0xa4444642cd8a9a 0xb6e43d88910b9a 0x3ce216fc1371f5d) (w 0x3ca442a42e98d36 0x1762177c0d311e6 0x4dc0c242f3914a 0x616480886d1cba)) (q (w 0x341c17784912095 0x1f7438b87890f2e 0x61434c868f0fbe 0xb7c42a42fb89da) (w 0x16842d28fd5033a 0x67470f8eee833b 0x17b42f0823f0f6a 0x13b40c282fb1522)))) (q (q (q (w 0x4dc06c891a830b 0x10c4069885481b3 0x27920cec3af1aea 0xebc4f242fb8d32) (w 0xc5e6c88be88623 0xcc61ed879f12cd 0x5d218bca91062d 0x7ac6e441758022)) (q (w 0xd060d98d2c83d7 0x36a21a4c65f11f5 0x1c8c1e04373870e 0xe5e334803a8707) (w 0xd021decf4b1331 0x2c9a1a0c255079a 0x24cc48089b3075e 0xf3e30783088797))) (q (q (w 0x20f21edc12106a9 0x24942fa81df0c1e 0x2a441ed8e9e87bf 0xc9c5e3834687c7) (w 0x36a415f8f970c82 0x95425482e71762 0xd042708ce4864f 0x2044259812107e7)) (q (w 0x166c1938255090a 0x121448782c1123a 0xfde704864c8583 0x1cdc5fc43f98242) (w 0x5141fb43fb9312 0x20a4795857d14ba 0x6541fd84851316 0x10ec1ab823487ef))))) (q (q (q (q (w 0x27343878a511e36 0x1a747cb8a5c846b 0xf541d283ab05f2 0xafc1ab828707a2) (w 0x2f241738bb11b52 0x8d44c588c707ee 0x29444ea87550f3e 0x273438787111382)) (q (w 0x95400086630be2 0xec160819507f6 0x1a8405d873087ef 0x1384463899d04c2) (w 0xea41a3809906ae 0x34b467283af0756 0xd5453d83cd0682 0x198c25483f70242))) (q (q (w 0x65412a8001090a 0x10aa05dc03b0582 0xee40c9855d0aae 0x2bb45fc869f076e) (w 0x180448e86990b36 0x2274482891b11d2 0x198c2f8890f1222 0x34fc13183828583)) (q (w 0x10cc3ad874307aa 0x10c45e083ab0752 0x2674481830106c2 0x6545fc859b118e) (w 0xd561d78430868f 0x6541a3898b11ea 0xe0e2cd8bf8868f 0xfec1a38927126a)))) (q (q (q (w 0x17c405d82c1032a 0xafc7fb83ec8177 0xb9c12a82511b52 0x123c246900a84a3) (w 0xc409b89db0b26 0x16fc276819504a2 0x15ec4a4905d00fe 0x2ee01d80bb0012)) (q (w 0x10d404f826b1585 0xc9c35886b31022 0x2d144c3843d0fe2 0x227412a86630be2) (w 0x9ae1dc83b70d32 0xd04672832709c1 0xb0612a81211d42 0x1d5440889c11fb5))) (q (q (w 0x9ac21e83d1064e 0x20d419b82c1168a 0x3802135c91b090a 0x215c7ea8a491b6a) (w 0x247434c826b0c1e 0xf6c11a426b9236 0xe8211ac195075e 0x212c17c860f0bda)) (q (w 0xb061ab83711cde 0x1d42e48327016d 0x1d612a82c5057e 0x1a843878a510581) (w 0xb241738d1d1412 0xb411a89b300ea 0x1214000826b032a 0x3ad205bc0bb0076))))))))) (q (q (q (q (q (q (q (q (w 0x1c6435886b30f7a 0xbf416582cf13aa 0x3f6c82b8ac30e22 0x10f403c8811013e) (w 0x183c41a83091462 0x9ae44e89110cc6 0x9ac42b8fd50a35 0x23a4300891d0d32)) (q (w 0x2ec2f889051236 0x123c2c8426b816e 0x1e5c3078a091cba 0x11bc3a788490e2a) (w 0x24cc48089b30796 0x1c5c05042c1832a 0x6743e684f31002 0x22644818855030a))) (q (q (w 0x6541b8836101a6 0x21540778ff08143 0x10c41e888991206 0x2f020c2c1950bda) (w 0x6140698301079e 0xb040ca86630142 0x61630788588143 0x24d41fa86e9106e)) (q (w 0x65416080a111d6 0x2ec2f880b704d6 0x252426c89808143 0xec05d80a103a6) (w 0xe0c48140a18006 0xdc460240b791ea 0x2ee4bd883d1b1a 0x4841468253145d)))) (q (q (q (w 0x34b42e082250592 0x41643388e6f1b52 0x68c1f1425384aa 0x156c4e087f90c62) (w 0x297c3aa87570ac6 0x20f405d83711a1a 0x25f434c83af04a6 0x24344b882550952)) (q (w 0x169c318425392f6 0x141c3fc893f0dae 0x1d5c0998431086a 0xebc1168a5f15da) (w 0x25f434c876f207e 0x22bc12988f306c2 0x9ae4bd890d12e2 0xa146c3df1c59))) (q (q (w 0x284492828d04d6 0x8d401d40a18076 0x55a160c9b304d7 0x10f20abc4c70ace) (w 0x1dbc4ad42fd823e 0x2484484895911de 0xd1e46087de864f 0x128c5348f3b0935)) (q (w 0xe545d58711089e 0xe5627681951412 0x1534180836113cd 0x387424f43cf94fa) (w 0x1ee41d5904687b7 0x1d742a3826704d2 0x241c40787ab0136 0x2641ed84a30996))))) (q (q (q (q (w 0x22640988135072a 0xb7c7d788f511ee 0xf7e2768195079e 0x23ba1f6c54d05bd) (w 0xec1d782350862 0x24241e2895912b6 0x117465b43c59242 0xedc19b836f02c2)) (q (w 0x166c644829f0d3e 0x55c2a1890f11da 0x246c44e866312d2 0xdf42cd86d082af) (w 0xfde21e889d121e 0x20d419b8ea11689 0x295442b83f7018a 0x17c40ab843d09da))) (q (q (w 0x241448e891b0d32 0x24ca0abc0a1078a 0xf3446442c18582 0x39e411a84a91f66) (w 0x105c12a8fe1153e 0xea1e6c0010076 0x3ebc04c81210682 0x9a21fbc54d072a)) (q (w 0xec33083e31386 0x1ce430788290bda 0x262c463899d1096 0x9a633185f104d6) (w 0x24d441b8d750309 0x11341fb8269124e 0x6541e6843d09da 0x2841e281570582)))) (q (q (q (w 0x9a604c8422830b 0x1c5450489cd1406 0x65448083cb0e9e 0x5843f087d2879b) (w 0xfde42583e38ad6 0xfdc1aa83e3106d 0x25a420b804307ea 0xc041b08a7287c7)) (q (w 0x6541ef819d1206 0x37449a43df89da 0x37621e83df11d6 0x55c0ca83cd07c6) (w 0x55e05083c5030a 0x34e20c2ca3b0b85 0x9ac4ad43c58442 0x55e0ab800287bf))) (q (q (w 0xf8e54885ed07dd 0x185468789d70d5d 0x1a64341867d0592 0x343c5d286ae87f7) (w 0x20043fe875d13aa 0xebc1fd86490d8e 0x94c01d43fb8d32 0x94e0ab89250006)) (q (w 0x40fc602811f12b9 0x2844a5897d075e 0x94c4798361121a 0xc0ab892512f6) (w 0x20bc307833c823f 0x26844a4415786ea 0x94e050811f02ae 0x2c12483af05f5)))))) (q (q (q (q (q (w 0x242bd807f0b7e 0x1654734400b83ce 0x1ce42ea806f106a 0x15ec0e981df0016) (w 0x2524265828d0012 0x94c01880a102ae 0x100c805400b823e 0x113c24e849b0132)) (q (w 0x241449989db2026 0xa34276800b08aa 0x252405081570996 0x15ec1298031026e) (w 0x2e001811f0012 0x1be01d823518fd 0x2564477835512b5 0x47e0058cea8143))) (q (q (w 0x2c08f806f07bd 0x23f41aa89ac80df 0x2c0378ceb032a 0x28400586c10cba) (w 0x2c0378ceb032a 0xdf2037c00b050a 0x2dc2050c54312d2 0xa441ab8337175a)) (q (w 0x245c487803b0142 0x2d1c6f2411f9236 0x190c55742359b52 0x94e6e2807d015e) (w 0x2dc419b428d8076 0x13b421e42fb86ae 0x2b9c4ea868f127a 0xbec1ea87550eb2)))) (q (q (q (w 0x204448e82d30d32 0xb403e82530bb6 0x246c48b811f0076 0x47e037800b121a) (w 0xd0217dc0991755 0x1d5404c89c118da 0xcf60ca83d50d42 0x10f21a0c26b1359)) (q (w 0xa442a1854d12d2 0xcf4169881d06eb 0xf7c1ab823487bf 0x1904557423584aa) (w 0x1f411a83df815e 0x2c16083410076 0xa4211ac11f00de 0x17041ab8ac307f2))) (q (q (w 0x26405980b11162 0xb1414589528163 0x206c16980b1155e 0x1f41ef825512ee) (w 0x8d44bd896f0076 0x212a058c06f0016 0xcf41ab837116e2 0xb4160882905a6)) (q (w 0xd04135803b04a6 0x2c03780b1023e 0x19945f38e6e846b 0x275434886c705f2) (w 0x1d5c3ac8ae70ff2 0xebc34c8d0f0eaa 0x176c40d897d05a6 0x25dc01d807d04a6))))) (q (q (q (q (w 0x47c058823512f6 0x1c6a058c06f0016 0x208c350871f059e 0xeac1d480af0132) (w 0x18a4218803b0402 0x22ec4c88c0d1356 0x2c2f888fd122e 0x47e058806f090a)) (q (w 0x246c3008291121d 0x9f44e642018142 0x1f8c3ef87171412 0x1a8211ac3010daa) (w 0xd745398bc104d2 0xa841d583a9046a 0xc040ca85f105a6 0x40b478882a4846b))) (q (q (w 0x262421e84ed05be 0x802134c9010602 0x1bc058811f079a 0x292c5df901284fb) (w 0x27404d81310b32 0xe547d786d10f3e 0x25a421e8a7d120e 0x139444c8043096e)) (q (w 0x12142f883611392 0xa42152c201032a 0x20743c382c185fa 0x28dc47a42fd901e) (w 0x201421e83cf026e 0x270451d89cd0242 0x1a843aa875b0132 0xa9417e82d307aa)))) (q (q (q (w 0x19ca152c201032a 0x4842628855023a 0x13b47d783db19ce 0x10c0ed843d14fa) (w 0xd5c1b08c3b1392 0x48463942fd832a 0xd064b488050086 0xf3c16f829111e9)) (q (w 0x2bc17e8341087a 0x8040ca827d054a 0x2c4037811f0076 0x1e1c1b082c08403) (w 0x25ec4bb896f11e6 0x2c4037800b0402 0x9f61848bc08403 0x93a148c3cd1235))) (q (q (w 0xba2127c969082e 0x63c29680250aa2 0x4dc7568d550326 0x93c21e84ed1812) (w 0x1d544e0873d14de 0x12142f882d307aa 0x8143e142a5913a 0x258c6288a910b2a)) (q (w 0x100c21e84ed026e 0x371424f8275089e 0xa9440884c9015e 0xa4447486010076) (w 0x1bc0588201023e 0x168c0988bbe854b 0x292c02e89cd2026 0x26c3aa87571382))))))) (q (q (q (q (q (q (w 0xeb46c78d35013a 0xb4c1278855087a 0xd842728899019a 0xb060ca8291090a) (w 0x10c2b8830104f9 0x168c5df427d92d2 0x4c4525805d2026 0x27404d87550eae)) (q (w 0xeb46c789cb07de 0x334407885505a6 0x10f480681951132 0x65424282c104fa) (w 0x258c0ce890280bb 0x283c21e840309da 0x17401d80af04ea 0x47c14882a5032a))) (q (q (w 0x17610080b100de 0x93c39e895d1cf5 0x25dc16983d50eaa 0x40fc4be411f91e6) (w 0x206c057827512ba 0x23cc1b0803b023e 0x80402e890d12f6 0x176005806f0162)) (q (w 0x1be02e800b0291 0x2c6037810300b9 0x1f9c3fb8357001d 0x1f7c5738e6f0eba) (w 0x40b434783af05f2 0x1f42ed8b2f12b6 0x188432e803b12b2 0x242bd800b09da)))) (q (q (q (w 0x20f2007c06f00ba 0x3c2fa896110e6 0x3e058805d03be 0x1974597831112b5) (w 0x242bd8621032a 0x1bc0078031050a 0x6ca007c05d0016 0x9540578b7106f2)) (q (w 0x283482e8d790076 0x1e240578c7080df 0x164c3a1803b089e 0x272409b89db1cf6) (w 0x924276806f0062 0x1fc2df8e2d141a 0x17400481e70af6 0x31440940b1801e))) (q (q (w 0x2c7df803b04a6 0x40e02e80b1001e 0x47e40887391069 0xe473d8af10bcd) (w 0xc418080090af6 0x150c20882f28073 0x132405783db093e 0x47c0ca803b0072)) (q (w 0x40c0188137100e 0x78c2bd81d309da 0x17400481df03b2 0xe6058800f090a) (w 0xe44b087391079 0x1740ef800f0162 0x76c2a182fa801f 0x128c3e9403992d2))))) (q (q (q (q (w 0x105c01cc03902c2 0x20dc1f6843d12d2 0x249c00c88eb07ea 0x2a244828455124a) (w 0x1c3c35684068033 0x17616f8a0314e6 0x23ac180824f087a 0x249454480190002)) (q (w 0x200cc90508aa 0x3b0c3db40b1801e 0x40b43a2823f1862 0x3a244f287df0766) (w 0xc418089350d32 0x13b454484850162 0x24bc00c80090af6 0x249422a89051266))) (q (q (w 0x17c400788a11252 0x2312005c0030016 0x9541f9400f8166 0x2c6338803a8033) (w 0xea03ec07d0075 0x170479f410384a2 0x2e208fc03b04aa 0x1cf403882671996)) (q (w 0xf4c15087550322 0x6401d41618602 0x3143e188128033 0x1f2c022419d83a6) (w 0x2a447dd85908367 0x9143e241db921a 0x1cf43a48a13074a 0x91608e81c08403)))) (q (q (q (w 0x7ea01ac0350089 0x389401d41fb85a6 0x94e16a86c684a3 0x10f40d98349064d) (w 0x20041b0854d0eba 0xec3a88aed1ce6 0x31141d789a50d32 0x2c7f3830b0c2e)) (q (w 0xb24766819884ab 0x18b421d41999a1e 0x1d5c3a48a4b0ff2 0x140a13ac3af0eaa) (w 0x3c8c032842f08be 0x1fdc6148b290b8a 0x1d3c3a487971476 0x26dc13a81990796))) (q (q (w 0x2c4bd8ee5032a 0x246c4d983af090a 0xdf40bc41998076 0x1ac213ec89d087a) (w 0x17143d189d51872 0x198c36287650c92 0x166c34f855d0aae 0x186c05386d88523)) (q (w 0x28ec4ea85c50d62 0xb2414887ff0ffa 0x166c34f85570cc6 0x28ec3b285c4814f) (w 0xf543ab875b0ff2 0xee42ab855d014e 0x1804576869f076e 0x198c2cd827d0366)))))) (q (q (q (q (q (w 0xec34c889d1222 0x2c48e890d122a 0x29e12a8199090a 0x165425e83a71865) (w 0x212c4378b0f0236 0xa1c4658bb907b6 0xb84276844d193e 0x3c9c05584a90592)) (q (w 0x3b34059843d0bd6 0x6cc37580071ea2 0x1e7cd897d008a 0x284c69e82630f89) (w 0x1c5c3a286e51412 0x10c41d583a90602 0x1e643d5827084c7 0x8043aa427184c6))) (q (q (w 0x8061b086a107aa 0x20a405788151569 0x104c1158261059e 0x165c36c86b50aba) (w 0x98c13887f10b32 0xeac09082010592 0xd842188bc10752 0x1c06e89030602)) (q (w 0x3e6c4ce88c70076 0x664005897d134e 0x2ea003c0a704aa 0x1f4421e82cd0162) (w 0x2ee1d78485008a 0xa4c643836f182d 0x9d457688f700c6 0x26dc52383551882)))) (q (q (q (w 0xebc34c81950b36 0x1d542fd87b081bb 0x23cc1b0876f045a 0x3741d7869912ea) (w 0x66400580070176 0x36c2003c0a704aa 0xa1c06087170592 0x1a643a88c411002)) (q (w 0x94a053c03b075e 0x39fc21d87490fee 0xebc45980a905f2 0x20fc1b7836b06ae) (w 0x39fa054c98906e2 0x2dfc48c40bb875e 0x22d46db86551156 0x1e9c05d82c91d9a))) (q (q (w 0xd5c1b8883f0152 0x29c2d0869904aa 0x92401d835511ea 0x26244c5800b12de) (w 0x2a63318007121e 0x1ac481086190e05 0x1d243fc89d50d8e 0x34343aa87570eb2)) (q (w 0x29c2d0859f0152 0x1a64331896f0492 0x243c4c583af1312 0x1e00580071306) (w 0xea054cc890cf1 0x19e2060c00b0972 0x153421e80c101ba 0x3fa434c83af0152))))) (q (q (q (q (w 0x2c6e48ad10016 0x2c0038feb000e 0x219c3078842800f 0x99c04d81cc8153) (w 0x1ea409281230f22 0x30611586d50e62 0x5a206ec0631b05 0x10f4090832508ae)) (q (w 0x3d4c4e681238132 0x24744e0897d1e82 0x1b43b341258c1e 0x302c567843d0a86) (w 0x198c307884b024a 0x12540bd4125898e 0x37dc09082310226 0x2ebc464845708b2))) (q (q (w 0x27042ee8325093e 0x363c3aa82870132 0x60c26383d3161e 0x44e39c8829005a) (w 0x5ec60b81211111 0x6ac0d6810b0102 0x26c60b40818306 0x27043a4906b0746)) (q (w 0x2cc42ca80810e0a 0x1a0c1418651092a 0x44c16482cb1cea 0xdbc42587391052) (w 0x26741ab836b06e2 0x24744378183098e 0x4ea040c03b005a 0x84437c8e9d02a2)))) (q (q (q (w 0x1a6c3df844f12fa 0xa1c0318325133e 0xe8c04c801b060a 0x1d24525906b06fe) (w 0xf441f787551382 0x60c21889030102 0x195409285ed10de 0x24744638c450076)) (q (w 0x1c33189b30016 0x1f92040c00b15a2 0x27043a48baf140a 0x392405780da8217) (w 0xc8c73a86830422 0x42c3aa8d0f0592 0x36e01684c710da 0x305c345806b0b25))) (q (q (w 0x1fe403383a30d8e 0x302033ca51152a 0xb2c03387570e1e 0x1a0c1028649104e) (w 0x65405d82c90646 0xda41b680db12f6 0x230c4cc866306ae 0x11bc48084c7075e)) (q (w 0x3f1a033c03b1092 0x1fe43aa8a4b0e92 0x40bc09140c18eae 0x25ec0ca8ff11e36) (w 0x19c68687551382 0x269448d80811092 0x4002033c00b000e 0x200438b870b017a)))))))) (q (q (q (q (q (w 0x125459885950d96 0xb2434186490ca2 0x209c0c180c11a6a 0x19c307873910da) (w 0x246c4d283af098e 0x19e00380810016 0x10f205ec0fd07a1 0x1b145ac85950ada)) (q (w 0x1d5c3ac87f913aa 0x10f475081768183 0x1fe436285950ada 0x1ac43f887e90e2e) (w 0xf541648e750c2a 0x20d440c86490182 0x3062638699066e 0x10f4328814502c9))) (q (q (w 0xb2427384ed0d06 0x18044868c7514aa 0x183c42b84c70d32 0x2f206dc7391022) (w 0x36c40c80fd8c92 0x131c060860f0bda 0x1a64003800b0c2e 0x29a060c08100ce)) (q (w 0x20f459881950b2a 0x20e426383fb0a86 0x198c1b888430cbe 0x40840ca8630814f) (w 0x10d410887030346 0x27542e786b109b2 0x11b42e987490ff2 0x1d642ca85070bca)))) (q (q (q (w 0x2f42a187550eae 0x29c0888d0d15da 0xebc34c86630b72 0x36e60083fa814f) (w 0x131c4d7821b045d 0x1b24236859501b6 0x343c3ab87f90d8e 0xdac1d786990cc6)) (q (w 0x253c60b410b86de 0xe8c6cd80630526 0x18ba089c9a9039a 0x367c090851f1e42) (w 0x200438b8e9f0b6e 0x150c32486510d8e 0xfec34180db0d0a 0xb241ab83af0d32))) (q (q (w 0x1c5c37281128247 0x87410f86908227 0x1b24236829d196e 0x44c3ef88010d8e) (w 0x42c09184c709b2 0x29c1d786990cc6 0x2c00380810182 0x42e033836f06d6)) (q (w 0x87417f86d907e1 0xe8435884d92042 0x1d244ea80db1352 0x16542368b311382) (w 0x150c28387550eb2 0x4446868aed017a 0xebc053860f0216 0x2c03386990182))))) (q (q (q (q (w 0x10f2033c081000e 0x1ce407840a78ae2 0x196c33c88430176 0xb456e87af0126) (w 0xd5c1b0837102e6 0xb64df8ff51fd2 0x1e6c0ca81830b59 0x10d438184092042)) (q (w 0x1d244ea86b10cca 0x1d543ac85e508da 0x343457680bd0a0e 0x37241d7802d0222) (w 0x2040338fe90d32 0x1e00580070b72 0x1c22a402d926a 0x4cc0318bd680cf))) (q (q (w 0x7341d28bb70d8a 0x1b943cb87f70396 0x1f7c3ee8ae70e2e 0xd9460b40638b36) (w 0x2edc358808180d6 0x294454a89d5074a 0xe92060c70f0e22 0x14e437284192076)) (q (w 0x23b436285431002 0x10bc3b2410b8b36 0x2eda089c5c50b86 0x292c69f83a50102) (w 0x1eac3cf87450dca 0xc0458d83b30762 0x10bc38140818b36 0x2042e285c308d2)))) (q (q (w 0x73409080990216 0x17fc2f980c10396 0x13cc27580630d22 0x22c1d883b309ce) (w 0x6cc47583011636 0x22842cd82cd087a 0x42434c89051252 0x24b401d865b0cbe)) (q (w 0x24cc0168067124a 0x1b2033c00b000e 0x10f42b688a51136 0x31f4347885909da) (w 0x294454a87d90ff2 0x1b64998699120a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15503646784),(1,114),(2,710640149700285549333606301718),(3,9150449814914673672223),(4,1761313),(5,136354945564703),(7,8855369496720516964464),(8,98967590600851),(9,657604719695413264),(10,164713282907300581937537245383196120678425),(11,9150512885651294593079),(12,1040444775902396560),(17,1117024659453141020),(19,1121523315909451977),(21,569517707961641409315949715604),(22,9150449819865831440415),(23,114852565094406978030247963),(24,12214255649),(25,1581239),(26,69521167660138610362884193),(27,113810863366283),(28,38385860193550224352057757945970286618),(29,174),(30,1121523863517569184),(31,284755831075917299109211815967),(32,517287690242628605853346771535619414253600),(33,14564114486),(34,1035928528602734689),(35,11879653521),(36,1013428127349866653),(37,954876934013198478),(38,8296436495377361965758123587502114),(39,20463052497357493135641591433841684413486945476630),(40,104580053358461655569883162),(41,1693472765024043064),(42,6509830169),(43,594245979606659892016111157279),(44,309515236545769524621889232925),(45,75264229494205337832972438),(46,20106906138682655983248190103999471642),(47,123709890822174),(48,67797768039999964398932169738355474454),(49,277626578289396584992366900060826532368057391879766034),(51,9150449814916821155871),(52,47151501575752748586229782),(54,567632198980612539515695134304596409409600),(55,8523404682182683713569),(56,124824800856404757194203143),(57,106113409409163),(58,72846303955385601953751174),(59,4575161866133491146774),(60,123709487816849),(61,67703388042617239539802134),(62,1117024664487215287),(63,123158187687969),(65,2028369718219765427300904573444102),(66,11812552870),(67,131955221004312),(68,9187514495383337705639),(69,309521584070553929409513275418),(70,1950089428668399638),(71,1080987069697228833),(73,1080987615492989040),(75,1013429227599626264),(80,9150625515233054761018),(81,123157181997089),(82,23575307942155871548686342),(83,123709622001750),(84,8892366595144202551320),(85,1085463728604979335),(86,15100993671),(88,12282175623),(91,554652147082306064256919134234),(92,93695994163116321102151711),(93,3732416490908575270331898757644319),(94,37783211994006760236449824),(95,309514329630174497402702397472),(97,4888575735318684794046332956573725),(98,123708950945945),(99,114910240563337),(100,123709487775768),(101,12987192428367037726752),(102,1013409982253522998),(103,7708108006276379231926934898696224),(105,123707273224246),(106,1013428127551463581),(107,304924905316223672993002545130166567788569),(108,614080523592995309232350035999),(109,40047557459937898337490874703765004320),(110,3689583028863454478351),(112,9150598484287764537398),(113,126456790638765),(114,596758434082319724361089867919),(115,1282428976984032725543442498211747406125645841),(116,3833751785436357697108280883798040),(117,1121528813870391503),(119,436943330585774325228765961568513371095055),(120,1035907086716248113),(121,136904701427881),(122,58493050060618718108806181376839909402),(124,131951596724248),(126,71633467020638500919115808),(127,123155772538913),(128,8302007726701180100761),(129,1085494516071473297),(130,1282433060372415482019929133871607916181839898),(131,1598832848935682120),(132,126457663193152),(135,118207701319704),(136,309521584070535900715809177632),(137,63145469517484062153555043572781842464),(143,1040432681274392710),(156,12618009843415447429145),(164,131954281152545),(165,931005871208527255603281461304),(166,8486511176441534398497),(167,1013428677173059741),(170,106112536551457),(171,8892258490609593229343),(172,247603725516224686323537100806),(173,1008911880117420065),(174,1950076232918024206),(175,14228750536),(176,10505680474750054669412210551738883693013318754322),(177,27808651527870649867649038),(179,309514329630174497402702463008),(181,1013428677307007133),(182,1069616768191759401598297776150),(184,13893214353),(185,131956831862838),(186,8264952087524081270817),(188,20771641890456881210710186934908764192),(190,85766269517857),(191,123709286916303),(194,1932097572630626336),(197,126457662865432),(203,14942272559708702466054),(205,37783101264017565484982304),(206,8302025738899659399201),(207,968386083359498375),(208,1967611635298177712997310776205334),(210,7969961830322858557586),(211,777520042916010807289908232247),(215,8855365002467409272865),(216,1039942173161127325876206632990),(218,1121520016166494365),(219,127005942538418),(221,136905372598441),(223,67704089045920786837405718),(226,113813010046991),(228,1080987066341130273),(234,75264524664630714949877933),(237,12766155791090414207007),(242,8302003213202793668761),(244,85772108693537),(245,1035927981598810170),(246,5030423856781267796783771928715319),(247,1072109273214080734491128037431),(248,69521130730605173451858054),(249,9187518993483057954984),(250,83572547919905),(251,1008911879848984609),(252,30829084315358019092299782),(253,4169401060404111015953),(263,1035951072483074081),(266,72846525437937515333279914),(272,91819019944070),(273,100617260679225),(274,98416089710726),(275,124804368777350),(277,14905419600110310195234),(281,1035951073423523873),(282,1416180786877588074113071163425686114246422020467892412433),(283,9187564043225642967215),(285,8265006116423945207841),(286,113809252540446),(287,23757373539),(289,8892344074952009580701),(290,66498779238543056822280332),(291,9187564043225038971025),(292,123151745015835),(293,5050916748231637524401333480923281),(295,127008694264015),(296,114363102445713),(299,111829918476949987696984103),(300,130872713745144500380434487),(301,69823804979453883109982342),(302,819738701105192983),(303,1035927981128999046),(307,1823976541990764550),(308,2765597333179099013348426263001501005607338015),(309,571983611118188938019704406047),(310,37783396492999085485949016),(311,8302030243050049241230),(314,6510963002542203947807878729392159),(315,8782592878151301594139630334378006),(316,127006478434358),(317,75264635363109005894017224),(319,37361029557394780168056576227783341733437218488351),(320,34231515423619814515075923824446013471),(321,128102769434758),(322,16107815002),(324,14315123814493904920648),(326,74962256293717612290302097),(327,1121528813870358728),(331,98967859069096),(333,14315123814493300858897),(336,284745856294081232413839851546),(339,126457663111222),(340,1035927981665935533),(341,105565801316529),(344,13892952209),(346,1121528812729393357),(347,792352958149339777467081490464),(348,16926990841650492131721241),(349,8707899145068306055345),(350,4482947376886669760739649415938182),(364,8265109703064537874528),(365,614090802119094926869317025822),(367,284753715345052498620269723679),(372,252563344724350982228952563718),(373,12282290311),(375,856722515978014329132726796319),(376,1121528811319795872),(385,9664471073),(387,1121528813467205789),(388,1013393482733314071),(389,126457662414941),(391,136903627563161),(394,72539792432453599763890207),(395,554644289064492082165188911126),(396,3752530530693246216296961308573718),(397,131955220553821),(399,1116976274834137118),(400,39880734472562630194254859648266141724),(401,1085491219147391136),(402,1085491219147604110),(404,3914940843157395123115444261830678),(405,1085497266461483153),(406,74961038556369229336289311),(408,560826717775408353645572435615541914681376),(412,1013430876330533017),(414,38385170492553433296406812990801969183),(415,1059735010793124028277760385050),(419,1670871199909281824),(421,37781108803955435071840278),(422,24832032869),(423,114859537981668596111482906),(433,8892344041415361306654),(441,9187518980838405824665),(442,571990864525631769989467275296),(443,869290946961055897),(448,8855301925680386932766),(449,37782510941178460310331418),(452,594269555984914069065441632368),(458,34396107108226992084263570341009547278),(459,106113409425438),(460,36572035410388216220696601),(461,67706303038051334840655903),(462,72542633514826559015665803),(477,1121530462734835865),(478,206724829847640),(480,93702598165047054264844328),(481,75262753488934623635546142),(482,69823804979453880693768326),(492,869290946692645017),(494,8486367044206531452959),(496,614064202946775497104503005216),(497,58034195018417962018398230),(500,13652184952592550117426),(501,1085494515534733454),(502,2454456317570696583682623694700575),(506,299616248301339463385859964953),(507,72845787487097130348150808),(511,96722920871096011880398878),(512,136904298930380),(514,29319845736440270149992480),(525,69520835123292142592843802),(526,309520072913274905323253260317),(534,16108011550),(536,299616248522722925113529073690),(539,1121528813870317745),(541,94905288935630121780789279),(542,1753174),(544,8855446081008154804368),(545,136903225057464),(548,284754017687187866718277197846),(549,1080969473349779489),(550,299616249482075199291347124249),(552,118211392749703),(553,3579060206902305873945),(554,105557411487771),(557,1288115257482665998),(562,113259899052056),(565,309514329630138465305336471574),(567,37783174906860529969782809),(570,72846303995931744575815833),(575,123157450194977),(576,117659959230487),(579,871614364352427296577523671066),(585,5050916748228279694518374927654944),(586,123709622419609),(587,1121528813870358744),(594,212942008510136900825406062598),(596,132502896615590),(598,1080987069696835665),(605,1837523629186318408),(609,1121528814205788361),(615,614056042660604113809916182558),(616,1116976276981882910),(619,1085494517279613073),(622,83569393745953),(624,113259563843727),(625,1008923428546789520),(635,1121528813870129327),(637,136903762043084),(640,85768417001505),(642,9187564043223227007144),(645,1121528813870252205),(646,106115221422225),(650,83569394008097),(651,1117015863091757145),(659,819754099772031030),(660,1769969634775760968),(664,1085491220020125856),(665,1040453024387555530),(666,136903761952921),(672,995413729243398294),(675,1751918947952836614),(684,15052993577442018426905),(690,297135835857889432578000748568),(694,9150670551779957727439),(700,1121528813467697312),(701,14362001441),(703,37782326473739374294351901),(706,1121523314298642585),(707,74961702814824861019668632),(718,29079742750146929419105613692732178458),(728,106115489857681),(733,284745856257174233466464870422),(741,1117015858930720855),(742,1116998272918429726),(744,66497856869814173953056908),(751,1884387),(758,12886179901),(764,1085473624812920889),(770,16624574865262352122691598),(774,27506087995559712257204246),(775,132506251927705),(776,8301904116411758010391),(779,15436726330),(782,13282160193960348811304),(785,131955221250102),(789,1117015867454496920),(798,1008912432020783137),(807,1639371844329504812),(812,131957301805228),(820,869290945887281182),(822,126457662898204),(828,16108011610),(832,72846303995931194484441226),(836,34760011924706101771321366),(838,1121528813937500377),(847,36574286124867380446691360),(849,1008892084478025759),(852,16443408564),(859,11806749441829015871520),(864,136355548954703),(870,14942272545964605792262),(871,8486466158039661658246),(872,19109721485375914416294164928947044384),(873,9187564043224904753297),(877,15089887040847405711394),(878,14362787926),(879,309521584070576447955929595929),(880,10551929453568162258958),(881,1670888794243072032),(882,3547451),(883,37782916774058281973399612),(884,37783396492986988307603485),(885,824254950284402785),(886,123155772309537),(887,37783396492984790827851801),(888,9187311809207695777850),(890,72845455409661261185933454),(894,1121528813870227632),(897,4132561611054912176172),(899,309514329630138468605683499040),(900,3514653),(902,55915217504139753480732694),(905,2535600816705977789725482202652727),(906,3514655),(907,3547423),(910,14351814606019314769930),(912,136355549659256),(915,252569994259103259348777099270),(916,215511796072526),(917,537320987417808517285672173590),(919,1860004240370647054),(921,103367400765086945107173401),(924,123708950913169),(926,3383607),(928,3449143),(930,3547447),(932,3383611),(933,106390084321065885076029457),(936,14020088512500852293692),(937,1121531011081502901),(942,3547457),(943,3187043),(944,1121528813869990061),(945,9187564043226314358990),(946,7707625169460437396075983185518664),(947,1013428677374443677),(950,3219811),(951,96718677800160054364004384),(952,7121289988699447361689),(953,30226244894692669982834698),(954,1008902535140999201),(955,8357145113593232685493246939848736),(956,8783303496237146274366720655712288),(957,1121520016837714127),(958,113808983597131),(959,1085484072322023622),(960,4612208486017445355549),(962,284755528881373903497283764246),(964,3514711),(971,3514715),(974,80273610948638),(979,1035945575932354699),(983,1080990364205138054),(989,1121528813870309583),(996,1400971),(998,114852565094406981922807837),(999,3579064710499651502097),(1001,114363102503110),(1004,3416435),(1005,3449203),(1008,132505379938511),(1013,13893157003),(1014,1080969473349263390),(1017,11585118278274758623261),(1020,3416445),(1021,11806208973589243494429),(1026,1040449725315334286),(1033,105563317993505),(1042,1085491220020134100),(1045,810744701695393960),(1056,9187491980133442781341),(1059,123709823328401),(1063,69823399137573463825432678),(1064,438268557303517604303000043549),(1069,869298643206906003),(1077,1121520016233332893),(1082,98967590625448),(1086,338961118208069118379056693912029861502998),(1088,4340886311299181682536833895104542),(1098,1035945575999725773),(1099,58337312412494697623429178),(1103,80273610948666),(1105,864771402066083904),(1108,927821796849270862),(1109,101167352111273),(1110,1085466477988216974),(1112,80273610948698),(1114,1008886590141939808),(1115,8486511165991677288498),(1118,5050916748228279694518374927663136),(1119,1121530463808970977),(1124,98967590600828),(1125,810744151738220686),(1126,9187473962985214902432),(1128,27505276271257128777539606),(1129,136904768422068),(1131,136905372475561),(1132,12618090910408166268950),(1133,11585483105583132950578),(1134,136904768463029),(1135,11806713413031996907552),(1136,3691774919419057713945379395207200),(1137,9187347845152077373612),(1138,9187564034978970435768),(1139,105563586428961),(1144,9187491977384999256209),(1151,98967926169768),(1155,12987052816778589241376),(1157,1080990366487117992),(1161,1121520015696437393),(1164,98967590600871),(1167,616566985868155845438965407888),(1173,1121523864255864985),(1176,1121520013012082833),(1180,1013430876934668495),(1186,1441253589946597408),(1187,1040449725315334290),(1188,1085473072976502815),(1192,1040455223813529757),(1195,1121520016233693344),(1198,963870381855465495),(1199,1085497266461335697),(1201,26297162157928485549760538),(1204,127008090284239),(1205,1445719259778662482),(1206,113256207982670),(1209,1121523315238363340),(1212,1085473624813707417),(1216,8892344067805116891281),(1223,12953460881),(1225,1121523315909517519),(1226,968387731083411591),(1227,9187564043223428407471),(1229,554644290282125825760641146902),(1232,1085494517682331793),(1233,94906284942713212645924888),(1243,2535585955985303143781221217329166),(1244,126453434687504),(1247,16108011694),(1248,3383583),(1254,10551947470165694996502),(1255,10469466139),(1256,113813212225681),(1258,3449209),(1264,26599578134303431016497166),(1265,113812742193227),(1268,126450682552347),(1269,13023838195441448722446),(1270,13909362977973501091862),(1271,15436054641),(1272,1080943081916342302),(1275,9150666051479267893455),(1276,972895730972352647),(1281,86441553801713007995387935),(1284,10551947470165694996494),(1285,15975443353523980795952),(1286,123158188392481),(1289,11437526296992653131814),(1290,123617277192009961460531234),(1294,10551974489564368805902),(1297,1121528814205984944),(1302,1121523864993988761),(1303,19647258394216945615552526),(1304,36574286205931623916429337),(1306,1085491219751624864),(1307,12987016787981636984849),(1309,3514721),(1317,3383643),(1320,3416379),(1321,2580767),(1322,37783211917454912755327005),(1323,80273610948732),(1324,1040449725382910154),(1328,2629943),(1329,2398324453952576544793),(1330,2810167),(1332,3449175),(1335,3383639),(1339,869290946961080477),(1342,9150593984536427307062),(1344,1121530462063755417),(1347,16107814942),(1349,131955221332032),(1351,1085473625686343855),(1352,10469236763),(1354,3416411),(1368,8892123369431062618246),(1369,15436726302),(1377,19647110820264355939139598),(1380,972895731307700371),(1381,118211795427475),(1384,16108011644),(1387,132505715417264),(1388,72543814295617704243101838),(1389,15033663581),(1390,1080990368299081867),(1395,3383667),(1396,3039553),(1398,37783211921949166198521888),(1399,2332704912893443004169322554933270),(1405,16107815036),(1408,13872496542762679066649),(1409,136347294523422),(1413,80273879416966),(1416,2535581004225145997741678519263246),(1417,1085473625417785500),(1421,309521584070553912365539541018),(1422,14020088509751603503133),(1423,864791192133902366),(1427,11585073225236054728730),(1428,12987070831177367224352),(1432,1085491220020134095),(1435,1040449725315375251),(1440,1040449725315760270),(1444,616564265231213465769741877280),(1451,9187559539076260069576),(1454,9187559539076595622088),(1457,106115020226720),(1459,136904768684244),(1460,123709555318944),(1462,123708548317340),(1464,69823103863554299089068166),(1467,1292586425544015904),(1468,3579078226246335963158),(1471,100617461899411),(1477,1121520016703504534),(1478,16926990841650492131688462),(1480,8855450584058294812829),(1481,8486322025257252274310),(1482,1121523315305160857),(1484,1121528813870252208),(1488,27808651491856696322809878),(1492,29319698112917294823981078),(1493,29319698112917294823981070),(1497,131956831944768),(1498,1040449725517127830),(1500,29319845736440270149648410),(1501,1562812850090295378),(1503,23576857725373137717116934),(1504,16926990841650492131721238),(1506,1121523315976560841),(1510,896312544523829383),(1512,37782916774043986778521632),(1513,309517654397557380915957006361),(1519,118761685926023),(1521,8486466158589753508040),(1522,1121530462130856089),(1524,27808651527870649867649046),(1529,1013416031648391321),(1531,8486497688185728516296),(1532,29319845736435318991872026),(1533,132506990543021),(1535,75264118786712700137881800),(1540,10551929453568162258970),(1542,131948911779867),(1543,11812552846),(1546,106115020071065),(1547,3689583026114675408906),(1548,1040455772629491847),(1549,1121530463808970968),(1550,8486466158589753491531),(1551,284753715345052483775252078606),(1556,12765561280205473407007),(1558,75264118786712700272099528),(1559,1013428126947156118),(1560,11437373169657520209951),(1562,710635919714376543991970873366),(1569,1049465169229775018),(1570,15436726396),(1573,1085491219214500000),(1577,1121515068766748853),(1582,309514329630138468605683433504),(1588,15435964446),(1598,940939013525403965817992208413),(1600,13872496542763148582935),(1605,136903694680181),(1606,114859759342597481028821024),(1619,1085463728604979342),(1624,11806353092076122865689),(1626,2398324453952106733582),(1629,11806208973589042167833),(1631,1085473625417654417),(1640,29319845686869884500394006),(1648,1666466566462398514),(1652,132505111232683),(1653,16107814970),(1654,7708187232019566117512123920121888),(1659,12765561280206010277919),(1663,136904768725208),(1665,136905372664009),(1666,869296444452053046),(1668,8486479672687237652682),(1670,11806479192865622130720),(1671,11806479192865622065184),(1672,16711819465),(1675,16443408573),(1679,27808651527885493341773846),(1680,16174686381),(1681,576949579437753854169768378502),(1682,11584893080700599877643),(1683,111834013960417611940257874),(1689,7121276475151517745308),(1692,1040455773166624934),(1693,111829918476942290041921591),(1695,11437499272096421175334),(1697,1044962121573064870),(1704,3579082724898160984081),(1718,98967590600734),(1720,98967590600762),(1722,37783396492986989851140125),(1728,64475265903537215234865257122017591328),(1732,51133398073373),(1733,16174686353),(1734,1116976276981891161),(1739,859185701154617269142688104474),(1740,136903627759817),(1742,1013428677642551452),(1743,14832705692),(1749,100059182260251),(1758,1117024664621359272),(1759,6510321694),(1760,1080982122162995230),(1761,1121523315976298665),(1762,1013423729169260689),(1763,34760011924705551143452694),(1764,16108011578),(1768,1117015867252736089),(1771,7932964726946336424000),(1773,1080981022584717456),(1776,8597218685024632193230),(1780,37783396492999085485940824),(1781,869298643206905886),(1783,1121502422503882782),(1784,34760233285634986286137366),(1786,1121520015226929305),(1795,7600761199081552486428),(1796,116010759012502),(1799,8707854109072032374924),(1800,74961665804228828026634297),(1801,111612242813070),(1803,105563586494497),(1809,37781108803955435071840270),(1810,936862535235526801),(1811,932341339932188702),(1817,136904701386921),(1822,15436726362),(1823,9187564044322738634842),(1824,7600851288121161212048),(1825,819740354534367366),(1831,458075596825053846703043764238),(1833,124806650757288),(1842,1013430876934512797),(1843,85222285762590),(1844,299616249518986732075724759071),(1849,309521584070576447957808676896),(1850,1085495068646301872),(1851,1040437628540108969),(1852,113812742463627),(1853,11437499272096421175318),(1859,8523368657784717828230),(1863,132502292406414),(1868,16174817457),(1869,86441553675610017862246425),(1870,104576326557677776622018591),(1871,1288115257482666006),(1872,117657945194519),(1874,1008885483583037465),(1876,1035926881885814886),(1879,11806208974138932191257),(1880,11585897383967863488556),(1883,1035911484024561697),(1889,123617129618052973334986786),(1891,1288112508703596570),(1892,927847086018904097),(1897,1121530463808970936),(1898,1121530462734844057),(1901,5050877131127955068161976922505360),(1905,684596627222290455),(1906,136347495702621),(1909,37781108803954885181751310),(1911,12765664863547799822362),(1913,8597218666330316988586),(1914,123158188490785),(1917,27381252195),(1918,932341891634348167),(1920,11812520078),(1922,3579078221848289452046),(1930,8265010643115799937057),(1931,1013430876330533009),(1932,1121530462734917785),(1933,309512515282083774287235506198),(1935,11806208971389213605905),(1938,1121528813870096557),(1944,96218878451854),(1945,824254950418817166),(1946,1121530462130839705),(1952,157238484533262),(1958,1121528813870317752),(1964,13893034119),(1967,1121515068766724249),(1971,111829881506892948957519927),(1974,12618550336945597931607),(1975,1085495066498539680),(1983,702611022107893777),(1985,98967590600794),(1986,9150512885652569923662),(1987,136347495161883),(1993,13892722831),(1996,684600475647664158),(1997,8321753115),(1998,963853891463290969),(2003,113812339654689),(2006,869298643206905946),(2007,284753715345052498618726211606),(2010,1121515068766822581),(2013,123155772055610),(2017,8486322025807343861928),(2018,963853889651286074),(2023,123159127580768),(2024,11585046203638290464813),(2026,85770296336442),(2027,83572548124705),(2035,126458871267424),(2036,136355549855864),(2037,131956832206944),(2040,309512515282083774287235506190),(2042,16108011726),(2045,131956429406304),(2055,1400667868462891030),(2060,127005875323022),(2061,15503646887),(2063,13892706443),(2067,127558852821175),(2068,1035919732711039073),(2070,284755831075894781111074963487),(2074,127005942538390),(2076,62870636662092568835793031),(2079,309519768837001462063827255318),(2080,67705454100474793426346016),(2094,123158188458017),(2098,15033147422),(2102,2535585955985303265378411156332566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2387277 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13b421e85410ad9 0x2eec2c9408189ce 0xc9422784570102 0x72c0e681210132) (w 0xb434c806d0e1e 0x19c49384551266 0x1c0058bb30212 0xd3c231870280db)) (q (w 0x10942ad86c51852 0x2cc43b388370b2a 0x1abc42c85430c1e 0x2a543fc89d518fa) (w 0x1a64387871114a2 0x320441b40c1898e 0x21643c9860f13aa 0x115c0408d750b26))) (q (q (w 0x48404c8325089e 0x17cc06081cb039a 0xb434c890500da 0x1154496865b1266) (w 0x2ecc0848067124e 0x1c49280070016 0x3bc39740078006 0x17b442b83d10eaa)) (q (w 0x3d2016c91d113a 0x1c3c4e08a950f3e 0x2cc01a40678b36 0x1b6c0304035808a) (w 0x11ac3be8ba080db 0x7c471240818b36 0x132c05780df2072 0x3fac7f3803b05ce)))) (q (q (q (w 0x74c005905d141a 0x30600381e70012 0x3fd40ab865f0151 0x3ada077c1df03b2) (w 0x3d607783dd0e72 0x204c42284c91301 0x1ce44a4410b83a6 0x48c39c844a8247)) (q (w 0x3d432d803b0216 0x77c00580c101de 0x40a449340c1800e 0xb9c6538c4b01be) (w 0x2524265803b015e 0x3044998bb30212 0x1e005800703a6 0x256c4148f9b0f9d))) (q (q (w 0xb441ea40c19316 0x3ccc46540df86ba 0x15cc24b40ef9e62 0x340c0af40f5851e) (w 0x48e2b98d028217 0x288a092c3851155 0xebc1ab869701fa 0x240c7a68c1b046e)) (q (w 0x23946f040fd8086 0x1a5c540413b8d7e 0x12428885b682cb 0x184429d85d316d2) (w 0x53c02441698242 0x1260b48e9f040e 0x53e132821903f1 0x2042024c56f0091))))) (q (q (q (q (w 0x338429d41779262 0x6661c985771502 0x39ec0c6814f0689 0x66441c414f8602) (w 0x48409b8127087a 0xf120ccc9090602 0x282441a41a3844e 0x20142bb809904ba)) (q (w 0x4dc093843d12d2 0x15a442741ab8242 0x1c9a0d6c5f112d2 0x13a4213802508ce) (w 0xef429585c70b86 0x1e7c05c826513c2 0x27044ea874114d2 0x4dc3708b8d0e22))) (q (q (w 0x28ec51b40258602 0x53c05287430173 0xd12052c18d0322 0x7e00e801f201e) (w 0x1fe41d98fd10d8d 0x2e343878ec314a2 0x1f641f4418d839e 0x73c0c6870f0f6e)) (q (w 0x81c298418d8602 0x5e448141b392a2 0x22644808a7d11e6 0x26aa0ecc5b90066) (w 0x30220efc97707da 0x7c4578005014a 0x121401282df0132 0x9a2002c301026e)))) (q (q (q (w 0x77c00285cb0a9a 0x16e4019843d03b2 0xe44224005890a 0x25a460689ab07ea) (w 0x2e43ee401f882e 0x139c81686951036 0x12144028bb5015e 0x9601d89690a86)) (q (w 0xe609f81430345 0x2d0452c80af0881 0x1a644bd40a592d2 0x1f644e6869112fa) (w 0xd143a1873f0e2a 0x39dc6de8d430482 0xe431580a50c86 0xec73c80250242))) (q (q (w 0x10c2ed8301003e 0x144b4841713ee 0x162dc85f10066 0x245c00fcde91239) (w 0x1448d890d0142 0x2b6c5bb40058b72 0xa012c5b91d3e 0x166c4814005800a)) (q (w 0x23cc6d584ed1772 0x10f42dc803314fa 0x20f41b3804e814b 0x2a440ca854d12f2) (w 0xcc17283291f0e 0xec027c1370b72 0x2e621e8005014a 0x128c01d82e50de9)))))) (q (q (q (q (q (w 0x29bc04c879f0b8e 0x28427688d913c2 0x29409b80b9121a 0x142dc8033087a) (w 0x1dfc31a832a814b 0x143c006825b016a 0x20145da894708a2 0x3620b89690066)) (q (w 0x1a641b389ed1601 0x25ec41e897d016b 0x166c1b383f68173 0x6545d08bc11dca) (w 0x1a0401c844f0172 0x34090802500e6 0x10c1808543082e 0x294002803312d2))) (q (q (w 0x1f8423a85888287 0x25a456b8bb50a1e 0x25e40ca80b883b3 0x76409080250652) (w 0x142dc814305ca 0x2944b480430a86 0xd9c00a40258066 0x2de442b8979106a)) (q (w 0xec17281d90242 0x244444e891b121a 0x25a42a18043004a 0x142dc8033014a) (w 0x36ac05b40058006 0x16e401988ef11e6 0x2554136895a802b 0x654390831b17f2)))) (q (q (q (w 0x362012c005050a 0x1cc0f640a58a9a 0x14ec5ef813f1152 0x256c7c2808b09ce) (w 0xc6c5fc895912aa 0x942a180a5087a 0xa1400a81950602 0x960028ceb000a)) (q (w 0x212a052c25d0171 0x1e5c51d8839090e 0x654194833f024e 0xcfa052c033014a) (w 0x25e45488adb030a 0x29617285b9014a 0x363428b81950705 0x252a05bc5b91f0a))) (q (q (w 0x73402885c50916 0x48438a87971476 0x2a4456d8329067e 0x2942a180b712f2) (w 0x542dc804f087a 0xec01282e5000a 0x1464bc8a90809f 0x166c34c8bf907c2)) (q (w 0x246c4868909123a 0xec00a8025009e 0x240a002c003000a 0x5642a84ed1aea) (w 0x23cc4b480e1087a 0x10c474890111ea 0x1d140b640258066 0x20f42aa83671cf6))))) (q (q (q (q (w 0x25f41a58861018a 0x25bc027c1370602 0x141c08340a592f6 0x10a42f0823f08c2) (w 0x258c816860d1a3e 0x2de0ca84ed05be 0xc042428137014a 0x20fc16c8bb481c3)) (q (w 0x262481683f509ce 0x176c127896f0492 0x10f420b89f71cf2 0x12142f8830101c2) (w 0x50e00280250076 0xce4062859500d1 0x20d4377891c80d3 0x10f409b84ed00d2))) (q (q (w 0x246c486890f049e 0x1a600280250286 0x3e1c1248195009d 0x25ba027c1370652) (w 0x30bc0874143849e 0xca4090812703b2 0x10f420b8143032a 0xb940028025009e)) (q (w 0x10f2012c03b00d2 0x20d4548844d049e 0x243c191820d040e 0xb94012891b121a) (w 0xc01d800500d2 0xc0402e80d8804b 0x1b0400b404f832a 0xc2404b8bc107ea)))) (q (q (q (w 0x25441038e6503ca 0x15c418440178602 0xd2c57d405d82d2 0x10f400b802300ba) (w 0xa141808195009e 0x147fd80330c46 0x5e0128ceb004a 0x25e44c586e910c5)) (q (w 0x26241fa803b107e 0xcc47a896f0492 0x52034c017000a 0x3b1a00ac033019a) (w 0x139c400853b0e2e 0x10f44818d750f9a 0x36ac0668855002a 0xcc021890111e6))) (q (q (w 0xfac456401580d2 0x634103809916c6 0x25f419486991522 0x22bc4b8803b05ca) (w 0x17c409b80d9009e 0x540348017004a 0x27c03c881a809f 0x1a641a5818d10c2)) (q (w 0x252c4bd897d00ba 0xc042f888af12e2 0xb9402e832880f3 0x10f403c81950076) (w 0x940348015009e 0x3f545f44015802e 0x28c441a89791522 0x23a4486813709da))))))) (q (q (q (q (q (q (w 0x132012c6990066 0x193c33f87c70c2a 0x1b242318649053e 0x1fe44ea85910d8a) (w 0x3a7c3878711152a 0x1740d98a911faa 0x247434c8025087a 0x23a4487803b05ca)) (q (w 0x244444e891b121a 0xcc00b8663002a 0x1202002c003000a 0x3bbc8368a4b0662) (w 0x240c4b4859b087a 0x10c47a88f31b56 0x5601980050076 0x1d140388191029d))) (q (q (w 0x153c3d5879f1752 0x218460a883d0196 0x206c7c18059096e 0x22bc4b8897712fa) (w 0x266a00bc1370602 0x41b47ce88c9182a 0x5e09b801705be 0x962148107047d)) (q (w 0x258c81684610a0e 0x13b416f807b1a3e 0x5c4b7824912fe 0x4dc43e82e305ae) (w 0x57200bc301087a 0x171c0ca87ab04ba 0x1744008404d9756 0x30d443182d710b6)))) (q (q (q (w 0x20fc5048e23024e 0x1344b782491316 0x2cc25181a3166e 0x1f4c23d84770132) (w 0x6b42a185771cf2 0x25a420b89731b32 0x17c400a8301002e 0xcc01d8e33090a)) (q (w 0x30546b84015800a 0x13b47e2831706ee 0x243421e8137037e 0x13e487803311d2) (w 0x26459489eb1069 0x36640d685430aee 0x243c48e804f12d2 0x38cc00a890d11d2))) (q (q (w 0x5600280330076 0x347c34b8f190901 0x13b442a85a50f02 0xcc47980cd1206) (w 0x6d41a58860809f 0xc0409b80b712fa 0x10f424285f1009e 0x13e00280151326)) (q (w 0x2a4442b8d8917d1 0x23a40da84ed026e 0x264c21e804f121a 0x560028033002a) (w 0x20e4031839302c9 0x65409781270332 0x12b2027c8a70602 0x13c43e8cd105c6))))) (q (q (q (q (w 0xc6c5fc895b002e 0xec01986231ff6 0x236a00bc285032a 0x1654528895b1cca) (w 0x347c2a1870f091a 0xb7c50189630c1a 0xc040ca84ed026e 0xb1c27081a4809f)) (q (w 0xa1c1208fb51bea 0xe941a281f3074e 0x1d0417182d7164e 0x1c3c3888c3514a2) (w 0x10f42b7804900ba 0x6541808017009e 0xcc31182850be2 0x1400a803b1c66))) (q (q (w 0x240a00ac01519d6 0x5e47a88f320da 0x54024c4f70075 0x15fa002c003000a) (w 0x11fc0ba40158b4a 0xf9c16e82e305ae 0x3eb43b8406383a6 0x3cc4162824d1232)) (q (w 0x55428a82e3015e 0x20aa034c1d312de 0x30541ec817505c6 0x2362038c1d314ee) (w 0xd5c6e88c3114ca 0x4dc034806300e2 0xc418080090af6 0x7b437640698066)))) (q (q (q (w 0x1a435181c9065a 0x243a034c0330062 0x24340508917003e 0xec00280691236) (w 0xe6c1eb882a803f 0xe4c1c8838b1e2a 0x141e4801f00c6 0x1324137401f8076)) (q (w 0x8a034c0af1e2e 0x3f5c40d80c503ae 0xc7414a8c168047 0xe9474e806504ca) (w 0x2a540e88e7b164e 0x178438b87450dca 0x23646f8878b0f06 0x15ec09b85430e56))) (q (q (w 0x65401883010012 0x1e60e9816a80cb 0x1e42ca8e690659 0x15ec0e980650ba6) (w 0x1ee01980310012 0x75c41a80c510ad 0x8a04bc81103ba 0xec034809700f6)) (q (w 0x8e002801f03a6 0x3dfa04fc1b51521 0x2332050c81b036a 0x174c03c81e90726) (w 0x25c01180a100ca 0x74c01d801f00d2 0x236200fc0050066 0xd5c3c48aef0b7a)))))) (q (q (q (q (q (w 0x242bd8063067e 0x654011c0330062 0x15ec0198031026e 0x55417182850012) (w 0x1401d8ceb1ff6 0x39a439040a1803e 0xa1403285d30b2a 0xc4004857b03a6)) (q (w 0x1400f80a10066 0x165418c88cc8167 0xa140ca80650ba6 0xc409b81d30166) (w 0x14004857b0066 0x225a050c0a1003e 0x20d442b83d9182a 0x2ce0e981dd03ae))) (q (q (w 0x7e00f80a119d5 0x21b2050c0630075 0x3c941df86150296 0xa1c73b882b1ede) (w 0x2944593839f0306 0x39ec0f7873f0fe2 0xf945b18357074e 0xc0401d82e500c6)) (q (w 0xcc018813703a6 0x7c00280090af6 0x1374038803a816f 0x2dc48780718a02) (w 0xacc07240b7800a 0x39dc15f82c31056 0x1cfc528839f050e 0xf9c1d383571cf6)))) (q (q (q (w 0xec17283e516c6 0x65434440cb8602 0x3660628860819b 0x3344be8fd71dd6) (w 0xbd42ca826f0132 0x28d419185d50a86 0x15ec09b81d3098e 0xcc01883010012)) (q (w 0x4dc0e980ca819b 0x242bd80330062 0x32e05b801f000a 0x74c04b82f50645) (w 0x312c26c8810812f 0x32c01d82e50166 0x140e9801f016e 0x2f345c940058006))) (q (q (w 0xf64754401f8942 0x2ce60a837703fe 0x2de00281950cf1 0x20466884b71371) (w 0x2cc2cd8843024e 0x2ce32d89a7116e 0x265442283890f5d 0x5cc7fa8121024e)) (q (w 0x1b6c2ac40cb8066 0x170c42282650762 0x4fc4db8605069e 0x117c52887f90f3e) (w 0x27040338099001e 0x2f046688ba10e1e 0x21a406581cb0102 0x26444d6859b00b2))))) (q (q (q (q (w 0x38c56e80b31176 0x5cc1808feb1fea 0x1dca059c6790066 0x29442f084611a4a) (w 0x152c816860d1a3e 0xb7c276870f0a8a 0x2cc21e81371812 0x121401981730602)) (q (w 0x2dc7f586791fea 0x2ce01d8003000a 0x65400182e30045 0x140aa89bf0cf2) (w 0xc4004857b026e 0x147f580330166 0x146028825c8047 0x2ce26580af0de9))) (q (q (w 0x2a3a028c03300a1 0xb9446b88e31f5a 0x38c54889790172 0x8c0ca800500a2) (w 0x16470340518006 0x31144bc82090b8a 0x253c453883912da 0x3a412e40b78836)) (q (w 0xcc56d8ee512f2 0x17142a18089024e 0x2dc37a84a30b8e 0x34fc1ab8a8f07ce) (w 0x9041d2874d0e82 0x26416182c5050e 0x1c5451d843d039a 0xca419f8137024e)))) (q (q (q (w 0x8c17280330602 0x1460018051000a 0x2de02880331b55 0x2e60198005054d) (w 0x14ec54785131a2d 0x10c17288e30d7a 0x158425240cb8066 0x2ee400d809b01da)) (q (w 0x19c27381cd0116 0x166c09085230a76 0x39cc2fc869e8037 0x226400d890280cf) (w 0x48406589010086 0x1a2c1d2401b8066 0x29443fc806b0eca 0x12c438784eb0ee6))) (q (q (w 0x72c68f8ba1096a 0x240c00d859b08d6 0x2e424280b3101e 0x8c172866311e6) (w 0x2dc02888f701c6 0x3bf200dc0050066 0x5ec4778ab10052 0xf1c2d583351aa2)) (q (w 0x215417289031626 0x32fc4078a8f12f2 0x48424080331a0a 0x6c21e80170066) (w 0x14407180230086 0xc05b8033000a 0xa6124801b8076 0x20c1d3810d0351)))))))) (q (q (q (q (q (q (q (w 0x26241b28e1106b6 0x1c740448d3f0de6 0x26c27e856b0e82 0xe9440e87e10e9a) (w 0xa1c12080b30dea 0xb0c1628fe710c6 0x10f441f809912f2 0x4bc0998127039a)) (q (w 0xca43848715026e 0x25fc00282e5067e 0xcc47a83011166 0xec01480230036) (w 0x2cc232401b8006 0x20ac0a68775071e 0xb9403180e316c6 0xec014c03303a6))) (q (q (w 0x6c011800503c2 0x3a940598fce80a3 0x260c01982e50052 0x1400d80510076) (w 0x146e4801b8046 0xa634c8b1c8047 0x159448e86990225 0x170c22f842f09fe)) (q (w 0x3eec0ed8f050b1e 0x1fe43cf890d1522 0x116c38789c1152a 0x198c001890f1222) (w 0x20d44bc8857026e 0x8c01988e9024e 0x2472028c01b0076 0x16445df84630052)))) (q (q (q (w 0x1e7c3d08a4b0ff2 0x246c4868fbb0b8a 0x128c3f0856b0112 0x71c04d86f5058a) (w 0x25e442b80510132 0x49c097843d106a 0x23a444e81370266 0x204432f8003121e)) (q (w 0xec30b82e50166 0xcc0118005122a 0x238c48d40298036 0x1b141d38699151e) (w 0x128c34186490d96 0x243448e859b0b8a 0x1c3c4e087f90f3e 0x8c1728003121e))) (q (q (w 0x1400d803b03d6 0x13ec04440518066 0x1d141a183671236 0x166c21e85c50f56) (w 0x25e448e88352082 0x12f4120890d1d3e 0x26437a82c50946 0xb940148051039e)) (q (w 0x23a400286170076 0x8c00d890f0066 0x6e00d890f00e2 0x3722011c4190579) (w 0x8c29e4029800a 0x174c08084c102fe 0x10f403485710bae 0x6c09b83090c22))))) (q (q (q (q (w 0x1401981730242 0x2c9c1d38bf28047 0x2a443878a511216 0x8341ec80c51d3e) (w 0x3fa2028c0050036 0x35454840638732 0x1a9c5ab40698036 0x366413d856f1216)) (q (w 0x1a4194806305ba 0x144180801b0192 0xa400280e30046 0x65403180f880d3) (w 0x6c2dc80e1014a 0x1dca031c301000a 0x118403585070852 0x347c4b183a5069a))) (q (q (w 0x13b452887d90c1a 0x72c33c870f05be 0x1a421e8063013e 0xa400d830100a2) (w 0x8c00280e3090a 0xec002803302e6 0x8e0028ff50006 0xb9473a8ce91de5)) (q (w 0xa601d84c70066 0x14600280230036 0x18e02880050c2d 0x6c002804f1c79) (w 0x6541728328809f 0x1402e8e3d0076 0x13c21e405d8036 0xcc03182a700ba)))) (q (q (q (w 0xc0118051000a 0x1ec5b68b5c8047 0x19403c8d9d0ba6 0x146e489bf0cf2) (w 0xcc01181d30036 0x25a027c0051fea 0x146011801b019a 0x174c1f382431a65)) (q (w 0xec03282e501c6 0x13c02886171c7a 0x8c00281d30036 0x29a002c0030066) (w 0x232a00dc309026e 0x3cc42868b6304e6 0x8e05782e3058a 0x204448e874b122d))) (q (q (w 0x1d2c449404f921a 0x1464418809111a 0x9b44488e330785 0x29dc44089690a86) (w 0x1fe463e884d0cd2 0x1e7c3d086e51496 0x8c4f880510f56 0x223432d888b0076)) (q (w 0x224c44180330006 0xf6436f882c8047 0x238c6b683a71122 0xf9c5b183e506ae) (w 0x17601d80e305ca 0x1db41d3823f099d 0x13dc172872907ca 0x18e2f886631126)))))) (q (q (q (q (q (w 0x1cc05a80391059 0x1ba4426800d0242 0x15340bc400d9106 0x21c4242800d087a) (w 0x36002888310f2 0xad4368892b1f31 0x22443dd861f087a 0x1742f88063001a)) (q (w 0x220c43884850602 0x1443c80231126 0x1444290650006 0x36002803310ee) (w 0x8e00680051565 0x3401cc005150d 0x19c4bc84d0801b 0x2c0c374803b109a))) (q (q (w 0x224c44190651122 0x176006800510f2 0x187c7b7803d0a09 0x174442403d85e2) (w 0x8c002800d007a 0x1443b400d8006 0x1342006c033001a 0x22440f6826d03fe)) (q (w 0x3dc07d8dc08047 0x389c2998b370382 0x2b6422b87d308f6 0x22044b4841712e6) (w 0x7fc1018deb13e2 0x222c01d88850066 0x25ca01ec88d0cb6 0x28ec21e805113a2)))) (q (q (q (w 0x1fcc2bf874f09da 0x8c719803d109a 0xec44588931b7e 0x223418088830cb6) (w 0x340028879110a 0xf66cc81ac8047 0x8e00180230071 0x2c0c268906500cd)) (q (w 0x37aa01cc8931122 0xe44718a8f11ae 0x8c172800d03fe 0xe6002803b01c6) (w 0x14642686e91105 0x1fdc676405d9126 0xe7c3a787491476 0xe4c5898fc3050e))) (q (q (w 0x16ac1da805d1122 0xc0401c884d0426 0x2cc4498879001a 0x8c559803b05ca) (w 0xe60018033000a 0x13441b390650d3d 0x20b444788911606 0x8c00681ff0092)) (q (w 0x2242006c0050072 0x21e4006888f00ba 0x8c01c8049000a 0x8e14c8702801b) (w 0xe6425873312f9 0x1ac202ec8ad0075 0xc0434c8d3f04ae 0x14006888480c7))))) (q (q (q (q (w 0x18e0318002801b 0xc1c2bc8b6d00bd 0x140148ab280cf 0x131c15a89568053) (w 0x20b4518843c80d3 0x7b454380c501aa 0x21e44498b031106 0x144478891111a)) (q (w 0x1c6145803a80d7 0xea039cdc50075 0x2b7401d40799a46 0x20e709803a80f7) (w 0xea044c7a70075 0x135c01d408b9b86 0x27e465803a812f 0xea052cb710075))) (q (q (w 0xe7401d40a79a4e 0x2d6743803a815f 0xea05bc2150075 0x1bac01d40b98952) (w 0x32e2ce803a8193 0xea066cc190075 0xaa401d40d58da6 0x38e48f803a81c3)) (q (w 0xea072c9970075 0x2ac01d40e9848e 0x3b60f5803a8157 0xea07bc3730075) (w 0x3c01d40b38166 0x3be077803a801f 0xea07cc1250075 0x390401d407580ea)))) (q (q (q (w 0x7e00f803a81f7 0xea01ac0350075 0x257c01d40fd81fa 0xee19e803a8203) (w 0x34ea083c0090af5 0x16ac58d410d9606 0x21344498801005e 0x20b41d3839704b2)) (q (w 0xc0c02a898f0b62 0x18f2017c30103a6 0xe4c6f780ff077e 0x2841ab802f1122) (w 0x340028879110a 0x3d9c001400d8006 0x3443b402f8bb6 0x1ac006c0050066))) (q (q (w 0x213400a889280ab 0x220c0da86dd09da 0xc044458055049e 0x22340018a870cb6) (w 0x34002803310f2 0x1fc402985d280ab 0xe9c269825900be 0xf9c1f28c4b06ae)) (q (w 0x21e402a800d1d32 0x81c0284053800a 0x344498b0300a6 0x223c002889110f2) (w 0x1240144051800a 0x21dc006805500a2 0x8aa002c033000a 0x1c4c083400d832e))))))) (q (q (q (q (q (q (w 0xebc441906515da 0x21e4014cb031126 0x224419d85cd10f6 0xce0018005000e) (w 0x1cf457389d500c5 0x224c3b787550eb2 0x173443d888b10f2 0x12619d8005000e)) (q (w 0xc8c3078d8b03e9 0x31a44468ab31f4e 0xcc02481d310f6 0x20e2019c005000e) (w 0x2242024c85d0c1e 0xce0198005000e 0x166c028c19b0541 0xebc32d867913d2))) (q (q (w 0xc544f780051766 0x147f58bb3085a 0x199c62e40539b92 0x2ecc0f3842c80ab) (w 0x14e02980051fd6 0x269a031c0051765 0xc54528865b0876 0x65418081cb0e1e)) (q (w 0x144c5ab406b8cf2 0x1b746cc8b8b04f6 0x1ac09081370036 0xcc029833b085a) (w 0x6e7fa8dc900c6 0x21e40be81e302ed 0x21040ce406b83a6 0x3e9a07fc1d30143)))) (q (q (q (w 0xcc02980050142 0x6e7fa801b03a6 0x14e002806b1209 0x67a00dc01b0005) (w 0x2b2c44f806b8832 0xee404e81588143 0x3abc78f8a1d191a 0x63c3ae87170ff2)) (q (w 0x33443d587a10326 0x43e093859b0b8a 0x116480f87c9003d 0x132c0878810803f) (w 0x2414488889d0946 0x3e4c747410f800a 0x25410b81b8824b 0x14ec1978e43024a))) (q (q (w 0x45c35384f50d7a 0x27e412f8d71113e 0x49c1f1810f0376 0x57c050883506be) (w 0x2414487833b09f6 0x243443c891d000a 0x115c15d8682812b 0x252050c651097a)) (q (w 0xcec09180ed003e 0x256019801b0142 0x163404c840313c5 0x29bc52581cf0a5a) (w 0x3b63d5879f0e2e 0x9442a3829b1021 0x113c6e3802b0816 0x22740af811d17c6))))) (q (q (q (q (w 0xae25189151222 0xe346b8865317f5 0x1714251802b0376 0x3b46818193031e) (w 0x3f142a2831717d2 0x6fc2cd84ed0a86 0x25436e8137121a 0x243c48e88790142)) (q (w 0xae019801b0676 0x256565806b14ad 0x212c087c35f0571 0x24d444980951f36) (w 0x375c2284095800a 0x1d543bb41179146 0x268c41e87490b36 0x3f4208ec46f107e))) (q (q (w 0x26da092c7030e92 0x22c445a83af0132 0x1ac08b8b0b0f3a 0x322c089406b9596) (w 0x2f043fc879f06ae 0x3a6c093870f1382 0x249422a88370b36 0x4740028929124e)) (q (w 0x11a409241138602 0x59c5e987550abe 0xebc1af8cb10e0e 0x22146df8883105a) (w 0x254035811310f6 0x48c27d815f09fa 0xac1808663000a 0x7c019801b0142)))) (q (q (q (w 0x13b408240958676 0x224c4d3897d1f36 0x41b449241058602 0x294c21d4113924e) (w 0x4dc08941179406 0x1a9c71f411390f6 0x20f429a86bd0d7e 0x38669080e0823b)) (q (w 0x20f429a811d0215 0x11bc81f8357022e 0x102085c301026e 0x1d2451d87550fee) (w 0x12c401140418e9e 0x202462e8bd1096a 0x2dc62181010592 0x1e12011c2870cc6))) (q (q (w 0x1b742a185350902 0x57c27e8022816f 0xe7c05b8d031692 0x221483288830082) (w 0x44c1d780e10216 0x28404a86dd020a 0x6c242833b000a 0x8e01583010066)) (q (w 0x20d47e2812d037d 0xae487833b0dba 0x1e2c1af812d0119 0xa01cc0391096) (w 0x362c05940238046 0x140118a0d011b 0x1122011c01b0676 0x25643d8925026e)))))) (q (q (q (q (q (w 0x1d3c09b87151d3d 0x273c6cf8b2700be 0x2414016890c8167 0x2e2a016ca91000a) (w 0x2cc5e086dd0242 0x1af41ab802d0602 0x17b4548851d0a22 0x340c02f876702be)) (q (w 0x100459886630676 0x131c050895703a6 0x14019801b0046 0x2403440238006) (w 0x14084402d83a6 0x3114020843a80d3 0x3f9c5598e3d0616 0xcc30b830100d2))) (q (q (w 0x8c00282330046 0xd7c096903e8167 0x2ce0598002816f 0x4061e88a611861) (w 0x69a082c02300d1 0x19ec3aa873d0e92 0x144c1ab86b907a2 0x30b441284cd11ca)) (q (w 0x15bc0918bf717fe 0x2a432f80488213 0x2a609b834a8093 0x1b7405b80491566) (w 0xc0462283af0212 0xcc19d81050c2e 0xc05980230036 0x54183866c820b)))) (q (q (q (w 0x311471e830109da 0x74c08380230c2e 0xcc00d80b3020a 0x153416d401b8006) (w 0x8e36e8891110a 0x25a42a182db1109 0x6c00580228067 0xcec01980050676)) (q (w 0x8e002801b0016 0x6c019c00b150d 0xca011c023000a 0x8c00d824f000a) (w 0x434574876e8047 0xcec36e88831126 0x2c43c887b1122 0x8e01180050036))) (q (q (w 0x224458f80291121 0x1f6c0d840298676 0x224c08683af0e26 0x2c7c08388831122) (w 0x21e443d833b1122 0x8c002801b0016 0xa6014887a8047 0x492019c1111125)) (q (w 0x1d54283856308da 0xebc08880bd15da 0x20b44498b030ede 0xc0444886630c1e) (w 0xf041148eb08167 0x8413387250e5a 0x61c39e87491426 0x16ec21887550312))))) (q (q (q (q (w 0x2cc42683ad0ff6 0xc0443888910be2 0x136404b85868043 0x25e00481d303ea) (w 0x25c307836311cd 0x21ec014802103a6 0xcec4488b1f10f2 0x8c002801b0016)) (q (w 0x3db45ca400b8006 0x25a47fd402181e6 0x20fc005801b0aee 0x144938249021e) (w 0x2492011c90f0602 0xa60028905005e 0x394a059c6250ea5 0x2e547a68c1b0666))) (q (q (w 0x4dc0d088350a86 0x242443c807f08a6 0x6c0028905121e 0x28541e940f38016) (w 0x1514257866f0976 0x37c36885c50a96 0x1d743cf807f0b36 0x16343cc8a4b01bf)) (q (w 0x2474486859b09da 0x24444828917121e 0x6c2f88005113a 0x4260898934820b) (w 0xfe449803f12f9 0x184278819b02c1 0x1eac3ef827f0d2a 0x9dc1ac835d0f16)))) (q (q (q (w 0x220c457895d0202 0xcec36e897712e2 0xd1a030c3af0602 0x166c017888d0336) (w 0x1b742f88061022e 0xebc2ed83010676 0x221408b896e821b 0x1b74084803f021a)) (q (w 0x4362ed83010676 0x29bc37081c50a59 0x17143d5879f0e2e 0x2fa40c98773095e) (w 0x1af2089c485026e 0x35c41c686bf0166 0x4e441a85350042 0x24344b986dd09da))) (q (q (w 0x6c005833b121e 0x2bc30486468043 0x1f2401b84590fd6 0x1e2c53780de806f) (w 0x243c48e890d0042 0x22744888905122e 0x1b7424285f1000a 0xcec00d800b12e6)) (q (w 0x4dc27680768043 0x3d7a03bc89312fa 0x20f47c180b38a6a 0x1b9c0cd805481bf) (w 0x45c442888d20ca 0xebc05b80df09da 0x2c002810900ee 0x2cc00840558602))))))))) (q (q (q (q (q (q (q (q (w 0x57c02a823b20ba 0x18fc04580cd178a 0x2c4b986dd089e 0x6c32c80370676) (w 0x37a01bc021000a 0x3cd202ac97d016e 0xe44c540cd8a6a 0x2dc08b882c8073)) (q (w 0x1a9c02a80cd0072 0x2f14323815f10ea 0x196408681090116 0xcec4b986dd090a) (w 0x84002800b0602 0x27a010c01b006e 0x12c29a8b950166 0x84506905d1f26))) (q (q (w 0x2c00d8005006e 0x15c0ca80508043 0x2a2c543831b0502 0x141428ffb15f6) (w 0x12e010803799d6 0x12a028c1e7150d 0x860028021011e 0x33440e7809d0d99)) (q (w 0xee411588790356 0xd743ae871707a6 0x7ec16987ab06b2 0x20442cd804f096e) (w 0x245c487891d121a 0x1444e8911120a 0x12e005801b0676 0x13e00283811109)))) (q (q (q (w 0x15dc04c84a30099 0xf452c80230a86 0x2c00d833b12d2 0x18413f8efa8047) (w 0x25c44be896f115e 0xf619d86dd12ee 0x26744d682351051 0xc4c01e8117118e)) (q (w 0x42404582f7052e 0x13c01186dd021a 0x6c2f8833b000a 0x115c242800b0d56) (w 0x840b8804b0602 0x840028171141a 0x1360028a8a8043 0xdc02680511ff5))) (q (q (w 0x1bc2010c02100a3 0xac29a8f4d172a 0x2c01087bb056a 0x419424940558036) (w 0x8fc01f810b110a 0x1408487290eda 0xad424286630be2 0x8400587bb0dba)) (q (w 0x154180833b0036 0x6c00280e9141a 0x6f202ac00b0042 0x2e6429081c101a2) (w 0x57c21b8c1b01c6 0x18609180f509f6 0xb242a1857711c1 0x1841fe86fd16ce))))) (q (q (q (q (w 0x22f42f683a70c3e 0x1d8a030c0050b36 0x60403086dd01e6 0x6c19d887917f2) (w 0x1448280210016 0x243c2cd80551212 0xe0a030c90d123a 0x24d4492892108aa)) (q (w 0x23e002887b124e 0x187c071824b16cd 0x14d406a80c0813b 0x2b6c425809d0a86) (w 0x25f47cd8bf9021e 0x84449898b12b6 0x23c03083010036 0x68204fc00b00aa))) (q (q (w 0x150c2bb86dd12ba 0x11bc430883d013a 0x25bc457894b00b2 0xc0419d89711106) (w 0x2ce2cd849280b3 0x1b743aa86b71459 0x11bc08b8749107e 0x16405988850876)) (q (w 0x187c19d808f013e 0x154005801b0042 0x27202cc0610602 0x417477a80d50a6a) (w 0x1402a8059141a 0x86005801b0042 0x5c422b8023009d 0x8e005801b12e6)))) (q (q (q (w 0x1b7202ac005120a 0x1448280550212 0x113c08940558676 0x1b44082854b0a8a) (w 0x25cc43c86dd09da 0x2434025859b02e2 0x244448b890f123a 0x6c2f8833b113a)) (q (w 0x8c025c4850016 0x2fa42a582888047 0x65416f81370ebe 0xfc44984ed047e) (w 0xfe180899d12fa 0x45c08083590079 0xebc19d86dd0602 0xf41588380807b))) (q (q (w 0x1b7401085f1007e 0x121402580550676 0xfe002801b0046 0xfc4c5803d1109) (w 0x12c02a801b0be2 0x1d7415b40238046 0x17147a687ab06ae 0x2434015859b0a6a)) (q (w 0x14482890f123a 0x128c3dd82b50ca6 0x1d8415182ad0a16 0x8400d800b0046) (w 0xa42cd86e28057 0x144938935124a 0x3d343ae89448053 0xe401785350fbe)))))) (q (q (q (q (q (w 0x2b6a017c30112fa 0x124c059883d048a 0xe47b3896e8073 0xa843aa818115ce) (w 0xbc1d780b71a1e 0xa3c2ed802b0052 0x75416482ad0dba 0xad42518d110fc2)) (q (w 0x194c3b08f250f76 0x2c19d80230a16 0x8e01b80210036 0x8c014cd210ec1) (w 0x8e010801b0016 0x303a015c00500fd 0x1c450680a31f26 0xbe0118021000a))) (q (q (w 0x5bc769403780a2 0x138c0e186a916ce 0xab414781f702b6 0x1d847928d1105da) (w 0xbc01b861f0a16 0x8411c802303a6 0x8600d800b000a 0x31434b8a5510ad)) (q (w 0xd5c1af88351daa 0x8e00289050016 0x72c296818f05d1 0x26c3aa89c114de) (w 0x154c65a83d5003a 0x20d416980e714c6 0xf8c48980c51022 0x12142f881370046)))) (q (q (q (w 0x2414488889d004e 0x2434276891d000a 0x2c01089930dba 0x245c43c833b0036) (w 0x16840128962803b 0xb7c22a902d0b3e 0x249443d809509da 0x17c40028929126a)) (q (w 0x844c986dd090a 0xc0419d801b0016 0x113c03988288047 0x25f44498077046a) (w 0x1aac463899d135a 0x2c01089930dba 0x74011833b0036 0x2a406c883c804b))) (q (q (w 0x54426402f822e 0x220c41684ed018a 0x8c01280b7005e 0x2c01089930dba) (w 0x74180833b0036 0x7607f8fa6802b 0x2c0108015000a 0x84005801b01d6)) (q (w 0x33aa011c04d002b 0x16544234025802a 0x1fdc16980cf102e 0x1d2415085830eaa) (w 0x10ec0ca865d010e 0x2a1c1d7805708de 0x94180828515f6 0x8c00a800b0042))))) (q (q (q (q (w 0x1414319808a8047 0xccc21b87611446 0x8434688bf1e9a 0x6c00580230c3e) (w 0x1945c888f08047 0x2a1c0d7865d1d92 0x140298149050a 0x5400580210676)) (q (w 0x15e200ac02303a6 0x5430f868d19fe 0x2c010802303a6 0x2c0a005c0030036) (w 0xffa00ac005000e 0x1a00dc893075e 0x14015887900a6 0x13646c58c4a8043))) (q (q (w 0x9630788e68047 0x1c216402b812e 0x5ca01bc005005f 0x50405240398016) (w 0xf61ab831f206a 0x224443d888506ea 0x1c0058877111a 0x21d201fc037000a)) (q (w 0x303c1a88071061a 0x20416483570242 0x9d404c8d0f1a1a 0x1ebc1d7859b136e) (w 0x37245d98ad10cf2 0x3e47ac8005085a 0x3fac01c803f00f6 0x2c44009404b8006)))) (q (q (q (w 0x3c4588a57116a 0x3e80f8f930132 0x166c0cd82751a1d 0x21dc4798903075e) (w 0x23ac47488fd11ea 0x47a009c00b000a 0x3c043e488ff06f6 0x13680d80f92032)) (q (w 0x4847508e091769 0x21e440882d31586 0x51c02d4051922e 0x2d469c81a31a86) (w 0x3b8a029d01b1eb2 0x2141648ac30076 0x406c007801100e2 0x10f402780990002))) (q (q (w 0xe1c1bd805100a6 0x3e4c80f811f06ae 0x47ac804d0132 0x12c009901b01f2) (w 0x3ba007c003007e 0x417411d8f9316fe 0x460448f59141a 0x3c0188009000a)) (q (w 0x1bc01840138016 0x3c00980050016 0x36645648b56801f 0x292c74e40138ade) (w 0xf5421686790eaa 0x1e435f83571766 0x20c32284010592 0x10f4367844f08ae))))))) (q (q (q (q (q (q (w 0x145858dc90026 0xdc007807b015a 0x393c05d40138072 0x2ecc33c8ad101e2) (w 0x1ebc0498f93000a 0x1ec00980991b92 0x10b40078039015a 0x7401740138006)) (q (w 0x4e0078013000a 0x1de2017c2231fe1 0xbbc2d287991496 0xc47980431206) (w 0x144758877000e 0x10f4069885511d2 0x2c0078013049e 0x6c276896a806f))) (q (q (w 0x21e414685db1106 0x1c001807d002a 0x93c21e8001000a 0x6e0098037001e) (w 0xe60e78a091dc5 0xf5441482d30641 0xee00287fb1a1a 0x184c0e08e67014d)) (q (w 0x1d9c49c84990232 0x383a01fc23d2036 0xabc01f84010ef6 0x213404282ab055a) (w 0x35b42768c7d00e2 0x3d0401c805f1106 0x1d245258ae70ff2 0xec3aa87571382)))) (q (q (q (w 0xd5c1c3837b00a2 0x2647c9901f023e 0x9c001804d01f2 0x42dc80050036) (w 0x3c127843d015a 0x6e00980372036 0x1a3c1ab8a0b0fbd 0x7d43f685db014a)) (q (w 0xa3403e801509da 0x1c00188831126 0x140568021003a 0xc40008107001e) (w 0x3e009800b0036 0x32c41981531a19 0x2042cd806b04ea 0x48c4798dab02be))) (q (q (w 0x21dc0038903075e 0x1447588e9001e 0x3602009c00b11ea 0x9d42a38a4b0fee) (w 0x4c409a809b19ee 0x5c4db84ed0b36 0x2264009843d11e6 0xebc046880f11ee)) (q (w 0x3c43b80a11206 0x23d400288eb11d2 0x23ca009c01f0016 0xebc0098099136e) (w 0x23ac47488771206 0xc00588f5000a 0x30c5408c1c8027 0x367c2db838d0d4e))))) (q (q (q (q (w 0x23ac070852711e6 0x173c0dd890311d2 0x131c2eb821110aa 0x1c04680a10802) (w 0x34c007800510ee 0x3a009c00b0026 0x23a400288eb01fa 0x21da009c0130016)) (q (w 0x2c0028013000e 0x224c0bc88828027 0x121401a843d0a9a 0x1c43888910026) (w 0x183c6cf4017800a 0x165402f8aed063e 0x224c00a83af01b6 0x21e400b8885098e))) (q (q (w 0x14003889110f6 0x314c0af4017801e 0x101200dc12309f6 0x227c2278b7f1f8a) (w 0x10f404486cf09da 0x3d6402e837b0036 0x24342cd80f90142 0x76009891d001e)) (q (w 0x48c27d8ac902bd 0xe1c29a817a803f 0x46407681211d42 0x128c3f080c70b8a) (w 0x35c2010c43d10f2 0x10145fd8fc516fe 0x24342cd844f0c72 0x340c5f14027923a)))) (q (q (q (w 0x2a4401080271a12 0x7c21e84ed02c6 0x7404c901f113e 0x21e4486891d0b36) (w 0x3e40508f59121e 0x76009800f002e 0x1aec35f851902bd 0x191431c80790986)) (q (w 0x1741bd801b0d9e 0x22c200dc0a11eb2 0x8941108a57005e 0x3d6400f823d1146) (w 0x3c002901f0132 0x4540bd401f8026 0x4f446986a90506 0xe1c29a8be516fe))) (q (q (w 0xb3c165806c8043 0x1e7c5178cbb0b86 0x4a42a78a690eaa 0xe441e87111382) (w 0x206c4be83af0042 0x22bc4b889251162 0x295c010884a804f 0xe540b1854f0b36)) (q (w 0x3d64013819509da 0x4ac1b4800c804f 0x59c5dc82cf0596 0x20b42a780bf0f0a) (w 0x202411e84ed0042 0x221c449888320ca 0x10f4013887b10e2 0x2847ac8005003e)))))) (q (q (q (q (q (w 0x6c80f8f930132 0x3c009801701f2 0x152406b400d803a 0x20fc2768c1f0aa6) (w 0x25bc00f8021087a 0x740068885116a 0x2640508f59000a 0x3e400d901f1f26)) (q (w 0x360078013002e 0x2cc43b38edb02bd 0x131c20089571a06 0x3e400d8f93001a) (w 0x3c00280170142 0x4192006c0030026 0x2bb42a185951662 0xf444983af0222))) (q (q (w 0x44488879002a 0x340078005000e 0xa428240178026 0x5c07280f90037) (w 0xc009800d001e 0x3d640228884801b 0x225424a81f48027 0x4c2638023146a)) (q (w 0x240e9889110f6 0x2c0068031001e 0x1ba009c005000e 0x4c00089a10056) (w 0x34018800f000a 0xb400840138016 0x4c00780050012 0x26005800d0062)))) (q (q (q (w 0x3e400480e50035 0x34018800f0026 0x2c31140098016 0x4031400d8012) (w 0x9ac1424001801a 0x2bec6758a871fea 0x6004800d0002 0x2a1a006c0091fe9)) (q (w 0x3e00280070012 0x460a082eb06a5 0xeec423851d11e1 0x4e4988e170b06) (w 0x376c2218b6902bd 0x204c4358583070e 0x240028a0d11ce 0x4018800f03a6))) (q (q (w 0x2bc11240178016 0x440518047027a 0x406c07b9035036e 0x41741c38017001a) (w 0x2c0008031000a 0x1400b8013001e 0x4018800f03a6 0x32405540018016)) (q (w 0x21dc448800d808a 0x430788850016 0x21da007c005000e 0x2c00280070206) (w 0xca007c00f0002 0x8c001888509a2 0x21ec18f88791122 0x3c0008005000e))))) (q (q (q (q (w 0x22440198002801f 0x1c43d831f10f2 0x81444284d1000a 0x14003800f03fa) (w 0x1c0048ab2801f 0x51400c4011800a 0x4e00588770012 0x1d7407d88df1125)) (q (w 0x10f448387ab0032 0x183c44284ab0026 0x21fc43d88791122 0x400788090012) (w 0x1400388772036 0x224a007c0110016 0x1443d88791a1a 0x1ef4114861c8027))) (q (q (w 0x16842b185290e06 0x4442cf86b1017a 0x5444183af0ea2 0x21e444886631126) (w 0x1c2f8887b110e 0x27540018001000a 0x563ab87590ff2 0x3c18f882d0026)) (q (w 0x14003801110f6 0x22141058362801f 0x2144441400d801a 0xc05880751126) (w 0x21ec44880010012 0x21dc007884d0022 0x4e0058005000e 0xc7c41680150ff5)))) (q (q (q (w 0x21ec43c80110026 0x14003800f109a 0x460128a0c801f 0x21dc4488001001a) (w 0x3c0058005000e 0x41740118812801b 0x4e0e98001000a 0x3400881030001)) (q (w 0x1c43b80010026 0x1e007800b000a 0xa9a006c00900d1 0x33da007c0090016) (w 0x13b40ca81211b2e 0xc2c21e906d075e 0xc1878c451c7a 0x3430b8fe7001e))) (q (q (w 0x107421e40118012 0x311418786971c7a 0x12400780030776 0x1c0048011001a) (w 0x372008c1510002 0x343c1d1894f06da 0x1045fc8cbb1a1a 0xc2c4db819504ea)) (q (w 0xc62283af1c7a 0x3430b818b1fce 0x4e00880070012 0x65409d81210e19) (w 0x108471e84cd0a7e 0x311468183af17fe 0x15bc30b800f015a 0x4c00380010012)))))))) (q (q (w 0x19d42e7400f801a 0x113c2ca86bf0c8e 0x183468f854306ae 0x13b47d78f1b050e) (w 0x31141d78e3d11a2 0x62c00181290bbe 0x24007843d0c2e 0x4c0088001000e)) (w 0xe0048ab3001a 0x406c07c80b91ca5 0x23a4006d02701ca 0x3e000861f0016))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,240),(1,1884192),(2,193),(3,248),(4,207),(5,55),(6,1121528813937549495),(7,16711999546),(17,132506251952273),(24,12214255649),(51,1121528813467205662),(126,616566985867966611231621955616),(171,8892258490609593229343),(263,1035951072483074081),(316,127006478434358),(327,1121528813870358728),(587,1121528813870358744),(666,136903761952921),(700,1121528813467697312),(706,1121523314298642585),(838,1121528813937500377),(1129,136904768422068),(1134,136904768463029),(1188,1085473072976502815),(1286,123158188392481),(1369,15436726302),(1914,123158188490785),(1958,1121528813870317752),(2094,123158188458017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2387277 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0x46005800504f1 0x3c008800d01f9 0x1c000861f0016 0x8c10740038006) (w 0x240ab894903a6 0x2acc00080050006 0x2440e140098012 0xa3c29a88dd0236)) (q (w 0xe1c2c28f4d11a6 0x74c002905d1dea 0x187c00580030062 0x2e00380010012) (w 0x2c2bc868d092d 0x1c30f800303a6 0x19a004c0010012 0x40028a0d1292))) (w 0x1c001800903a6 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h23 h55 h59 h61 h79 h95 h97 h117 h119 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2387277 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3879,(R u1 Z8 1),(R u1 Z8 1)⟩,Z816,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2618 u59 59)⟩,⟨⟨Z249,(R Z3970 u79 79),Z249,Z249⟩,(R u82 Z1011 82),(R u98 Z1950 98),(R Z2908 u119 119)⟩,⟨⟨(R u65 Z447 65),Z4048,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1248,(R u34 Z2122 34),Z3439⟩,⟨⟨Z618,Z4134,Z618,Z618⟩,Z1427,Z2267,Z3716⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3912,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 (R u65 Z859 65) 82),(R Z1795 u97 97),Z2679⟩,⟨⟨Z315,Z3987,Z315,Z315⟩,(R u18 Z1095 18),(R (R Z2010 u111 111) u119 119),Z2972⟩,⟨⟨Z512,Z4067,Z512,Z512⟩,(R u18 Z1305 18),(R u98 Z2163 98),Z3496⟩,⟨⟨(R (R (R Z670 u79 79) u93 93) u109 109),Z4154,(R (R (R Z670 u79 79) u93 93) u109 109),(R (R (R Z670 u79 79) u93 93) u109 109)⟩,(R (R Z1470 u31 31) u61 61),Z2337,Z3759⟩⟩,⟨⟨⟨Z159,Z3933,Z159,Z159⟩,Z917,(R u98 Z1836 98),(R u125 (R u117 Z2744 117) 125)⟩,⟨⟨Z378,(R Z4012 u121 121),Z378,Z378⟩,(R Z1178 u119 119),Z2042,(R Z3123 u128 128)⟩,⟨⟨Z546,Z4095,Z546,Z546⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2222 u111 111) u123 123),Z3575⟩,⟨Z722,(R (R Z1548 u93 93) u126 126),(R (R Z2456 u47 47) u64 64),Z3810⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3951 u109 109),(R u1 Z205 1),(R u1 Z205 1)⟩,Z970,(R u34 Z1910 34),(R u55 (R (R Z2829 u23 23) u53 53) 55)⟩,⟨⟨Z405,(R Z4030 u23 23),Z405,Z405⟩,Z1215,Z2061,Z3335⟩,⟨⟨Z595,Z4116,Z595,Z595⟩,Z1401,Z2242,Z3632⟩,⟨Z784,(R (R Z1654 u95 95) u128 128),(R u34 (R u18 Z2551 18) 34),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3897 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,Z820,Z1763,Z2636⟩,⟨⟨Z275,(R Z3974 u79 79),Z275,Z275⟩,(R (R Z1046 u23 23) u53 53),(R u55 Z1964 55),Z2921⟩,⟨⟨Z455,(R Z4053 u93 93),Z455,Z455⟩,Z1259,(R u34 Z2131 34),Z3456⟩,⟨⟨Z626,Z4139,Z626,Z626⟩,Z1432,Z2275,Z3722⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3917 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z890 18),(R u34 Z1801 34),Z2690⟩,⟨⟨Z330,Z3994,Z330,Z330⟩,(R u82 Z1109 82),Z2019,(R (R Z3016 u121 121) u126 126)⟩,⟨⟨Z519,Z4071,Z519,Z519⟩,(R u82 Z1319 82),(R (R Z2193 u47 47) u59 59),Z3508⟩,⟨⟨Z692,(R Z4162 u121 121),Z692,Z692⟩,Z1501,Z2343,Z3763⟩⟩,⟨⟨⟨Z175,Z3938,Z175,Z175⟩,(R Z940 u23 23),(R u98 Z1840 98),Z2753⟩,⟨⟨Z387,(R Z4016 u126 126),Z387,Z387⟩,Z1182,Z2046,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z558,Z4103,Z558,Z558⟩,Z1375,Z2227,Z3589⟩,⟨(R Z746 u47 47),Z1606,Z2474,Z3818⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3957,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z982 18),(R u34 Z1917 34),(R u55 Z2863 55)⟩,⟨⟨(R u1 Z414 1),(R Z4034 u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1222,Z2067,Z3352⟩,⟨⟨Z601,(R Z4121 u121 121),Z601,Z601⟩,Z1406,Z2252,Z3639⟩,⟨Z788,(R Z1658 u128 128),(R u98 (R u82 Z2577 82) 98),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3902 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z824 u79 79),Z1778,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z288,(R Z3979 u79 79),Z288,Z288⟩,Z1076,(R u55 Z1977 55),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z486,(R Z4057 u93 93),Z486,Z486⟩,(R (R Z1286 u93 93) u121 121),(R u98 Z2148 98),Z3463⟩,⟨⟨Z632,Z4145,Z632,Z632⟩,Z1438,(R (R Z2300 u47 47) u61 61),Z3735⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3922 u23 23),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z903 82),(R u34 Z1811 34),Z2699⟩,⟨⟨Z342,(R Z3998 u109 109),Z342,Z342⟩,(R u82 Z1119 82),Z2026,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z525,(R Z4076 u121 121),Z525,Z525⟩,(R u82 Z1328 82),Z2200,Z3546⟩,⟨⟨Z714,(R (R Z4166 u121 121) u126 126),Z714,Z714⟩,Z1507,Z2368,Z3769⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3942,(R Z188 u66 66),(R Z188 u66 66)⟩,Z952,Z1854,(R u117 Z2782 117)⟩,⟨⟨Z394,(R Z4020 u23 23),Z394,Z394⟩,Z1200,Z2053,Z3319⟩,⟨⟨Z565,Z4107,Z565,Z565⟩,(R (R Z1390 u95 95) u123 123),Z2231,Z3596⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),(R Z2483 u111 111),Z3825⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3961 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z997 82),(R u98 Z1932 98),Z2872⟩,⟨⟨(R u1 Z423 1),Z4039,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1226,Z2080,Z3399⟩,⟨⟨Z608,(R Z4125 u109 109),Z608,Z608⟩,Z1413,Z2256,Z3651⟩,⟨Z792,(R u34 (R u1 Z1669 1) 34),Z2594,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3907,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 (R u1 Z833 1) 18),Z1790,Z2655⟩,⟨⟨Z300,Z3983,Z300,Z300⟩,(R u18 Z1083 18),Z1991,Z2966⟩,⟨⟨Z492,(R (R Z4062 u93 93) u121 121),Z492,Z492⟩,(R u18 Z1296 18),(R u98 Z2157 98),Z3488⟩,⟨⟨Z638,Z4149,Z638,Z638⟩,Z1444,Z2331,Z3741⟩⟩,⟨⟨⟨Z139,Z3928,Z139,Z139⟩,(R u82 Z910 82),(R u98 Z1826 98),(R u125 (R u117 Z2734 117) 125)⟩,⟨⟨(R Z352 u79 79),Z4006,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1156,Z2034,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z532,Z4081,Z532,Z532⟩,Z1337,(R Z2218 u111 111),Z3560⟩,⟨Z718,Z1515,Z2435,Z3784⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3946,(R u1 Z195 1),(R u1 Z195 1)⟩,Z963,(R u117 Z1894 117),(R Z2805 u126 126)⟩,⟨⟨Z401,(R Z4025 u23 23),Z401,Z401⟩,Z1211,Z2057,Z3327⟩,⟨⟨Z590,Z4112,Z590,Z590⟩,Z1395,Z2236,Z3616⟩,⟨Z780,Z1644,(R Z2487 u128 128),Z3835⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z3965 u79 79) u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1007 82),(R u98 Z1943 98),Z2901⟩,⟨⟨(R u65 Z440 65),Z4043,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1235,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3424⟩,⟨⟨Z614,(R (R Z4130 u109 109) u121 121),Z614,Z614⟩,Z1423,Z2261,Z3670⟩,⟨Z796,(R u98 Z1736 98),(R u55 Z2600 55),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,Z817,Z1746,Z2623⟩,⟨⟨Z261,(R (R Z3971 u79 79) u109 109),Z261,Z261⟩,(R u82 Z1012 82),Z1955,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z449 65),(R Z4049 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1251,(R u34 Z2125 34),Z3445⟩,⟨⟨Z621,Z4135,Z621,Z621⟩,Z1428,Z2268,Z3718⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3914,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 (R u65 Z862 65) 82),(R Z1796 u97 97),Z2680⟩,⟨⟨Z318,Z3988,Z318,Z318⟩,(R u82 Z1103 82),Z2011,Z2989⟩,⟨⟨Z513,Z4068,Z513,Z513⟩,(R u18 Z1306 18),Z2170,Z3498⟩,⟨⟨Z671,(R Z4155 u121 121),Z671,Z671⟩,(R (R Z1471 u31 31) u61 61),Z2338,Z3760⟩⟩,⟨⟨⟨Z161,Z3934,Z161,Z161⟩,Z925,(R u98 Z1837 98),(R u117 Z2745 117)⟩,⟨⟨Z382,Z4013,Z382,Z382⟩,(R (R Z1179 u95 95) u119 119),Z2043,Z3196⟩,⟨⟨Z547,(R Z4097 u121 121),Z547,Z547⟩,(R (R Z1366 u31 31) u59 59),Z2223,Z3578⟩,⟨Z723,(R (R Z1549 u93 93) u126 126),(R (R Z2458 u47 47) u64 64),Z3813⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3952,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z971 18),(R u34 Z1911 34),Z2859⟩,⟨⟨Z406,(R (R Z4031 u23 23) u121 121),Z406,Z406⟩,Z1216,Z2062,Z3337⟩,⟨⟨Z598,Z4117,Z598,Z598⟩,Z1402,Z2243,Z3633⟩,⟨Z785,(R (R Z1655 u95 95) u128 128),(R u34 (R u18 Z2557 18) 34),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3899,(R u65 Z26 65),(R u65 Z26 65)⟩,Z821,Z1766,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z281,(R Z3975 u79 79),Z281,Z281⟩,(R u117 Z1053 117),(R u55 Z1968 55),Z2922⟩,⟨⟨Z459,(R Z4054 u93 93),Z459,Z459⟩,Z1260,(R u34 Z2135 34),Z3458⟩,⟨⟨Z628,(R Z4140 u126 126),Z628,Z628⟩,Z1433,Z2285,Z3724⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3918,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1802 34),Z2691⟩,⟨⟨Z332,Z3995,Z332,Z332⟩,(R u82 Z1113 82),Z2020,Z3071⟩,⟨⟨Z521,Z4072,Z521,Z521⟩,(R u82 Z1322 82),(R (R Z2195 u47 47) u59 59),Z3521⟩,⟨⟨Z694,Z4163,Z694,Z694⟩,Z1502,Z2345,Z3764⟩⟩,⟨⟨⟨Z176,(R Z3939 u126 126),Z176,Z176⟩,Z948,(R u98 Z1841 98),Z2767⟩,⟨⟨Z388,(R Z4017 u23 23),Z388,Z388⟩,Z1196,Z2047,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R Z559 u79 79),(R Z4104 u109 109),(R Z559 u79 79),(R Z559 u79 79)⟩,Z1381,Z2228,Z3591⟩,⟨(R (R Z747 u31 31) u47 47),Z1617,Z2476,Z3820⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3958 u121 121),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z983 18),(R u34 Z1918 34),(R u55 Z2865 55)⟩,⟨⟨(R u1 Z417 1),Z4035,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1223,Z2070,Z3380⟩,⟨⟨Z605,Z4122,Z605,Z605⟩,Z1407,Z2253,Z3641⟩,⟨Z789,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2583 82) 98),Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3903,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z825 u79 79),Z1780,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z293,(R (R Z3980 u79 79) u126 126),Z293,Z293⟩,(R u18 Z1077 18),(R Z1980 u47 47),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z488,(R Z4058 u93 93),Z488,Z488⟩,Z1288,(R u98 Z2151 98),Z3464⟩,⟨⟨Z633,Z4146,Z633,Z633⟩,Z1439,(R (R Z2302 u47 47) u61 61),Z3737⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3923,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z906 82),(R u34 Z1812 34),(R u125 (R u117 Z2731 117) 125)⟩,⟨⟨Z345,Z3999,Z345,Z345⟩,(R u82 Z1120 82),Z2028,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z529,Z4077,Z529,Z529⟩,(R u82 Z1329 82),Z2205,Z3547⟩,⟨⟨Z715,(R Z4167 u126 126),Z715,Z715⟩,Z1509,Z2370,Z3771⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3943 u23 23),(R Z190 u66 66),(R Z190 u66 66)⟩,Z960,Z1867,(R u117 Z2783 117)⟩,⟨⟨Z395,(R Z4022 u23 23),Z395,Z395⟩,Z1202,Z2054,Z3321⟩,⟨⟨Z575,Z4108,Z575,Z575⟩,(R (R Z1392 u95 95) u123 123),Z2232,Z3613⟩,⟨Z777,(R (R Z1630 u31 31) u64 64),(R (R Z2484 u111 111) u128 128),Z3829⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3962 u79 79),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z998 82),(R u98 Z1936 98),(R Z2885 u64 64)⟩,⟨⟨(R u1 Z424 1),(R Z4040 u109 109),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1227,Z2083,Z3412⟩,⟨⟨Z611,(R Z4126 u109 109),Z611,Z611⟩,Z1414,Z2257,Z3661⟩,⟨Z793,(R u34 Z1719 34),(R u55 Z2595 55),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3908 u109 109),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 (R u1 Z836 1) 18),Z1791,Z2656⟩,⟨⟨Z302,Z3984,Z302,Z302⟩,(R u18 Z1087 18),(R (R Z2005 u111 111) u119 119),Z2968⟩,⟨⟨Z497,(R Z4063 u93 93),Z497,Z497⟩,(R u18 Z1297 18),(R u98 Z2158 98),Z3489⟩,⟨⟨Z639,Z4150,Z639,Z639⟩,Z1446,Z2332,Z3745⟩⟩,⟨⟨⟨Z146,Z3929,Z146,Z146⟩,(R u82 Z912 82),(R u98 Z1827 98),(R u125 (R u117 Z2735 117) 125)⟩,⟨⟨Z353,Z4009,Z353,Z353⟩,Z1158,Z2039,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z536,(R Z4083 u109 109),Z536,Z536⟩,Z1341,(R (R Z2219 u111 111) u123 123),Z3561⟩,⟨Z719,Z1516,Z2446,Z3793⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3947,(R u1 Z199 1),(R u1 Z199 1)⟩,Z964,(R (R Z1900 u97 97) u109 109),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z402,(R Z4026 u23 23),Z402,Z402⟩,Z1212,Z2058,Z3328⟩,⟨⟨Z591,(R Z4113 u126 126),Z591,Z591⟩,Z1398,Z2239,Z3618⟩,⟨Z781,Z1646,Z2488,Z3837⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3966 u79 79),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1008 82),(R u98 Z1944 98),Z2904⟩,⟨⟨(R u65 Z441 65),Z4044,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1236,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3432⟩,⟨⟨Z615,(R Z4131 u109 109),Z615,Z615⟩,Z1424,Z2262,Z3680⟩,⟨Z797,(R u98 Z1737 98),(R u55 Z2601 55),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3895,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z818,Z1751,Z2624⟩,⟨⟨Z262,(R Z3972 u79 79),Z262,Z262⟩,Z1021,Z1958,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z450 65),(R Z4050 u93 93),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1254,(R u34 Z2126 34),Z3451⟩,⟨⟨Z622,Z4137,Z622,Z622⟩,Z1429,Z2269,Z3719⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3915 u121 121),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 (R u65 Z864 65) 82),Z1799,Z2681⟩,⟨⟨(R Z323 u23 23),Z3991,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u82 Z1107 82),Z2013,Z2991⟩,⟨⟨Z517,(R Z4069 u109 109),Z517,Z517⟩,(R u18 Z1308 18),Z2174,Z3505⟩,⟨⟨Z674,Z4156,Z674,Z674⟩,(R (R Z1473 u31 31) u61 61),Z2339,Z3761⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3936,(R Z164 u2 2),(R Z164 u2 2)⟩,Z926,(R u98 Z1838 98),(R u125 (R u117 Z2746 117) 125)⟩,⟨⟨Z384,Z4014,Z384,Z384⟩,(R (R Z1180 u95 95) u119 119),Z2044,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z548,Z4099,Z548,Z548⟩,(R (R Z1367 u31 31) u59 59),Z2224,Z3579⟩,⟨Z725,(R (R Z1550 u93 93) u126 126),(R (R Z2459 u47 47) u64 64),Z3816⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3954,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z972 18),(R u34 Z1912 34),(R u55 Z2860 55)⟩,⟨⟨(R u1 Z408 1),(R Z4032 u23 23),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1217,Z2063,Z3339⟩,⟨⟨Z599,Z4118,Z599,Z599⟩,Z1403,Z2247,Z3635⟩,⟨Z786,(R (R Z1656 u95 95) u128 128),(R u34 (R u18 Z2560 18) 34),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3900 u23 23),(R u65 Z28 65),(R u65 Z28 65)⟩,Z822,Z1769,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z282,(R Z3977 u79 79),Z282,Z282⟩,(R u117 Z1065 117),(R u55 Z1970 55),Z2932⟩,⟨⟨(R Z483 u2 2),(R (R Z4055 u93 93) u109 109),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1264,(R u34 Z2137 34),Z3460⟩,⟨⟨Z630,Z4141,Z630,Z630⟩,Z1436,(R (R Z2297 u47 47) u61 61),Z3726⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3919 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z901 82),(R u34 Z1803 34),Z2696⟩,⟨⟨Z333,Z3996,Z333,Z333⟩,(R u82 Z1114 82),Z2021,Z3087⟩,⟨⟨Z522,Z4073,Z522,Z522⟩,(R u82 Z1323 82),(R (R Z2196 u47 47) u59 59),Z3524⟩,⟨⟨Z695,(R Z4164 u126 126),Z695,Z695⟩,Z1503,Z2351,Z3765⟩⟩,⟨⟨⟨Z184,(R Z3940 u79 79),Z184,Z184⟩,Z950,Z1850,Z2768⟩,⟨⟨Z389,(R (R Z4018 u23 23) u93 93),Z389,Z389⟩,Z1197,Z2051,Z3317⟩,⟨⟨(R Z560 u79 79),Z4105,(R Z560 u79 79),(R Z560 u79 79)⟩,(R Z1388 u95 95),Z2229,Z3593⟩,⟨(R (R Z748 u31 31) u47 47),Z1620,Z2479,Z3821⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3959,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z985 18),(R u34 Z1922 34),(R u55 Z2866 55)⟩,⟨⟨(R u1 Z420 1),Z4036,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1224,Z2076,Z3385⟩,⟨⟨Z606,(R Z4123 u126 126),Z606,Z606⟩,Z1411,Z2254,Z3642⟩,⟨Z790,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2586 82) 98),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3904,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z827 u79 79),Z1781,Z2647⟩,⟨⟨(R Z296 u66 66),(R Z3981 u23 23),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1081 18),Z1985,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z489,(R Z4059 u93 93),Z489,Z489⟩,(R u18 Z1290 18),(R u98 Z2152 98),Z3465⟩,⟨⟨Z634,(R Z4147 u121 121),Z634,Z634⟩,Z1440,Z2329,Z3738⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3924 u93 93),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z907 82),(R u34 Z1813 34),(R u117 Z2732 117)⟩,⟨⟨(R Z347 u79 79),Z4000,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u82 Z1121 82),Z2029,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z530,(R Z4078 u126 126),Z530,Z530⟩,(R u82 Z1331 82),Z2211,Z3553⟩,⟨Z716,Z1510,(R (R Z2376 u109 109) u126 126),Z3773⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3944,(R Z191 u66 66),(R Z191 u66 66)⟩,Z961,(R Z1875 u53 53),(R u117 Z2789 117)⟩,⟨⟨Z399,(R Z4023 u23 23),Z399,Z399⟩,(R Z1205 u23 23),Z2055,Z3323⟩,⟨⟨Z588,Z4110,Z588,Z588⟩,(R (R Z1393 u95 95) u123 123),Z2233,Z3614⟩,⟨Z778,(R (R Z1631 u31 31) u64 64),(R (R Z2485 u111 111) u128 128),Z3830⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z3963 u23 23) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z999 82),(R u98 Z1937 98),Z2897⟩,⟨⟨(R u1 Z426 1),Z4041,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1228,Z2094,Z3415⟩,⟨⟨Z612,(R Z4127 u109 109),Z612,Z612⟩,Z1418,Z2258,Z3663⟩,⟨Z794,(R u34 (R Z1729 u2 2) 34),Z2597,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3909,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 (R u1 Z838 1) 18),Z1792,Z2670⟩,⟨⟨Z305,(R Z3985 u93 93),Z305,Z305⟩,(R u18 Z1089 18),(R (R Z2008 u111 111) u119 119),Z2969⟩,⟨⟨Z498,(R (R Z4064 u93 93) u126 126),Z498,Z498⟩,(R u18 Z1299 18),(R u98 Z2160 98),Z3491⟩,⟨⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R Z4151 u126 126),(R (R (R Z667 u79 79) u93 93) u109 109),(R (R (R Z667 u79 79) u93 93) u109 109)⟩,Z1453,Z2333,Z3756⟩⟩,⟨⟨⟨Z148,(R Z3930 u109 109),Z148,Z148⟩,(R u82 Z914 82),(R u98 Z1828 98),(R u117 Z2736 117)⟩,⟨⟨Z356,Z4010,Z356,Z356⟩,Z1161,Z2040,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z541,Z4085,Z541,Z541⟩,Z1344,(R Z2220 u123 123),Z3572⟩,⟨Z720,Z1538,Z2448,Z3794⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3949,(R u1 Z200 1),(R u1 Z200 1)⟩,Z966,Z1905,(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z403,(R Z4027 u23 23),Z403,Z403⟩,Z1213,Z2059,Z3331⟩,⟨⟨Z593,(R Z4114 u109 109),Z593,Z593⟩,Z1399,Z2240,Z3619⟩,⟨Z782,Z1649,(R Z2511 u53 53),Z3840⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3967 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1009 82),(R u98 Z1948 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4046,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1239,Z2117,Z3434⟩,⟨⟨Z616,(R (R Z4132 u109 109) u126 126),Z616,Z616⟩,Z1425,Z2265,Z3690⟩,⟨Z814,(R u98 Z1739 98),(R u55 Z2606 55),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3896,(R u65 Z24 65),(R u65 Z24 65)⟩,Z819,Z1754,Z2630⟩,⟨⟨(R Z270 u2 2),(R Z3973 u79 79),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1023,(R u55 Z1961 55),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z452 65),(R Z4051 u93 93),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1256,(R u34 Z2128 34),Z3452⟩,⟨⟨Z624,(R Z4138 u121 121),Z624,Z624⟩,Z1430,Z2273,Z3721⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3916,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1800 34),Z2682⟩,⟨⟨Z329,Z3993,Z329,Z329⟩,(R u82 Z1108 82),Z2016,Z3007⟩,⟨⟨Z518,Z4070,Z518,Z518⟩,(R u82 Z1316 82),(R (R Z2191 u47 47) u59 59),Z3506⟩,⟨⟨Z675,(R Z4157 u126 126),Z675,Z675⟩,Z1500,Z2341,Z3762⟩⟩,⟨⟨⟨Z172,(R Z3937 u121 121),Z172,Z172⟩,Z937,(R u98 Z1839 98),(R (R u117 Z2749 117) u119 119)⟩,⟨⟨Z386,(R Z4015 u126 126),Z386,Z386⟩,(R (R Z1181 u95 95) u119 119),Z2045,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z554,(R Z4101 u126 126),Z554,Z554⟩,Z1370,Z2226,Z3582⟩,⟨Z735,(R (R Z1551 u93 93) u126 126),(R (R Z2460 u47 47) u64 64),Z3817⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3955,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z981 18),(R u34 Z1916 34),(R u55 Z2862 55)⟩,⟨⟨(R u1 Z411 1),(R (R Z4033 u23 23) u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1218,Z2064,Z3341⟩,⟨⟨Z600,Z4120,Z600,Z600⟩,Z1404,Z2250,Z3637⟩,⟨Z787,(R (R Z1657 u95 95) u128 128),(R u34 (R u18 Z2561 18) 34),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3901,(R u65 Z29 65),(R u65 Z29 65)⟩,Z823,Z1777,(R Z2643 u119 119)⟩,⟨⟨Z287,(R (R Z3978 u79 79) u121 121),Z287,Z287⟩,(R Z1070 u93 93),(R u55 Z1974 55),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z484 u2 2),(R Z4056 u93 93),(R Z484 u2 2),(R Z484 u2 2)⟩,(R Z1282 u93 93),(R u98 Z2145 98),Z3462⟩,⟨⟨Z631,Z4142,Z631,Z631⟩,Z1437,(R (R Z2299 u47 47) u61 61),Z3733⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3921,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z902 82),(R u34 Z1810 34),Z2697⟩,⟨⟨Z336,(R Z3997 u109 109),Z336,Z336⟩,(R u82 Z1115 82),Z2025,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z524,Z4075,Z524,Z524⟩,(R u82 Z1325 82),Z2198,Z3525⟩,⟨⟨Z703,(R Z4165 u121 121),Z703,Z703⟩,Z1504,Z2355,Z3767⟩⟩,⟨⟨⟨Z185,Z3941,Z185,Z185⟩,Z951,Z1852,(R Z2776 u53 53)⟩,⟨⟨Z391,(R Z4019 u23 23),Z391,Z391⟩,Z1199,Z2052,Z3318⟩,⟨⟨(R Z564 u79 79),Z4106,(R Z564 u79 79),(R Z564 u79 79)⟩,(R (R Z1389 u95 95) u123 123),Z2230,Z3595⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),(R (R Z2482 u111 111) u128 128),Z3823⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3960 u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,Z995,(R u34 Z1924 34),(R u55 Z2869 55)⟩,⟨⟨(R u1 Z421 1),Z4038,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1225,Z2077,Z3395⟩,⟨⟨Z607,(R Z4124 u109 109),Z607,Z607⟩,Z1412,Z2255,Z3644⟩,⟨Z791,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2587 82) 98),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3906,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z828 u79 79),Z1789,Z2652⟩,⟨⟨(R Z298 u66 66),(R Z3982 u23 23),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1082 18),Z1988,Z2965⟩,⟨⟨Z491,(R Z4061 u93 93),Z491,Z491⟩,(R u18 Z1293 18),(R u98 Z2154 98),Z3467⟩,⟨⟨Z637,(R Z4148 u121 121),Z637,Z637⟩,Z1442,Z2330,Z3739⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3925,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z909 82),(R u34 Z1815 34),(R u117 Z2733 117)⟩,⟨⟨(R Z348 u79 79),Z4005,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1126,Z2031,Z3117⟩,⟨⟨Z531,Z4079,Z531,Z531⟩,(R u82 Z1332 82),(R (R Z2217 u111 111) u123 123),Z3559⟩,⟨Z717,Z1513,(R (R Z2380 u109 109) u126 126),Z3774⟩⟩,⟨⟨⟨Z194,(R Z3945 u93 93),Z194,Z194⟩,Z962,(R u117 Z1881 117),Z2795⟩,⟨⟨Z400,(R (R Z4024 u23 23) u109 109),Z400,Z400⟩,Z1210,Z2056,Z3325⟩,⟨⟨Z589,(R Z4111 u121 121),Z589,Z589⟩,Z1394,Z2235,Z3615⟩,⟨Z779,Z1643,(R (R Z2486 u111 111) u128 128),Z3833⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3964 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1000 82),(R u98 Z1942 98),Z2898⟩,⟨⟨(R u65 Z434 65),Z4042,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1234,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3417⟩,⟨⟨Z613,(R Z4129 u109 109),Z613,Z613⟩,Z1421,Z2259,Z3665⟩,⟨Z795,(R u98 Z1735 98),Z2598,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3911,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 (R u1 Z840 1) 18),(R Z1794 u97 97),Z2678⟩,⟨⟨Z309,(R Z3986 u93 93),Z309,Z309⟩,(R u18 Z1094 18),(R (R Z2009 u111 111) u119 119),Z2971⟩,⟨⟨(R Z510 u66 66),Z4065,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1303 18),(R u98 Z2161 98),Z3495⟩,⟨⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R Z4152 u126 126),(R (R (R Z668 u79 79) u93 93) u109 109),(R (R (R Z668 u79 79) u93 93) u109 109)⟩,(R (R Z1469 u31 31) u61 61),Z2335,Z3758⟩⟩,⟨⟨⟨Z158,Z3931,Z158,Z158⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1829 98),(R u125 (R u117 Z2743 117) 125)⟩,⟨⟨Z377,(R Z4011 u121 121),Z377,Z377⟩,(R (R Z1177 u95 95) u119 119),Z2041,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z542,Z4091,Z542,Z542⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2221 u111 111) u123 123),Z3574⟩,⟨Z721,Z1540,Z2453,Z3800⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3950,(R u1 Z201 1),(R u1 Z201 1)⟩,Z967,(R u34 Z1906 34),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z404,(R Z4028 u23 23),Z404,Z404⟩,Z1214,Z2060,Z3333⟩,⟨⟨Z594,Z4115,Z594,Z594⟩,Z1400,Z2241,Z3620⟩,⟨Z783,(R Z1653 u95 95),(R (R Z2538 u97 97) u121 121),Z3841⟩⟩,⟨⟨⟨Z244,(R Z3969 u79 79),Z244,Z244⟩,(R u82 Z1010 82),(R u98 Z1949 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z446 65),(R Z4047 u121 121),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1242,(R u34 Z2119 34),Z3437⟩,⟨⟨Z617,Z4133,Z617,Z617⟩,Z1426,Z2266,Z3691⟩,⟨Z815,(R u98 Z1740 98),(R u55 Z2607 55),Z3878⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
