import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 100065222246416) (lf 548875) (lf 548875)) (lf 98967590600866) (lf 15503843527) (lf 13429720636300764741676)) (node (node (lf 113809185431691) (lf 16107421726) (lf 113809185431691) (lf 113809185431691)) (lf 11879702695) (lf 114363102478534) (lf 13872528070710125199448)) (node (node (lf 12282159251) (lf 128655343566906) (lf 12282159251) (lf 12282159251)) (lf 31339772796951) (lf 1720470) (lf 3227941)) (node (node (lf 10551960966121102983182) (lf 16644964472) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 68723839311931) (lf 15101198496) (lf 3490139))) (node (node (node (lf 10134560903) (lf 10200834072) (lf 10134560903) (lf 10134560903)) (lf 3825541159) (lf 1044949476249747592) (lf 132507057856689)) (node (node (lf 97316510998665) (lf 15033172003) (lf 97316510998665) (lf 97316510998665)) (lf 132503030849681) (lf 132505178595529) (lf 139104664527037)) (node (node (lf 1269787) (lf 13825065027) (lf 1269787) (lf 1269787)) (lf 66524279136309) (lf 50033349713947) (lf 3408183)) (node (lf 35736342749209) (lf 139101174472885) (lf 1612345848116297798) (lf 3309929))) (node (node (node (lf 900812294115631238) (lf 138548666662936) (lf 900812294115631238) (lf 900812294115631238)) (lf 1400875) (lf 129206375243915) (lf 134706483585203)) (node (node (lf 10134659219) (lf 12886327360) (lf 10134659219) (lf 10134659219)) (lf 63225878437907) (lf 1728595) (lf 3187075)) (node (node (lf 87421711769747) (lf 133054732320846) (lf 87421711769747) (lf 87421711769747)) (lf 136901614297241) (lf 51133398294557) (lf 3473729)) (node (lf 88521357598865) (lf 1433759) (lf 13282196222757233557544) (lf 3473779))) (node (node (node (lf 13624500363) (lf 133051376877596) (lf 13624500363) (lf 13624500363)) (lf 7315234859) (lf 15906480331) (lf 139104933028083)) (node (node (lf 954862087519248530) (lf 119858981978166) (lf 954862087519248530) (lf 954862087519248530)) (lf 4094107701) (lf 1089990970819895442) (lf 3162391)) (node (node (lf 1286173) (lf 136354475212896) (lf 1286173) (lf 1286173)) (lf 11584825526706189451290) (lf 6375989279) (lf 3440975)) (node (lf 352291) (lf 811075) (lf 1630362445917470762) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 113259361976336) (lf 1335431) (lf 1335431)) (lf 10846928731713944436742) (lf 1035941177416278150) (lf 132507057873069)) (node (node (lf 113811198713999) (lf 1425443) (lf 113811198713999) (lf 113811198713999)) (lf 792729753094504590) (lf 113813011087502) (lf 136905641238713)) (node (node (lf 6715326495144419672198) (lf 138550948364346) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1396146124410372118) (lf 66526963769429) (lf 3162407)) (node (node (lf 10805829787) (lf 138555109113976) (lf 10805829787) (lf 10805829787)) (lf 68723570860061) (lf 106994141370980030466244642) (lf 3408225))) (node (node (node (lf 11208351879) (lf 102264782405656) (lf 11208351879) (lf 11208351879)) (lf 7046832169) (lf 58829979623499) (lf 132506990543024)) (node (node (lf 7674566190327676371080) (lf 15704342563) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030800529) (lf 132505178595473) (lf 16980476092)) (node (node (lf 32437539397643) (lf 15435874371) (lf 32437539397643) (lf 32437539397643)) (lf 66524279136297) (lf 12765570287405265141786) (lf 3211577)) (node (lf 53330676293663) (lf 139100905906333) (lf 128108608643271) (lf 3457387))) (node (node (node (lf 2885804043) (lf 11678220316) (lf 2885804043) (lf 2885804043)) (lf 10994736873683535806474) (lf 129207314768011) (lf 133605831098546)) (node (node (lf 12013723795) (lf 15033811040) (lf 12013723795) (lf 12013723795)) (lf 133602945179827) (lf 12470404363979179180050) (lf 3285391)) (node (node (lf 102814874558603) (lf 14630559834) (lf 102814874558603) (lf 102814874558603)) (lf 106115288604825) (lf 53332555767837) (lf 3178821)) (node (lf 88521223381137) (lf 35738222010401) (lf 136904835915977) (lf 3277173))) (node (node (node (lf 95118293082253) (lf 10940039198) (lf 95118293082253) (lf 95118293082253)) (lf 7315365933) (lf 1062963875027697804) (lf 139104664576181)) (node (node (lf 30238650343447) (lf 128655075131446) (lf 30238650343447) (lf 30238650343447)) (lf 7852236853) (lf 7852433491) (lf 3522841)) (node (node (lf 103914386186389) (lf 16241279077) (lf 103914386186389) (lf 103914386186389)) (lf 1414162721943142426) (lf 53332555735073) (lf 3211601)) (node (lf 1400995) (lf 1745101) (lf 130307900334251) (lf 3383707)))) (node (node (node (node (lf 89070240874630) (lf 126453501706256) (lf 89070240874630) (lf 89070240874630)) (lf 127004935774343) (lf 5973352521) (lf 139104396091565)) (node (node (lf 113810124955783) (lf 12482723875) (lf 113810124955783) (lf 113810124955783)) (lf 1369121227708629008) (lf 53331750412305) (lf 16712007864)) (node (node (lf 84122774184073) (lf 123158187999296) (lf 84122774184073) (lf 84122774184073)) (lf 12416639127) (lf 53332287234073) (lf 3244331)) (node (lf 10671546511) (lf 68723839311917) (lf 133056612294818) (lf 3539297))) (node (node (node (lf 13356032135) (lf 119856968712216) (lf 13356032135) (lf 13356032135)) (lf 15637749927) (lf 58829979607051) (lf 64329148555347)) (node (node (lf 1204243) (lf 16241279011) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 132506252353737) (lf 25636634718)) (node (node (lf 32437673615371) (lf 16643981379) (lf 32437673615371) (lf 32437673615371)) (lf 66524816023593) (lf 14698496154) (lf 3506491)) (node (lf 53328528777233) (lf 1581239) (lf 127558852821158) (lf 3244397))) (node (node (node (lf 9597722763) (lf 10469531676) (lf 9597722763) (lf 9597722763)) (lf 129204361715851) (lf 1679437) (lf 66528306159669)) (node (node (lf 14161436819) (lf 1966254) (lf 14161436819) (lf 14161436819)) (lf 133602945163411) (lf 14295916691) (lf 3449251)) (node (node (lf 120407194820747) (lf 133055537627226) (lf 120407194820747) (lf 120407194820747)) (lf 7084382990303170461848) (lf 68725718491165) (lf 3293509)) (node (lf 123705863938193) (lf 11806492703664302850080) (lf 132506789159081) (lf 3375481))) (node (node (node (lf 1171471) (lf 105563719991326) (lf 1171471) (lf 1171471)) (lf 15906218155) (lf 12322848423588720623686) (lf 136905641074869)) (node (node (lf 10256632912558071889926) (lf 138550679928886) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 16443154611) (lf 7852433429) (lf 3359007)) (node (node (lf 846764701413228692) (lf 133056342933606) (lf 846764701413228692) (lf 846764701413228692)) (lf 12550824107) (lf 106390194929471084095471648) (lf 3293523)) (node (lf 434221) (lf 56630151012359) (lf 129758144512170) (lf 3506559)))) (node (node (node (node (lf 2617368583) (lf 136349106503696) (lf 2617368583) (lf 2617368583)) (lf 8486322021408760414342) (lf 15638012103) (lf 1080994218401956012)) (node (node (lf 7600770206283894702214) (lf 13825064995) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 97318524493969) (lf 123709085573325) (lf 14020102025498824900700)) (node (node (lf 828750302635278484) (lf 16107700288) (lf 828750302635278484) (lf 828750302635278484)) (lf 12282290327) (lf 1794139) (lf 3277107)) (node (lf 18144022470673) (lf 139101174472891) (lf 958565) (lf 3457383))) (node (node (node (lf 110510650499207) (lf 128653061865496) (lf 110510650499207) (lf 110510650499207)) (lf 12416524425) (lf 129206509478091) (lf 1666395641519816754)) (node (node (lf 5570224147) (lf 16912449571) (lf 5570224147) (lf 5570224147)) (lf 63225475784723) (lf 8855446076609906966728) (lf 8658034785)) (node (node (lf 50031738707979) (lf 13825253454) (lf 50031738707979) (lf 50031738707979)) (lf 136901614297269) (lf 53332555817037) (lf 3350935)) (node (lf 53330676293657) (lf 1532079) (lf 1908841) (lf 3482023))) (node (node (node (lf 11476787339) (lf 10469810204) (lf 11476787339) (lf 11476787339)) (lf 1417261) (lf 7315529805) (lf 68727597867061)) (node (node (lf 99516339658901) (lf 102266795671606) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 16309248211) (lf 3383707)) (node (node (lf 6862900449933387776138) (lf 126458870415456) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 33539064487979) (lf 6510338127) (lf 3342663)) (node (lf 123708011454609) (lf 869298094524989600) (lf 1117024664621220008) (lf 3187075))) (node (node (node (lf 43432789794827) (lf 123155906297886) (lf 43432789794827) (lf 43432789794827)) (lf 15906349229) (lf 12322848423038629232654) (lf 1135043461982617780)) (node (node (lf 100615582834823) (lf 119859250413626) (lf 100615582834823) (lf 100615582834823)) (lf 16443220149) (lf 134154714497172) (lf 3490079)) (node (node (lf 1302559) (lf 133056611369066) (lf 1302559) (lf 1302559)) (lf 1548349) (lf 15101198496) (lf 3359067)) (node (lf 1482915) (lf 127007486189767) (lf 1941613) (lf 86871082516496))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 102264245534736) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1368103) (lf 13893165191) (lf 13429788191944442740780)) (node (node (lf 87420906365063) (lf 133051511095326) (lf 87420906365063) (lf 87420906365063)) (lf 11879702671) (lf 936862535504150670) (lf 13872528070710125199416)) (node (node (lf 10671546503) (lf 16107651130) (lf 10671546503) (lf 10671546503)) (lf 1396146674501828646) (lf 14094483606) (lf 3260709)) (node (node (lf 10551960966121102950414) (lf 16913399932) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 33539064504349) (lf 1859683) (lf 3244381))) (node (node (node (lf 11208302727) (lf 10939990040) (lf 11208302727) (lf 11208302727)) (lf 7046766631) (lf 1663051) (lf 132506789224625)) (node (node (lf 114909770817677) (lf 15033720928) (lf 114909770817677) (lf 114909770817677)) (lf 132504104607917) (lf 114912858284177) (lf 16980541676)) (node (node (lf 32437673631771) (lf 14630469699) (lf 32437673631771) (lf 32437673631771)) (lf 35737953558569) (lf 12765570287955625001034) (lf 3424567)) (node (lf 53328528793625) (lf 139101174472877) (lf 1612345848116297766) (lf 3342697))) (node (node (node (lf 1138699) (lf 86871887822876) (lf 1138699) (lf 1138699)) (lf 58827831877675) (lf 129207314800843) (lf 134156727894226)) (node (node (lf 10403094675) (lf 1425475) (lf 10403094675) (lf 10403094675)) (lf 92484965266054652776169490) (lf 63228026200147) (lf 3195139)) (node (node (lf 120407194837147) (lf 136353267253326) (lf 120407194837147) (lf 120407194837147)) (lf 106115288703129) (lf 51133398229021) (lf 3506497)) (node (lf 123705863954585) (lf 864793395251757214) (lf 136905372803303) (lf 3506547))) (node (node (node (lf 9887797121271134789642) (lf 136349911810076) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 4094042157) (lf 13758980237) (lf 136905641320661)) (node (node (lf 1237015) (lf 123157516910646) (lf 1237015) (lf 1237015)) (lf 3825639445) (lf 1744981) (lf 3211543)) (node (node (lf 85837127663781805736280084) (lf 138553498501216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1414163272303001642) (lf 1843297) (lf 3457359)) (node (lf 417827) (lf 11953940565911115726914) (lf 1630362445917274154) (lf 3506557)))) (node (node (node (node (lf 1204363) (lf 119856431841296) (lf 1204363) (lf 1204363)) (lf 10847144904496058220550) (lf 1646665) (lf 139104127639757)) (node (node (lf 96217938911371) (lf 1425571) (lf 96217938911371) (lf 96217938911371)) (lf 1450033) (lf 1712209) (lf 16712106216)) (node (node (lf 1253401) (lf 12885450816) (lf 1253401) (lf 1253401)) (lf 12416639155) (lf 53332287332377) (lf 3309863)) (node (lf 10805829783) (lf 35738221977629) (lf 133606435250403) (lf 3440993))) (node (node (node (lf 13355835527) (lf 105563317338136) (lf 13355835527) (lf 13355835527)) (lf 7046897705) (lf 58829979639883) (lf 132506722107568)) (node (node (lf 7674638256168252850316) (lf 15704809578) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607889) (lf 132506252353741) (lf 139104597409980)) (node (node (lf 50031738724379) (lf 15704342595) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136281) (lf 120410684874907) (lf 3359035)) (node (lf 35736342732825) (lf 7084401006900703232156) (lf 128108608643239) (lf 3506539))) (node (node (node (lf 5033287691) (lf 100066027552796) (lf 5033287691) (lf 5033287691)) (lf 129204361732267) (lf 981897982156300426) (lf 2007157)) (node (node (lf 14161207443) (lf 1425509) (lf 14161207443) (lf 14161207443)) (lf 133603213615283) (lf 12470512450370236071954) (lf 3293443)) (node (node (lf 120407060603019) (lf 126458467762266) (lf 120407060603019) (lf 120407060603019)) (lf 136902151184553) (lf 68725987057741) (lf 3195205)) (node (lf 106113677893785) (lf 11806492703664571351088) (lf 136904835915945) (lf 3309941))) (node (node (node (lf 112710479126669) (lf 11678236702) (lf 112710479126669) (lf 112710479126669)) (lf 11879686315) (lf 1695823) (lf 134706483601589)) (node (node (lf 30238650327059) (lf 16107618358) (lf 30238650327059) (lf 30238650327059)) (lf 12416622771) (lf 6241853525) (lf 3244315)) (node (node (lf 103914654638229) (lf 16643981413) (lf 103914654638229) (lf 103914654638229)) (lf 12685107379) (lf 53332287299617) (lf 3260753)) (node (lf 1466531) (lf 14228750536) (lf 130307900137643) (lf 3408255)))) (node (node (node (node (lf 1105927) (lf 128652524994576) (lf 1105927) (lf 1105927)) (lf 127005875364007) (lf 7047094345) (lf 132507057627309)) (node (node (lf 113811198697607) (lf 12483584058) (lf 113811198697607) (lf 113811198697607)) (lf 106114751783085) (lf 53331750395921) (lf 136905574121656)) (node (node (lf 101715631349911) (lf 12885729344) (lf 101715631349911) (lf 101715631349911)) (lf 101717107859607) (lf 66526963769369) (lf 3309867)) (node (lf 720663361889681550) (lf 68723839311901) (lf 827491) (lf 3309923))) (node (node (node (lf 7305658333200028598407) (lf 123155503644696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416589993) (lf 99739700883462732043010058) (lf 64329148424243)) (node (node (lf 1543675923) (lf 16241680498) (lf 1543675923) (lf 1543675923)) (lf 32439284441139) (lf 123709085524113) (lf 8658067577)) (node (node (lf 50029859659787) (lf 16912449603) (lf 50029859659787) (lf 50029859659787)) (lf 66524816023577) (lf 120410617757850) (lf 3522875)) (node (lf 53330676293661) (lf 1581231) (lf 1044962122311188646) (lf 3309933))) (node (node (node (lf 10403029131) (lf 113260167282716) (lf 10403029131) (lf 10403029131)) (lf 129205167022219) (lf 5436448843) (lf 68727329415253)) (node (node (lf 7748434236364146507923) (lf 16241770610) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133603213598867) (lf 133605361361107) (lf 3482023)) (node (node (lf 120409073901723) (lf 136354072559706) (lf 120409073901723) (lf 120409073901723)) (lf 9150449853405433594008) (lf 105180088500219139439820828) (lf 3342661)) (node (lf 123708011454621) (lf 12953559217) (lf 136904835670185) (lf 3424633))) (node (node (node (lf 17043571204107) (lf 10603749406) (lf 17043571204107) (lf 17043571204107)) (lf 12685025453) (lf 100948774286038799349235726) (lf 1135043461982863540)) (node (node (lf 10268893331) (lf 105565599039546) (lf 10268893331) (lf 10268893331)) (lf 12685090997) (lf 16443416787) (lf 3408159)) (node (node (lf 846764701413228684) (lf 136354877866086) (lf 846764701413228684) (lf 846764701413228684)) (lf 12550758555) (lf 106390194929471083827036192) (lf 3342675)) (node (lf 10773348927599370633250) (lf 12027628456416746422278) (lf 1062978719843958954) (lf 3539327)))) (node (node (node (node (lf 4764852231) (lf 138548129792016) (lf 4764852231) (lf 4764852231)) (lf 8486322024707295297670) (lf 13490512009) (lf 1135037413930401964)) (node (node (lf 1187857) (lf 13825761358) (lf 1187857) (lf 1187857)) (lf 132503030849705) (lf 132505178595533) (lf 14020102025498824900668)) (node (node (lf 828746454143238280) (lf 133053792796736) (lf 828746454143238280) (lf 828746454143238280)) (lf 828762948696850582) (lf 51133398278219) (lf 3309875)) (node (lf 35736342749213) (lf 139100906021045) (lf 1892455) (lf 3178857))) (node (node (node (lf 92919001391241) (lf 16107372568) (lf 92919001391241) (lf 92919001391241)) (lf 15637881001) (lf 113813212455051) (lf 1666395641519685682)) (node (node (lf 3422773267) (lf 16912769148) (lf 3422773267) (lf 3422773267)) (lf 32439284424723) (lf 8265082710607389065360) (lf 8658034753)) (node (node (lf 85231410240267290920763402) (lf 126457662455886) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 136902151184567) (lf 68725987057755) (lf 3375425)) (node (lf 53330676293649) (lf 1532063) (lf 66527500755017) (lf 3359091))) (node (node (node (lf 13624270987) (lf 126454307012636) (lf 13624270987) (lf 13624270987)) (lf 3288703019) (lf 5436448781) (lf 112434528969722038816768052)) (node (node (lf 117108525703317) (lf 105565330604086) (lf 117108525703317) (lf 117108525703317)) (lf 3825639475) (lf 14698569875) (lf 3178765)) (node (node (lf 8043618172539944263826) (lf 128657893703776) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 33539064487963) (lf 6510338079) (lf 3244363)) (node (lf 7084274890716363292816) (lf 581699) (lf 1925227) (lf 3219847))) (node (node (node (lf 43432789794823) (lf 10604027934) (lf 43432789794823) (lf 43432789794823)) (lf 15906218125) (lf 114912858300615) (lf 2039929)) (node (node (lf 10268893319) (lf 123157785346106) (lf 10268893319) (lf 10268893319)) (lf 16443154581) (lf 14161600663) (lf 3522847)) (node (node (lf 18144022454287) (lf 136355146301546) (lf 18144022454287) (lf 18144022454287)) (lf 35738222026805) (lf 1843360) (lf 3391835)) (node (lf 1417385) (lf 113812943986823) (lf 68726792478797) (lf 9663963152))))) (node (node (node (node (node (lf 1138823) (lf 105562780467216) (lf 1138823) (lf 1138823)) (lf 56628540153895) (lf 127007486173319) (lf 139104396091627)) (node (node (lf 113809185431687) (lf 136350046027806) (lf 113809185431687) (lf 113809185431687)) (lf 11745452199) (lf 114363102478478) (lf 13872528070710125068344)) (node (node (lf 12282224791) (lf 133053390143546) (lf 12282224791) (lf 12282224791)) (lf 1396146674501828630) (lf 1622166) (lf 3309861)) (node (node (lf 10551960965571011592206) (lf 136355683172466) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 68723570860085) (lf 63229100089443) (lf 3318163))) (node (node (node (lf 13355786375) (lf 11678187544) (lf 13355786375) (lf 13355786375)) (lf 3825606697) (lf 50033081294923) (lf 132506990739664)) (node (node (lf 114910844559497) (lf 15435874339) (lf 114910844559497) (lf 114910844559497)) (lf 132503030833297) (lf 132506252353743) (lf 139104597409980)) (node (node (lf 50029859676187) (lf 15033172035) (lf 50029859676187) (lf 50029859676187)) (lf 35737953558553) (lf 12765570287955625000986) (lf 3506487)) (node (lf 35736342749201) (lf 139101174472861) (lf 1612345848116068390) (lf 3391851))) (node (node (node (lf 1006739467) (lf 10469269532) (lf 1006739467) (lf 1006739467)) (lf 58827831861259) (lf 120410416439435) (lf 134156727894194)) (node (node (lf 14161191059) (lf 13825851470) (lf 14161191059) (lf 14161191059)) (lf 92487031301390908245950482) (lf 63227623530515) (lf 3227907)) (node (node (lf 102814874558611) (lf 138552290541646) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184565) (lf 68725718605853) (lf 3522881)) (node (lf 123705863954577) (lf 1581121) (lf 132506789404873) (lf 3539315))) (node (node (node (lf 86321394720907) (lf 138548935098396) (lf 86321394720907) (lf 86321394720907)) (lf 3288702989) (lf 15906513101) (lf 136905641320629)) (node (node (lf 17044108140563) (lf 12214640694) (lf 17044108140563) (lf 17044108140563)) (lf 7852204085) (lf 5973385299) (lf 3277079)) (node (node (lf 85837127663781805736280076) (lf 15704342629) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1414163272303001626) (lf 53332555800657) (lf 3490127)) (node (lf 811043) (lf 1679561) (lf 1630361895557480490) (lf 3539325)))) (node (node (node (node (lf 1335435) (lf 123154966773776) (lf 1335435) (lf 1335435)) (lf 127005338443943) (lf 5973286983) (lf 139104127639725)) (node (node (lf 113810124955787) (lf 12214255651) (lf 113810124955787) (lf 113810124955787)) (lf 35737416605713) (lf 53331750412365) (lf 136905574121656)) (node (node (lf 84628054252200188107210772) (lf 113262583201856) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101717107957911) (lf 66526426865689) (lf 3326247)) (node (lf 10805829775) (lf 68723839311925) (lf 128658297348258) (lf 3490145))) (node (node (node (lf 11208417415) (lf 10201096216) (lf 11208417415) (lf 11208417415)) (lf 11879653543) (lf 50033081278475) (lf 1085497268139327664)) (node (node (lf 7674638256168252850312) (lf 1966115) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7084346957107568115856) (lf 123709085556881) (lf 139104597409980)) (node (node (lf 32437673615379) (lf 1966147) (lf 32437673615379) (lf 32437673615379)) (lf 35737953542169) (lf 14698561738) (lf 3391803)) (node (lf 53328528777241) (lf 9298023808194401697964) (lf 128108608413863) (lf 3539307))) (node (node (node (lf 2885902347) (lf 102265050841116) (lf 2885902347) (lf 2885902347)) (lf 129205167038635) (lf 1053955576194228362) (lf 68727597867123)) (node (node (lf 12013756563) (lf 15436464230) (lf 12013756563) (lf 12013756563)) (lf 133602810945683) (lf 14698586323) (lf 3326211)) (node (node (lf 120409073885339) (lf 128657491050586) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184537) (lf 53332555702301) (lf 3227973)) (node (lf 123705863938201) (lf 11806492703664571351072) (lf 136905372803273) (lf 3342709))) (node (node (node (lf 918828891648401546) (lf 100066161770526) (lf 918828891648401546) (lf 918828891648401546)) (lf 12684992683) (lf 44535523139655) (lf 139104933028053)) (node (node (lf 30238650327047) (lf 133053121708086) (lf 30238650327047) (lf 30238650327047)) (lf 12685058227) (lf 7852466261) (lf 3293467)) (node (node (lf 6936696433977169445004) (lf 16912449637) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399648939) (lf 106390194929471084095537232) (lf 3162451)) (node (lf 1859747) (lf 1630279) (lf 129207851638955) (lf 3441023)))) (node (node (node (node (lf 1006706695) (lf 16107307024) (lf 1006706695) (lf 1006706695)) (lf 127005338427527) (lf 7047159881) (lf 1135039063399416012)) (node (node (lf 113811198828687) (lf 12885426211) (lf 113811198828687) (lf 113811198828687)) (lf 97318524526737) (lf 53331750363153) (lf 2072701)) (node (node (lf 101715094462601) (lf 126456722931776) (lf 101715094462601) (lf 101715094462601)) (lf 12282388631) (lf 66526426767385) (lf 3211569)) (node (lf 1318945) (lf 95509714816837451367415836) (lf 860261) (lf 3342691))) (node (node (node (lf 40133852274697) (lf 10201374744) (lf 40133852274697) (lf 40133852274697)) (lf 11879653513) (lf 99740291233316286277107722) (lf 63228563054643)) (node (node (lf 1812111379) (lf 16643981347) (lf 1812111379) (lf 1812111379)) (lf 63225610018867) (lf 132505178546321) (lf 8658067553)) (node (node (lf 50031738740763) (lf 119860592590926) (lf 50031738740763) (lf 50031738740763)) (lf 94300641405253634983526424) (lf 120410617757850) (lf 3178813)) (node (lf 35736342700049) (lf 1581215) (lf 127558852591782) (lf 3342701))) (node (node (node (lf 13624254603) (lf 119857237147676) (lf 13624254603) (lf 13624254603)) (lf 6862972516324592599178) (lf 6241755211) (lf 68727329415221)) (node (node (lf 86321931657363) (lf 16644423800) (lf 86321931657363) (lf 86321931657363)) (lf 6863008549520194945170) (lf 120410819158163) (lf 3514795)) (node (node (lf 120409073868947) (lf 138553095848026) (lf 120409073868947) (lf 120409073868947)) (lf 9150449853405433495704) (lf 105181121517887267174711324) (lf 3162439)) (node (lf 123705863905425) (lf 12953559201) (lf 1080992019110232232) (lf 3449251))) (node (node (node (lf 17043571204103) (lf 113260301500446) (lf 17043571204103) (lf 17043571204103)) (lf 15906250925) (lf 12322848423588720623630) (lf 1117027414004367540)) (node (node (lf 87421443301511) (lf 12482797626) (lf 87421443301511) (lf 87421443301511)) (lf 12416622741) (lf 14295916693) (lf 3440927)) (node (node (lf 846763051944411276) (lf 138553901154406) (lf 846763051944411276) (lf 846763051944411276)) (lf 102816351084699) (lf 106390194929469984315408416) (lf 3178841)) (node (lf 1384611) (lf 12027736542807803314182) (lf 129758144315562) (lf 83572547584016)))) (node (node (node (node (lf 2617434119) (lf 85772107743256) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 15638077641) (lf 1135039063399170220)) (node (node (lf 82209907429036952849072140) (lf 14630469667) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 106114751783057) (lf 114912858316945) (lf 14020102025498824769596)) (node (node (lf 828750302635278472) (lf 136352327729216) (lf 828750302635278472) (lf 828750302635278472)) (lf 1515577) (lf 51133398278171) (lf 3326259)) (node (lf 53328528793629) (lf 139100906021037) (lf 57731273482311) (lf 3211625))) (node (node (node (lf 110511187435657) (lf 133051108442136) (lf 110511187435657) (lf 110511187435657)) (lf 15637749897) (lf 129207314784459) (lf 1666395090623021106)) (node (node (lf 5570256915) (lf 12215238710) (lf 5570256915) (lf 5570256915)) (lf 63225878470707) (lf 8855378520966094717072) (lf 8657838145)) (node (node (lf 85232590831888008332066826) (lf 128656685744206) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 101717107875993) (lf 53332555816989) (lf 3408193)) (node (lf 88521357631641) (lf 1499311) (lf 66527500754985) (lf 3391859))) (node (node (node (lf 11476885643) (lf 128653330300956) (lf 11476885643) (lf 11476885643)) (lf 4094009387) (lf 7315628109) (lf 112434676543674628493180980)) (node (node (lf 117110136348821) (lf 12214362166) (lf 117110136348821) (lf 117110136348821)) (lf 4094074931) (lf 16309182611) (lf 3244303)) (node (node (lf 8043618172539944263818) (lf 16107962464) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 33539064422427) (lf 6376087631) (lf 3359055)) (node (lf 8265006124671624741008) (lf 614467) (lf 59930565173323) (lf 3375485))) (node (node (node (lf 9961593089371192508422) (lf 126454441230366) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 11879702699) (lf 114912858300559) (lf 66528306077785)) (node (node (lf 12282175639) (lf 12483076154) (lf 12282175639) (lf 12282175639)) (lf 1499191) (lf 1720518) (lf 3178789)) (node (node (lf 17044242358287) (lf 138554169589866) (lf 17044242358287) (lf 17044242358287)) (lf 35738222026797) (lf 15101198496) (lf 3440987)) (node (lf 1482921) (lf 15503794375) (lf 68726792478765) (lf 10939924496))))) (node (node (node (node (node (lf 1204359) (lf 9664225296) (lf 1204359) (lf 1204359)) (lf 56628540137479) (lf 15503777927) (lf 132507057873101)) (node (node (lf 113810124972175) (lf 138549069316126) (lf 113810124972175) (lf 113810124972175)) (lf 11745452175) (lf 114363102445710) (lf 13872528070709319761976)) (node (node (lf 12282159239) (lf 136351925076026) (lf 12282159239) (lf 12282159239)) (lf 1396146674501730326) (lf 14094483606) (lf 3326245)) (node (node (lf 88521357615255) (lf 138554706460786) (lf 88521357615255) (lf 88521357615255)) (lf 68723570860077) (lf 106993846205060452603936802) (lf 3375457))) (node (node (node (lf 10134610055) (lf 100065759117336) (lf 10134610055) (lf 10134610055)) (lf 3288670217) (lf 58829174317131) (lf 132506990739632)) (node (node (lf 6493974569610265067656) (lf 15436374118) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607913) (lf 123709085573265) (lf 16980541628)) (node (node (lf 32437539397651) (lf 827459) (lf 32437539397651) (lf 32437539397651)) (lf 66524816023607) (lf 12765570287955624935450) (lf 3522871)) (node (lf 53328528793617) (lf 139100905971869) (lf 1612345298024710182) (lf 3441003))) (node (node (node (lf 1812062219) (lf 10940022812) (lf 1812062219) (lf 1812062219)) (lf 10994520700901422022666) (lf 129206509461643) (lf 134156727763122)) (node (node (lf 10403111059) (lf 14631157850) (lf 10403111059) (lf 10403111059)) (lf 92487031319405306755432466) (lf 63228026183699) (lf 3260675)) (node (node (lf 120407060603027) (lf 123159932829786) (lf 120407060603027) (lf 120407060603027)) (lf 136901614280857) (lf 68725987057749) (lf 3547567)) (node (lf 123708011454623) (lf 35738222010417) (lf 132506789404841) (lf 3178869))) (node (node (node (lf 95118293049483) (lf 10603487262) (lf 95118293049483) (lf 95118293049483)) (lf 7315267629) (lf 14027432077) (lf 139104664576213)) (node (node (lf 17044108140551) (lf 126456051843126) (lf 17044108140551) (lf 17044108140551)) (lf 4094074901) (lf 6241820755) (lf 3375385)) (node (node (lf 103914654638235) (lf 1966181) (lf 103914654638235) (lf 103914654638235)) (lf 1414163272302936090) (lf 53332555800609) (lf 3539279)) (node (lf 1368227) (lf 1745097) (lf 130307900334283) (lf 3359103)))) (node (node (node (node (lf 1335443) (lf 9664503824) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 7047028807) (lf 139104396091597)) (node (node (lf 113811198697611) (lf 12215148598) (lf 113811198697611) (lf 113811198697611)) (lf 35737416572945) (lf 53331750412361) (lf 16712106168)) (node (node (lf 84628054252200188107210760) (lf 119859653066816) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12416639143) (lf 66526963769417) (lf 3162411)) (node (lf 10671579287) (lf 35738221912093) (lf 133056343859362) (lf 3514795))) (node (node (node (lf 13355901063) (lf 113259898847256) (lf 13355901063) (lf 13355901063)) (lf 12416524455) (lf 58829174300683) (lf 1990771)) (node (node (lf 7674638256168252833928) (lf 1966243) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855301943827363070096) (lf 132505178579089) (lf 1056863)) (node (node (lf 50029859659795) (lf 16241279043) (lf 50029859659795) (lf 50029859659795)) (lf 66524816023605) (lf 14698561690) (lf 3440955)) (node (lf 35736342732817) (lf 1581243) (lf 127558852821190) (lf 3178861))) (node (node (node (lf 5033385995) (lf 105563585773596) (lf 5033385995) (lf 5033385995)) (lf 129204227498123) (lf 1053962173263995018) (lf 66528306159701)) (node (node (lf 14161240211) (lf 15704899690) (lf 14161240211) (lf 14161240211)) (lf 133603213631667) (lf 16309199059) (lf 3350935)) (node (node (lf 120407194820755) (lf 16107913306) (lf 120407194820755) (lf 120407194820755)) (lf 136901614182553) (lf 68725987057693) (lf 3260741)) (node (lf 106113677893777) (lf 11806492703664571285536) (lf 136905372803241) (lf 3252619))) (node (node (node (lf 918828892453707914) (lf 102265185058846) (lf 918828892453707914) (lf 918828892453707914)) (lf 11611234445) (lf 44535523139599) (lf 139104933028021)) (node (node (lf 10256524826167014998022) (lf 136351656640566) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12148170901) (lf 5973385237) (lf 3490077)) (node (node (lf 720662262378037388) (lf 16108011622) (lf 720662262378037388) (lf 720662262378037388)) (lf 103916399583387) (lf 106390194929471084095537184) (lf 3277139)) (node (lf 368681) (lf 56630151028807) (lf 129758144512202) (lf 3473791)))) (node (node (node (node (lf 1543626759) (lf 133050571571216) (lf 1543626759) (lf 1543626759)) (lf 6715398561535624495238) (lf 14027399367) (lf 1135039063399415980)) (node (node (lf 6420178585566483398790) (lf 12886237248) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 132503030849709) (lf 12396576851988690042896) (lf 68727329366109)) (node (node (lf 720660063086346376) (lf 128655746220096) (lf 720660063086346376) (lf 720660063086346376)) (lf 100617327796375) (lf 12691900403601361141784) (lf 3162419)) (node (lf 18144022470681) (lf 95509714830349899516968988) (lf 893029) (lf 3424615))) (node (node (node (lf 84122371432583) (lf 126454038577176) (lf 84122371432583) (lf 84122371432583)) (lf 15637815465) (lf 120410416455883) (lf 1666395641519816786)) (node (node (lf 3422740499) (lf 16644333688) (lf 3422740499) (lf 3422740499)) (lf 63225878454323) (lf 132506252353681) (lf 8658067521)) (node (node (lf 50031738707987) (lf 123159127523406) (lf 50031738707987) (lf 50031738707987)) (lf 94300641436780481642561560) (lf 53332555817045) (lf 3277117)) (node (lf 53328528744465) (lf 1532087) (lf 127008761233574) (lf 3285391))) (node (node (node (lf 10403045515) (lf 123155772080156) (lf 10403045515) (lf 10403045515)) (lf 8633913990596238000266) (lf 7315497035) (lf 68727597867093)) (node (node (lf 117108525670547) (lf 16912859260) (lf 117108525670547) (lf 117108525670547)) (lf 8929061900174174208146) (lf 133604958691475) (lf 3547567)) (node (node (lf 120409073868939) (lf 15033213024) (lf 120409073868939) (lf 120409073868939)) (lf 1531963) (lf 6510338139) (lf 3211591)) (node (lf 123708011454617) (lf 106115557171361) (lf 1117020816129196200) (lf 3539321))) (node (node (node (lf 43432789811215) (lf 119857371365406) (lf 43432789811215) (lf 43432789811215)) (lf 12684992653) (lf 12322848423588720590862) (lf 1135041812513849524)) (node (node (lf 10671562903) (lf 113262180548666) (lf 10671562903) (lf 10671562903)) (lf 16443187381) (lf 16443416725) (lf 3473695)) (node (node (lf 846764701413179532) (lf 16108044394) (lf 846764701413179532) (lf 846764701413179532)) (lf 846779546229620890) (lf 1843408) (lf 3211609)) (node (lf 1417379) (lf 13893181639) (lf 129207784521898) (lf 85771570872336)))) (node (node (node (node (lf 4765048839) (lf 86871619387416) (lf 4765048839) (lf 4765048839)) (lf 3288670247) (lf 14027399305) (lf 132507057856721)) (node (node (lf 79724190736521) (lf 14631067738) (lf 79724190736521) (lf 79724190736521)) (lf 132504104607919) (lf 123709085573321) (lf 14020102025498287898684)) (node (node (lf 828750302635262088) (lf 138551351017536) (lf 828750302635262088) (lf 828750302635262088)) (lf 35737953558581) (lf 51133398212635) (lf 3359031)) (node (lf 18144022437905) (lf 139100906021021) (lf 57731273482279) (lf 3260777))) (node (node (node (lf 110512261243017) (lf 136349643374616) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034123400) (lf 120410282221707) (lf 134706483716307)) (node (node (lf 5570453523) (lf 12483674170) (lf 5570453523) (lf 5570453523)) (lf 63225610002451) (lf 8855446076609772716176) (lf 3162371)) (node (node (lf 85232590957988797898440714) (lf 16107814990) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 136901614297257) (lf 68725718605909) (lf 3440961)) (node (lf 123705863954589) (lf 1499295) (lf 13282128667113555558440) (lf 3424627))) (node (node (node (lf 13624369291) (lf 16107405340) (lf 13624369291) (lf 13624369291)) (lf 3020251149) (lf 14027432139) (lf 112434676557187076642734132)) (node (node (lf 954862087250813074) (lf 113261912113206) (lf 954862087250813074) (lf 954862087250813074)) (lf 7852171315) (lf 133605361344659) (lf 3457297)) (node (node (lf 8043618172539877081226) (lf 133055940280416) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 32439015923739) (lf 6376087583) (lf 3408207)) (node (lf 319523) (lf 680003) (lf 1630362445917470794) (lf 3391869))) (node (node (node (lf 96216999387275) (lf 128653464518686) (lf 96216999387275) (lf 96216999387275)) (lf 97318524510351) (lf 113813078204559) (lf 66528305946681)) (node (node (lf 10671546515) (lf 126456320278586) (lf 10671546515) (lf 10671546515)) (lf 31339772796967) (lf 14094483606) (lf 3195173)) (node (node (lf 10551960966121102983190) (lf 16242311282) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 35738222026781) (lf 15101198496) (lf 3473755)) (node (lf 1482925) (lf 13490512007) (lf 59930564993069) (lf 11678122000))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16824c5c4d909f9 0x168a4c6c3db07c2 0x12124c7c1df03ca 0x1bc24c8c489082e) (w 0x264e39d86f18fd2 0x1fa439d499582fe 0x2574289883a932f 0x4d40bf49999302)) (q (w 0x267602c80969337 0x1d124cfc49d0909 0x1b543a147458dae 0x1f4a4d0c6f907a2) (w 0x269639f89a38faa 0x4d447d49a78d06 0x26ae2c585ae9353 0x1f4e3e987d50f15))) (q (q (w 0x1bc43c349ad8ae6 0x1ac24d8c183135f 0x1f424d9c6d90fce 0x1fa43c349b58fd2) (w 0x26e63f487e6936f 0x26f635889bb8f0e 0x1fa439549bf8ae6 0x1d443c287049383)) (q (w 0x27161f189c383e6 0x1e624e3c1bb0ae5 0x1e662d386d38da6 0x1ac44dcc9b90fa1) (w 0x26d64da871e9393 0x17624e5c4430a59 0x9c24349cd8462 0xfac21d8010939f)))) (q (q (q (w 0xfaa4e8c3f70806 0xfaa4e9c49d0946 0x1b5c37d49d58876 0x1fc63f886b093af) (w 0x1bec35886d70fe5 0x276e1bf885e93b3 0x27761e6837f10a9 0x6024efc0fb0a09)) (q (w 0x278e0d489e1826a 0x27962ab855b10ed 0x27944a3855f10f1 0x6a40d2880c93cb) (w 0x7ac169801093cf 0x1c5e3ec871693d3 0x1a6a4f5c3270605 0xe163598659070a))) (q (q (w 0xfaa4f6c4170a09 0x27be20b84090936 0x27c60d180e90305 0x1cea4f9c2eb05a9) (w 0xf341b189f59382 0x27de35a81a90702 0x27e60e581cd1221 0x1d324fdc6050c49)) (q (w 0x154c1f187830f9e 0x27f633086468aa7 0x21aa4ffc6050bdd 0x1f72500c3b50766) (w 0x1e3c3c64a038db2 0x281e3dc8762940b 0x1af44384a098fde 0x1af44194a0b90f2))))) (q (q (q (q (w 0x1e3c3b24a0d9056 0x1b4636887228ecb 0x1cf2391c9af0ae1 0x42507c7df0fc2) (w 0x1de2508c1470296 0x28563c38a138fd2 0x1cb250bc6d50e61 0x2866379872d8fc2)) (q (w 0x23ea50bca170f01 0x258a50dc8f30d7a 0x1af44874a1d8d6e 0x284447c4a1f928e) (w 0x227c0084a119126 0x5340a28149113f 0x284c3ee41459422 0x284645d80108293))) (q (q (w 0x42510c8970021 0x224c0084a239146 0x289620084809127 0x24323f6c7ed0d61) (w 0x10dc2984a27888a 0x574005815a9453 0x57624c83ea82b7 0x5440084a2b921a)) (q (w 0x1fa438f4a2d829e 0x26d64da8306945f 0x1cea518c9a50d09 0x1b4437a4a33945e) (w 0x223e4478010946b 0x1be251bc7e10fbd 0xc9c4b046d58daa 0x1bfa37cc8e31222)))) (q (q (q (w 0x1ca60f987290fb6 0x1c0c16386c90e31 0x28e63a483e28d93 0x1c1a45dc8bb0401) (w 0x270a367c1f30d9e 0x14ba171c3e305c6 0x198434747078196 0x28ee27d84889387)) (q (w 0x4251ec4db0a01 0x1cb43904a3f819a 0x290e33086449483 0x1d72522c58b0be1) (w 0x1f843bd475d8fd2 0x1adc359891c948f 0x21c435d88849493 0x293625585769497))) (q (q (w 0x1a4433685cd07d6 0xfdc2434a4f8d1e 0x294e330868a94a3 0x11dc52aca070ded) (w 0x2966307862894af 0x296e48886b91239 0x296c35e86bb12c1 0x8342e385b494b7)) (q (w 0x297e18e868e94bb 0x121c240805b012d 0x23142b0886a94c3 0x2996222852c94c7) (w 0x299e1c0837f10c9 0x1ac41e789970fcd 0x21841bf8904932f 0x21241c988d694d3)))))) (q (q (q (q (q (w 0x26864d0818294d7 0xcd64b587290669 0x42536c88b0021 0x156c43e489b9136) (w 0x161443f4a6f92b2 0x256a539c88314e3 0x156c4af8a758b0a 0x156c4344a7794e6)) (q (w 0x4944a348a39146 0x27bc3154a7990ae 0x29f6268850094f7 0x29fe11682310c55) (w 0x18a4313841d0bad 0x2a0e4ec81829503 0x2a1602f85f50b21 0x215c4b18545128d))) (q (q (w 0x9b413c85f4950f 0x2a2e232861c9513 0x12fe1f383e9097d 0xd4e1aa81fd06a5) (w 0x1cbc1aac7d50f7d 0x122422f844e8e5f 0x1fa43dd4a8d890e 0x2a4650783cc951f)) (q (w 0x156443a809310d5 0x283c34e4a938ab6 0x2a5e26683ea952b 0x2a663de87e10e41) (w 0x15d23ddca030f75 0x3fc00845758fa6 0x27d41b247d38206 0x1f6435f4a03879a)))) (q (q (q (w 0x7cc00186fd1537 0x2a7e2898684953b 0x1ef2550c64d1109 0xc9c48b47bd8fc2) (w 0x2a844434aa392f6 0x1b0435f80029543 0x1b0601784868d7f 0x20fa552c64d0c75)) (q (w 0x2302553c325064e 0xfaa554c8bd064e 0x1b5c3994aab8942 0x15d41958a9e8daf) (w 0x7b42c745758a26 0xd944e087dc8b1f 0x17402f85f68e67 0x1cce399869c953f))) (q (q (w 0x12ea556c4430911 0x2abe3138629083a 0x17c2558c32707a1 0x156c43a4ab38c0a) (w 0x158443c4ab58ab2 0x110c55acab5126e 0x192c3514ab793ca 0x1abc1bf8a029573)) (q (w 0x192c1bc86a69407 0x2af630286a29577 0x20ca501c2bd1405 0x21c255fc81f0ab6) (w 0x156c4364ac1864e 0xaf431e4ac391c6 0x2b1e33e8636958b 0x2a4e0498a931191))))) (q (q (q (q (w 0x21aa451c8a30021 0x13fa564c8c90ab6 0x17e455c4acb81e6 0x23c5644acd8c6e) (w 0x2b4632586a6959f 0x1ea2569c1550a5d 0xbe435147a98f72 0xaf41b24ad58d52)) (q (w 0x2b662fc86a295af 0x1e9256dc557118d 0x128424347a58fc2 0x1efc3ea87a695bb) (w 0xd8a3dfc6370bbe 0x17143124adf8dae 0x2b8e2fc862495c3 0x1d243b6c7d90ed9))) (q (q (w 0x2b9e326894495cb 0x29b2574c4a50aed 0x14d2048c091012a 0x19b43534aeb8886) (w 0x2bbe195891c95db 0x14d2578c3c11181 0x1f543cb4af389b2 0x1f5620084888f2f)) (q (w 0x28ae486849f1455 0xfaa57ac0570909 0xe244274af787ee 0x26d64da868295f3) (w 0x2bee016803109fd 0x21c257ec3f70901 0x2c062b08aff95e2 0x121a581c0c70a01)))) (q (q (q (w 0x15da582c90d1456 0x289c4874b07883a 0xaba513c5570ab2 0x8dc2eb4b0983fe) (w 0x141a585c6250c52 0x105c1f54b0d8806 0x2c3e2bb850508be 0x133426d89d10a09)) (q (w 0x2c044868501112e 0x243c2af8afe93a3 0x19da4e8c9d11603 0x2c46345869105ee) (w 0x243c51584cd0a01 0x2bc4438855f0ac2 0x28b42984b138aee 0x225c2ad88710806))) (q (q (w 0x24342ab890f13a2 0x2c4c28289110ab2 0x289c0468a3a93a3 0x156c43888970fa6) (w 0x27444888559121a 0x1f4c51381510a6a 0x225c488855b10e2 0x161448b4a2793a2)) (q (w 0xbc27e4a2d922a 0x13f2589c0c71442 0x2c4c2974b1588f6 0x17c2964b1393a2) (w 0x120a589cb130a5e 0x21c42b0890d1456 0x28ae02f815100ae 0x15ea566cacd0bbd))))))) (q (q (q (q (q (q (w 0x15844388b178316 0x28ac2988445121a 0x13344e884fb144e 0x15845824a2b9626) (w 0x1f4c5108871004e 0x13ec06584cd1456 0x274444b8a271626 0x2746325868a912f)) (q (w 0x16e43484a278b72 0xd42582c31d1457 0x8ec2ea4b1385d6 0x2c0258cc68b0d1e) (w 0x1ea42f14897912e 0x2c6e10b85b09603 0x29b20aec49f02b9 0x208c0084b1d829e))) (q (q (w 0x1b643ee869e9047 0x2c7e2ae88c68db3 0xf8c0018a9b0e91 0x2a6e58f88c48e93) (w 0xace15982bb1539 0xfaa0fac1f50021 0xa2c31642bb8962 0x2c861bc86a8963f)) (q (w 0x2c8e45e83251049 0x2c9646285591191 0x2c9e35a86bd123d 0x14c2594c4d90a01) (w 0x134c2974b2b887a 0x2cbe2218480965b 0x8ee345823b0d1d 0x15ba364c6c903e5)))) (q (q (q (w 0x1922598c17f135e 0x1f843794b33859e 0xd9450c8180966b 0x1a1259bc381034a) (w 0x19344dcc6b11372 0x2cee4de856e9673 0x148c59eca470fd5 0x1ad429d8b3f8d62)) (q (w 0x10b43a44b418aae 0x105c2da442d884a 0x9e43514b43883a 0x14b402f844c968b) (w 0x28d40c1444d8a5e 0xe4c1e64b47860a 0x28c41e64b498d6e 0x74425e4a318d76))) (q (q (w 0xfa41f385770af6 0x17941af863c9697 0x148c36c8778969b 0x2d3e27d84f88ef3) (w 0x18aa5a8c2a70c4d 0x2cd43bd4b538b86 0x4d4293899b0ef7 0x2d563f786b0966b)) (q (w 0x1a1c14585b90c55 0xaea5abc33307a2 0x49429342bb8956 0x26bc2b94b598856) (w 0x2d6e091817e935f 0x2d761f584cd0895 0x149a5afc4010a0d 0x17c57a4b618a76))))) (q (q (q (q (w 0x2d8e30585ee95eb 0x18242ec4b658872 0x2d9e33586630402 0x2da60bf8a350609) (w 0x23025b5c60511ad 0x18241004b6d8556 0x8ec58c82eb16df 0x2dac4684b718d1e)) (q (w 0x26bc0bf4b6b8d66 0x2dce2e385b0935f 0x123c2b94b75841e 0x2de60d1882496ef) (w 0x15141bc81751091 0x266a5bdc6990d36 0x1fac3584b7d93b2 0x21ac5be88be96ff))) (q (q (w 0x2e0e1cf88489703 0x2e1629d853d11ae 0x1faa5c3c53b1675 0x1fae35887df0fc2) (w 0x235c29d8b898d32 0xf8a5c5c64b0cce 0x46441247538ea6 0x18741088b72971b)) (q (w 0xc42d84b738402 0x2dcc0fd8b670b5e 0x162c321866b0cce 0x68c5c04b7387d2) (w 0x23425c0c86b0abe 0x2e464648b8f95d2 0x5fa5c0c3b71702 0x2e044124b9393b2)))) (q (q (q (w 0x140407180fd020a 0x2e5607e88249703 0xb2c11d8b6f1631 0x2e5e4f9868e96df) (w 0x191c28080c916de 0x155c5c54b6f8cc6 0x122c2bb4b8b8bf2 0x2e2e5c58b909733)) (q (w 0xc142b789b70e3d 0x2e4607481a3136f 0x6e41e68a0f0d3d 0x28044604a0f8702) (w 0x2aa40d489b69737 0x14ec1d788bd1182 0x155c468860511ae 0xb5417784f8936f))) (q (q (w 0x222c43589b705df 0x283c45f49b78562 0x14ec1da83bb1182 0xcac468860511ae) (w 0x17e44db80f7104a 0x140406480e3117a 0x283e2458570936f 0x1c43f484850f0e)) (q (w 0x6a41828b470e3e 0x1c7e45e88c11552 0x14ec38f83af05dd 0x21ac468860511ae) (w 0x26dc289882501ee 0x155c28080e30192 0x23545c586470562 0x231c5c0888b16de)))))) (q (q (q (q (q (w 0x26de0eb857a8e3f 0x75c0388aa9168d 0x12942bf8485032a 0x21ac084855f11a2) (w 0x23425cec0e3117a 0x2342428b9f894a 0x14040648011173a 0x191c158871f1192)) (q (w 0x2e045b788d51716 0x1a2a38fc8c71116 0xe0445f4b6f8c3e 0x28041dd8b819182) (w 0x16e43454b8b90d6 0xe0436c4b9d8b42 0x1ac446088bf0fce 0x1b664358a010776))) (q (q (w 0x13f23f3c25313d1 0x1c7e38f8ba18812 0xda45d1c6d70fe5 0x14b438f4ba58d62) (w 0x32422380108e3f 0x2e9e27e85010812 0x19225d4c3bb10d5 0x1c7c2f3888b174e)) (q (w 0x1c9e3a387268e3f 0x2eae35883050fe6 0x14025d6cb571181 0x12025d7c4fd005e) (w 0xac2404bb18916 0xc743414bb3890a 0x1c7e5d7871e976b 0x100c5dbc0270911)))) (q (q (q (w 0xec45c04bb9961a 0xe241b24b81876e 0x8045ba82d49777 0x162c13887e70c3a) (w 0x2ef618488bc96eb 0x2d9c2d88317042d 0x80c5de4b678b16 0x18742e385b1062a)) (q (w 0x1f843908b6703f6 0x15402f8b7b0fbe 0x3240088b750bee 0xfa42fc850101c6) (w 0x19ac325888b16e6 0x235c32482b109ee 0x1c7c2c586430cce 0x17c51f47df918e))) (q (q (w 0x19243ef8b2d0a5a 0x222c38f858b16e6 0x191c2c58b708e3f 0x2dac46a86630c86) (w 0x2e8238fc88b0e3e 0x21c43547df975e 0xcfc34847e18ffe 0x2d9e30388d0947f)) (q (w 0x95238fc71f07d6 0x23225b8c0590fce 0x11942bb4b738aee 0x2c625bdc3eb16eb) (w 0xfaa5d0c3eb09e6 0x23443038bbd899e 0x69c435471f8e3e 0x15da5e0c7ff177f))))) (q (q (q (q (w 0x1e143e54bc396de 0x2f161f1865d0ea2 0x1a425e3c30b0d1d 0x2f262e585b1045e) (w 0x16c2185c30b0c89 0xf8a5e5c5cb041e 0x27342db474d8e9a 0x170c34549cd8b5e)) (q (w 0xcac0eb8824979b 0x2e2a5e7c8bd1552 0xd8c1b48bd1826a 0x2f5633086a297a7) (w 0x21aa5ebca8310d5 0x1f4c0798b7996f2 0x2e6a5ecc88b0022 0x1ffc5edc1a70376))) (q (q (w 0x2f7e21e852c97bb 0x140a5f0c15d0aed 0x6ec3ff4be387da 0x2f9e3258b1897cb) (w 0xf8a5f4c1350a4d 0x1f4c28047518ea2 0x1ac23e9c88b10d6 0xbc433c4beb8abe)) (q (w 0x1a1a5f6c6430c92 0x199432349c99392 0x173c135820116e2 0x12145d986250c52) (w 0x2dc621c849b0bea 0x2fbe0d181b91735 0x16842d382230b81 0x23445b887de97e3)))) (q (q (q (w 0x2dc6445871f07d6 0x1f860d481bb0fc1 0x144c28080f31049 0x1c7c24d8b0a97e7) (w 0x1f7c5b888d107d6 0x4945c188be96e3 0x2b941f14bf5826a 0x94c18a8b9695cb)) (q (w 0x3245d380110bea 0x2e5e4458501175e 0x1ffa5fbc3cf1181 0x6a40d388c10556) (w 0xdc45e988be97f3 0xf325e9c2b10482 0x2e2c4608a5f94be 0x1e3c3c04bfb9402))) (q (q (w 0x191c38f8b9697fb 0x22fa5cbcb710cc6 0x2e8c3584ba99752 0x212403681749747) (w 0x484092824d04a6 0x266c0bf8379117e 0x1d1c3f186fb0d3a 0x15c43c687910f1e)) (q (w 0x1bee3ff853b034e 0x22f441281bb0ae9 0x28041df80f71182 0x17d43ff86fb10d6) (w 0x2c2c245847b0952 0x140427e80e311a2 0xfa438f853b11aa 0x235c27b864b172e)))))))) (q (q (q (q (q (q (q (w 0x15d63ef8b710cce 0x231c29684430fbd 0x2e3c3ef45758aea 0x15d62ba88c90df7) (w 0x2b24463818f0a5d 0x231a0c7c5630aae 0x11ec435852d0abe 0x63c4648577162e)) (q (w 0x15d428084fd0fbe 0x4940958ba8831f 0x1e3606d84f88aeb 0x235a5d1cba306c9) (w 0x94c1774ba98d46 0xc545d380110bea 0x222c2808baf0192 0x63c3238b710e3e))) (q (q (w 0x17bc030844a831f 0xccc5ca42ef8be2 0x1a8a5cac8c11552 0x1acc46b8ba78cce) (w 0x300629d8ba897ff 0x14ec5f589bb0ae1 0x23545ff818e9377 0x63e38f8b71172e)) (q (w 0x2cf63588b3d0a49 0x2dc614585b90c4d 0x2e5e0668baf0021 0x2fae030844b0a5e) (w 0xb440fd85d91635 0x10144f4801104aa 0xfa433189cd17d6 0x27a603086490c86)))) (q (q (q (w 0xdb61b6826d04a9 0xec403b8b371181 0x22fc3ff886b14c6 0xdd425b818905aa) (w 0x15dc2bd8121019a 0x222c462844b0a5e 0x235c57482b100c2 0x222c1f4866713d2)) (q (w 0xdd6321864905e2 0xfac4f4c45f0aed 0x29142c585ef06ea 0x2cb2531c71f031e) (w 0x112c324888b172e 0x2d8258dc3e900c2 0x1f743c0869d17a2 0x1cac39887e90f1e))) (q (q (w 0x155c1b88bd3117e 0x100427e472b8a76 0x110c39588c68f03 0x291433388d71636) (w 0x108c32186490c96 0x63c38f858b0bde 0x235a3f4ca631192 0x10f446386a90e56)) (q (w 0x298c46487e907d6 0xdb421186430c96 0x162c32485ef00c2 0x222c38f818f148a) (w 0x1fa62e186248e57 0x117c3548bed11a2 0x1841b6837507d6 0x235a1b6c88b0c92))))) (q (q (q (q (w 0x1ae435a88d50cc2 0x17bc395836d1192 0x63c2c58a450c86 0x2824358418f8e3e) (w 0xdd603b818086db 0x14143b183ed08ed 0x2a0c3f780e30f72 0x602395c0770d62)) (q (w 0x1ffa3b1c07714ae 0x7b42c647ef80ee 0xb5e0f582d68b1b 0x86a10bc1e7042d) (w 0x7b42c8421b83ce 0x9560f482548b23 0x86212bc1e904ad 0x7ac16a421983ce))) (q (q (w 0x222e0f589f285ab 0x922046c08d0121 0x16542df409183c2 0x16fe2cc865c8493) (w 0x10d21fac3db07e9 0xf74219443587ba 0x17062ca85c08867 0x196a32ec5990cbd)) (q (w 0x78c163465b8b32 0xb160f182c4858f 0x822161c1e30585 0x165c301420983be) (w 0x18062cb86008c07 0x132a264c3df0991 0x78412344cb87be 0x82e0ef820a848f)))) (q (q (q (w 0x161a1f9c3db07e5 0x7942c4458783ca 0x197e2ad89f08b13 0x266a4f8c0f314f9) (w 0x155c5b0499b8abe 0x278e2ad89e293e7 0x2a1219ac8b50669 0xf742164a0983da)) (q (w 0x295e2ab8b86885b 0x1d8a4d7c55b135d 0x156c4dd47638ac2 0x298e2ad8b909377) (w 0xa365c6cb0005 0x1b0c00146cd8d9a 0x1b1636280028d87 0x7ca001c6c70005))) (q (q (w 0x1bfc0f946c78dfa 0x1bfe38081f28dfb 0x7ca380c70303e5 0x1d2c1f141f38e0a) (w 0xf8e3a783e28e07 0x1b7a358c7f30d61 0x1e3c37746df8f72 0x1ba63a386e88ddf)) (q (w 0x1b82382c7d90ea9 0x1f6438446e18fb2 0x1c3e3ec870e8e13 0x1bf2361c7db0d85) (w 0x1f6c38146fd8fb6 0x1b163e786c48e07 0x1d3237fc7cf0dfd 0x1edc3b547478f9e)))))) (q (q (q (q (q (w 0x1d363db879e8e97 0x1c02001c7b70005 0x1edc1f147018f6e 0x1bb63c286ec87c7) (w 0x1b2a3a7c7850ee1 0x1e143a846cb8f0a 0x1c3639c870c8ea3 0x1b3238ec7390e39)) (q (w 0x79c00846cd8e72 0x7e60fc801083cf 0x420f6c1ed0021 0x7ac00841e983d2) (w 0x7de0fb801083d7 0x4239cc8690021 0x22cc0084755914e 0x1dc645780108ed7))) (q (q (w 0x423c2c8470021 0x22ac008478f916e 0x463fe80108f3f 0x802004c0090401) (w 0x3c100400d801a 0x8061f08586801f 0x8022c3c3e10b11 0x164c2c342018b26)) (q (w 0x16262af8b348b0f 0x295a3dbc05d1411 0x1ad44dd47b98d6a 0x1f665de818e8f9f) (w 0x29b23edca4d11a1 0x1f623f9c48500b2 0x175c31547fd8fb6 0x175e30d827503f6)))) (q (q (q (w 0x222a423c12b1775 0x1634321430d861a 0x23041ea86a690d3 0x229e35986bb11ae) (w 0x1bee1f584cf0df5 0x22ae006800903d5 0x1bea457c37f0799 0x4ac42446fb8fb6)) (q (w 0x22de30786a29167 0x27124ddc60f1615 0x1cea504c5bb0b7a 0xd742f14a579366) (w 0x2c6e1df886a950b 0xd9259ac6cb0e35 0x27a42964b618702 0x2e4621f8530970f))) (q (q (w 0xdfc5cbc12306c9 0x2e1e26c8b869777 0x2ef632284f30c91 0x198c46b86b311a9) (w 0x29540c04bd18cce 0x6044354bd388f2 0x2ffe02d844e97d7 0x186a601c4870902)) (q (w 0x3016312862b04ea 0x11c2603cb8f1189 0x10ac27e83ed06da 0x122c462844d118e) (w 0x2e3c3fe88cf0aee 0x302613c861886db 0xdb2605c6a30d4e 0x231a1b6c3eb099e))))) (q (q (q (q (w 0x23142ae84cf089a 0x30342678780981b 0xfac37d87fd06da 0x1ff61c886ce86db) (w 0x4ac34f81490a4d 0x2f320a4c3890a8a 0x10145364c0d8cc6 0x12dc3f78474981f)) (q (w 0x160c2ef47ef8916 0xdb63ed836c9823 0xf42609c9d90301 0x7442be4c1594ae) (w 0x30663668772982f 0x34007800914d9 0x307626086469837 0x177a60fc3d50d51))) (q (q (w 0x13642964c218f4a 0x309623086a89847 0x309e283840714d9 0x484614c4c10a5d) (w 0x2f44453857a9857 0xfac4688c0d11aa 0x1f6c1b6c6fb06da 0x1f6e263842c8df7)) (q (w 0x229e2ae85250a4e 0x1a725e8c3ed08e1 0x17e434c4c2d8fd6 0x30c63a283cc985f) (w 0x306a619cb9310d5 0xf3261ac3450696 0x281c23c4c3794ae 0x211c31985249873)))) (q (q (q (w 0x1cb45238c3b8d3a 0xe244d98b7f0fba 0x18cc34e4c3d8256 0x212427b8170987f) (w 0x4845fa81250d4e 0x310e27986a69883 0x22fc07482bd16d1 0xebc41288bd179e)) (q (w 0x6540eb8a010762 0x2da60bf886a83af 0x2f3e2fb82710c39 0x1e0423d858f0bde) (w 0xccc5c64c4589fa 0x2e36460831d172a 0x1e82623c0e30a09 0xde461b4c498ea2))) (q (q (w 0x313646b8c4b8d4e 0x304a627c60505dd 0x21ac4248077024a 0x304e0ca81c3039a) (w 0x314630087510f65 0x10946244c5384d2 0x281c34184730492 0xa3c37a86f71346)) (q (w 0x21ac03b89a10306 0xfb4071859b162e 0x232c27e85010fbe 0x23141f584e31186) (w 0x12dc3ff848b15d2 0x4940eb44258aee 0x74c0e3884910d6 0x2c5c0b581da83af))))))) (q (q (q (q (q (q (w 0x109432584f90d4e 0x230419981950a02 0x1ffc609882503ae 0x2ba44628577096e) (w 0x5ae1f586fb11a6 0x1bc443580770305 0x38c08786e7162e 0x1ffc57488c50a02)) (q (w 0x2312212c577096e 0x12dc3ff8ae91826 0x1e7412446e78aee 0x151454a49a18dfa) (w 0x6fc4248a6b1692 0x1a54326872b10d6 0x312a535c333032a 0x29ac46b816b09e6))) (q (q (w 0x2094199848b032a 0x1ffc0eb88c10dce 0x23141f58577096e 0x5ae37d88d315d2) (w 0x29ae1db80e91179 0x1dc45f89d70306 0x1a145c583810fae 0x3134199864d1462)) (q (w 0xd428a842509e6 0x1b9c412833302d6 0x12dc3ff81d71182 0xfac57488c50aee) (w 0x15ec0ca86fb11a6 0x29b201ac8d511a2 0x54c298416b80b6 0x2ebc0638a6c82a7)))) (q (q (q (w 0x14bc02f81d78a02 0x1b9e26684258a5a 0x3e408b4a9587d6 0x29b415e8037117a) (w 0x3e60a6814b117e 0x14ac57a8bb314d9 0xd454a88c69827 0x1bdc50387ee806b)) (q (w 0xdd2624c0770302 0x1d943f74c4b93b2 0x1ffa3f7c86b0fe2 0x301a624c4b71892) (w 0xd437388c70aba 0xe940b8403587d6 0x2c760a88b1c980f 0x30f45c98a6b117d))) (q (q (w 0x21ac41281250a8a 0x2d2c0e281d51092 0x234c2bd8195097a 0x7161f585770df6) (w 0x15ec0ca872b10d5 0x12dc3ff848b118a 0x7162bb88c7038a 0xaf439d89c1108d)) (q (w 0x22fc45e8b23079a 0xefc5c588491182 0x6fc0e181c70776 0x714395c19502f2) (w 0x231c2bd86fb11a6 0x211e1798c1a838b 0x1a3c35186a70c1a 0x235a535c66d0476))))) (q (q (q (q (w 0xfac01a8a6b038a 0x234439587ee838b 0x10ac37d88d30af6 0x3022395c577118a) (w 0x19b435186a716de 0xd42bb872b11ae 0x231c0e288cf07d6 0x19b460541c5971e)) (q (w 0xfac37381c48e57 0x1fbe33686a2838b 0x14021b7c36f04a9 0x192c3474c098982) (w 0x1402626c31d187b 0x4ac61d4c558626 0x1b9c4634c3b8a8a 0x2e3c1f588c50aba))) (q (q (w 0x151429241c5838a 0x19345d44b8f824a 0xbe43544ba98c96 0x316617c867498af) (w 0x189262dc3550ef9 0x268c62ec6810b72 0x1aa23bec5230efa 0x13f262cc6a318b2)) (q (w 0x31861f68c5f8982 0x2f941e74c638a46 0x189c312828b095e 0xde41d288c117cb) (w 0xea412a85f098cb 0x1aa4424863f170a 0x1df2633c53d1802 0x180a3bec42308be)))) (q (q (q (w 0x1794634c5df04c2 0x183c63286a898d7 0x3042632c53d1092 0x133c60086430bf2) (w 0x304663283eb0cce 0xfac2c186670c85 0x18942fc860f0bbe 0x148c2b684c10916)) (q (w 0x281434085b91822 0x1d144d18a470f4a 0x1ac43f68b7f0fe2 0x28144e34c118856) (w 0x2f9425787430ffe 0x171c312848b0c4a 0xe941d488c11836 0x3004354866906f2))) (q (q (w 0x271e29e88490c1e 0x1eb40dc83331861 0x36c2ef88c1104a 0x17e41bc83a50b06) (w 0x3004353864309f2 0x271c1f58667099e 0x11c23d6c53d1092 0x1e1c3ae8a1318c6)) (q (w 0x9cc60d475d8ada 0x122c31286290b8e 0x132a3aec6a50eba 0x123c2468be595ca) (w 0x148c293856d017a 0x177c3d58bfd140a 0x30444694c318bf2 0x18fc22085ee9823)))))) (q (q (q (q (q (w 0x2af2220cc0118ce 0x1df42f74c638c7e 0x133c1f5844118c6 0x233c38f818f0982) (w 0x110646988d51822 0x10ac26787ad10d1 0x2af430788cf07d6 0xbb43ae477d9802)) (q (w 0x16342158c310d4a 0x190c32388cf0b06 0xfac27184cf031e 0x1104325877d116e) (w 0x235446188cb11a2 0x234c46b88c7118a 0x1d765c286a88883 0xfd23bec42b167d))) (q (q (w 0xe945c643f58036 0x2ea435484f71372 0x16c2434cc0118b2 0x1a1c4f585b90406) (w 0x2aa446088bf057a 0xefc50083bb117a 0x1ec3a448b790d6 0x11c423c848f0092)) (q (w 0x1a042dc85af07da 0x310429484c70c62 0xfac2c288cd116e 0x17e430785df0bc6) (w 0x10ac44488c31196 0x2cfe31785db0b22 0x212446a862f10d1 0x2cfc46748698a7a)))) (q (q (q (w 0x1e943b288690c0a 0x1fc439389a3148e 0x235435887ed16fe 0x232446885370a72) (w 0x8ac1244869918a 0x18c4124c9b90d02 0x31ac3f689a30b0a 0x1c0c3a3879d0f62)) (q (w 0x1e94215877d0986 0x2e54282463196fe 0x16e445b86870b52 0x18945858bf90556) (w 0x18c446786050c52 0x123c24684910ffe 0x268c502856d0916 0x1fb43f88b3b0e4e))) (q (q (w 0x235c46188cb0d62 0x22f259fc8d511a2 0x2e161df88bf057a 0x23144648869167d) (w 0x16142ef486991ae 0x1814467842b167f 0x21a42204ba98bf2 0x2302220c8c71192)) (q (w 0xe945c68869879a 0x316435484f706f2 0x14f442488d51802 0x11c42c283f49823) (w 0x233c21585df08ea 0x30442fc88d10c0a 0x1fc43a287a50eca 0x1d5c31786b116fe))))) (q (q (q (q (w 0x14e42b385650e06 0x142428788c31196 0x3dc2804c3191aa 0x23041d286a898cf) (w 0x31b60ce81a91092 0x11dc09080710325 0x141426083ed0a4a 0x31b443580f718ce)) (q (w 0x319c620886a98db 0x10ac3be85270982 0x183c30283eb119e 0x2e3417d86a498df) (w 0x23041e783d106f2 0xaa415582a51836 0x124431487ff0516 0x31b25c6c5710916))) (q (q (w 0x31bc5c68c6d8ad6 0x144c41288c511a2 0x2dfc52386b10e8a 0x31be3f88a050eca) (w 0x18f2638cbf50d51 0x30c46374c738b06 0x30c646a88c7118a 0x5ee633817b10d5)) (q (w 0x130429384750ae2 0x1df45238765140a 0x31be2158b7f0fe2 0x1d945028c6d0ae1) (w 0x31b65bf87f1148e 0x31d62f784230a45 0x31de0c7858b0982 0x1eac5fe8c410a4d)))) (q (q (q (w 0x319c2c1886b0bbe 0x10ac33384cf0c86 0x1c7c30788cf07d6 0x15ac5c64c418bf2) (w 0x1fc46368745140a 0x144c4128c410d62 0x235446388d1118a 0x310646b8c3111a6)) (q (w 0x31b633384cf0f19 0x31945ca823d0239 0x306c1bc83cd063a 0x23041d48c010cd2) (w 0x212430786a9074a 0x31b41f58a570a7a 0x159c29e884911a2 0x209461888d31882))) (q (q (w 0x235446484410a26 0x141a220c8d7118e 0x1b3c3da4a578982 0x21241d386a49863) (w 0x230434081b30c96 0xa9415585b91836 0x1ffc31486250552 0x268c2b6848b0922)) (q (w 0x1fc43f68b3b140a 0x31dc5854c4191ae 0x31e61528c1a98cb 0x2d342944c7b8552) (w 0x11c43ab83f498fb 0x143c2b2870308ea 0x32060dc882498ff 0x15b4247848d0c61))))))))) (q (q (q (q (q (q (q (q (w 0x320e0dc83cc8c63 0x2e22642ca370d31 0x17e438f88d30c9a 0x13f406584e0990f) (w 0x322e1fe8c898a0a 0xf941f382ef0b1e 0x158c46b84410c0a 0xf642dc8bb4991b)) (q (w 0x6a45fc88c10c4e 0x1a742fc83791716 0x18bc646864d0d32 0x2dfc51b87ed1346) (w 0x18145c64bb591aa 0x1a741348600971b 0x235c32682698d32 0x12343a387b1171a))) (q (q (w 0x230c4658bb50ae2 0x1ac43a288d108d6 0x14242878b7f146e 0x229a5c6c8cf11aa) (w 0x4945c98181002e 0x7240e0884910d6 0x6542b884910ffe 0x18020e0c8891196)) (q (w 0x17142d746018f62 0x1ec3664bb587fa 0x21ac1f6813308f2 0x22244618c6709fa) (w 0x2ff421585270eca 0x1df426384c10fe2 0x2e34637848d0ea6 0x142428988250382)))) (q (q (q (w 0x146446188cb0a1e 0x1fc45028bfd0daa 0x181462041c191aa 0x16e45714b8d91ae) (w 0x193434086991883 0x28dc3f689a3171a 0x28142b6848b16fe 0x17f40f94b8d8fe2)) (q (w 0x1a6434e82e10456 0x193459c87510d02 0x233c3be86310986 0x15b4247848d171a) (w 0x28144d18a370382 0x232c3f887ed16fe 0x234446a88891186 0xb861f38c8a8383))) (q (q (w 0xf42318c5830c71 0xedc554868316e2 0x2dc64608381117e 0x85a5c6c0e30a01) (w 0x32360168c8b81fa 0x2ea4467842b18fd 0x14e446188cb0c0a 0x323e29d88d70a6e)) (q (w 0x21ac460807713c5 0x6f40e588bf0ffe 0x235c608875d0392 0x159c29e88490a76) (w 0x323c46a8513104a 0x1b543b287450f4a 0x18bc3f886b116fe 0x278e46881c111aa))))) (q (q (q (q (w 0x7240e78bad1049 0x15cc24584910ffe 0x23345da8441032a 0x11ac3028ba90b22) (w 0x235c31785190ac6 0x2ea646a87f1140a 0x2eb622083e718b1 0x304646b8563032a)) (q (w 0x12443ff81c91759 0x158c2358c110ae6 0x2d5c5b64bad91ae 0x122c24887ff0c52) (w 0x2eb44128bef0ae6 0x281431785191752 0x268c3d288d50fe2 0x1ac43f68b7f0e8a))) (q (q (w 0x70429d853d1092 0x16ba0e0c9e311a2 0x3f428249e387fa 0x1a945fa886a96af) (w 0x130431f80f70a4a 0x14125b6c4fd0a0a 0xf941774ba987fa 0x30463b784ca975b)) (q (w 0x149c1f1886b025e 0x1304523848d18ce 0x10ac3be8b7f18de 0x2ed2637c8c31196) (w 0xd0c60d4c8f8b16 0x6a446083d90692 0xd0e0ca86d917f2 0x27cc1a4c0bd0995)))) (q (q (q (w 0x161c2d0846d1682 0xf8c3a8876f0f26 0xde41a18571091a 0x281434c869f0cfa) (w 0x1fc43cb8a47146e 0x230c46587ed16fe 0x181446b86090bf2 0x233c38f8c8f119a)) (q (w 0x1424289882518de 0x18921a1c8d30a1e 0x2db4648c419082e 0x65422083e505de) (w 0x2db646b85190ac6 0xa9460d86690d45 0x18a431287ff046e 0x2db42b8848b0922))) (q (q (w 0x2dfc3f88a47140a 0x31bc46788d308d6 0x143c2848513104a 0x23540e088d10686) (w 0x12bc5ee4b6d91ae 0x63c63284cf07d6 0x18a420e86269927 0x21ac07b8504992b)) (q (w 0x324c6488c9517f2 0x8841c881f29927 0xb642d183d1079e 0x233460d85871182) (w 0x17443c982a50556 0x1ffc647828b0b72 0x319431486250ea2 0x15c4245848d0922)))))) (q (q (q (q (q (w 0x1e5c5238a051926 0x1fb45bf87f10e8a 0x222446188cb0d62 0x209463788cf11a6) (w 0xd0c28785090a26 0x2db446a81c111a2 0x2db6647871e8687 0xd264f983490a45)) (q (w 0xfd623a83f508e1 0x31da637c40713bd 0x31de28c858b175a 0x230464bc2ab0c55) (w 0x16f40f983911933 0x161c23685a10b72 0x1ffc3b787930692 0x123424883e30ea2))) (q (q (w 0x15b432c86570916 0x28dc50286990d3e 0x2dfc3f88797148e 0x235c466840b0fda) (w 0x176c3028b6d0e3e 0x234c44488c31196 0x183c46b43498bf2 0x138c27483eb0d32)) (q (w 0x5ec23c46578bf2 0x23345f7859d104a 0x13a432b8681176a 0x160c247848d17ca) (w 0x149c2ef856d017a 0x1e9451b8765140a 0x2cec26089a3148e 0x1df43f68b7f0fe2)))) (q (q (q (w 0x17e41a488cf0856 0x31920bdc8c31196 0x291c502856d0916 0xd0c0bd8b7f0fe2) (w 0x23440e088d311aa 0x324c1df8b228693 0x16e443588c10d0e 0x32543128bf90556)) (q (w 0x122c24887ff11aa 0x268c5238a050ada 0x1fb45bf87f11676 0x23440bd88d30692) (w 0xd2646a81c10686 0x12345f284e918b9 0x15b405e848b091e 0x268c5238a050a4e))) (q (q (w 0x1df43f68b7f0fe2 0x5ec1a488cf0856 0x70446a88c31196 0x2fb20bdc8d10686) (w 0x319c61943438b16 0xd26260851d0172 0x21ac0de80f70325 0xd242948121025e)) (q (w 0xfc403880490d9a 0x178c63f847108ea 0x1fc452387a50eca 0x1814467842b16fe) (w 0x235c44485f911a2 0x159c29e88490a76 0x232c28787530aca 0x209429b85391186))))) (q (q (q (q (w 0x162c2f741bd8a26 0xd8c09b82c48693 0xc9c0f9825b06ce 0x1b5c1e683cf065e) (w 0x306c10e86b10e8a 0xe941d388bf1182 0x1aa43ae83790752 0x14f44248889037a)) (q (w 0x7042b3853b11ae 0x143c1f187190ea2 0x14e446188cb11aa 0x16fa0dec17b0a6e) (w 0x190a162c68705ca 0x2ed43d64657899e 0x233c21585df0b06 0x14ec46b85f916da))) (q (q (w 0xff410785b48cb3 0x26e41f585c71552 0xe9c32586671836 0x1aa460083a9074a) (w 0x21245bf87a50cb2 0x14ec46b89c70a7a 0x6f40e088d311aa 0x195a32cc17b11a2)) (q (w 0xb1434047ad8cce 0xba41d28868858b 0x26e432585bf0d4e 0x16fe358874511ae) (w 0x20940e4803d0239 0xc744608b950666 0xaac1d283d890d3 0x16fc18e8869039e)))) (q (q (q (w 0x11c424885690ffe 0xf8c3e482c50b3a 0x177c3d683eb0816 0x183c467858d0856) (w 0x230c46585f90c0a 0x212429b853911a6 0x268c29d88d70a7a 0x1d945bf87a50fda)) (q (w 0x1ffa0e7c8cd0fe2 0x6540dd844110d2 0xb16460856311aa 0x15cc1e7848b163d) (w 0x26e434085b9058a 0xde41d2864b1182 0x28140e786a91802 0x1fb43f887451346))) (q (q (w 0x11ac46886590d62 0x14f4424851911aa 0x7040bd853b11ae 0xff42da417b837a) (w 0x7063348644837b 0x18140e7c60f0899 0x189c63d84ba858b 0x31641f383e90c4a)) (q (w 0x192c17c86810b72 0x110646a86a90d46 0x16fe0ce81b31735 0x92232ccbf91715) (w 0x1c0c3ce87ed1346 0x52c22485308493 0x21ac0a1852e8f3b 0x271e0d48b8a90d3))))))) (q (q (q (q (q (q (w 0x17c413583bb04a9 0x130422486370b06 0x21ac0a1852f0a62 0x189c245857317f2) (w 0x1e0c2aa4b1f8c4a 0x130432145558e8e 0x18dc05f84c88f07 0x323c0c74b6d8c72)) (q (w 0x11240eb4b9589b2 0x17ba5cdc52d0a5e 0x16d2600c607087a 0x51c536840715f6) (w 0x2bee296852f0892 0x30ce30286e718b1 0x2c7c57d8607152d 0x136c0a58a6c95f7))) (q (q (w 0x101c58fc52d0a62 0x108c57d85910b5e 0x123c2dc840f08e2 0x193412486810816) (w 0xd5446188cb0c5e 0x28143b287ed1346 0x75a124c59b0fe2 0x2bee296852f087e)) (q (w 0x234c26c8b95089a 0x231c46a846b0492 0x21242a3854b02f6 0x99c1e742498a9e) (w 0xcbc0f983910d36 0x12442b487ff1932 0x15a644488cb0916 0x11dc238804b0869)))) (q (q (q (w 0x2db42ce8585086b 0x28e43ad876d0ad2 0x16f42dd87470ea2 0x2ce432686810b72) (w 0x1ac43a288c31196 0x28dc3f689a306aa 0x152c3f8876516fe 0x136421245698a8e)) (q (w 0x9242b488cc884b 0x231c21288d311aa 0xca124c8d102f6 0x40c04183ff0072) (w 0x604101886b163a 0x11b423787ff0b4e 0x4842df85730922 0x108c21385310aaa))) (q (q (w 0x161431b85df0c9e 0xfac2058bb5119a 0x164422684c1099a 0x17e4302860f119e) (w 0x11ac46188cb0882 0x1ac44eb856311aa 0x1fb44d183550f2e 0x1fc45028b7f0f4a)) (q (w 0x5ec463824911ae 0x234a019c8d10c5e 0x2de201cc8c7084a 0x9265ec810301f6) (w 0xce0bd80330071 0x31fc2118c6f163d 0x142446188cb119a 0x29b201cc513104a))))) (q (q (q (q (w 0x2e6c4ef856989b6 0x3ec58f459d8892 0x10d41f685050b3a 0x159401c8585119e) (w 0x230c46587470eb6 0x144c412850f0a12 0x153c424854b118e 0x1fc41aa876516da)) (q (w 0x193451c876d0fda 0x143c46188cb0a96 0x2ed41f540398a12 0x30cc62c85910c1e) (w 0x38c07b8b68886b 0x1b9c21a88d096d3 0xcc01c88d7119a 0x5ec463862f11aa))) (q (q (w 0x11241b7852e96f3 0x17bc2f884f304da 0x181455e8c590d52 0x166c2c788d711a2) (w 0x16841f6850486df 0x18dc090867d16d2 0x113421184c10a62 0x31642fc860f0bbe)) (q (w 0x161431788d50dce 0x11542ef4bd9919e 0x2f644634c5d88ba 0xd543cb86b113ae) (w 0x23445bf87a50fda 0xe446b8b7906de 0x5ec463846b0c5e 0xcc28988250ace)))) (q (q (q (w 0x231c21288d311aa 0xaac1ec403382f6 0xc741e483791182 0x2dfc51b89b90d3a) (w 0x2c6c5544039832a 0x16e43158c9717f2 0x1fb44d189b90d02 0x3341248c2686df)) (q (w 0x1134296852f087e 0x159e2d484fc819b 0x2aa626c8b950199 0x191c5548b9b0b19) (w 0x193446984d90c86 0xe659d80390c96 0x110221ac6e70869 0x18dc26081cf839e))) (q (q (w 0x16e44fd88cf0b0a 0xd542b188d50d02 0x10d446687ed1346 0x5a407c4aa98c5e) (w 0x18f421188490a62 0x130426d85df0b7e 0x11040e786a70bf2 0x2fbc41281950ac6)) (q (w 0x233c2c288cf0c5e 0x2334554864b157a 0x268c1aa862f086a 0x3e65bf87a50fda) (w 0x16320e7c3fd09f9 0x2af43218647019a 0x234c26c836f0c96 0x1ffc01c88d701f2)))))) (q (q (q (q (q (w 0x28142b6848b0922 0x11ac46887f11676 0x5ec463803311aa 0xd0c1f3818e8073) (w 0x3e60e7818e819b 0x22fc1c482bd0e65 0x4840a581571092 0x3f422488bd0a6a)) (q (w 0x2fcc2808baf14da 0x73e3268513104a 0x80413487bb16d9 0x28e43c987b30eda) (w 0x69c3ff42698ea2 0x10842b8886b096a 0x1f0c01f8a0501ee 0x16d431b80fd042e))) (q (q (w 0x17142c189df0a0a 0x12341f58bb507fa 0x1304266826908a2 0x230c46585db039e) (w 0x209446385090a1e 0xfe2cd864d0a26 0x193431482ab16e1 0x1fb44d186b10e8a)) (q (w 0x122c2b584910ffe 0x1db45b685dd07ea 0x17ec3818a390eae 0x1d9434c869d0bf2) (w 0x2dfc3f88355146e 0x166c01f88cf0fda 0x142428788c31196 0x167201fc8d30c9a)))) (q (q (q (w 0x136c5ae8a6d07fe 0x10f42898825039e 0x17e423585ef0892 0x2db20e7c64d0d32) (w 0x16142fd826995ca 0x28dc34c81cf119e 0x163c3f68b7f06aa 0x234c326803f119a)) (q (w 0x143c46388c31196 0x231c01984250a12 0xce46a803902f6 0x18e45b680bf1831) (w 0x10c33e82070c6e 0x29b445e85a10b4e 0x13f45d780fd07da 0x22244618bf30a02))) (q (q (w 0xfe28988250a12 0x1b1c21385ff0bbd 0x10c36686bf0ea6 0x22f453682bf040a) (w 0xfc428280fd01f6 0x19442d085a307da 0x136c31b863d0cfa 0x230c465803f0982)) (q (w 0x231c284850f1112 0x23342c28513104a 0x1e5c1aa87a5086a 0x30cc46787ed16fe) (w 0x231c46a803911a6 0x109401988d702f6 0x5ca019c17b118e 0x1ffc0ab839900ca))))) (q (q (q (q (w 0x69c45f88c11092 0x21ac15e81a9033a 0x3f407b8249117a 0x52c5794039832a) (w 0xce01988d082f7 0x3d40a180830325 0x6ec41288490ffe 0x21ac0ca8bef0366)) (q (w 0x17da041ca011182 0x16c207ac53100ba 0x14120e7c5b70832 0x1c8c0bf4343880e) (w 0xe6639d83d086df 0xfd607d80f314d9 0x15da21ac0d501a5 0x15ae1f384418576))) (q (q (w 0x23222cec4170aed 0x17fe1f380330882 0x2322391c2bb0af9 0xd2399c033149a) (w 0xcc46487330bfe 0xd60e9857a8067 0x1a722ffc381132d 0x160c31b47338cfe)) (q (w 0x12c425581c48eaf 0x105c644476d8aee 0x38c60447c387ce 0x2aa6260863a949b) (w 0x316258dc4230a61 0x2aec1e64b718c1e 0xcc46849b99372 0x2aee52685248067)))) (q (q (q (w 0x2de62e683e71621 0xaf42f8824106c5 0x1b6445f88bd0bf2 0x21ac5c583bb077e) (w 0x2425cacb7f0e5a 0x96c388c6ff0e22 0xf3c0268225063e 0x1d141b18365079a)) (q (w 0xaf45bf86b10e5a 0xeec1df88bf117a 0x232c50088c11716 0x176c43588d31112) (w 0x40c1a14bd991ae 0x2d7420c8b109833 0x1b9c282843d0892 0x2c7407b8b9b0a62))) (q (q (w 0x21ac5f78083104a 0x2e6e019846b17b2 0x23224dec9bd0ae1 0x8cc3484b9b9736) (w 0x19bc1398c1b17b3 0x2af42e186a90c4e 0x17244e84c278c0a 0x2cac26083eb0c76)) (q (w 0xdfc42449d18a5e 0x2744090814306ca 0x2dfc1aa872d14d6 0x22fc45e82bd0fda) (w 0x280446083bb077e 0x2fda4e8c03310d6 0x173464a8b510516 0x10f413683eb1836)))))))) (q (q (q (q (q (q (q (w 0x17c4336866f06f2 0x181455e86a90bde 0xaf41bf836497ef 0xefc46088bf117a) (w 0x2342619c3b50776 0x163c358874517ee 0xcc46388d313a2 0xcc61388d093a3)) (q (w 0x16fc5c18254984f 0x17bc2f8844904da 0x23445c1c6050d52 0x231c4e88c270b1e) (w 0x274646388c91736 0x29fc22f861b0c4d 0x85c29881fb045a 0x16c41df8031163a))) (q (q (w 0xcc46885c30b5e 0xd94615863c9737 0xefc45f88bd057a 0x31964358b8b0776) (w 0x108c31b86970bbd 0x50c29785310982 0x319234bc54f1092 0x1fb45bf83550e5a)) (q (w 0x231c5cd88cd0b0a 0x234c46b88cf10d6 0x85a5cdc9d10b22 0xeec5c24c658062) (w 0x13042118acc970b 0x16ba566c52f0a62 0x2342632c5b118ca 0x2f246328c7b8b86)))) (q (q (q (w 0x10544e24c7f877e 0x31fe63f80329927 0x4840a18c331091 0xd5439687a5159a) (w 0x23342c287ed16fe 0x233c2c888d318fe 0xd3c3464c33918e 0x30cc5cd4c7f8b9e)) (q (w 0x2fea4e8c9d110d6 0x1a7432586b10e8a 0x2e2e5bf8a371716 0x297a5cdcbc918c9) (w 0x13cc5884a5f8c96 0x31925fdc5c3179a 0x16c45e48691061e 0x8cc63c84ba861f))) (q (q (w 0x179c619c6270c4a 0xf9c1f486710a5a 0x2f34588869117f6 0xcc23585c3061e) (w 0x181c2f74c9791a2 0x326e2e683ea9933 0x163c60086e71622 0x231c0198c9711a2)) (q (w 0x327602e8254992f 0x278a64fc5c90b5d 0xdcc64e49e38b92 0xe0452f869c993b) (w 0x32861198c1a94bf 0x328e3068a890d51 0x2fda652c60b07d5 0x32742fb4b839706))))) (q (q (q (q (w 0x23425fbc5311946 0x231c35887451706 0xd343484b838066 0x309c2c78b82993b) (w 0x23025c1cc971192 0x8cc1e88c1b0546 0x325e18e8c950516 0x16c463284cd18a9)) (q (w 0x170c5e48b110d22 0x15a62b484fc98ab 0x14ba653c3810799 0x32ae26d8ca9828e) (w 0x2c7e58f843f14da 0x31560198c5511a1 0xf3a58fcb1f1091 0x164462a4cad8702))) (q (q (w 0xfa4279844c98ab 0x1afa657cb110d16 0x2a0c5c980bb00f2 0x6740028b1e9963) (w 0x194c51c8cb10492 0x38c31b863d08a2 0x1b9c28284c107d6 0xfb41f883ef09fa)) (q (w 0x2de465785b90b42 0x11ac44488c31196 0x1e5c2c288d70066 0x315446687ed06aa) (w 0x234446788d31192 0x2c7e5c189d1118e 0x1682187c5c3061d 0x13041f68637144e)))) (q (q (q (w 0x2e4c07185010a0a 0x1e5c0198acd0242 0x2dfc3d287ed06aa 0xd341ec4a278b0a) (w 0x212441288c1074a 0x6740d181a917f2 0xc3c4668a27032a 0x232446988d10066)) (q (w 0x2e0c467859113a2 0x1a321a6c8c7163e 0x2d8a1ecc66f0672 0xe6c35349d1887a) (w 0x10745884a278cde 0x1db44684b1f87ce 0x91a1a6c34d0edb 0x2e0e363870f8e1e))) (q (q (w 0x31563f683550c6d 0x18f441284c118cd 0x2e145c5858317de 0x1fb41aa886b172a) (w 0xd3429d88d3195f 0x32c646b88c90066 0x19c41f48c2f1865 0x2f3458886910c96)) (q (w 0xb8446888d70b86 0x14ec4d987dd08d6 0xd3428c88c911ae 0x123c2164c2f8066) (w 0x6a453687cf0026 0xfac460865309a2 0x181c12983af0d32 0x17bc2fb88bf0bf2)))))) (q (q (q (q (q (w 0x14942118135025e 0x2de43ef84c11682 0x14ec23588891196 0x26cc3ee803311ae) (w 0x234c1a687f117fa 0x32c461788d10b1e 0x2aec0bf47cf9192 0x30be19c868e9577)) (q (w 0x1aa2658cbc91835 0x1f3a659c60d0752 0x2f643134c27984e 0x4725ecc6050b9e) (w 0x19bc60d4cb58076 0x117c3148abd04d6 0x2f642f782ef0be2 0x32044604cb78c0a))) (q (q (w 0x32e665988489903 0x309c2c78cb711a1 0x1464019846b0f9e 0xfa40e247cf869a) (w 0x1db43e74c2787ce 0x32de15d89fa8f9f 0xfbc02685fb0e91 0x16842f285df07e2)) (q (w 0x23442e188cd0b0a 0x2ff43cb87a513e6 0x1fb45bf84c3098e 0x230c465877d0fe2) (w 0x10ac46980331112 0x16e41a6853b119e 0x17e461988d09977 0xfa432586710d32)))) (q (q (q (w 0x2c44345869107ce 0xcc23589b30fba 0x235c65d834d0a76 0x306a619c7cf1192) (w 0xca65dc3a70752 0x131c3664c7b98f6 0x1d4c45f8c7d048a 0x232c29c85370eba)) (q (w 0x17e42f288891186 0x317c3be4cbd8bbe 0xfb41f883ef197a 0x31ec46685850b42) (w 0x2ff43cb83550f4a 0x234c3f887ed16fe 0xd343e788cf0856 0x32fe2dc8c331192))) (q (q (w 0x32c2660cc7110d5 0x2f42658c8d10c22 0x18942d78bd18916 0x19bc658ccb111a2) (w 0x320c4604cc38d16 0x22f41a0833b104a 0xc7431c8359057a 0x22fc34586910c96)) (q (w 0x177c2f285f90eba 0x1e9466188cd0b0a 0x2dfc39d876506aa 0x234c4d987f10fda) (w 0x1f3c467842b0b22 0xcc61988c9069a 0x1d946584c83997e 0x233c21585910fe2))))) (q (q (q (q (w 0x1a2c337834d0f9e 0x32c66198033197e 0x1bb45fa85750275 0x22fc123871306ee) (w 0x192c31c82b106be 0x904130804d0d16 0x149c2ef85e50242 0x2ff41aa87a5098e)) (q (w 0x1fc43f68b7f0efa 0x320c65888cd0b0a 0x234c0198c33197e 0xd343e788cf0856) (w 0x15d61f68c888277 0x1d942bb8bd11911 0x233c21585190fe2 0x4ec613834d0f9e))) (q (q (w 0xd3626187da8277 0x14f44248cbb0d4d 0x1f6e29e8cb88f9f 0x18aa5e8ccbb0d59) (w 0xd543f64c338916 0x32c624586289907 0x1a72617c665185d 0x6cc4604a919522)) (q (w 0x32ec60d88490746 0x3a40bf4cb985e6 0x330e230852c997f 0x15b434c848b15c5) (w 0x26cc29d87870fba 0x23442e18bcd0c96 0x11c2571c8c90066 0x2f45f2848f081a)))) (q (q (q (w 0x1df42fd89f309ca 0x17e463b88cf0856 0x2ff4345864b0d32 0x26cc3f887dd0eca) (w 0x18bc23588c31196 0x232429d80330276 0x1df2571cc7b15c6 0x1e0e467858d0f06)) (q (w 0x306c61a83471901 0x22fc0b988b298ef 0x17d4544824d04de 0x15c40ca8c770242) (w 0x17bc2c185a108da 0x130429285230846 0x17343c1818f0e3e 0x4ec347823b11a2))) (q (q (w 0x1e1c464853b0066 0x1e5c3f88bfd1366 0x235c57188cd0fda 0x18fc63a426f8b72) (w 0x1f7a236c18f0982 0x11b4467877d0982 0x1a642fc88d10b9a 0x4ec235826f0c96)) (q (w 0x1f74464853b0066 0x2b8c3f88bfd1366 0x196464a426f91ae 0x199429d846d192e) (w 0x2f92236c13b0066 0x15b423884e5081a 0x1ffc1198c788cb3 0x196424584910c5a))))))) (q (q (q (q (w 0x1df42fd89f3017a 0x234423688cf0856 0x199434c869d0bf2 0x9bc34586910c96) (w 0x1e1c3ee876517fa 0x232c4d987f10e76 0xcc09d862f1186 0x9be46488d70a76)) (q (w 0x4ec1378425118d 0x18ac3048ca084df 0xc74348446d8c4a 0x196630886a48c5b) (w 0x211a3c1cc771972 0x1a3c5ea86a704f2 0x4ec13786610476 0x162c4f140338066))) (q (q (w 0xce3b680328277 0x16ba137c3891875 0x2345f5476d8802 0x3fc53e484780e2) (w 0xfac4f0886b011a 0x120424283f700e2 0x4d426087d29167 0x108c22389f30a46)) (q (w 0x1e1c4eb8a131166 0xcc462856f0f22 0x22ce13882548fa7 0x17dc2f783af00b2) (w 0x28943f0858f1182 0x92460449f3890a 0x27cc21184471682 0x23342c285a093e7)))) (q (q (q (w 0x12045128a7d87da 0x1e0453e84fc9513 0x108c5a08a7d8982 0x27c45364ae39512) (w 0x197c2fb882504a6 0xfdc038858f07d6 0x12042428bb3144a 0x81c1c88a9c84a7)) (q (w 0xc1c1e682b5040a 0xfd44128b2314c6 0x1e0428088cd01c6 0x108c22385230982) (w 0x2aec099812f04a6 0xebc45e886b1182 0x1c9c50983b70776 0x1e1c45f874513ae))) (q (q (w 0x232c2b787d30f22 0xcc46288891186 0x2d9c2f747d391a6 0x94e51282530b1e) (w 0x168459186351755 0x23341f680e307ea 0x13043c084fd0a02 0x94c21184471682)) (q (w 0xedc1d788bd1182 0x2e2c55d8135117e 0x231457188cf13e6 0x2ff436a85b90066) (w 0x234c3f687970fe2 0x4a7 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(25,95666102321231),(26,15101075613),(28,5131991900054998150848756775804961),(31,503677390255537157385878224133682094620761),(65,8080457604843490779166),(70,113810124980367),(72,1342130966025822218),(102,76171477315286115515252910),(122,1058470171944501387),(124,1094503917571162286),(157,1121529913650503881),(162,707150362641645626),(164,316950432973840415854866948125),(169,120410080764063),(173,981886983952629915),(174,123709286916303),(181,914326391666892934),(189,1094495119531548811),(199,1094503916161794222),(222,127558852616358),(224,1139544311555596466),(226,1013422079767593088),(231,127008761258150),(235,115460399128714),(243,91819019944070),(244,94018043199622),(245,98416089710726),(246,124804368777350),(249,14905419600110310195234),(250,92918531571846),(251,95117554827398),(252,99515601338502),(256,194620672491619),(260,1324087979945549830),(261,1324114368224616454),(267,819750800968704134),(268,1035927981128999046),(269,1035927981531652230),(285,16712106153),(291,1342104577746755594),(292,783709357552181281),(297,338961451326443676614854458862206993530971),(298,837765199746654346),(299,1053944578930204810),(308,61479147849322818512665291973406031938),(311,63145348290971402350547985950191345693),(345,16616688732438838669006218255830958086),(349,132506252378321),(353,11289668611578937106450),(354,9335137999114055860430),(355,11289920815357093109778),(362,837769598330101906),(363,1089973376486105234),(368,133056410894537),(369,16617053857906804222971012032785301525),(375,8707921672962785788108),(389,1099011914909294775),(390,837771247530205330),(391,1121528813870399662),(410,614054529363309102598229131288),(417,15503376519),(420,1094504467595583690),(422,2332724719933924086383570313297926),(425,1116998273120780440),(426,3449203),(438,1094498418201002158),(439,2596388618048186500197491214073878),(442,86441664446133808216096785),(450,14020088512500382261301),(460,15200693613226860347424),(492,1139547610493149365),(497,14794739153262386675778),(505,1468216364308684806),(506,95667780509834),(530,16309248174),(534,2028466290842674116885172300431366),(537,12175256455500821782538),(538,63475173277808086433841299),(544,16175079636),(550,1053962723422486732),(566,72846451646445526441164974),(607,1080987070167130256),(612,1522266157712302098),(613,1522279351851835410),(681,2028478672963555933725056765018140),(682,2515266406971510306941989988876316),(691,128108608643282),(692,986397181723361414),(693,16175079625),(698,133055538430023),(707,194621209395299),(708,27808651491856696322809878),(710,15705358563),(711,16242229475),(712,16242262243),(718,15101141191),(735,95664021446685),(736,1621361843598065704),(747,5111781311226231937892173995409608),(767,38690238337060664039047200),(768,1783485382936592428),(769,1639378441399271468),(790,16712007737),(792,1666456664482406450),(811,134156727894229),(812,1139544862318100653),(813,13724918087124272185396),(814,13724936103172250435636),(815,10551974489564368805902),(843,503678055052076747761843985121332245045341),(856,28992077918),(863,14351864145614343323654),(864,936862532081139847),(865,14499438098204019736582),(866,14647012050793696149510),(867,14315123789751604543522),(868,2312442300355490579888528234397714),(869,14942159955973048975366),(870,15089733908562725388294),(871,15089887040847405711394),(872,3449143),(873,3481959),(874,3514655),(875,3547451),(876,52592996082728572103131166),(879,3481873),(880,3186967),(883,14698586286),(884,3547417),(886,3318043),(887,3514653),(888,3383583),(892,9150593972441799458873),(893,133605763907758),(894,14499591230488700059682),(895,14647165183078376472610),(896,14794739135668052885538),(897,14499591248083033849922),(898,3187015),(899,120406859243667),(900,3186983),(902,3350823),(903,1751932143837470730),(904,262473513392650549699564290058),(907,3186995),(910,3350835),(911,1094505017351143598),(913,132506252378272),(915,3547447),(916,11548112178695171801122),(917,9335174029561348923596),(918,3416379),(919,3039547),(921,940873120095347681622732800057),(924,711649014735487006),(930,3547457),(931,14647165200672710262850),(932,2028448957264014187361744988487686),(933,3285329),(934,3285353),(935,3318099),(936,14942313105852063088706),(937,15052993570294320398402),(938,1035908187906162790),(939,1666456664482406482),(942,76473265796096880548749403),(945,24181431293125797785845777),(946,3514703),(949,1089951383434608754),(950,127558852821199),(952,131951194357894),(956,2596457946921700691196017059119164),(957,2842911),(958,38689574254288856049926223),(960,15503868111),(961,5132066197616803897033061850423329),(962,702641815480746012),(966,1098995421160906905),(967,1116972981198831736),(971,3449191),(972,1914086473058533414),(974,129207314391179),(975,1053922586415644778),(978,3416427),(980,3481963),(982,139104530219221),(987,1090000867430719627),(988,563003285842886688),(989,3121523),(990,3416435),(991,35063092006408789468790858),(993,133055538405577),(999,76473560885451966210875483),(1001,22107832885339562107619401965976203131647110610976),(1002,127007486197902),(1004,1094503915759141038),(1005,76473228844061388218015835),(1007,126457931743432),(1008,7637735751472508313633),(1011,8966176068551625236614),(1012,1121528814205984976),(1013,25569525854),(1014,28186771550),(1015,139104932954325),(1016,28723642462),(1017,62871780481830026556358790),(1022,1012672734756945604285477224482),(1041,684627416971264024),(1059,708164270802527116120000036890),(1076,986403778793283614),(1093,837771247731761298),(1095,819735405792378934),(1097,837749804301860922),(1099,12885680192),(1101,927821796849270862),(1103,981864992377716826),(1105,8264852994036614611039),(1107,470969905499487010437540806338517494087686),(1109,810746350761476242),(1111,96718788228419618752167965),(1113,1067455377946534026),(1115,62480003920864786923007733964240257054),(1117,1135006073687965820),(1221,16309248198),(1222,196819561537603),(1223,196819561537571),(1224,113813011112078),(1225,2629919),(1226,11843233051280771596310),(1227,4722789856972772868128),(1228,1117024664016846937),(1229,10551947470165694996502),(1230,6420237140058287759494),(1231,932357836364718222),(1232,259998239548003133278107533346),(1233,3449209),(1234,3088705),(1235,11843386222602074521656),(1236,8264979067335235330075),(1237,1094503917638443206),(1238,113945981302062516168949792),(1239,316941969755170267668999782422),(1240,13023824671998182866958),(1241,27717009502),(1242,316949224343213723158590046230),(1243,15101075609),(1244,6490997509518503701202938517454880),(1245,76473708761179823231574216),(1246,4722803383716721328160),(1247,4722803383716452892704),(1248,3383611),(1249,139104933011640),(1250,2028448957264014187371642338213922),(1251,6420029940935021797409),(1252,4722911475605470642232),(1253,129207314825423),(1254,9150666051479267770566),(1255,936862535235330183),(1256,1139539913509396685),(1257,116562259992721),(1258,954876934080757899),(1259,3547423),(1260,19261292638),(1261,1080949676838461499),(1262,6490910862178492698276088439570464),(1263,13288808583),(1264,86441664500191847218667534),(1265,136904701657289),(1266,123159933337695),(1267,1008885485730537503),(1268,15101173963),(1269,11437526296992653131814),(1270,14027399318),(1271,8892366588004559020166),(1272,14295441555),(1274,2629947),(1275,309514328670813196232205615135),(1276,725165861937872960),(1277,1139543212648366288),(1278,1139547611231568050),(1279,1139543212648317130),(1280,1581086),(1281,2332712332674627857776404397793306),(1282,3514721),(1283,3481935),(1284,20106703344301110340738612848971055138),(1285,1008911880251514910),(1286,1008911879848861720),(1287,106393183441624262893076512),(1288,1134987379708313724),(1289,3383643),(1290,2892123),(1291,2842939),(1292,2580767),(1293,1008911882130563130),(1294,1135030260057505857),(1295,1008926176184377434),(1296,864771402066083904),(1297,1008886590141939808),(1298,127007553347786),(1299,139104932552885),(1300,120410416455834),(1301,16711614569),(1302,8634112159971199967296),(1303,3383607),(1304,36574286084320138514333728),(1305,2629943),(1306,2547999),(1307,3416445),(1308,14315123807345938333762),(1309,950373334385877134),(1310,14698070163),(1311,136904768413865),(1312,2580791),(1313,1139547611231699122),(1314,1094504467595583658),(1315,3416411),(1316,136352327803005),(1317,1116998271308406814),(1318,679959),(1319,1139547611097473208),(1320,114363102470286),(1321,139104933011688),(1322,2744607),(1323,13288783955),(1324,1139543210836205744),(1325,136354475802753),(1326,1085494517078286505),(1327,7708108006273132604969962017611808),(1328,62871780463815627174445190),(1330,120410617798795),(1331,1134992872366907451),(1332,8929061886975671803965),(1333,1139547610694721710),(1334,95667310641286),(1335,1035951070201561183),(1336,8633787858466026315806),(1337,8929278060856559296542),(1338,8634085096041432768608),(1339,73148646171804746002489439),(1340,8265123215508995563547),(1341,72846340956976084891861126),(1342,108206498591245391153135699),(1343,132505111175335),(1344,9150670557827942449320),(1345,4722789838828884639758),(1346,109411771653769707727052827),(1347,9298167939323382202461),(1348,886427939908814106850570887272),(1349,1135039063399211180),(1350,8634058125027579117706),(1351,3383667),(1352,316950433268979299540374323232),(1353,8265073677015761084511),(1354,120410215088302),(1355,120410684883144),(1356,3039543),(1357,119860593279071),(1358,2028404384168011861222355525255174),(1359,129207784136843),(1360,9298275992726473170974),(1361,9150639008432972570679),(1362,13651153631026661179442),(1363,1116976274834137143),(1364,1666447868389384242),(1365,1085484072456282316),(1366,1058466322848465038),(1367,72846488503903778604712080),(1368,96718788480624496352821280),(1369,1139543212648317098),(1370,123159128031327),(1371,1058469071358771295),(1372,16980476021),(1373,856740948849987863269226045466),(1374,139104597450987),(1375,1008893188150911000),(1376,7084261359569871495198),(1377,1008906382693097526),(1378,13651108582383788974135),(1379,111830102944390724457275474),(1380,123156980547679),(1381,115462009725075),(1382,916185046192895401651203825762),(1383,8265073677015761117279),(1384,16980082805),(1385,120410617634963),(1386,16980476085),(1387,11585073225236054728730),(1388,16980541549),(1389,119858445164639),(1390,1085481323140268174),(1391,1950091627960090666),(1392,1085497268072218825),(1394,12507342888122402275394),(1395,9298086821201158496334),(1396,16175079631),(1397,1058466323049865370),(1398,139104932765884),(1399,9150449786876590481433),(1400,12886204480),(1401,133605361270938),(1402,114363102093451),(1403,116562125750471),(1404,7084252354570109820987),(1405,120410617782446),(1406,114363102478537),(1407,12885426206),(1408,1914089222441615402),(1409,14094131347),(1410,16710967353),(1411,15638208713),(1412,8855301946026721869968),(1413,9150670557827942711496),(1414,115462613680263),(1415,123709286867094),(1416,1135044011537268948),(1417,7084382990303103352984),(1418,115462748365003),(1419,15100797079),(1420,1121530463741853896),(1421,14698102859),(1422,986383986577334406),(1423,1135044011537080521),(1424,16980475965),(1426,123159128162399),(1427,138551351058529),(1428,16309248150),(1429,129207314784410),(1430,133605361361050),(1431,1058466322915647686),(1432,2596388618048186536226288233037846),(1433,1094498968359362743),(1434,11326598117525976858630),(1435,2535533952831065964220534805897230),(1436,38690238458685344117882936),(1437,4722803383716721393696),(1438,4722789871818260496410),(1439,13355960682703672369226),(1440,563003285842837578),(1441,127007620407462),(1442,139104597024941),(1443,232749654376493142173167042574),(1444,11806479192865420607517),(1445,1080987619922919581),(1446,7505387856700126030729720984199195),(1447,1098995420422660244),(1448,1085497268139204777),(1449,1121528813870252208),(1450,28455207006),(1451,13289054361),(1452,856686849419560108616812060701),(1453,86441664356061815668711446),(1454,7785453852792479875210),(1455,127007687565462),(1456,11585118263981107462170),(1457,1139539913509281994),(1458,1139539913509298381),(1460,86444616258517399339532314),(1461,1067482315981070457),(1462,111838108835827811588194388),(1463,1121530463809020113),(1464,9335169527061702934733),(1465,13960069216),(1466,15906644173),(1467,871548476862227118711013711904),(1468,1135044011537342665),(1469,130307229122760),(1470,38689094625413994817773590),(1471,27918336094),(1472,100616991907901),(1473,247605539200120032794440384522),(1474,95668182868019),(1475,133605764063437),(1476,4722929496601989464156),(1478,1720343),(1479,104576695506072249255059485),(1480,120410281820299),(1481,4722789838828884672534),(1482,4766925858348895624244278850191390),(1483,11584825526706189361181),(1484,1843281),(1485,9187523510829667762350),(1486,13208990287230585815110),(1487,123709085573294),(1488,9187559539075924459720),(1489,4722789854223926706202),(1490,4722789853673566847002),(1491,139104530301141),(1492,15503794326),(1493,4722789852024635015190),(1494,8707921672962785788105),(1495,1720455),(1496,113813011087441),(1497,114363102478471),(1498,132506655146185),(1499,932356186828890247),(1500,115462614106247),(1501,11584848044704326213661),(1502,133605831123122),(1503,783713203090890769),(1504,783713206245531681),(1505,1121530463809020129),(1506,2515308503280075497729613917339700),(1507,136905573720243),(1508,136904701657257),(1509,1121523315976364201),(1510,136905574195431),(1511,76171182140359338062610634),(1512,9335151509360161915037),(1513,232756606401022273084432007182),(1514,139104933011692),(1515,52594102900876092815622158),(1516,1139547611097555113),(1517,95664021446673),(1518,95667176087585),(1519,129207314825421),(1520,15101231311),(1521,14094090311),(1522,282280555201983913344918634514),(1523,1121528264047263861),(1524,104575551798932479471476767),(1526,9298276039463033012434),(1527,95664021446681),(1528,891425031574011810672575840326),(1529,7748416218115399753817),(1530,9334903777290224918555),(1531,9335110971468977619118),(1532,8892127876326069903391),(1533,9298280542513911357651),(1534,3514715),(1535,1053962173263995023),(1536,1085496717980950733),(1537,8634058125577939419334),(1538,9298244509318241714380),(1539,9334921783996583198868),(1540,1228883),(1541,1139544862251368652),(1542,1121529914053157077),(1543,8523328116589763641482),(1544,1801502528748806162),(1545,66196474086762586370695314),(1546,4722789856972504432672),(1547,123709018054801),(1548,15503450247),(1549,98967724851368),(1550,134156727500883),(1551,139104060186785),(1552,1878060425422848074),(1553,16309248202),(1554,139101979893948),(1555,123709353738368),(1556,14698102867),(1557,14697521179),(1558,4722929496601049923644),(1559,136905506611381),(1560,13466573562360965169186),(1561,132506721845329),(1562,1121502422503899308),(1563,4722789856972772933664),(1564,15680155844453767626766),(1566,16711614581),(1567,940873120095320660024565923891),(1568,132505110683753),(1569,139102516830396),(1570,623994928667413960369993539788),(1571,1622039),(1572,40047557432692940459858478011454316570),(1573,38689094571355955815202833),(1574,16711065657),(1575,76473450479738995181469900),(1576,269902968788159846498022473772),(1577,269902968788159846498022473789),(1578,4722888963654916227154),(1579,139104664518837),(1580,1139547061408858324),(1581,3039579),(1582,1630361895557636173),(1583,1622099),(1584,680007),(1585,9335147008513407738067),(1586,8560329705972183711912),(1587,14094164121),(1588,901329760961706433388141428779),(1589,110025605586145804856950858),(1590,1139544310682984601),(1591,15503401095),(1592,9335115446472711331867),(1593,1666456664415027250),(1598,503678057627796674783938580335646133010491),(1599,1121530463808463001),(1601,24898437214),(1602,15385161086953331720284),(1603,4807512968336621043403290703544412),(1604,133055538430150),(1605,6420223634207812018310),(1606,783718705347633303),(1607,1094507216374653129),(1608,132506990485703),(1609,17448145906016103238116823905534804002),(1610,132506990485680),(1612,1085496717980836042),(1613,1121528814004502732),(1614,136904768495769),(1615,1121523315976511686),(1617,139103993151661),(1618,1139541013624946888),(1619,96718788498638895130804256),(1620,120410617389203),(1621,14698127507),(1622,96718788498638895130738720),(1623,41376988165904188596424611870922211358),(1624,132506990280785),(1625,139103992914077),(1626,6789163015433339715729),(1627,9335137998015416770772),(1629,1139514621251879069),(1630,2268364312648779157644852073799253228896760648434318901254),(1631,86441664338047417159204889),(1632,9335115446477208117275),(1633,130306826453197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30d460d86710d1d 0x1bf438a49f38546 0x273c28242918522 0x94c46b46fd8806) (w 0x17e431288d084a7 0x192c4d987dd0d32 0x94e46b82530d16 0xfac38ac66d1631)) (q (w 0x163c2f7860b0c0a 0x273e2408a2507ee 0x13f41fb8a6b07d5 0x108c21c85230982) (w 0x29f429149cf939e 0x324a531ca890846 0xf341e88b3b04c6 0x22fc1d788c10352))) (q (q (w 0x21ac45e82bd056a 0x11442808b850622 0xfac11184c10986 0xfdc2d386370c72) (w 0x2334644858507da 0x1db4325866d063a 0x298c2dc868b0d22 0x232c4e788cf0b22)) (q (w 0xcc46288891186 0x26cc39d82530a32 0xd543cb87f117fa 0x1c52129c8d30fda) (w 0x3274460471587ce 0x29f60408488939f 0x12fc5a083f50846 0x170c2608c890a0a)))) (q (q (q (w 0x146446487810802 0x2c8e27983ea95c7 0x12a424e8ba11889 0x163c5ca81a70ffe) (w 0x15c44698033118a 0x235c24589b30f0e 0x2b8c0d489ce893b 0x20943e1849d195e)) (q (w 0x26cc3c3857117de 0x1464129848b11a6 0x235c01988c51192 0x1c143ba8516893b) (w 0x103464483f309c6 0x168c2d0801f07da 0x2b8c46685850e0b 0x19ec46988c50b72))) (q (q (w 0x1a723bac8250a32 0x327432588c1138e 0x1dd446749c78d16 0x15b43f68797093a) (w 0x2fbc41288d7138e 0x94c24587870ae2 0x232401989b30fba 0x10045358c88893b)) (q (w 0xfac23d8b628eeb 0x1e0a3e1c7c31912 0x19b438a868f0476 0x1e0e3ba858f0f86) (w 0x172c2828c8d0b6d 0x21aa3e1c4010eda 0x230431c81a9170a 0x16e43458c9d0c96))))) (q (q (q (q (w 0x1f0c46685850e0a 0x234c3c188cf0b22 0x23145f788250cf6 0xd542b68571093a) (w 0x26cc3f687870f2e 0xcc28c82530916 0x20453642539192 0x2344ce449d810a)) (q (w 0x108c24485f3004e 0x141426084d10a46 0x11ec2f745f389fa 0x1e1c50987058be6) (w 0x122c01988c50ae2 0x1e242fc8c848f07 0x1e0e24585710f06 0x18dc31e82df0cb9))) (q (q (w 0x267633683ea8f13 0x15c24e7c60d0d49 0x1ffc43581a71362 0x122c038849d0322) (w 0x231422184810912 0x2a224d8c0e30066 0x1e5c5f78437141e 0x20941f585b90f0e)) (q (w 0x278c3b689b30fda 0x26c446785910f86 0x100426d84cd0a0a 0xcc46288d30f02) (w 0x283e27989ca8f87 0x2322395c72b07d5 0x1f0e12988c70f86 0x95426d83730a69)))) (q (q (q (w 0x1bf4242805914da 0x119458f8a9486e7 0x17dc138837317ee 0x234254ac4430bde) (w 0x2b8e58883e9180a 0x168422283ed0ad1 0x15a637e85851512 0x13f41fb8afb07d5)) (q (w 0x192c33686370982 0x15a42dc868b15c6 0x2a2646988cf0b0a 0x22f402182bf0d99) (w 0x3f412487590c7a 0x13f428283f30982 0x168c1f6840d003e 0xfce44488c30b42))) (q (q (w 0x18dc31c80391811 0x1a2c4e3864b11ae 0x2fbc41283f30b72 0x2a2201cc5710ada) (w 0x1e5c1aa80390916 0x26cc3f687870fba 0x231454a88cf0b0a 0xe646988c70066)) (q (w 0xe23acc7ef07d5 0x94c3e188cd0b1e 0x5ac24340399192 0x94e2008a250dfa) (w 0x14123e1c18310d5 0x1e0420082530196 0x1fbe01988c504a7 0x1c407181910f85)))))) (q (q (q (q (q (w 0xfac3058c588f87 0x2a261248504938f 0x2ff41aa87570be5 0x23143f887ed190e) (w 0x2af446b864d0066 0x322426084a909e6 0x10043c082e104a6 0x234c4638033118a)) (q (w 0xf9c1fb8c888be7 0x2a5602c84848eaf 0x1f4a571c4470bee 0x13442808bf30492) (w 0xfac46b8ae314da 0x1bf458586070c0a 0x163c01988c511aa 0x1e0e32687828fa7))) (q (q (w 0x1e0c46b86050e09 0x2f6c2b887871426 0x12a424d87ff07d6 0x163c3ab87d30916) (w 0xcc46288d50be6 0x232446888d3118e 0x136c4d845f38072 0x231420087810a0a)) (q (w 0xdca382c8c90066 0x2f742b843738886 0x28141b9848b0952 0x235c32686990fc6) (w 0x17dc2fc86090c0a 0x2324382858f0bde 0x110c469803911aa 0x234401988c50be6)))) (q (q (q (w 0x134424e84be86e7 0x17ce20087811912 0x144c28283f51049 0x1c1621c8c9887eb) (w 0x1e0e57186fd14d9 0x14c43e9c0cf1825 0x2aea3f1c4431396 0x235c45b8bdb18e2)) (q (w 0x1db42dc86810c9a 0x284c4d18033118a 0x1e1c3c589d70e4e 0x2354464856d0f22) (w 0x187c24588c711a6 0x10044e684a90ffe 0x1db43f7841d0072 0xcc46283730b22))) (q (q (w 0x20940028c8a8f17 0x1fbe28983f50a0a 0x126c1f584cd0f01 0x1e2c129841d139a) (w 0x1db42db82310fde 0xe446a88c90802 0xcc46283730b22 0x22de326869c8f17)) (q (w 0x16c291824914ad 0x26c624084870846 0x21ac242808717b9 0x18ac2ef8bf90846) (w 0x168458585b90bf2 0x26c452bc3ed07ee 0x2cec46889b1919a 0x2ff42c28033118a))))) (q (q (q (q (w 0x1e943f687970fe2 0x140255dc8cd16fe 0x177c260852116d2 0x2c2c33e85f90c6e) (w 0x209446889b114c6 0x231c55d85130eae 0x1b542c28033118a 0xd543cb87f117fa)) (q (w 0x23345bf87a50fda 0x2a22290c8d311aa 0x295c4d8c481088a 0xcc4628b3b11a2) (w 0x1e943f687970b0a 0x15a252bc8cd16fe 0xfc26086370cfa 0x2314290851914ae))) (q (q (w 0xd543cb85850066 0x234c46a88cd0fda 0x1ffc6338bbe807f 0x234431b84a90982) (w 0x144c41283f30cfa 0xfc245856d0ae2 0x1e1c2c28033118a 0x1fb41aa87971366)) (q (w 0x233c46988d5119a 0xe446483730f16 0xe8c1d08c1a8073 0x16f410285a2807f) (w 0xfce1d286a686e7 0x63a290c4230909 0x135c1f5456987ee 0x10141fc8a6d031e)))) (q (q (q (w 0x1d443e5865a8f17 0xfac21c83488cb7 0x162c09d87ad0e3e 0x298e2d4868a94af) (w 0x272a544c48b04a5 0x10743c14abb89b2 0x3e44d589cd09ba 0x212207cc4010b16)) (q (w 0x137c435819d1952 0x2d02043c49d010e 0x13b432d47838982 0x111c2424afb85d2) (w 0x2d8e24e8a6d163f 0x2d9e26786630c85 0x2bee34f8afb0d31 0x231a2b4c56909f9))) (q (q (w 0xfec5b14b859682 0x128e24e84a3090e 0x12741f58439133d 0x126c55544a38946) (w 0x1e0431f876c933f 0x3012555c5c3179a 0x2d8e1f584a10b9a 0x17d424d86fd0fe5)) (q (w 0x1374267871f07d6 0x128457e47f38ad2 0x148c21187f315fb 0x2f6c2b787871426) (w 0x133c26e84a30ffe 0x2aec2b488c70982 0x137428044a39192 0x20424e82491577))))))) (q (q (q (q (q (q (w 0x92455d8a6c9717 0x9265c584850876 0x2f6c5b387ff16c6 0x1e1c2b6848b0dfa) (w 0x128c2c68b3b1366 0x234401c88c91556 0x11b2251c033118a 0x11b634586910cca)) (q (w 0x29b42e684470fe5 0x15a426e86fd08da 0x11b62b484cf133e 0x177426084d91709) (w 0xfb43e185a10a02 0x2f922b6c481090a 0x29b429180b109ca 0x108c21b843b118e))) (q (q (w 0x17e431285b90ada 0x232c2b8841115f6 0x1e1c37e862f1186 0x2ff436a89b30fba) (w 0x23343f687970fe2 0x235423688cf1556 0x15b62288033118a 0x15b45ed82490ffd)) (q (w 0x92601988c50dfa 0x9242b6cb6716c5 0x2aac236858d11ae 0x92601988c511aa) (w 0x1634124849b0ad9 0xcc4628aab08da 0xe446484a311aa 0x18aa124c8d111aa)))) (q (q (q (w 0x2dbc5ea44a38466 0x9cc352456d8cc2 0xbac3078c1b0c52 0x16343d6864507d6) (w 0x2f3411d868f08da 0x15b4330868b0b9a 0x234401c88d50492 0x16da124c033118a)) (q (w 0x121a014ca6d0052 0x11b62008a2517fe 0x1e0412984cf133d 0x17761fb8c028adb) (w 0x10e43ec4aab87ca 0x5ac24047f38fe6 0x12841fb86fd090e 0x5ae2b484dd0fe6))) (q (q (w 0x3ac02184510e91 0xc1453683eb003a 0xac406884cf0606 0x2e043228643117a) (w 0x1a6434f864b0cfe 0x232c58585f90db2 0x1b4433d88891186 0x1bf45bf8a370fda)) (q (w 0x15c428785090916 0x26cc3c3858d0ade 0xcc462856d02d6 0x121423085d688a3) (w 0x1ffc2548b8b1616 0x15b433d845117b6 0x235c01988c502d6 0xfdc4c58c0288a3))))) (q (q (q (q (w 0x5ac22883e50942 0x121a0b5c033118a 0xfac3c584d70052 0x63c2c5870515c6) (w 0xbb416a40299616 0x149c3bd818488a3 0x5ac46444d7826a 0x5ae12488d10072)) (q (w 0x234423860f1981 0x136426e83eb118e 0x275c3e18507099e 0x16c1fa856f0f22) (w 0xcc46284870902 0x16343d683ea8baf 0x2c2c38f86d98c1e 0xcc46285d70802))) (q (q (w 0x1e042c645d78cf6 0xfac3ec84cf0f5a 0xcc46285d70936 0xa630280288baf) (w 0x121c24e84dd1595 0x100436c8b0a8f17 0x1ffc25480290f16 0x175c5f78bdb104a)) (q (w 0xa601988c50cf6 0x1e444eb87c30a09 0x120402d83f50ade 0xa425083f7090e) (w 0x32522ebc033118a 0x300c15586d98c0a 0x121c3f080871182 0x1ffc1fb84a107ca)))) (q (q (q (w 0x5ac01485d717b6 0xcc46288d10492 0xb0a014c0391192 0x126c5b140398e32) (w 0x5ae2e1876c810f 0x10dc2d085b91809 0x926243848507da 0xaae340848b1359)) (q (w 0x1db42db85c70fdd 0x101424445d78802 0x126c2508a96880b 0x14ec46387e31396) (w 0xcc46288c90052 0x94c32682aa8f17 0x1db40b585b911aa 0x10dc2668b628557))) (q (q (w 0x60409085310a5e 0x2b923e1c24900e2 0x19343408b6d0826 0x15cc24587c311aa) (w 0x1f4436a87bd0f2e 0x1fc45bf87ed0f0e 0xaac46685851366 0x152c2a388c31196)) (q (w 0x2324014853b118e 0xcc46288cf11ae 0x5ac2eb88d48557 0x1f0c37380868baf) (w 0x19342878268810f 0x1ef43cb808711aa 0x1fc45bf87ed0daa 0xaac2eb88cd0b0a)))))) (q (q (q (q (q (w 0x152c2a388c31196 0x2324014853b118e 0x233c46b8033118a 0x234c468878b0b22) (w 0x9142f2408791ae 0x2342508a5084d3 0x234426684db07d6 0x50c29884370a5e)) (q (w 0x153c424808710d6 0x14ec4638033118a 0x21e464802911ae 0x2dfc3d287bd0d2d) (w 0x14c422188cf0b0a 0x231c2a788490286 0x231446480290a76 0x109404342ab8066))) (q (q (w 0xa446b853b118e 0x137c65440879192 0x111c2f9848889bf 0x1aaa34bc2530802) (w 0x13cc2f3817f17ea 0x2ebc64489cd01c6 0x1dd424487570a0a 0x231c200879113ae)) (q (w 0x1aae01988c5010e 0x11f425f84e11771 0x1a5c53686ab093a 0x1a5e01988c504a6) (w 0x12242238c1914d9 0x100434b886b011a 0x1e0234bc033118a 0x1aae20085050196)))) (q (q (q (w 0x1a5e01988c50d2e 0x231434b8a890ae5 0x11b234bc8c90066 0x15cc2458a25184a) (w 0x26cc11887871976 0x1a5c2c885b70b5e 0x2324463853d1092 0x23142008029010e)) (q (w 0x8b42da446d8066 0x32ec2e386270d2f 0x1e023bac6050d52 0x187c1f586ad09e6) (w 0x8c465d82530936 0x16442db85af176a 0x2124043846d0eea 0x232401488c70a7a))) (q (q (w 0x11b601988c50802 0x1e2e06780c716bd 0x17bc2f8844704a9 0x1f0e30287db0eba) (w 0x1ed4263801f0d99 0x31f412285a30b42 0x98445f85b90c06 0x177c2f2875d0c4a)) (q (w 0x120460184230c1e 0x14e434a88891186 0x7e4678585118e 0x25c5a7814101a5) (w 0x134406b864b0562 0x211c31b863d0016 0x147c28d809b090a 0x177c1f584970846))))) (q (q (q (q (w 0x1c0c2fc860f0ed2 0x16842dc84130c4a 0x7c1f683f70806 0x1ef43cb85730916) (w 0x1e1c36a8bfd0f4a 0x26cc3f88b7f0fda 0x23443e188cf0b0a 0x232c23688cd0b1e)) (q (w 0x234c29b85391186 0x2324463853d1092 0xcc4628029010e 0x235422383f481a7) (w 0x1dd42f98a6b0912 0x232420082531912 0x163c3e188d081af 0x231c29e884901ae))) (q (q (w 0xcc46280291192 0x85c189868e81af 0x13cc4e68231005a 0x16bc2eb8c890a0a) (w 0x10043c082e10b6e 0x8ec5b78bd08283 0x1d465e43138cda 0x2da4435851f0306)) (q (w 0x209428280e301ee 0xc4c46a850f0a26 0x126c25087ff07d6 0x14f4424801f0952) (w 0x7e4678585118e 0x19f431b851b18d5 0x1d443d087b317e2 0x7c1f685a1082a)))) (q (q (q (w 0x1e943de879711a2 0x2dfc3f686d517fa 0x50446685850fe2 0x34c06b88cf0b22) (w 0xcc46288c31196 0x14dc29c80870d2a 0x232401488c711a6 0x34e325863a803f)) (q (w 0x1a4206bc3e916e1 0xd0a07bc5cb069e 0x122402b8a6d004e 0x272c22184db0a62) (w 0x50601988c50802 0x28a453680570911 0x14141f5802d086e 0x94c20e86e70d56))) (q (q (w 0x5042c8876d0b6e 0xcc462801f0802 0xc4e1fc8c9e8283 0x211c0c0814f10d5) (w 0x2fda1fac0710242 0x7c01988c50886 0x11b60a0858f010e 0x175e3e98af503ad)) (q (w 0xfaa0ebca6503ad 0x105c35185f388ca 0x14ac31b84890c96 0x175c37381d70982) (w 0x16143d28acd07ea 0x1b545bf87bd010e 0x233423688cf0fe2 0x231400f88d30282)))))))) (q (q (q (q (q (q (q (w 0x295c07c401f8066 0x234463187c281f3 0xa401988c50ad2 0x506043801f1192) (w 0x63c2e884a113f5 0x2af4354863f1976 0x14f442487c30c0a 0x5060a088c6831f)) (q (w 0x2344019856d1189 0x2f5458541d7803e 0x1eb455583eb0c1e 0x122c46883f58b1a) (w 0x75c3f88a050ae6 0x21c00f8033118a 0x18620a0c1411192 0x18fc10b86a303f6))) (q (q (w 0x10745a1876d0632 0x117c22783eb000a 0x6445eb41d7899e 0x38c0eb848900e2) (w 0x100412987810a0a 0x2314043801f01f2 0x8ec3e740f98066 0x15b407c41918cc2)) (q (w 0x3e601988c5003e 0x23440c7899f07e9 0x144c07c882518da 0xcc462819111aa) (w 0x14f4424801f010e 0x5044648029118e 0x21c212801e810f 0x28a43e9852c803f)))) (q (q (q (w 0x10044d84087886e 0x7c014853b118e 0x3e601988c51192 0x5061f584d51951) (w 0x2c6a07cc0f911ad 0x17e424e85df028e 0x1e5c3d286290492 0x21ac3f68b7f17f2)) (q (w 0x233446882ab0b0a 0x234c3f180f9119e 0x153c4248bdb0ffe 0xa446b853b118e) (w 0xcc46288c9003e 0x3e425488d081f3 0xcc4628bdb0ffe 0x303a07cc8c9003e))) (q (q (w 0x63e2428487088a 0x64624e808d1781 0x2b42698bf910d1 0x29b41fd802507d6) (w 0x12142438445086e 0x1ffc0ca88d10952 0x3e426f819117b6 0x153c4248033118a)) (q (w 0xa446b853b118e 0x45a012c8c9003e 0x5c40bb80c7013e 0x2a411a8cba813f) (w 0x1940b980f98156 0x3e4354419195ea 0x27c41f5846108c6 0x6441fb840314da))))) (q (q (q (q (w 0x20940ca8485090e 0x212446884a917de 0xa401288c70a7a 0x232400f8033118a) (w 0x3541d2809e81f3 0x3e43f0849d1182 0x21240ca8033118a 0x209401488c70a7a)) (q (w 0x232400f802517de 0x232400f8bdb0ffe 0xfe40a0818e8053 0x1114536409f890e) (w 0x51c06a8c0681f3 0x5063f0849d1182 0x1e942d08c410bbd 0x16143f68b7f0f2e))) (q (q (w 0x27c21183ed119a 0x1f8c4678485090e 0x50204fc033118a 0x21245f78825032a) (w 0x2fe405641418b7e 0x137c53680370106 0x5040c8809f11a6 0x65446884a9010e)) (q (w 0xcc4628bef104a 0x9401485bf1092 0x23245ee88c9003e 0x1934518401f803e) (w 0xa650b8366804b 0x2f82041c62f16f1 0x7c01988c5184e 0xce38b82c6803f)))) (q (q (q (w 0x2672043c66f0d1d 0xfc35486a70c1e 0x1a4a04fc5cd0b9e 0xa9c61a8c1b0cde) (w 0x27c312862b0c22 0x1aa45a8803e8283 0x306c33786a4831f 0x189c5a882a3007e)) (q (w 0x184461a86908323 0x1af4460809f0322 0x234435c88d50323 0x75e46486b511ae) (w 0x229a11ac01f0aee 0x1bcc1f883ef148e 0x151409283750ec6 0x71c0e9886b1092))) (q (q (w 0x230444488cb032a 0x15ec124c01f0d6e 0x231446385c3119a 0x235415d84e30916) (w 0x234c25b87ff0d66 0x8d425884ab06da 0x7c46b88d103ae 0x23342c88b9a84a7)) (q (w 0x15ec31382490c12 0xd2c61a833b13e6 0x1adc46088d10d22 0x7c35988d509c6) (w 0xdb43ff825311a6 0xaec25584b70962 0x235c46882350916 0x7c0eb88c5118e)))))) (q (q (q (q (q (w 0x94e0748b468493 0x1a8a155c6690d49 0xc6615d866d0c3e 0x1a2a1b6c7650f55) (w 0xc6615d866d0632 0x63c01f85c70b1d 0x233c5b586a905de 0x21240928c490856)) (q (w 0x23040e381d310d6 0x65418c88d50d76 0x12ac25886fb0af6 0x231c12488d1046a) (w 0x63e00f81d7118a 0xfa0ebc6d706cd 0x27c35386930696 0x126c25083eb0cda))) (q (q (w 0x235446888d70282 0x1af435c86b51182 0x2dcc01fc18f003e 0xfc464818f173e) (w 0x234437382ba807f 0x235c35a809f9192 0x50611a803f003e 0x5020c7c34b0d21)) (q (w 0x232400f88d10322 0x64418c88d08323 0x27a0a0c2350282 0x8d40a088d50d72) (w 0x149200fc03f003e 0x162c4e6403f8256 0xb406581e6813f 0x116c27782e28283)))) (q (q (q (w 0x5940b1822504ca 0x141c23f85348323 0xccc477423589b6 0x9962c585f68493) (w 0x2c34201852b0911 0xfd6201850485c7 0x1b321fcc44311c1 0xf32212c12d0262)) (q (w 0x1a72231c32f071a 0xb961c683cd05ca 0x11b609781330d95 0x11fe1bd832d0799) (w 0x223a26ac4af14b1 0x16d2277c00f001a 0x2427745078502 0x14ae1e088bc89df))) (q (q (w 0x17d22b4c08f0911 0x14ac436456d88ca 0x14c4067852c8b7f 0x175e1d386a68ba3) (w 0x186646d83b510d9 0x92373c20d0b61 0x17e465846fb8702 0x1da604a84868ebb)) (q (w 0x1fc22bec4a70af9 0x30c0bb47758d7a 0x8c410c47a182e6 0xd242c58bce8f67) (w 0xb2c33286448f87 0x1f4e13986288f9f 0x5bc0b8827700d9 0x4942af81808fb3))))) (q (q (q (q (w 0x1f8656788a28fb7 0x2b223f1c4db1605 0x6c442147ef8772 0x100c54984888fe7) (w 0x133429647ff956a 0x214243484787d6 0x41c45140858806 0x1f8c29748498202)) (q (w 0x14d2434c4db0fc7 0x27944518501018e 0x222655a84fd0806 0x2222453cacf0909) (w 0x22264f28ab514ca 0x222422287e31145 0x2ad427e840313ca 0x222615e86388fc7))) (q (q (w 0x27bc1f5843b114d 0x166c20183f71146 0x27943f184cd09b6 0x1bf445148a7956a) (w 0x2ad44f28481088a 0x136c55a88a7133e 0x22044f287e3099a 0x12243ff87e0914f)) (q (w 0x1d6e37f875a8fff 0xc7431b8a99060d 0x22fe34586910c96 0x7ec13982190511) (w 0x1e0443e48cb8756 0x1ffa466cab5114e 0x2ad4453887d0802 0x233e4f288cd09b6)))) (q (q (q (w 0x16441f58141039d 0x233c55b8437088a 0x233426c84cd0a0a 0x229c43e840113ca) (w 0x50428248a7956a 0xa5c54048cd89fa 0x126c4ae48cf83f6 0x1f8c26683eb156a)) (q (w 0x2676453855b13ca 0x267437e87e10909 0x27943f184db156a 0x1f841fb87fe8fc3) (w 0x27943f184db156a 0xcac34889608fc3 0x1f143938305063a 0x1fbc47d82bd0c7a))) (q (q (w 0x277c55f895f0982 0x2b0c07184db1146 0x29dc20e85051092 0xfdc4668b4314de) (w 0x1114266843707d6 0x1364453855b156a 0x1f8455b89e50fc6 0x1f8422288a30dfa)) (q (w 0x27943f184db156a 0x1f8e22f84ba8fc3 0xb523f7c0c903d5 0x192432187ff85e2) (w 0x228e2fe869a9093 0x1922453c4d90c91 0x267626c864305e2 0x13644ce82d50c91))))))) (q (q (q (q (q (q (w 0x26b61e087e0933b 0x16bc2db8231042d 0x27360dc88309363 0xf3a4f2c9ad118d) (w 0x23224f7c37f035e 0x26b44f9c9e50aae 0x29464d688c89463 0x22ce2fb88b30bdd)) (q (w 0x29442ac89ad1189 0x23604687e094af 0x16da52cc2bd1125 0x3fc0464a6b8802) (w 0x295a537c7e114ae 0x53c11a408d811a 0x1f8452b8a31011a 0x1334070408d94de))) (q (q (w 0xc944118c670232 0x6cc5014235863a 0x7e44ce876b046a 0x223c449878503da) (w 0x8d417188c4846b 0xefc5288559135a 0x5440a181210776 0xed444b8a310326)) (q (w 0x14d211ac7e1011a 0x11140a883bb9476 0xfaa29ac10314da 0x14d4462489787fa) (w 0x28c44d687e1046a 0x8d60468a510ab2 0x8d40a780ff0325 0x23651887e1011a)))) (q (q (q (w 0x2b6a0c9c4011361 0x23243f089ad163a 0x155c4f24235935a 0x27962c286368a6b) (w 0x14d2397c72f0c75 0x1f840c3823505c6 0x8d64d688c9011a 0xeea171c7bd0c75)) (q (w 0x26b44f98235088a 0x26b407f810314da 0xaf418143bb8fc2 0x14c426d80f88a6b) (w 0x155c1fa88c70a02 0x8d44d683bb1192 0xcac348897281f3 0x10042824235863a))) (q (q (w 0xf842c98a9c8777 0x232620c8504918f 0x8ec17983d706a1 0x3e459243d78d1e) (w 0x27b42ee40f9935a 0x63407c45dd87ca 0x1482046c08d0fc2 0xfec56e40f98916)) (q (w 0xfee621852e831b 0x232290c5c30b61 0x16144a647e18af6 0x27ce2c28638935b) (w 0x17da501c5cd0c49 0x2012518c5f108c2 0x28ee4888871034e 0x23dc43a812310a5))))) (q (q (q (q (w 0x2204091885e94a3 0x153c2b74a579206 0x29be30485f094db 0x9342f883b90e3d) (w 0x1a3c17588ab1116 0x191432180d10476 0x15fc046801e849b 0xebc46483510226)) (q (w 0x222c126841d0772 0x1a2c11d868f05d6 0x936322864301a2 0x1c7e1c08adf0d61) (w 0x91e12386cb0e25 0x29de00680090ed5 0x3c00680091125 0x2400687389503))) (q (q (w 0x3c5104a89801e 0x186a549c009001a 0x186e313862b08ca 0x16c2555c58b0b6d) (w 0x18444674ab58b16 0x92c30685f0956f 0x19ce3548672957f 0x2b0e29d853d10c9)) (q (w 0x2b264a985131061 0x2132565c2bb0c55 0x189a566c8fb0a7a 0x10ac2384acf8c0a) (w 0xfb461c877e95b7 0x153c4aa477f8a46 0x2502561cac310aa 0x16144734add95ce)))) (q (q (q (w 0x2b4233806e95bf 0x192c60e406f814e 0x2a1e5618a8695c7 0x2b0e2808baf0211) (w 0x2b9625684b307d5 0x2b9e14d82971511 0x14c257ac24b14dd 0xfa425d4b038296)) (q (w 0xa941548a88961b 0x2c9601e8116963b 0x2d463028c571579 0x1f4a5afc5c30c4d) (w 0x1d9423a47d38c22 0x2d8e2ae842b0fe2 0x14b4297805f02b1 0x19bc1cd86a496cf))) (q (q (w 0x2da61aa863c8737 0x128a5b5c66f0d15 0x2b9c43544a38b9e 0x2dc61cf81da95cf) (w 0x31525b9cc830c71 0xfac539841718be 0x18ac2d8860f10fa 0x23443c86bd0c4e)) (q (w 0x220c2c888710882 0x19b4117834b0466 0x8ec348864b0cc2 0x289c54485cf17b2) (w 0xaf45398b729703 0xcfc2d8886d10fa 0x2f643488591045e 0x1984441864b0b9e)))))) (q (q (q (q (q (w 0x21c25b9cb8110de 0x173c5b986bd031e 0x63e11d8563011a 0x11045b9c66d0475) (w 0x1a9a0c7c18f10f2 0x2e163378b8185e6 0x1a3a5c5c6050d49 0x2a245cac66f170a)) (q (w 0x19bc351418f831e 0x2e862158876973f 0xfaa5dcc42b0a4d 0x92c4354bbf896a) (w 0x322400384089783 0x2f1c3224bcf89c2 0x9325e8c5e7049a 0x21da185c58b0616))) (q (q (w 0x2c4594bd78a76 0x83e107820d05aa 0x192433287e71512 0x21aa5edc58b0c86) (w 0x21aa5eec5b1041a 0x2fbe2fb8beb84a2 0x2a242e3820f0b61 0x17dc3e182710fce)) (q (w 0x210a107c58b0692 0x52413d827902ea 0x52644385f90c3a 0x3445f8c0c90a01) (w 0x2fd6203873897e7 0x2a225fbc06117e6 0x137439c4bc19782 0x19245ffc40717f3)))) (q (q (q (w 0x2fde2c5806117ee 0x11242698bf117e9 0x28c41fe83eb177a 0x31925f8c58b17ee) (w 0x52443783b9059e 0x17c45448a6f0bb2 0x162c51883eb177a 0x52644288870d66)) (q (w 0x7ec30e85c717b9 0x190c33584f70292 0x157402f84cf0f5a 0xfac5f888770896) (w 0x2fdc2f88a3107fa 0x100443a858b0846 0x190c335820e8293 0xfa45de84cf0f5a))) (q (q (w 0x5245f7420f8b16 0x32945f64bdd8b16 0x162c2038bff041e 0xff45ee81490692) (w 0x16c40188bda8293 0xd241388a890b96 0x2202107c1490b16 0x83c22f84610fd2)) (q (w 0x199433183eb1462 0x2ffc1fe858b0292 0x1914164824c841f 0xb525eec58b17b7) (w 0x190c32280d1178e 0xb3c1264bc78b16 0x83c3228bdd178e 0x17da107c1490b16))))) (q (q (q (q (w 0x83c12785f117a2 0x21aa167c58b0292 0x198c1f581cf0426 0x2a241278a31059e) (w 0x52410782c91796 0xee45cd42cf8b16 0x1f9c51883eb0b92 0x162c331866505aa)) (q (w 0x524107800b000a 0x162c167824d059e 0x28c444b41498292 0x2fac2c58149177a) (w 0x17141f54149841e 0xf943e1420f8c0e 0x1994334820f0bb2 0x2a241648645177a))) (q (q (w 0x94412783491362 0x16dc118800500c2 0x93e0a489ab0b16 0x95406882150e71) (w 0x19943e786430c8a 0x1ce410a82548593 0x190c32280d10596 0x21ac10a8bf88597)) (q (w 0xb2c335866917da 0x162c2db81ff0592 0x8c45e0824f0292 0x5244d5858b0b6e) (w 0x17c43028880849f 0xb52164c58b049e 0x21ac0ff82130772 0xf9c33c86450427)))) (q (q (q (w 0x26ac2db82310bb2 0x28c430e81ff0292 0x162c12785f10592 0xfac1098bbc8597) (w 0x26ac30e82cb0b92 0x28c42f881490b6e 0x84e164858b049e 0x83c544866b0cad)) (q (w 0x16dc118821314de 0x93c2f881491356 0xb345de42138b16 0x8c4537820f1512) (w 0x17c40a489ab0b6e 0xb26109858b049e 0x27e1f38663013d 0x2fb4165c5c907d5))) (q (q (w 0x190c544860d013e 0x16dc11880d1059a 0x28c42f881491356 0xb24109858b049e) (w 0x2a243068678813f 0x7fc334861c8427 0x2ef41f585c90426 0x28c4164809f0c8a)) (q (w 0x16dc118824f0be2 0x27e2c581491356 0x12120a4c05f02bd 0x287448842138886) (w 0xc9460a4231964e 0x2d52127c1b90d7a 0x1762164c5850f32 0xcec34842cf883a))))))))) (q (q (q (q (q (q (q (q (w 0x195e289881e8677 0xbc432080d105ad 0xf9c1f484bc85af 0x19ae3dd869a8c83) (w 0x1e6627e84190fbd 0x190c06483150ffd 0x1eee5de84cf0a02 0x186a3e1c09f1105)) (q (w 0x65c65f47cf8b9e 0x1fe40dd88788fcf 0x182c35447ff93ce 0x15b622f856c90d7) (w 0x22f208fc0d9023d 0x279e1d888bd8766 0x28ea24ec0890939 0x1adc65647ff8ffe))) (q (q (w 0x28ee2af8be8943b 0x280a455c00f1155 0x1acc45b44a18942 0x280e2ae8b58916f) (w 0xdd2593c55f171d 0x157c4f043758ac2 0x118e359846293c3 0x231a3bac55b0ee9)) (q (w 0xf7c5f248c783ca 0x196e2cc865a96b3 0x1f3a123c1e1048d 0x1acc59c47cf83f6) (w 0x2a4635b8a909673 0x2822172c6b705c9 0x157c26b4a098b2a 0x1df62ae877c89af)))) (q (q (q (w 0x1c7a2ffc6b70bfd 0x1b7403e471f8d6e 0x19e4322407d8d8a 0x1c0ac4679977a) (w 0xe4c54846dd800a 0x2e6e2c285a2971f 0x95a5e0c4430a61 0x2f1e2f5806104e2)) (q (w 0x17625e5c4090a09 0x9525e8c5b1039e 0x2f762f885ef00c2 0x2f96049808f0e71) (w 0x2fa62f88a310c39 0x24006800f0f1d 0x2fae21585288f1f 0x14025f6c42b0bc9))) (q (q (w 0x31c0844bef89e6 0x1844339865897e3 0x3400781ec97eb 0x3c0f34bf78012) (w 0x19de279867697f3 0x1cda5ffc25d1705 0x24c20247378e02 0x301e26c8bae880b)) (q (w 0x1a920a6c14d0a61 0x107434846738ce6 0x304e3de8638981f 0x30765f482750be1) (w 0x1fae35987eb116d 0x1f742928ae30d39 0x2b8e3f889b317fa 0x27e441809f10fd))))) (q (q (q (q (w 0x18e2612c2bd0609 0x3c411466b8cd6 0x1a9a613c009001a 0x1cbc1b44b45968a) (w 0x14c429681210982 0x34004879e8e5f 0x27644f04c35801e 0x240f449d980ee)) (q (w 0x2444d4c39801e 0x189a61dc00f001a 0x1a42350c68d0d42 0x183c3544c458b9e) (w 0x19b462bc3eb1893 0x317e34885cd0d1e 0x2784631c12310a9 0x170c6324c678302))) (q (q (w 0x31c61d98c1a98d7 0xe8662f83a10746 0x1a82631c13518c5 0x317c1d082a70b9e) (w 0xd143088c70854f 0x31c21d0c2a70696 0xd16153834b068a 0xa9c31386890cb1)) (q (w 0xe841a283a30546 0xa9e35c89bc8547 0x20a435c85131675 0x288a1a2c08d11f6) (w 0xd2e006800f0012 0x5dc0b8805300d9 0x1a8635c89be8743 0x317e09581351085)))) (q (q (q (w 0x31c62ae855f10e9 0x203263ac1251099 0x1d5263bc19f0346 0x31e6006800f0012) (w 0x14ba53bc00f14ed 0x15845e94c7b89b2 0x31f609187e697a7 0x320619281a10799)) (q (w 0xd8c1b2804d0121 0x3cc07d81e89907 0xd1c19c8108990b 0x296a643c00b000a) (w 0x2c9a645c2310cde 0x1aec4c04b278ef6 0x324e00582d4991b 0x30ea60ac3271829))) (q (q (w 0x2aa64bc347069e 0x1d4213dc27b04ea 0xe343fe4c998a8e 0x152c2a387528ffb) (w 0x327e22485f6993b 0x32625bbc50f16ed 0x87c1054c998a96 0x329600e820a9943)) (q (w 0xc8619483210d9d 0x269a654c0b7058d 0x1c424349a78c96 0x32be3d485e0995b) (w 0x2eca658c4430ba1 0x13942654bb38886 0x32ee09886be9973 0x1802346c5c30d19)))))) (q (q (q (q (q (w 0xd1c34746018dfe 0x32f625b86288dff 0x30da0ebc1d70d61 0x15ea65fc55b0352) (w 0x10e42fa4cc1832a 0x10f42fa4cc58c0e 0x170c3484cc78c0e 0x332e0ca857e9993)) (q (w 0x2baa666cc0d0575 0x3b435f4ccf828e 0x334e120828899a3 0x10443a44cd58406) (w 0x11427880b3002e 0x15bc2b8869d08b6 0x5940b1818102fe 0x1bbc36a8a050fba))) (q (q (w 0x153c1b287311382 0x1ad42ad83890246 0x4d429d836e808b 0x2b3a059c6b50ab6) (w 0x184435441638b8e 0x116e0388cd282cb 0x8ea278c1cd0af5 0x14f401f4cd78cc2)) (q (w 0x336e274865c99b3 0x311266ec7090d8d 0x12dc2c04cdf869e 0xbb417886a68b03) (w 0x2aa63258aa899c3 0x1a9a671c64b1579 0x270456b4ce58cc2 0x103c2e04ce78e76)))) (q (q (q (w 0x1212207c5a30b4e 0x4b465d45a78872 0x334265dc6c70b83 0x17e45af4cd181d6) (w 0x33ae30783ea99d3 0x18f2676c66d133d 0x18e266dc63919b6 0x1e4c0f982010ca2)) (q (w 0x33c633386a699df 0x305a679c6050c51 0x12943154c17896e 0x1c0c3bb851699eb) (w 0x9ac13a85f48a2f 0x18ac3098c9a8e07 0x12bc5df46138c52 0x1a923bbc613095f))) (q (q (w 0x1d625dfc2f705e6 0x12d45704cf79802 0x30c6618860295c3 0x18aa22bc4570c05) (w 0x15ea67cc5c5096a 0x6fc2bd4cfb83aa 0x247c3dc890e99fb 0x3406193884a99ff)) (q (w 0x254a163cb35058d 0x4fa59ac9890a76 0x23aa09fc6c50dd6 0xb1a362c4ef0b9e) (w 0xf42163c1e30176 0x340e19186eb851e 0xb741cac7370729 0x341629d869c8e6f))))) (q (q (q (q (w 0x4fa683c31f0d8d 0x1a42684c07900f6 0x2d7a2e9c3eb0ba6 0x2cc2685c27904e6) (w 0x172c2da4b31824a 0x343e03b8a829a1b 0x209a616c53b1859 0x20aa124caa70492)) (q (w 0x30e2553caa715de 0x19bc37f4aef801a 0x2cc629e8b308dff 0x17d2619c5b91865) (w 0x13dc0704c398892 0x14ec40540c38186 0x2f5c44340e19036 0x217c092894e97af))) (q (q (w 0x344e35f87ae9a23 0x15262a685490ea5 0x30da2a6c2b11745 0x30de442886d064e) (w 0x314a68ac6d50fb5 0x1a6634c869d08b2 0x26f452384530a4d 0x5ca629c53916fe)) (q (w 0x1ff464e406980d2 0xbc617888aa9a2f 0x5ba68cc13511b1 0xea40344d1b80d6) (w 0x11a43d0814880d3 0x34762e3862a8f43 0x3c219ec33d1969 0x36408c40f18dc6)))) (q (q (q (w 0xf6c1ee8bd28dc7 0x347e03280a8996b 0x2e8a3d0c7a102e5 0x6ec3fb4d21857a) (w 0xd342924d238366 0x1994347434d8a4e 0x1243654d25868e 0x340668088629a4f)) (q (w 0x34a646f83271285 0x34ae27783270f1d 0x34004800f0f09 0xea41d38a809a5b) (w 0xd1c1a788ba9a5f 0x2400787709a63 0x24b44e24d33801a 0x5ba69ac8ad12ce))) (q (q (w 0x1a7213bc3ad04ee 0x4e436547e58fca 0x34de3f187e88273 0x174a09cc1370271) (w 0x1ca419b45d38e2a 0x1ca61a78a92866f 0x213a69cc4c10a65 0x14f44274d3b833a)) (q (w 0x280e29e8a029a7b 0x8dc135c26b15dd 0x2404501884c9a7f 0x35061d18bf49407) (w 0x350e0ce81a70fed 0x28605280a108d1 0x351648489e1110d 0x1fe26a3c4910ec5))))))) (q (q (q (q (q (q (w 0xdd23f9cd430fe6 0x66442b4d438246 0x200c09187f69a93 0x6a40d1882a9a97) (w 0x6a40dc881e9a9b 0x35461d38a929a9f 0x3c0068009113d 0x68c0ce881c9aa7)) (q (w 0x207c0d688429aab 0x144c48341ad9aaa 0x6dc40f4d559052 0x68c3fa41b7834e) (w 0x22ca0dbc1b70ff2 0x22ac52148b38886 0x35060ff8d409aaf 0x25525eec60517b9))) (q (q (w 0x4d44aa4d459a8a 0x11843144d599212 0x19e03381749ab7 0x2fe253ec44714f9) (w 0x273a5fcc00d0012 0x2b3447c49cf8746 0x19d65f78674959b 0x2fbe426812511f1)) (q (w 0x35765ad899b10a9 0x9ea6afc1e90bed 0x9ee30b861508ca 0x30a1a2c345120d) (w 0x2545f240c385f6 0xbee1cf8d2e812b 0x336230ac55d15b5 0xa8c6a046178aae)))) (q (q (q (w 0x15662ac8b7695b7 0x2e0a5bbc1ff17e9 0x7845ff4b8383c2 0x2fd62cb8c5097cb) (w 0x15ea300c5970c01 0x165c6184bff8392 0xdbe2ad836e9863 0x1122adc6bd197d)) (q (w 0x78c1594045833a 0x30b635a8c2c8567 0x312a598c5571661 0x1ae42ac4c4b8ac2) (w 0x1ae635a8d048ab3 0x30525dcc55d1771 0xa943bb4c158d76 0x155e2ab8c2c8eef))) (q (q (w 0x592598c19d1661 0x15741a64c2d8752 0x15762ae89d8869b 0x2bba4ecc3e71619) (w 0x9841b14b0d84e2 0x22040cb885e98a3 0x216c095894a997f 0xe6001803899b3)) (q (w 0x1fcc4068d4910f1 0x32fe65f883a8fe7 0x311a682c19710ad 0x9fc2424d2f87da) (w 0xe245cb427f8bea 0x35065d483ea972f 0x21da6a4c53d12a5 0x121a6b0cc5f18c6))))) (q (q (q (q (w 0x7a45f4449d893a 0x4060808a3c9ac7 0x28f66a68d4f10e1 0x28a61fb8a2907d5) (w 0x21c258fc081163d 0x94464f4d3b9a76 0x353e2678646993f 0x7a69ecd3d121d)) (q (w 0x6a44214d65877a 0x34ee69d81b38366 0x359e48681a910e9 0x35a648a81a910f9) (w 0x245c4878beb1219 0x28840d4873897d7 0x35b601e80a89ad7 0x349e0f980171a4d))) (q (q (w 0x23526b7c0b916b1 0xf9c5e548d5877a 0x18454a4bcb89c2 0x2f2e5e58500952b) (w 0xfaa375c3310dd5 0x9b45bb49bb9376 0x19e25eecbdd1566 0x7a40fc81eb1566)) (q (w 0x1184585467983da 0x1186601848107ca 0x233a5d8c4231761 0x1cec4dc48cf8c12) (w 0x267c24049b99366 0x35ce19882909ae3 0xe826bac3c1003d 0xbcc1d543a183ba)))) (q (q (q (w 0x35e60d48a929aef 0x20126bdc4a9163d 0x6c6691884f0362 0x31c443b85611269) (w 0x348e0d0882e98e3 0x35f64408561127d 0x158639c85611135 0x220244dc4490a59)) (q (w 0x353a2afc94f0abe 0x16c2434d4f8cce 0x36062bb808c9aff 0x5746c1c4cf0a01) (w 0xb4426e86489b0b 0x55e0ab853085a3 0x14b26c3c71517c1 0xea40334b15962a))) (q (q (w 0x76c06f800d0296 0x2c19d83d9147e 0xcee21f852c80cf 0x2e426c4c4cd0fbd) (w 0x10fc0ab4d8b82a2 0x23340f68a6a82af 0x16c355c4010d56 0xcec2264d8d890e)) (q (w 0x226e44d844c8677 0x16da6c7c4cd02b9 0x36461a18407005a 0x14bc44d80c70ac1) (w 0xaec2668baf0a02 0x36046be808d0956 0x158458a8d808ac3 0x15840468d811b1e)))))) (q (q (q (q (q (w 0x3604252855e8ac3 0x157e2b08c71011a 0x29fc1408023042d 0x171431585b50842) (w 0x10861e08a9a8047 0x157c28081870a5d 0xfa4269844c8ac3 0x2a6e0fb8d6289a7)) (q (w 0x2a6a210c4210abd 0x225c4c54a9b83da 0x8ec5898644912f 0x70c2bd498b8d1e) (w 0x2c5626787de9627 0xd443484c71981a 0x2f345e485c30ce2 0x19841eb8ce49ac7))) (q (q (w 0x364e20b84fc9afb 0x2a920e2c3c10389 0x13345874d959852 0x6240c585610a62) (w 0x1084046855f0fc2 0x157c35781c48313 0x2340c4849f0932 0x2a9c46d408d9b02)) (q (w 0x25145dc89548313 0x23461b41c592fa 0xac01385048843 0x6940cd87f68933) (w 0x23409a85248abf 0x1abe03b881a8ac3 0x1f864cd877b0ac1 0x6dc4198c7710f1)))) (q (q (q (w 0x2a9e6b38936836f 0x30de4ad81a9122d 0x202263bc1a9121d 0x202649b890d0376) (w 0x21fa63bcc7710ed 0x66c42a4c37986e 0x65c4384d6790ee 0x20726c0c84f1056)) (q (w 0x27344874d978342 0x36660468b3a939b 0x1536046854d15c5 0x2652571c08d1ae9) (w 0x26560468c8101d2 0x7a6bac6651799 0x17fa6cdc08d0766 0x1dec5dc45ff811a))) (q (q (w 0x35960468d649b3b 0x2cec2ad8a370e65 0x251a399c08d16fe 0xa42b04b3b98ee) (w 0x173c51f4029826a 0xe24095854c947f 0xca410283068a9b 0xc36064830c8653)) (q (w 0x190a63bc6b71231 0x365a6cfc68b0b52 0x23400f4d978336 0x243435d8942803f) (w 0x254c35d890e9b43 0x323664689189b47 0x236a4efc3ff13bd 0x369604681891756))))) (q (q (q (q (w 0x244442b819b10f1 0x3243244d3b9a76 0x33e26d3c5011092 0x3cc08b4cf98542) (w 0x35944704da981aa 0x36b619786c69b57 0xd926d7c6bd1231 0x276c48c4db198be)) (q (w 0x262435d891e93b7 0x6ac4214a499492 0x36066c08d97103e 0x365e4aa86b7121d) (w 0x235e48483b911ad 0x36760468d9d0301 0xa9615282a91501 0x1dfa5f1c4c117c5))) (q (q (w 0x23428085050982 0x36ce1dc801e8eff 0x16da106c20d1a19 0x260a686c407042a) (w 0xee44624c7798ee 0x210c0d787f89b6b 0x25840d488849b6f 0x238c0d4886c9b73)) (q (w 0x2cf60468b3c9b77 0x1aa25d0cba110fd 0x2fdc6ab4dbd8c0a 0x36fe2e786249aaf) (w 0x250a2afc55f1b6d 0x80c1444add95ba 0xc1c14580711b6f 0x275c39383d10306)))) (q (q (q (w 0x5fa6e0c08d0e8a 0x2340c1417f811a 0x15ce04685728307 0x6022b7c08d0add) (w 0x2340c24181811a 0x149e0468526830b 0x148a292c08d0a49 0x2342b84523811a)) (q (w 0x14a604685288ae3 0x11da23ac08d08e9 0x2342394477811a 0x11c6046847088e7) (w 0x2a0a23cc08d08f1 0x2345a34a83811a 0x1de60468778968f 0x2ce259bc08d166d))) (q (q (w 0x2345ad4b39811a 0x2eae0468baa96b7 0x1ac24d9c08d1365 0x2343f646b1811a) (w 0x2dfe0468b7e8fdb 0x2d523f8c08d0fe1 0x2345d24b55811a 0x2e4e0468b92974b)) (q (w 0x26fa137c08d04dd 0x23438f49bf811a 0xfe046803e8e3f 0x3152164c08d0591) (w 0x2341274c55811a 0x26f604689bc849f 0x2e223f3c08d0fcd 0x2346334b89811a)))))))) (q (q (q (q (q (q (q (w 0x1fae04687ea98cf 0x31f25d1c08d1745 0x23460a4c7d811a 0x1a8604686a0982b) (w 0x265a153c08d054d 0x2346294997811a 0x75e04681d698a7 0x94a687c08d1a1d)) (q (w 0x2346904253811a 0x35760468d5c9a43 0x2722536c08d14d9 0x2345f549c9811a) (w 0x2df60468b7c97d7 0x1fc2046c08d1371 0x2dbc35149b99a2a 0x15da6e1c66d1a2b))) (q (q (w 0xecc46943198632 0x1adc6e3c91b1b8b 0x24526e4c319130e 0x7a6e5c9750d6e) (w 0x1adc4864dcd852e 0x1c0c3144dcf928a 0x1adc43847038c12 0x2ba46384dd1910e)) (q (w 0x31c66e4844107ce 0x25f26e9c27d003d 0x1adc40d4dd58d6e 0x3766144801e9baf) (w 0x14926edc1210ec5 0x31d2292c6f3148e 0x60a63ac17f1336 0x10dc5124ddd80ee)))) (q (q (q (w 0x37861458dd89bbf 0x1aaa6f1c3c11105 0x275c6ee4de58932 0x34be69784769bcf) (w 0x14a26f4c06502dd 0xf044694deb949a 0x14443a94ded9106 0xbdc1a84def8a16)) (q (w 0x27844c98ca69be3 0x1aa45ba84bc9be7 0x27bc4c981809beb 0x11143b54df78246) (w 0x1a3c2e68b228ed7 0xedc16b4b238d22 0x29da16bc68f0636 0x15c218dc3eb0ce2))) (q (q (w 0x11da6fcc48d0a72 0x48c0c04dfb94aa 0x37fe07286cc9bfb 0x1d22700c2a1102d) (w 0x2f32701c4e7017a 0x9d45a94e058cda 0x18245af4e078fd2 0x43405a817e9c13)) (q (w 0x6a46f640b581ca 0x275c3584e0b9b8e 0x347a0c2c1851c1b 0x66c6f64d1f8102) (w 0x382c4af8bff10c2 0x37b2430cdc51236 0x246c4308817034a 0x6846f148619b8a))))) (q (q (q (q (w 0x371448d8861107a 0x67c415483d91a6 0x18f462d852890c3 0x3716326891e98b7) (w 0x22126f1c29b003d 0x1dec2944ded831e 0x344e68986028ef7 0x6026eacdd5122d)) (q (w 0x2012705c76713ae 0x2b8c6e84dd79bae 0x2ec1f882469c1f 0x26345a6804d04c2) (w 0x2fb42ef863d0b42 0x1e943de87970a52 0x16143af8761148e 0x1dc707475f8856))) (q (q (w 0x122c215875f08ea 0x372c6e784b71bae 0x16e42668d970982 0x2de43ef84f30d16) (w 0xaec2528c710c5e 0x1d7e524823118ee 0x2dbc3af82ef1ba9 0x163c3ef84cd09e6)) (q (w 0x2924638862f16f2 0x31dc15d84a50956 0x37ec6ee475f8462 0x62c6e8476180ee) (w 0x13f407183ed0ec2 0x6543af8bfb0a02 0x122c5248c710c5e 0x12946e784b71bae)))) (q (q (q (w 0x8c42bd823118ee 0xd2a118c2310aee 0x37343afca930d7a 0x1a4434785cf1916) (w 0x296a524c231149e 0x322c3af4c7795d2 0x12842e686110d16 0x2efc3af44a18462)) (q (w 0x8cc25083eb0c1e 0x31dc524823115d2 0x173467544a19b9a 0x267c250862b0c52) (w 0x2572250c23118ee 0x12845f08a499b5e 0xc441eb86a68943 0x15ec1dd868f0226))) (q (q (w 0x323452487150cda 0x184435143118462 0x2ba4179875f07af 0x31dc336868f0476) (w 0x2efe11884a10622 0x19b45df86a70461 0x8c4250831118ee 0x241c35d88f28623)) (q (w 0x261459f89728943 0x1aec4c24b3f92f6 0x1af448a4bbf9236 0x1af448b4be192b2) (w 0x322c3454c7792b6 0x238c35e88da99d7 0x36be15e89029b2f 0x372e64583470d25)))))) (q (q (q (q (q (w 0x373e4af86bd1235 0x37464bd86bb122d 0x375641f86bb1055 0x24da6ebc2a1003d) (w 0x37ee188890d0d7a 0x316e26382c118b5 0x344e12282431a25 0x213a62dc13718b5)) (q (w 0xcfc4454e0f8d7a 0x190c17580d10ebe 0xbae52d82311486 0x622445cdc9177d) (w 0x1aec46d41898492 0xf044404bbf91de 0x3846188893e9b93 0x15ea709cae31101))) (q (q (w 0x33ec4024e1583a2 0x38666b288da9c2f 0x322428281131385 0xaf40694e1b87da) (w 0x5340b389030d4e 0x14b42608a490af6 0xefc44040d38462 0x344470d8762829b)) (q (w 0x73444088150c82 0xc4411881c319f6 0x6542bb848b191a 0x240a1dfca490af6) (w 0x1d8c0ba8135073e 0x33c571888103b6 0x119c5ea84e1018a 0x27b428084bd16ea)))) (q (q (q (w 0x6542458c8d0462 0x20541df894f0af6 0x29242bb83110c82 0x38c3b08e12818b) (w 0x15dc2458815018a 0x316524857b032a 0x289c353839d1a65 0x34ca70dcc8d0462)) (q (w 0x1a8c39582f30c1a 0x8ec64682310d4e 0x12b4572866d0d1e 0x15dc64682310966) (w 0x9e469944ad9492 0x33946be8c2f067e 0xfb464489c317aa 0xefc2568641018a))) (q (q (w 0x15dc64683110462 0x19a062ca490af6 0x34cc3b88b450d12 0x8c40828339020e) (w 0x44c2bb8ae5191a 0x532033ca490af6 0xfb429881210ec6 0x4040338505161e)) (q (w 0x20542bd81950916 0x314524857715ca 0xfb46ed853080cf 0x44c4408505161e) (w 0x122c03383510386 0x2b9440a857b032a 0x29240628b850aee 0x1dc2033c231191a))))) (q (q (q (q (w 0x23aa080cd8b1832 0x46c39680fd15ae 0x1b741ba80410de6 0x240c080888103b6) (w 0xea41ce81210186 0x1aa429885d106f2 0x17546998b7508be 0x303c4bf866f097a)) (q (w 0x19c4e1868f0d22 0x15ec0ca8c8d0622 0x2b9440a8231018a 0x7d2033ca490aee) (w 0x30c0ab811b01f6 0x1aa429885d10756 0x8f425e8b7508be 0x7341a78691181e))) (q (q (w 0x29242bd85770622 0x8c411d81fb03fa 0x27b46fa40c3991a 0x14c40a981870756) (w 0x29242bd85770622 0x2c5c58741018462 0x7f42bd81db0202 0x15dc57280c303f6)) (q (w 0x379c3b340c39492 0x108c587847501c6 0x34c475410180ee 0x1bcc28287bd020e) (w 0x1d8c1ba81f507da 0x14c42e881210296 0x30c0df88810202 0x3142bd81950916)))) (q (q (q (w 0x29242bb8ae5102a 0x19c11d866112fe 0x35da033cc8d0462 0x2d14347823b1c36) (w 0x19c5a5866d0d4e 0x292464683110462 0x30e3cc868a80cf 0x16143df40c5979a)) (q (w 0x2ed43458be10c96 0x16446e78c770bf2 0x18142118a5b14a6 0x19b45e740d38462) (w 0x270a083c6a30203 0x46e52d823105d6 0x263429483f10271 0x2ff43e585a1131e))) (q (q (w 0x1e9c3d5865d0f2e 0x373c2c285df0f7e 0xb645138a1b0236 0x2f842c684e30cda) (w 0x173c2e183eb0ebe 0x8c434a85b90b9a 0x10ac52d867b00ce 0xaec3f4414d98ee)) (q (w 0x55e2158da282a7 0x16cc3d2844d167e 0x1bcc27985f90c3e 0x377435386a907da) (w 0x76c40c839f0ec2 0x15dc220848b096e 0x6545718a4b0622 0x19c52d80d70af6))))))) (q (q (q (q (q (w 0x80c2c88dd10462 0x222c61284a1060e 0x3a40c48a5b00ce 0x2b8c5258bbf1baa) (w 0x1aa425b8b70830f 0x12840c386050aee 0x296c2bd888b184a 0x292c6ea80e90462)) (q (w 0x19c5df818915c6 0x70e6a78440830f 0x11346e8815708e9 0x1bdc2798605140e) (w 0x1dc6ee86a70d52 0x12dc0ed8805073e 0x12842bb84410916 0x35c0c38c250d76))) (q (q (w 0xc1415881c31116 0x296c2bd81950622 0x3a40c4823100ce 0x2b8c5258bbf1baa) (w 0x61e25b857682af 0x70e52d8067100a 0x6546ee81871031 0x3a40338a5b0af6)) (q (w 0x2b8c5258bbf1baa 0x61c35d81c2830f 0x55c39286d51bba 0x2b8c5258dd501d2) (w 0x2efc52d857b032a 0x2af427984fc82af 0x10ac0e1cdd1030f 0x1bdc1f68a0708ea)))) (q (q (q (w 0x368c09287db0ec6 0x1dc118857b032a 0x122c2208ae31496 0x8f652d80670aee) (w 0x48423a8a5506e9 0x1334296852f0846 0x15dc220848b047a 0x20144278077047b)) (q (w 0x7340ca8ae31496 0x296c033857b03aa 0x218c0ca823c8563 0x1aec40c8077039a) (w 0x19c2bd81d50562 0x8f65718a4b14b6 0x11dc21583ed0385 0x278437b8a0708ea))) (q (q (w 0x122c22081951496 0x15ec57183b70942 0x296c11e81570aee 0x20120abc23100ce) (w 0x1aa20e1c8190d76 0x133429782c502ce 0x70c03b81571b46 0x15dc22084b703b6)) (q (w 0x2b8c5258311047a 0x8c40338a5b0af6 0x484705847482af 0x59e296852f0846) (w 0x70e40686bd1009 0x8c411ecdc3095d 0x532158c06702ae 0x17e4308860f0982))))) (q (q (q (q (w 0x18ac3148cf30f32 0x19c188823116a6 0x70c15082b102ae 0x282c50f8077003e) (w 0x8c418c8ae300ce 0x2c8a0a6c15700ce 0xfac3af84f31702 0x17342e78611058a)) (q (w 0x1354188862b0c52 0x7c03b81c30542 0x55c0a683191416 0x8f4118806715c6) (w 0xc6450580770386 0x8c40338ae302ae 0x70e2e6862a829b 0x11e211ec60519ed))) (q (q (w 0x141429883ed0846 0x60c0c080e30242 0x1f143e089d7140e 0x2d1411d875e8563) (w 0x27fc63b42eb8462 0xee41878be10b0a 0x18ec2c182bd1436 0x55c03382310c6e)) (q (w 0x1a3c17982ea8673 0x31da175c2310d4e 0x1d7c5f08bd90b0a 0x8c41dc839d061e) (w 0xc3e2c1815700ce 0x2d1c19fca4d0c75 0x13045698ac2876f 0xc3c3af8637069e)))) (q (q (w 0xedc15e8a1b073a 0xac46b28d97063a 0x192c0a68ae31416 0xbac3308dcf0cde) (w 0x31da187c1570462 0x163c11e84c113ca 0x33242e6879917c2 0xac403383110d22)) (w 0x192c0a68ae31416 0x8c417586611b9e 0x3b782ae 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(15,174),(17,8892371089404626256054),(18,309521584070535900715876286496),(20,27808651527886044909617183),(25,14352080331592878678034),(26,15101075613),(28,1338782651207984607975840436797446),(31,12765561280206010277917),(34,2535548817783202240660741470543901),(51,131954281291855),(52,9334831712004035788945),(55,435806883542358030672054009992),(62,193138594659002634868287946758),(65,1135044011469906035),(66,114363102011527),(67,139104932528309),(70,76469281002092102731366432),(72,1342130966025822218),(74,932341339932188702),(79,1040418382992457758),(80,8707786551777073176713),(89,309514329630138465305336471574),(90,708186330525489717430808944659),(97,1121530463070601422),(98,1121530463808798926),(102,76171477315286115515252910),(105,4888647568184636435756341917655122),(107,1139547061408899277),(112,9298140877039728304144),(120,14462490561363849658374),(122,1058470171944501387),(123,136904701190297),(124,113808983597131),(128,5132066197919072448111041937260744),(131,5132066197012156722471185541611720),(141,604188189753744396071984267393),(143,6789217058629136621704),(156,122407096840672632358789126),(157,1121529913650503881),(159,1825580289944514897476308764278790),(160,116009685147786),(162,707150362641645626),(164,8043694749126906568850),(166,105561773957135),(169,9187564045975429062868),(171,136352327802959),(173,981886983952629915),(174,123709286916303),(177,9335137998015349260457),(178,139104395690157),(179,66196436616743308373516302),(181,1121528813870399695),(189,1094495119531548811),(191,1288047087694594070),(192,1288047087694594062),(193,1288047087694561294),(194,576477796478664718),(195,1139543212648210630),(196,1116998272919207993),(198,1085481323139809415),(199,9335174030106943537182),(200,212523165492200682788326650029407069528578917757329434),(201,8523413689381267292294),(214,711654513232846881),(216,864776900026572833),(217,711654509541597217),(219,1008893188151312417),(222,127558852616358),(224,1139544311555596466),(225,1121528812326690992),(226,856730678146176996341057290266),(231,127008761258150),(235,576493741612023834),(243,91819019944070),(244,94018043199622),(245,98416089710726),(246,124804368777350),(249,14905419600110310195234),(250,92918531571846),(251,95117554827398),(252,99515601338502),(256,194620672491619),(260,1324087979945549830),(261,1324114368224616454),(262,1121523314097250473),(263,8892398125847945208020),(265,1058466322915647630),(267,819750800968704134),(268,1035927981128999046),(269,1035927981531652230),(280,16913006721),(282,8560325134194445836313),(285,16712106153),(286,76473745654670720637821128),(291,19949416044135956002979846),(292,1116992773347090489),(294,9187577560622870315190),(295,436884901674221593),(297,16926990841650492131713038),(298,837765199746654346),(299,1053944578930204810),(306,1094503917571096746),(308,13355924648406880313355),(309,98967926169768),(311,7708172398800220013494626989596701),(315,5111642646223914509182821440110740),(317,76171182140358783877128334),(319,71335294263840300300902575),(328,30225064172449968842620944),(337,139104932995265),(338,8892168412026620747834),(339,544988887400448032),(341,1139544312226742453),(344,13688470434443738472462),(345,2028404386284037923462673126735878),(349,132506252378321),(353,11289668611578937106450),(354,9335137999114055860430),(355,282270278373146871828672757766),(356,4722884455657577693222),(357,1121524415823773900),(359,1117024664621293736),(360,133605830877331),(362,837769598330101906),(363,9187428909396083916950),(368,133056410894537),(369,1878064824006098994),(370,114859759342597481028821024),(373,1121530462667800705),(375,8707921672962785788108),(376,134702188298408),(381,1139514620849135674),(389,9187577560622870356153),(390,102266997989527),(391,554663333372875270449646919712),(392,13893107841),(393,1121523315976560841),(396,139104932995297),(397,616568195199713748898828058738),(400,123617129618052973334986786),(404,11437526317883373985814),(410,614054529363309102598229131288),(411,2434136759790973803798492227059736),(412,61481338564989386166393625783147552823),(413,1053962723422486667),(414,6752269527285920612497),(415,1666395641519423511),(417,15503376519),(418,74961665795205130460020768),(420,1094504467595583690),(421,1008905284121591904),(422,57491443542417847953778846112267059206),(425,1116998273120780440),(426,3449203),(438,2974031),(439,316941969902744220258676195350),(441,13208413748962376736809),(442,10551893412126692425745),(450,14020088512500382261301),(458,2515266397298923014271456770277404),(460,15200693613226860347424),(461,1139547610761617589),(464,37222521968962590327572612478661722256),(475,67707926437115810749734944),(477,15503843478),(491,139104597450925),(492,1139547610493149365),(497,14794739153262386675778),(505,139104597057693),(506,13892763783),(508,8670902071378999722038),(509,1139531116543705242),(514,1040445326933483655),(519,108816532174561988472799270),(528,614073271440088705760091176990),(530,123615100291544634567647238),(534,2028466290842674116885172300431366),(537,12175256455500821782538),(538,63475173277808086433841299),(544,16175079636),(550,1053962723422486732),(552,851282596369686674),(555,1639378441399263276),(557,792729752825061391),(560,614091105900292572028834799814),(561,11806479223652350337056),(566,122407096840658888262115334),(568,1504246261309063238),(569,12322785372643846045710),(570,1504246261309063182),(572,1504245711217672206),(575,96718788228419618550841369),(588,1171591),(590,936862535235289233),(593,1121528812326559913),(599,132505379938449),(607,1080987070167130256),(612,1522266157712302098),(613,1522279351851835410),(617,1094503367010066638),(618,1139543210634641553),(619,27808651491856696255627278),(623,133605360902291),(631,819754099772031030),(632,15100780697),(643,1044962120431968431),(651,297135835857880420980431011864),(656,1121528813870399654),(657,1558296054712647754),(658,1292583676697788442),(659,1558296054712582170),(660,1558295504352788506),(661,12215115830),(666,11437499272096421175334),(676,123314123386407213708361757),(678,73446966471072129072193565),(681,2028478672963555933725056765018140),(682,2515266406971510306941989988876316),(683,563013731606028348),(684,12987052816778052313120),(685,436884902009831455),(686,38688983890906357032017937),(687,711654512695713825),(688,12765561280206010277919),(691,128108608643282),(692,932356186829086859),(693,16175079625),(694,129206643695786),(695,12987084341976316444704),(696,12987084341976316379168),(697,12987084341976047943712),(698,133055538430023),(702,123708950970513),(704,132506251952273),(707,194621209395299),(708,27808651491856696322809878),(710,15705358563),(711,16242229475),(712,16242262243),(718,15101141191),(723,1058460275534569614),(735,12214255646),(736,117570471193471488694116358),(744,14698496147),(745,76473745650164370754699433),(747,139104596959389),(750,1053962173465305238),(761,130306356682952),(767,562985691509030944),(768,32947139636544433371283490),(769,1639378441399271468),(777,9187564032779745624237),(778,12322906976431257542726),(779,12765583798204147130397),(780,100059853537310),(781,9298244509318241452204),(790,16712007737),(792,1666456664482406450),(811,5829855740962542395422),(812,1139544862318100653),(813,297140974714950986839901093940),(815,10551974489564368805902),(821,316950433269082905973854011442),(825,9335169527061367193780),(826,1117027414004105366),(827,1135041812513841332),(828,74962367019223544285446278),(838,1121530463808970936),(843,1044962120431968425),(844,517250467903347457704092858406200857395266),(848,544988887132012576),(853,127007485673606),(855,9297807599670978142223),(856,3539072),(860,14020088509750865256508),(863,14351864145614343323654),(864,936862532081139847),(865,14499438098204019736582),(866,9187527987488173162550),(867,14315123789751604543522),(868,2312442300355490579888528234397714),(869,14942159955973048975366),(870,15089733908562725388294),(871,15089887040847405711394),(872,3449143),(873,3481959),(874,3514655),(875,3547451),(876,1139543212648112304),(879,3481873),(880,3186967),(881,6789217058629136621718),(883,1044962122311000233),(884,3547417),(885,96718788480624495413166097),(886,3318043),(887,3514653),(888,3383583),(892,9150593972441799458873),(893,309521584070535900715809177632),(894,13960339591),(895,139104932503705),(896,14794739135668052885538),(897,1085496716772851885),(898,1085496717980852429),(899,120406859243667),(900,3186983),(902,3350823),(903,1751932143837470730),(904,262473513392650549699564290058),(906,1139547611030405333),(907,3186995),(910,3350835),(911,562985691509047338),(913,132506252378272),(915,3547447),(916,75262716653999869247299648),(917,9335174029561348849864),(918,3416379),(919,66196141630987508627423274),(921,2596457950850820285393709006323743),(923,2515266397298923009767857142906908),(924,711649014735487006),(930,3547457),(931,14647165200672710262850),(932,2028448957264014187361744988487686),(933,3285329),(934,3285353),(935,3318099),(936,14942313105852063088706),(937,15052993570294320398402),(938,1035908187906162790),(939,133055538389193),(940,1139547610761756872),(941,12212194965348715659298),(942,132502963200081),(943,8265006135117924860033),(946,3514703),(948,936862535235526815),(949,73148092692946082948235378),(950,127558852821199),(952,131951194357894),(954,235301998436383),(955,1121528812594897041),(956,316950432973831408656149200956),(957,1292583126337929242),(958,4722848418613416312911),(959,5534437603311664840718),(960,15503868111),(961,950328247362216010),(962,702641815480746012),(964,921139219441970303187357958226),(965,127007485812883),(966,1098995421160906905),(967,1116991675178483832),(971,3449191),(972,128108541395150),(974,129207314391179),(975,1053922586415644778),(976,39216647955993635042601702099306913932),(978,3416427),(980,3481963),(982,139104530219221),(985,1049465169229701254),(987,1090000867430719627),(988,563003285842886688),(989,133605831123130),(990,3416435),(993,1058472916629209118),(999,9298280541963685331113),(1001,1139543210836074669),(1002,127007486197902),(1004,61661120465599488792330378),(1007,126457931743432),(1008,27808651527885493341773846),(1009,8265082710607321956496),(1010,15938563409164618137660),(1011,10551785325185745502233),(1012,1121528814205984976),(1013,563016481593065532),(1014,3440768),(1015,98416425255046),(1016,3506304),(1017,1008893188419747873),(1022,123617277192009961460531234),(1023,1008911880251637793),(1028,8265069192107898028065),(1041,684627416971264024),(1054,16241279009),(1059,120410215104712),(1060,8966135548799832473746),(1072,7084234306634415071249),(1076,1794195),(1077,139103993176252),(1092,13651113095330338922551),(1095,819735405792378934),(1097,837749804301860922),(1099,1094501717742616780),(1101,986403780941152395),(1103,981864992377716826),(1105,114852675792886373519163437),(1107,133605831172274),(1109,98968060395688),(1111,96718788228419618752167965),(1113,71032730817082911062605962),(1115,14020088512500852293692),(1117,1135006073687965820),(1118,12953501750),(1119,616564261504849560192244039702),(1123,29922832695026112912244742),(1124,15638012054),(1125,313091682872998208164800610350533086134406),(1126,13288923274),(1127,9150670557278186627245),(1130,16644497528),(1131,16912449594),(1221,75264635376617603538010264),(1223,196819561537571),(1224,113813011112078),(1225,2629919),(1226,316932297315483092517182980121),(1227,576496490458251296),(1228,1117024664016846937),(1229,10551947470165694996502),(1230,8966135553747634798738),(1231,132505379938511),(1232,259998239548003133278107533346),(1233,3449209),(1234,3088705),(1235,11843913147607103111224),(1236,8264979067335235330075),(1237,1094503917638443206),(1238,8634058074443668545626),(1239,316941969755170267668999782422),(1240,8523413684433464967302),(1241,3383424),(1242,316949224343213723158590046230),(1243,15101075609),(1244,4722776328030002585614),(1245,76473708761179823500034248),(1246,576514084792041504),(1247,576514084523606048),(1248,3383611),(1249,139104933011640),(1250,2028448957264014187371642338213922),(1251,9335169527061300281544),(1252,576527279736946744),(1253,129207314825423),(1254,8043645190835213647905),(1255,1139544861915488429),(1256,1139539913509396685),(1257,116562259992721),(1258,954876934080757899),(1259,3547423),(1260,1008923428546789520),(1261,1080969474154668091),(1262,6490910862178492698276088439570464),(1263,13490135175),(1264,10551947470165694996494),(1265,136904701657289),(1267,1581110),(1268,15101173963),(1269,11437526296992653131814),(1270,14027399318),(1271,96718788228419618215272465),(1272,14295441555),(1273,13651113095330943262770),(1274,2629947),(1275,309514328670813196232205615135),(1276,725165861937872960),(1277,1139543212648366288),(1278,1139547611231568050),(1279,1139543212648317130),(1280,1581086),(1281,7018293135022669957784852675117087),(1282,3514721),(1283,3481935),(1284,2454431560583041301546289728946210),(1285,1008911880251514910),(1286,1008911879848861720),(1287,1103511116020621519),(1288,1134987379708313724),(1289,3383643),(1290,2892123),(1291,2842939),(1292,2580767),(1293,1008911882130563130),(1294,11806479192865622065184),(1295,1008926176184377434),(1296,864771402066083904),(1297,1008886590141939808),(1298,127007553347786),(1299,139104932552885),(1300,986404880519848090),(1301,16711614569),(1302,8634112159971199967296),(1303,3383607),(1304,129207784546474),(1305,2629943),(1306,2547999),(1307,3416445),(1308,14315123807345938333762),(1309,12765561280205473407007),(1310,864778000075071521),(1311,136905372393641),(1312,2580791),(1313,1139547611231699122),(1314,1094504467595583658),(1315,3416411),(1318,679959),(1319,1139547611097473208),(1320,7600896314770914394139),(1321,139104933011688),(1322,2744607),(1323,1080966175754780699),(1324,56220437682920203387068467),(1326,1085494517078286505),(1327,7708108006273132604969962017611808),(1328,62871780463815627174445190),(1329,1121530463137849543),(1330,120410617798795),(1331,1134992872366907451),(1332,8929061886975671803965),(1333,127008761307302),(1334,106390195055573522660458525),(1335,1085496717980573866),(1336,8633787858466026315806),(1337,8929278060856559296542),(1338,8634085096041432768608),(1339,1089970077414260850),(1340,8265123215508995563547),(1341,72846340956976084891861126),(1342,1058459725174284427),(1343,132505111175335),(1344,837768498281513018),(1345,576478346570022926),(1346,109411771653769707727052827),(1347,1135030266030686301),(1348,810742502202261534),(1349,1135039063399211180),(1350,8634058125027579117706),(1351,3383667),(1352,37783211921949166198521888),(1353,864790096045736000),(1354,114363102224523),(1355,120410684883144),(1356,3039543),(1357,9298240006262598221958),(1358,2028404384168011861222355525255174),(1359,129207784136843),(1360,9298275992726473170974),(1361,9150639008432972570679),(1362,13651153631026661179442),(1363,8265069192108837552161),(1364,1666466566462398514),(1365,1094503917571063974),(1366,1058466322848465038),(1367,72846488503903778604712080),(1368,96718788480624496352821280),(1369,1139543212648317098),(1370,1094503917638443174),(1371,9335169526511208620205),(1372,16980476021),(1373,16308682899),(1374,139104597450987),(1375,1139539913509036205),(1376,7084261359569871495198),(1377,945855987910377618),(1378,13651108582383788974135),(1379,111830102944390724457275474),(1380,9150566928848098377817),(1381,1085495068646342832),(1382,8265123232005697019962),(1383,1139543212648366256),(1384,16980082805),(1386,16980476085),(1387,11585073225236054728730),(1388,16980541549),(1389,1139543762806513837),(1390,9298276038911934242894),(1391,8486321992267675230262),(1392,1085497268072161425),(1393,159),(1395,1085466478122352670),(1396,16175079631),(1397,1058466323049865370),(1398,139104932765884),(1399,98967590625448),(1400,12886204480),(1401,133605361270938),(1402,1085496717980590253),(1403,116562125750471),(1404,7084252354570109820987),(1405,4237315833064303522959802078134545244209348674),(1406,132505044336841),(1407,12885426206),(1408,1914089222441615402),(1409,120410080518283),(1410,16710967353),(1411,15638208713),(1412,8855301946026721869968),(1413,9150670557827942711496),(1414,130304208887976),(1415,123709286867094),(1416,1135044011537268948),(1417,15100797081),(1418,1094501167584100552),(1419,15100797079),(1420,1121530463741853896),(1421,14698102859),(1422,8892141388778314014750),(1423,1058460275534078091),(1424,16980475965),(1425,1121528812528042168),(1426,7416311777694326096017),(1427,10588994098295986184221),(1428,16309248150),(1429,129207314784410),(1430,133605361361050),(1431,1058466322915647686),(1432,38689205305894379926560790),(1433,1094498968359362743),(1434,9298276025712023183453),(1435,309504657042854804172140847118),(1436,563016481593032760),(1437,8265123235304366096417),(1438,576511335945879578),(1440,563003285842837578),(1441,127007620407462),(1442,16980541613),(1443,16926990841650492131688462),(1444,11806479192865420607517),(1445,1080987619922919581),(1446,7505387856700126030729720984199195),(1447,1098995420422660244),(1448,139104396075189),(1449,1121528813870252208),(1450,3473536),(1451,13289054361),(1452,34458075586179676921987090),(1453,10551803340134145040406),(1454,7785453852792479875210),(1455,1121528814205984944),(1456,11585118263981107462170),(1457,4722848418062922276878),(1458,1139539913509298381),(1459,8080619762471717273746),(1460,1896078671618916402),(1461,139104932921525),(1462,111838108835827811588194388),(1463,1121530463809020113),(1465,139104932765865),(1467,9335169527061702738093),(1468,1135044011537342665),(1469,130307229122760),(1470,4722776342873476685846),(1471,3408000),(1473,30225285546889652440727562),(1475,133605764063437),(1476,576529479565672540),(1477,1139544862318485692),(1478,1720343),(1479,37783211921949165929889821),(1480,120410281820299),(1481,576478346570055702),(1482,16980582581),(1483,11585118260681968443421),(1484,1843281),(1485,13208386729564038815782),(1486,13208990287230585815110),(1487,139104932954293),(1488,8634058098081557733406),(1489,576493741612089370),(1490,576493191252230170),(1491,139104530301141),(1492,15503794326),(1493,576491542320398358),(1494,8707921672962785788105),(1495,1720455),(1496,113812741693515),(1497,1058466322915647623),(1498,132506655146185),(1499,932356186828890247),(1500,12765628834750780792858),(1501,11584848044704326213661),(1502,133605831123122),(1504,129207314800794),(1505,1121530463809020129),(1506,2515308503280075497729613917339700),(1507,130305752514731),(1508,136904701657257),(1509,73148498570856949995421830),(1510,136905574195431),(1511,73148498570860252624437448),(1512,9150666051479267508390),(1513,23879015370781403396653070),(1514,139104933011692),(1515,9298140884736309698590),(1516,1139547611097555113),(1517,9187577560622870315189),(1518,626472622208528154501192302766),(1519,129207314825421),(1520,1035951072483483750),(1521,10067009607),(1522,30225396254380090508771338),(1523,1121528264047263861),(1524,9298240006267967209642),(1525,856725237389638869256136818714),(1526,13355924648408021327914),(1527,8043618171433854951451),(1528,6715326496793754263686),(1529,1466515),(1530,32947139672586426409041964),(1531,124806650757288),(1532,98967590600871),(1533,9298280542513911357651),(1534,3514715),(1535,123705595469969),(1536,1085496717980950733),(1537,8634058125577939419334),(1538,9298244509318241714380),(1539,16309248135),(1540,1228883),(1541,1139544862251368652),(1542,1121529914053157077),(1544,1801502528748806162),(1545,1878064824006230066),(1546,544971292731113504),(1547,132506251927697),(1549,98967724851368),(1550,9298240006267967250602),(1551,139104060186785),(1552,1878060425422848074),(1553,16309248202),(1554,11437499272096421175318),(1555,810742502202212376),(1556,14698102867),(1557,14697521179),(1558,139104395567261),(1560,37480722140563735033741346),(1561,132502963167313),(1562,1053941280395296874),(1563,8634085138376321482785),(1564,1062978719373934731),(1565,927840490828922958),(1566,16711614581),(1567,940873120095320660024565923891),(1568,132505110683753),(1569,139102516830396),(1570,136905372401833),(1571,1622039),(1572,139104395829436),(1573,4722722284834474115089),(1574,16711065657),(1575,76473450479738995181469900),(1576,11585046203638290464813),(1577,4722803382066446860314),(1578,576524531696156754),(1579,1139543211104600252),(1580,1139547061408858324),(1581,4243192539749424783379),(1582,1630361895557636173),(1583,711654509138894875),(1584,680007),(1585,981870484633411611),(1586,8560329705972183711912),(1587,86446239585456102966550542),(1588,901329760961706433388141428779),(1589,75264524642109965081100456),(1590,1139544310682984601),(1591,15503401095),(1592,1121528813466951794),(1593,1666456664415027250),(1594,86445058993852977741291542),(1595,1053965470992965738),(1596,1035926881885814886),(1597,16309248154),(1598,10551803352778528759833),(1599,1121530463808463001),(1600,96718788228420168440864793),(1601,94911671576630870917136428),(1602,94018513068170),(1603,9187311814154826997899),(1604,133055538430150),(1605,1103505066894467201),(1607,1094507216374653129),(1608,132506990485703),(1609,837769598330101899),(1610,132506990485680),(1611,9187406391946964574286),(1612,122408351372412926619615298),(1613,1121528814004502732),(1614,123315045737123898500644930),(1615,1058470171944280203),(1616,1324114368828596230),(1617,139103993151661),(1618,1324114368224616471),(1619,96718788498638895130804256),(1620,11289920815357093109783),(1621,14698127507),(1622,114363102445583),(1623,1914089222441812010),(1624,129207314800787),(1625,139103992914077),(1626,2914887322415409610766),(1627,9335137998015416770772),(1628,1522279352187379730),(1629,16616688732437931716369072554770653190),(1630,1085497267669303441),(1631,1080950782457741345),(1632,1843233),(1633,130306826453197),(1634,1085496716705767594),(1635,1085496717511073962),(1636,136905372786872),(1637,15101198369),(1638,9187573055923462873297),(1639,8670956118424497135763),(1640,117570471175457090184601610),(1641,792729752825872427),(1642,792729751214448679),(1643,139104933011625),(1644,8486484144393913065499),(1645,921139219441970303187357696050),(1646,10884029392041627942946),(1647,136905372278937),(1648,16980025523),(1649,139104396075125),(1650,139104933011644),(1651,11843327642267988451354),(1652,1121528813869989997),(1653,9187523506979095355521),(1654,9335174032310597722319),(1655,549957784193497929607120731413282958934050),(1656,139104530112700),(1657,1139543212648169648),(1658,1085495068646301872),(1660,1085494517279613073),(1661,15100747921),(1662,15100797085),(1663,76170370280882236046180384),(1664,9150404801458388541468),(1665,96718788228417418722279441),(1666,8264843959342521901081),(1667,960671696029278924051612762146),(1668,14955417426364607916704153666395979791),(1669,1121528813870096557),(1670,127008761045127),(1671,4722722284834474082321),(1672,1080983767805583387),(1673,20605244982255134494965230216925036550),(1674,1139547611298930897),(1675,20771215915288153484462613428554760226),(1676,6863008500583537827867),(1677,7563885732483294199953),(1678,1085494517749383337),(1679,62871780292669494613074056),(1680,4722884429816101527578),(1681,7600743148397011410975),(1682,136905506594969),(1683,16616688715104353277841031299877453839),(1684,9150512902143969075257),(1685,74960116241692341310070841),(1686,810742502202245148),(1687,1504246261308645390),(1688,9298280511173198815356),(1689,131953476337832),(1690,72538648572195291275821096),(1691,5050916749743348250800121921994896),(1692,120410080493651),(1693,1008911880251736097),(1694,8043645193034236928064),(1695,128105185681579),(1696,127007821758614),(1697,86441110953739604382162961),(1698,708177872841491411418101317646),(1699,29319366026487971778347025),(1700,9150566911255912357917),(1701,6862891436128740794384),(1702,864774697848676383),(1703,139104530112690),(1704,76471642491624498616574016),(1705,981883686357368922),(1706,9150422813660022513722),(1707,9335174031206992150696),(1708,9298140900131283918875),(1709,1085481873164558512),(1710,86446239585456102966550550),(1711,8670987639219748421766),(1712,981871590654828571),(1713,616566985868164850988013240472),(1714,183),(1715,8043492070646436339745),(1716,8486367051903113371681),(1717,58034269170230913495998497),(1718,62871558931738411075223692),(1719,34458075586179676921987095),(1720,1085484072322023622),(1721,2454419169696856929128845819527184),(1722,1121529914053157045),(1723,7084401006901038776476),(1724,58035080944080237218766879),(1725,1085496716705276043),(1727,936862535571259531),(1728,864778000343957537),(1729,16309198998),(1730,1094498418536603798),(1731,9335174029561080586447),(1732,1035948325114331336),(1734,8523332624589384106118),(1735,1013430326843285711),(1736,15503999111),(1737,14094573769),(1738,111833718681880553656836146),(1739,1008911881862127670),(1740,576514084792107040),(1741,193),(1742,264946977058585738679398121486),(1743,9187577560622601748679),(1744,1117005970171502670),(1746,614076294640189578897028169750),(1747,1094498968359354550),(1748,720662262310920328),(1749,14630469686),(1750,960678044181140015910979174434),(1751,1080966172868272179),(1752,94906506713487256108621874),(1753,187),(1754,13825957966),(1755,792729753094307879),(1756,9150593953745940783137),(1757,8264961087019841667105),(1758,139104396075196),(1759,1121528814205796521),(1760,71948015114477512044828670906033496086),(1762,9298023770806375309376),(1763,16241279040),(1764,16107560990),(1765,75264192569172749152624769),(1766,16174686381),(1767,1089994268011929714),(1769,1450155),(1771,16174686353),(1772,96768433111182),(1774,10551893412126692392977),(1775,1040451924406165709),(1776,93469629595697),(1777,16174686377),(1778,127007485714570),(1780,5903665253400882323595),(1781,1558295503815524375),(1782,9335137963375833579550),(1783,123314123386405014953541657),(1784,9039769388963176186008),(1785,2596457941782695898039535400116238),(1787,2596309379305947784580073947013134),(1788,106390194929469433955590176),(1789,123158188269646),(1790,10551803340134145040398),(1791,1012654900665982928595003195398),(1792,8929309596504143314960),(1793,16617236416925606785221221818539524102),(1794,1139547611097522389),(1795,1121528813870252205),(1796,9187564045425672847533),(1798,2351232),(1799,864776899019939868),(1800,131954281291854),(1801,1966110),(1802,15100780689),(1803,1013415479542808592),(1804,12885426230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfac26080d30671 0xc3c354860f058a 0x19846e783b70d12 0xac4175864b0cda) (w 0x19c1888d651b2e 0x282c118814d02ae 0x68448840d395c6 0xac65058a0d147a)) (q (w 0x337c3af8c8b0bad 0x34c69d8c2d0562 0x8c40ab8ae300ce 0x55c03382310632) (w 0x2f245ec859081a7 0x11e2175c5cf14a6 0x3a4215818314aa 0xfb450f8d9718ee))) (q (q (w 0xd3c6448441141a 0x2f6411d86910cda 0x63c51f80d3029a 0x173c5298ae303f6) (w 0xc3e118815700ce 0x2b8c0338cdf0561 0x6542bd830f02ae 0x30b43af430f861e)) (q (w 0x30b437f875e8633 0x8c46608d3b0562 0xc3c0ab8ae300ce 0x1bcc2c28c208563) (w 0x10ac4f08dcf0bf2 0x31dc50d8ce50d5a 0x322c5a88a27074e 0x33ac18c43398ebe)))) (q (q (q (w 0xc3c0ab80670462 0x19c61682308633 0xc642e18be10672 0x5340ab80670462) (w 0x2b8c50582b1061e 0x344a18cc0d3143e 0x177c2f28c5d131e 0x1e943cb83f118b6)) (q (w 0x32d46ce8bd30b0a 0x4d46e786f30dea 0x286c215811b18ce 0x2d445138c770b1a) (w 0x8c434a81ff1916 0x2b8c50582b1029a 0x16e418c80d3143e 0x55c03385c317c2))) (q (q (w 0x2f5408387de8237 0x170c08d875f0c22 0x19c18882310b9a 0x41e069830f02ae) (w 0x287c0928e0f14f1 0x294c2ba8bd28237 0x46c1188157020e 0xac40a680d30632)) (q (w 0x31da08dcae31416 0x46c211842b1946 0x55c118868b0cda 0x46e08380d3143e) (w 0x286c18e82bd04a5 0x289c3498a0d1b2e 0x1d7c6458dcb07b2 0x41c5298dcf0236))))) (q (q (q (q (w 0xc3c0a681570462 0x41e5718a0b0562 0x46e351866d0881 0x41c11882538c22) (w 0x30d218cc06702ae 0x46c302861f16d6 0x19b45e143398aee 0x8c40338157020e)) (q (w 0xede03381070882 0xefe09a877b13c1 0x3120a9ce0502a5 0x31845e940c58982) (w 0xce42158135077e 0xac418c8ae3031e 0x5340338107061e 0x11d223bc23102ae))) (q (q (w 0x12b62bb84a18916 0x10ac0c086f7140e 0x15dc25887de8967 0x41c18883b702a6) (w 0x12f6118815700ce 0xe6e696839b1099 0x12f435684b10201 0x4941cd82fb0aee)) (q (w 0xedc0a984770966 0x8c418c818f0672 0x34c0a68ae30622 0x31c431782b1061e) (w 0x4060338157020e 0x19bc35382f3149d 0x8c4033810702ae 0x5341298d52829b)))) (q (q (q (w 0x34c18781070202 0x19e118806702ae 0x36846fd811b0461 0x2dbc0338e110622) (w 0x36842bb84410cda 0x19c7088dfb0622 0xa5c46240678462 0xbac61d861116be)) (q (w 0xfaa069cbcd0cde 0x1fa45fb860f0626 0x19bc069899f1c0e 0x34e5e68e0505d6) (w 0x6ec080c9b30731 0xd2c60d82a10022 0x340048a9315d2 0xc74251866f001e))) (q (q (w 0x1a44345828b0c22 0x41e033862b0c4a 0xf340c0835d0bc1 0x69439d89d70f4a) (w 0x1ac45bf8a810022 0x1c404480951366 0x3400782890772 0x161418e8c1b0012)) (q (w 0x290c3368a770d1e 0x2a4c63c83eb03ce 0x3400488ab186a 0x18845868bf7001e) (w 0x17e4308860f0c0a 0x41c2e785cd00ce 0x5362bd834a8237 0xf443b481a5031d)))))) (q (q (q (q (q (w 0x168431c82ff07da 0x1cec3cb83550b46 0xef436289b30fda 0x16e4033868f0c96) (w 0x290c53b85851526 0x243cf8c1b1156 0x3c5778bf71566 0x5320a9c5cf001a)) (q (w 0xc7408081950376 0x306c150801102a6 0x340048a9318f2 0x41c2e78067001e) (w 0x373408d86290516 0x34c5ca811b0c52 0x41e4d9873a801f 0x22bc42b411b879a))) (q (q (w 0x536033891111f6 0x54e6ae8c7511f1 0x3e0078ced1a29 0x55e2f7845f05dd) (w 0x1aa2118cdb511ed 0x94e3088ab304da 0xac600783bd1189 0xc3e31c83550fd9)) (q (w 0x2eac1f680e30a05 0x1a3c2dc831d0b42 0x13043f687970d16 0xaf431c863d0c96) (w 0x237c3f683551276 0x19c00780d30562 0x8c600789410462 0x34432c839d05a9)))) (q (q (q (w 0x190c32286ff192e 0xac44e186611316 0x161411840d1801e 0x176c2c680d11282) (w 0x346069800f1276 0x3c0688abd1279 0xa2c40489968463 0x36fc5678cb7095e)) (q (w 0xde41368c3b0b9e 0x8c4337866d0d52 0x1814033890d1566 0x8c600780d1127a) (w 0x18141188bd50b1d 0x34c00780d1127a 0x34e0d0899481a3 0x1532118cd291219))) (q (q (w 0x66c42942b18a8a 0xb8e1718b7e8623 0x18a2189c1250fcd 0x2c045aa43198952) (w 0xd7629d856e8673 0x1a421ccc0d502dd 0x2d521cdc68b1be2 0xb7436443b78f52)) (q (w 0x128e31a852888ef 0x103a258c2291341 0x1d943f844bd85fe 0xce621583388a07) (w 0x243a2a6c42b0a51 0x1d222bac06713ba 0x28ec05c84e50096 0x5c5fe8c53007e))))) (q (q (q (q (w 0x2e4c3f886d50302 0x26f46cc84110246 0x5c1218a9c807f 0x2e4c0c083670092) (w 0x2dfc39687f10daa 0x1ad42a789bc8b67 0x98c1738a9c8bab 0x2d40868227002a)) (q (w 0x560c1810f07a2 0x36b2086c64d1711 0xf3c1e6828d051e 0x89e0cd88ae821f) (w 0x2dfa00ac0150799 0x359c48742e780ce 0xede1db85e48c43 0x18d6483832711e5))) (q (q (w 0x15d647c86210ae9 0x19064a781351205 0x180232ccd4d1221 0xaf45d2465d88ba) (w 0xc4e59383128d13 0x1a4e6128a33194d 0xf741f085df1255 0x266c09a8dea8d5b)) (q (w 0x9c42f582568dbb 0x10043d98289152a 0x1214243862b0c52 0x2ec41b74271810a) (w 0x7ca2f5c1350b12 0x1b2c1b2874986f6 0x3ac07680790566 0x1b5c4eb8b930302)))) (q (q (q (w 0x1d7e1e280670d62 0xef4150808904e1 0x25fc00f82718952 0xdf465d81808ec3) (w 0x275c076831f0646 0x1ac45418101132e 0x26123b1c3c500ce 0x1d9e18e83271992)) (q (w 0xfd429884db0ed5 0x6044a881210a02 0x2a0c4eb80e313c2 0x2b8c441883d0d62) (w 0x1b1a3b4c3c500ce 0x5f4668836506f6 0x2eac2e08d068ed7 0x1b5c159876b1726))) (q (q (w 0xace1e280670d62 0xacc146837d132d 0x19c4d9873b1a06 0x1dae0398075078a) (w 0x1da23d3c76707a1 0x22c44b4892f0ed6 0x23b45718883107a 0x205c482801f077a)) (q (w 0x9442fb47618ec2 0x28c418d4769888e 0x1a3c2c785cf15ea 0x26145bc8cc90d22) (w 0xef4476831d064e 0x14042668d408637 0xc6c0838ca68ed7 0xf14033883d130e))))))) (q (q (q (q (q (q (w 0x269c55e4107850e 0x2d7c1e689850637 0x36f42c783790ece 0x18145678ab30b72) (w 0x20f41418287020e 0xef447683c500ce 0x2b3c1ba8e00820f 0x1a0c29785b90242)) (q (w 0x20f455e864b09e6 0x1cec3788ae31106 0x2542141c73f1346 0x38144c282830dba) (w 0x2b8c441883d0ece 0xef447683c500ce 0x17d42118ab30b1e 0x1cec50986f10c0a))) (q (q (w 0x117c3f48c588507 0x18142fa828307d6 0x141a141cab30b1e 0x181464886d90b8a) (w 0x2b3c14587a68a0f 0x1d9e1e28067107a 0xa244c2828b1561 0xa0c3b385ab0b86)) (q (w 0x20f4559858f0a0e 0xef447683c500ce 0x163c11e81568507 0x33cc36c860516be) (w 0xc9c18d83cc847b 0x36f41bc823d130a 0xa0c13e8acf0b72 0x25041e28067107a)))) (q (q (q (w 0x41e08383bd11da 0x1a7411ec2670cb9 0x2614347864b0d36 0xc74112831f064e) (w 0x1cec3ee8a1d194e 0xf14033883d1162 0x331c54b42838702 0xff4011431b8a02)) (q (w 0x26cc141402393da 0xef44768107130e 0x176c4bf83c500ce 0x13342264107803e) (w 0x24bc3af813512a2 0x220c41e88b112d2 0xfa4476894115c6 0x48458d89508507))) (q (q (w 0x99c1b383390bc6 0x1ac436b826304b6 0x140219ccb7f0f4a 0x38c4c383791886) (w 0x8941838ca7079a 0x20f419c8283043e 0x26cc39d89791282 0xf1403386b10e4e)) (q (w 0x1ec159428391da 0x1d8c1be832300f2 0x26cc39d83cf07a2 0x16ca283c3c500ce) (w 0x141c3af81f104c6 0x1ac44eb817f01d6 0x141a0f8c3c500ce 0x220c4a088ed0506))))) (q (q (q (q (w 0x25a4458883d15c6 0x13544c34283925e 0xdd41128817194e 0x275c4d9873b0ebe) (w 0xa2c1e280670d62 0x20f457188830a0e 0x16ae49789691162 0x14c43afc45f1ab5)) (q (w 0x16ac090813512a2 0xa2c1e280670672 0x20f457188830a0e 0x16ae49789691162) (w 0x220c41e842b0db9 0xd641e646dd95c6 0x19c10f82250606 0x2c8c4c24763878a))) (q (q (w 0x2a123b3c31d064e 0x16f450481f1084e 0x1f4404686830a12 0x192c1bd8b7f0f4a) (w 0x1cec1e683790d4e 0x7c61e280671366 0x12d41a780df0741 0x2c8c337862b14ee)) (q (w 0x1a9c0f889850b9a 0x261c1bc8a69185a 0x25c43b38ca7079a 0x257c2268bb509b6) (w 0x1cec2c884410672 0x254464a85f91366 0x16ac14183eb0dba 0x23b4283828b12fe)))) (q (q (q (w 0x2b8c44188d3077a 0x24bc4b488b1107a 0x1ac44eb87f117fa 0x41c4bc83c500ce) (w 0x371c48287611282 0x267c5078abc81bf 0x3d622180f4820f 0x1c1a0f8c7130121)) (q (w 0x3a45be4283818e 0xe860e48b248673 0xc3a213cb4b0971 0x68432c430f8b0a) (w 0x28f44198879096b 0x196653a89588b57 0x253236ec3bd11a1 0x27cc42e470793e6))) (q (q (w 0x1d9e27984e08ec3 0x2f5c43c47a78d1e 0x65405387fe8f57 0x1f5422385908f67) (w 0x304c17347bf94d6 0x1f06441887d14e6 0x24244328dfd110d 0x1fa670689e08fb7)) (q (w 0x2362404cccd1c0d 0x117c24348179aca 0x4840b7483d8912 0x158431986b89107) (w 0x1cb45238a3706ca 0x14ec4f081350de6 0x222e69188748c67 0x245c48a830f1235)))))) (q (q (q (q (q (w 0xa84315430f80ce 0x22c6266852e9157 0x20122e7c5cf0c55 0x157c42788710332) (w 0x231633086428abf 0x19a068c2a301a1 0x42c25a42a39b36 0x234635a8a6c896b)) (q (w 0xd72476c6b7194d 0x299419d435d8d6a 0x1ad6532889a8677 0x37ca375c6bb0dd5) (w 0x784388489b8d6e 0x24160cd8df68e23 0x1a4a258c5950961 0xf7c70146938d6e))) (q (q (w 0x109e1f384269237 0x344a497c0671b49 0x1af4399494183c2 0x23635d808c8d7b) (w 0xf3e1e28067079d 0x1aee0c186f10e76 0x109a086c6b30219 0x2b04436442787d2)) (q (w 0x26442f984848e67 0x254631f84fc8be7 0x1d42451c3871145 0x221a2a0c5430a82) (w 0x51442646af8d5e 0x257e28c854f0a62 0x367a186c30d0c8d 0x341441946478cc6)))) (q (q (q (w 0x34fc3124969835a 0x28c430381570c52 0x20c407488e092e3 0x221c6ac81c492f3) (w 0x56c0298176838b 0x9dc0b8405382be 0x20a4199890682b7 0x24d409a88f684ef)) (q (w 0x4d42a6497f90ea 0x20cc19c88fa930b 0x262e43c894711c6 0x6024c6cc9304a9) (w 0x19224c8cc6717de 0x57a169c4dd05a6 0x2c04c499580ae 0x1eac4de4007800e))) (q (q (w 0x69c24889bc8133 0x23cc4cd890e9343 0x1fc44cb86d510e2 0x6540b98d3a934f) (w 0x27966dc891c93bb 0x23624f6c7331109 0xc9c4c046358c6a 0xfa4f9c8eb1232)) (q (w 0x25c4627403f8a7a 0x12bc20b84ba9417 0x12ee313862b0c1e 0x2836672827917a9) (w 0x254c507c32711d9 0x177c1b684749437 0x26604c887886db 0x2434402855d11e5))))) (q (q (q (q (w 0x15764388067121e 0x299c42683931211 0x175e33485d6943f 0x289e028899502e9) (w 0x1a9a029c05302e1 0x105c1f5866706d6 0x17da0b8c57709fa 0x2a52519c5ef161a)) (q (w 0xaf44c34a3d894a 0x261e1b383690702 0x203251fcabf003d 0x6c442b8911035e) (w 0x5ee224817a835f 0x173a0d8c3b30ffd 0x19945ed45cf8536 0x31c0f686488ccb))) (q (q (w 0x1124280852f0fde 0x290e61184d9175e 0x15bc2b9848f1939 0x292e12d87109493) (w 0x29561b28363009a 0x2bf20c8c4110321 0x296e1fb899f1afe 0x299614a82991511)) (q (w 0x7a2a9c45d0aa5 0x16b416b4a67812a 0x3f41a085050a02 0x23a4558897a85af) (w 0x40448c45ad922e 0xbd408b4a6980ce 0x1fc00f42f5823a 0x49462f884c94db)))) (q (q (q (w 0x29d663188f914e7 0x2432292c52502fd 0x243a53bc85306fe 0x11a253cc831064a) (w 0x6944004a8580b6 0x34644704a9d91b6 0x2b0614d81629563 0x66e440819b10bd)) (q (w 0x289637e8d8d1449 0x177a445c88b1219 0x168a22cc45308b2 0x2d4a115c22b0442) (w 0x70a569cb5f08ca 0x355a572c3eb133e 0x33944e18cd705e6 0x25c660089709387))) (q (q (w 0x2c06480858511fd 0x23ca56fcadf11d1 0x275c4cd8b0d8772 0x158c25a80670d62) (w 0x2c6e41588db01d2 0x309400c8047027d 0x197c0bf80b5060e 0x1f5c4eb86e90e4e)) (q (w 0x247c32688d10d0a 0x19c2b9848b13f6 0x12d428988951216 0x2c3205ac0e90ac6) (w 0x4fe0748727184a 0x1a1c2dc80b51231 0x2c6c09f87910fae 0x236c48e851300ce)))))))) (q (q (q (q (q (q (q (w 0x2d600f882b0312 0x4fe07980fb1441 0x7a25acdb311e5 0x1d9423c4287850e) (w 0x1f5e0c483068cbf 0x23460ca857b1a75 0x15c51080c71651 0x612586c49918f6)) (q (w 0x21c46d988f3026a 0x19c03880e301fe 0x12645108b0d121e 0x126451084dd0a02) (w 0x19c07181849637 0x15720c2c8f3026a 0x351a592c579032a 0x105c59289110ffe))) (q (q (w 0x61428283ed0812 0x20146d988f3026a 0x22c03f890d10e2 0x243c24c8071011e) (w 0x22e00f8b1b161a 0x22020c2ca0d1385 0x270e48c8815034a 0x218254eca9d10d9)) (q (w 0x1fd2430c80509e2 0x21840d081a509e2 0x2c36223856890c3 0x2c6e0908bc1121d) (w 0x1b02592c1350a51 0x267c23046c1804e 0x2c9e2b4801e88c3 0x17d23b4c769003d)))) (q (q (q (w 0x2baa54ac447152a 0xd8a575c0cb018e 0x7f45844a419482 0x366433f85569613) (w 0x15f469d467f8236 0x16ca59fc1950abe 0x2dc18088e511ba 0x2e4c14782db03c2)) (q (w 0x17fc08d81d71746 0x221235bc6b70702 0x25445da4b7195c6 0x4ec60283eb082e) (w 0x30345e68a5307d6 0x148209dc5c315a6 0xfaa4a8cbf917ee 0x10045124b75907a))) (q (q (w 0x1404186868e96f3 0xfac186c4cf0cc6 0x18a413f82549703 0x331421c86070e06) (w 0x173c00f42558936 0x184e6e686128e07 0x1f7a58ac3e71629 0x13742284b859b26)) (q (w 0x114633088c50c8a 0x40c07f815103d9 0x3fe26c8b290a5e 0x2dd2081c45119c9) (w 0x285429144018802 0x1e04267840088a3 0x198653184fc8c8b 0x13644ce80ff16cd))))) (q (q (q (q (w 0xfac32384fc81ff 0x13f42d48da68c8f 0x23142d482d2918b 0x122c62048c589fa) (w 0x7945f688a8942b 0x1d42e04a6383c2 0x17825bac18302fe 0x32ea5c4c1e103ca)) (q (w 0xee406f4bb188fe 0x22ce07a88b281bf 0x14a25dfc39d02c9 0x2ff40978b930172) (w 0xd6c1824bc38fe2 0x1ac439380e91726 0x37e06f88d297a7 0x234e5cb8a191bf9))) (q (q (w 0x286624480611519 0x46a5eccdff1bdd 0x27125edc7fd064e 0x98c208850905d2) (w 0x268c1e689c90d06 0x27164d9873b0fda 0x32643a885091b31 0xa3424a849303e6)) (q (w 0x26cc39d84630dd6 0x100c0498488892b 0xde46de40938886 0x226e03b889a97c3) (w 0x2eaa11bc2370d2d 0x19c5c9811b06b6 0xef44604697878a 0x67c6ee43b18762)))) (q (q (q (w 0x2fbe68583ac9183 0x2d32602c12b109d 0x13042988c0f8846 0x131431e4c138a5e) (w 0x1ec435f87470572 0xae63018c310f5e 0xe2441583af1051 0xee441244c58726)) (q (w 0x1d1e1de81888c07 0x23b23d8c4a502ad 0x306641581891982 0x20743fa8d43103d) (w 0x6540ec81c7105e 0x30642bd8ae9006a 0x1acc358874513ae 0x180c414883f1082))) (q (q (w 0x11042678b848c07 0x37c60ccae90aee 0x296e1f38a5a9837 0x11d2301cd650c05) (w 0x207c03b83750a3e 0x6542a2881d037e 0x108c2f788388a3f 0x291c28f85230efa)) (q (w 0x2d545bf89d7140e 0x13044188b6f0d62 0x1334279858f0fea 0x122c25b8b850546) (w 0x15dc2bd84411832 0x147e41786031082 0x377441581c7103d 0x6543a289d71692)))))) (q (q (q (q (q (w 0x147e574851e8c07 0x2e3a5a4c4a516f1 0x19341d9882b0e8e 0x20fc06f8545032a) (w 0x226a412c8251082 0x7c1dc88290e8e 0xd40df882b103e 0x20bc0ca8825103a)) (q (w 0x12dc3fa851f1692 0x18523a3c8410aee 0x1d1c2bd45038a06 0x180c26287e48c2b) (w 0x36cc41444c58a8a 0x6fc415881f1136 0x20bc262881d006a 0x12dc3fa851f1692))) (q (q (w 0x15ec0ca88410aee 0x192c28082a301c6 0x33245e68bfb063a 0x208a262c51f0c2a) (w 0x14045d786b50506 0x13144188545899a 0x13162bb84ab0576 0x20e426985031061)) (q (w 0x2b0a301c6b3105e 0x1eec5998b1705a6 0x13f41f686030b16 0x3034267883f0a02) (w 0x15dc24582bb098a 0x1316420851f1692 0x5c4064831505a9 0x353c2678ce10a02)))) (q (q (q (w 0x5c62bb84410956 0xe7c35442d5898a 0x4d42fc881d1052 0x10ac259836d024a) (w 0x20c462788390b0a 0x163c06f857b032a 0x20dc24583e905aa 0x12dc3fa881f00ee)) (q (w 0x1104574882f0aee 0x13340b34315898a 0x65440f8077062a 0x2ba4417848b0af6) (w 0x11042bb84b70fea 0x2ba41f38d8882cf 0xf9c3ef43158882 0xae21b6c44115d2))) (q (q (w 0x12437585df04c2 0x1ea41f783f10a86 0x1df45b1874506aa 0x1ac43f68b550a06) (w 0xae62158585076e 0xfbc2a087cb0f11 0x140c3be82b906aa 0x16141b684c10fda)) (q (w 0xc544188c4f1072 0x71c40e80671056 0x12dc3fa816719fa 0x2ba42bb882f0916) (w 0x163c22083e909c6 0x20d44168821106e 0x13142bd81950d2a 0x209a0b3c2d501be))))) (q (q (q (q (w 0x38c08282030fae 0xfb439385050b6e 0x176c28185910d62 0x62c33a410580ce) (w 0x41441c8b51157a 0x32cc5608c26820b 0x2d8c00f883916a2 0x41440f81db00ee)) (q (w 0x13142bd84411c0a 0x59c5a4882f05aa 0x1512033c09b00ce 0x4162bb84410956) (w 0x12cc41c8605183d 0xebc40f8a7300ee 0x15ec0ca8035038e 0x1fd44188b49105e))) (q (q (w 0x59c0828577096e 0x122c4188067098a 0x4142bb84b70fea 0x1c441b340679076) (w 0x1dc6978ddc820b 0x348428e82e282cf 0x62e32682bd0fd6 0x28e20e3caab01bd)) (q (w 0x37a15cc5370a72 0x30ac17142d5914e 0x237a18ac2bd0d12 0x250a1b3c80100ee) (w 0x103a1b6c81900ee 0x3a4033439f8f36 0xfc632480de87df 0xd92259c4d301bd)))) (q (q (q (w 0x37a1c1c383056e 0x48c43144c593fa 0x13c41f744d396e2 0x147e55d80de8a3b) (w 0x24644ed819b132d 0x30fa2a0c2a31206 0x26cc5d18b3d0fba 0x35d44a845438546)) (q (w 0xc4448645459c0e 0xa646bc8a648623 0x99c3004603852a 0x1fe40d087f48c2b) (w 0x6d40d2881e8c93 0x4d45b041b58c92 0xaf418f8a548c93 0x291406f46b3844a))) (q (q (w 0x19962c586648e8f 0x37a32bc6571109 0xb3406f44d989b2 0x19a633480de859b) (w 0x37a321c64301bd 0x18bc2c8458b8b16 0x18fe31f80de8b23 0xf2a1e8c2a307a1)) (q (w 0x18bc27043cb8546 0x15ce151857289c3 0x37a2b7c2a30add 0xa8c34246678cce) (w 0x1a1e15186868d0b 0x1a0a340c2a30d01 0x133c06f46838546 0x137626e80de899f))))))) (q (q (q (q (q (q (w 0x1a6a34fc2a30d3d 0xa8c2b8469b8546 0x1a76151869c8ae3 0xf32331c66301bd) (w 0xa8c54143cd8546 0x1e2631787b68efb 0x163a3dbcaf301bd 0x18bc588458f8c5e)) (q (w 0x1de615187788f97 0x37a3ebc2a31b31 0xa8c5d547e5965a 0x1fe65ea80de8feb) (w 0x37a411c2a3135d 0x2e1c06f4825974e 0x229e3178c589137 0x37a4d7c62f1911))) (q (q (w 0x1eb406f49fd981a 0x291664780de8f5b 0x26ca4d5c9ab01bd 0x31b406f49b38546) (w 0x1ac615186b094cb 0x2dfa3f6c2a30fd9 0xa8c3f84a738546 0x2a0e1518b548fe3)) (q (w 0x37a555c2a31749 0x2ef406f40cd819a 0x2b0e1518b929577 0x37a137c2a304dd) (w 0x18bc17043498692 0x2bce1518afa85c3 0x271a3abc62f0ead 0x18bc06b49c78c5e)))) (q (q (q (w 0x11fe151847e81af 0x37a26fc4df01bd 0x93406f499d933a 0x26fe15189be849b) (w 0xb224f7c2a313dd 0xc2c06f42c98546 0x2bee1518c548617 0x26f2588cc0701bd)) (q (w 0xa8c1b749bd8546 0x2c5e3178b7686df 0x37a3ddc7bb01bd 0x18bc33941c18382) (w 0x19ae151866a8ce7 0x2e8a424c84901bd 0xa8c6404b2d8546 0x2d2663d80de9667))) (q (q (w 0x265a594cb2901bd 0x339406f49978546 0x99613280de96ab 0x10825b0c2a31895) (w 0xa8c59844218546 0x1a6615186989663 0x75a5b1c2a318a5 0xa8c68141d78546)) (q (w 0x2dde1518d0e96df 0x19d25bcc2a31a41 0x18bc56d46758c5e 0x272615189c895b7) (w 0x2f72168c2d101bd 0xa8c5be4b7f8c5e 0x19e633c80de96fb 0x2f2a5c2cd8501bd))))) (q (q (q (q (w 0xa8c0694b878c5e 0x2e3e6d380de81a7 0x37025c9cc2301bd 0x225c06f4ba38546) (w 0x2cf61518b3c912f 0xac606f82a30561 0x2fea56ec62f15b9 0xa8c6fc4ba58c5e)) (q (w 0x4061518100974f 0x37a5d5c62f179d 0x18bc33b4a5394a6 0x89e15182268cef) (w 0x1a22482c2a31209 0xa8c2d946898546 0xce615183388b67 0x52457c2a3115d))) (q (q (w 0x2ad406f40158546 0x17ae15185ea956b 0x26e2087c2a3021d 0xa8c4da49b98546) (w 0xede15183b6936b 0x1e9a01fc2a3007d 0x18bc18747a78c5e 0x202640480de861f)) (q (w 0xb8a3e0c62f0f81 0x18bc3df42e38546 0x1d9e31787668f7f 0x37a451c2a31145) (w 0x290c06f4a0d941a 0x175e2eb80de9487 0x261a08dc2a30235 0xa8c3f4462f8c5e)))) (q (q (q (w 0x261e15189a68fd3 0x2624d3c2a31491 0x5ec06f40998546 0x262e151898a82f7) (w 0x16b2169c2d301bd 0x40c06f45ad8546 0x3fe07f80de8207 0x2682524ccf101bd)) (q (w 0x191c06f49a18546 0x19fe151867e8c8f 0x37a322c64501bd 0xc3406f4185830a) (w 0x2ef66c180de861b 0x37a5d8c2a31761 0x2c5406f413b8276 0x231646280de962b))) (q (q (w 0x2f4a045c08b01bd 0xa8c5e14bcb8546 0x2f3e1518bda9787 0x12524e2c2a31389) (w 0xa8c28144958546 0x5c60b880de8a07 0x62a52fc2a314bd 0x2e0406f418b8546)) (q (w 0xa8e15183149703 0x37a155c2ab01bd 0x349406f43158a8a 0x37e33280de8a8b) (w 0xdf41b0825b079d 0xc8c18f83010d8e 0x240a1b0c6d70e8a 0x35244b0466593b6)))))) (q (q (q (q (q (w 0x2f562c28bec97a7 0x325edc3250235 0x309214cc299052a 0x32ba5eec73b145e) (w 0x1a6a5fdca830b0a 0x13044c24c078702 0x240416488fe981b 0x236c15e830e9833)) (q (w 0x308615e87f4983f 0x16d2611c5f90d35 0x236a108c4070422 0x154c34d48bd917a) (w 0x11322a9c64d116e 0x2e4c26c845f1486 0x22f66dd88bc984f 0x212c0d581970c31))) (q (q (w 0x14ac67d88bc832f 0x6ac0cb88268357 0x6e470a88e2832f 0x6ac41383b511b6) (w 0x15ec4714197832e 0x209c0cb886d0346 0x2a720cbc1950356 0x65e295819713ce)) (q (w 0x70a0d5c2730759 0x1c43be41c38542 0x23c41c0811a875b 0x23aa1dac8d9032e) (w 0x275c358461995d2 0x15dc2458166917b 0x237c3f886d50eca 0x2004436819715d2)))) (q (q (q (w 0x14ae4758e150a56 0x279e39e8a370d35 0x26f254ec3b918c9 0x2adc00f4c2b8a76) (w 0x12bc3f18b92985f 0x32543e982bb133e 0x184441286a904e6 0x30c623580d08fc7)) (q (w 0x2e6c08d82ff0c71 0x23fc47989011602 0x30d63f683550f2e 0x18ec61fc1211a71) (w 0x30d2620c2bd16f2 0x1ddc22f8c41035e 0xd543258c2d0fa6 0x1d642dc8adb0fda))) (q (q (w 0x163c55984410b9a 0x1aa41bc8d0b04da 0x19b43f18bbf0c22 0x1aa41398627168a) (w 0x117e61781af8c22 0x14bc5b3878b0899 0x2d1445384f30782 0x18441d4839d01ae)) (q (w 0x1f8c0d78b1708be 0x159c2f8478b803e 0xfac279862704da 0x184455e8c9501ae) (w 0x2c5c139878b08be 0x19ca0d7c7e3035e 0x1ffa0ffc1ff073a 0x2b8c468439d95c6))))) (q (q (q (q (w 0x117e0b283a90746 0x7ec5af829718d5 0x5961d181648ce7 0x1f243d184bd19b5) (w 0xc7c19187010d9e 0xe8c590811a8747 0x1a5447e8891097b 0x1e5c22f861104b2)) (q (w 0x1e2e6d987ed06aa 0x19ec3c58db31601 0x59425a858f04a6 0x1e2e08d88f2896b) (w 0x2c5c0ff863506f2 0x36cc47f47d38c22 0x117c17e87d3096a 0xdfc5bc44b582ca))) (q (q (w 0x1f4e66c885b122a 0x252455989ad0745 0xc9c09581e10482 0xdfc4578ad706c6) (w 0x163c22f82590d2a 0x1ac436b8745057a 0x1f4c3f683550f2e 0x6bc6168165096a)) (q (w 0x1a943258c1e8fc7 0x2de412083791566 0x1f8c487812b0d12 0x6bc0b2861105fa) (w 0x2172095c4b50b1e 0x94c3b047e38b0a 0x94e30886a50c96 0x2acc19387e30745)))) (q (q (q (w 0x94c1bc826d0236 0x4ac422884f10b2 0x1fb43cb83550fa6 0x1a542c784b5057a) (w 0x594616845f04b2 0xa2c5af412b835e 0x94e08d89971a02 0x2c5c32586310ce5)) (q (w 0x532136c6110d4a 0x3014487414d8df2 0x2d143258683064e 0x2b5c31385b909a6) (w 0x9b41bc8d0b04e6 0x30b430882fd057a 0x268c35886d70256 0x5940d787ed06aa))) (q (q (w 0x342c6de859084db 0x1a0a25ac6110ce6 0xf3439f89a31572 0x16e4483863511e6) (w 0x26941e644d38c4e 0x9b426946318d06 0x7fc58b837904e6 0x12d4308845f02ca)) (q (w 0x18c2095c2fd0256 0x2f4c12941ff864e 0xbf44de8d3d03fe 0x594616845f035e) (w 0x18a424586270b72 0x2442129c611185e 0x16e4129896103fe 0x59422f86110c4e))))))))) (q (q (q (q (q (q (q (q (w 0x5966e6812b141a 0x5960b2864b07ad 0x1aa413982bb0c51 0x4ac0b28611104a) (w 0xc0a095c6111642 0x21b20b2c305194a 0x94e46c88e10fd2 0x9b6511819d0f09)) (q (w 0x69e51181a70021 0x2ca21ebcdd70ffd 0x117e4ce82d50192 0x2c4444780c71651) (w 0x13645c9852f00be 0x134e30287f8896b 0x1fb2308c2a115a5 0x291c539463186aa))) (q (q (w 0x2f3417b89508ce7 0x1a9614d82971992 0x273453c869312a9 0xbac1cd473f921e) (w 0x1d8659a896085d7 0xf2a3e9c3270799 0x247a1e5c6b10e8a 0x29ca3f1ca1f15f2)) (q (w 0x16f434147f9946e 0x26966b58a22933b 0x15c24d6c7ff0102 0x27546b8445188a2) (w 0x274c24149cd94b6 0x5bc2af44838102 0x4d43bd49d5832a 0x1efc5a186448ef7)))) (q (q (q (w 0x1dee3bd899a8c8b 0x1efe02b805113a9 0x275602a805f02dd 0x28364a3877b11f5) (w 0x37a252dc1cd13a9 0x6a448c4a798392 0x1f8c50f88f29573 0x122c21184508fc7)) (q (w 0x9c01786c10912 0x11464e9849c805f 0x127626784fb0196 0x69c1dc8b7d1125) (w 0x38c04a808f113e 0x3ec24e801f0196 0x2df46d98892943f 0x111c39c889f034e))) (q (q (w 0x38c07d8a1f0912 0x287e24e84fb0196 0x1a8a56dc53b005d 0x18fe31f8af98bce) (w 0x624144828b14d1 0x70417682aa94d3 0x2f1c13e823f15de 0xd4c31f8abf14d2)) (q (w 0x1bf44cf8a530766 0x2dd451c41c1899e 0x248c44e894911f2 0x1b546ac853b0a96) (w 0x2b0c4df84eb01c2 0x264070c9bd0fe2 0x6dc071898b0382 0x12240168021093a))))) (q (q (q (q (w 0xfac20e840b0916 0x133c27d8027107a 0x42400f83b90dfa 0x2660658d65143e) (w 0x7065068a7506dd 0x207c43783250d25 0x704438886d110e 0xecc0ee87d9150e)) (q (w 0x130407183b902be 0x108c0848005036e 0x7060658767157a 0x21e443b8bd7005d) (w 0x12fc0e0801e805f 0x9c37e84890916 0xfa40658d650212 0x13ec04c89af09ea))) (q (q (w 0x72e0e5816e8383 0x2844449853b0bd5 0x36cc00f8b0d1446 0xaae586801e847f) (w 0x1ce211fc23f113e 0x72a11fc23f0556 0x111c244805700a2 0x1440d3873880a3)) (q (w 0x252028c7ff0fe6 0x121c53080710efa 0x14411f8abd097e 0x1d9c07181c101f6) (w 0x2644d784f50196 0x2af43b8405189f6 0x108c1bc877880af 0x17c42fb83770bf2)))) (q (q (q (w 0x14943f081211126 0x227c02b8a110a76 0x1ce40f687ef1446 0x130407180fb190a) (w 0x15e04c80cb0ece 0x38c3bd8adb11ad 0x72e6d98a0c8383 0x23e20e0c0e30382)) (q (w 0x7c1dc83b30e7e 0xbc0e088e1128e 0x108c04c84c101c6 0x15c08480270912) (w 0xbe27d80cb1aca 0x70638a8af914d5 0x8fe4a38ac9137d 0x246205ac0b510e1))) (q (q (w 0x4cc1d7832b002a 0x22b441d86411302 0x22044758967125a 0x275c3748a130a52) (w 0x15cc3c887870e8a 0x3094436401581c6 0xecc6aa818916fa 0x1c9c00f80e30772)) (q (w 0x122421180150d62 0x21e200ac027047e 0xbc0e080150396 0x122c25484890846) (w 0x15c0848085004e 0x1d9c6b284c101c6 0x13ec04c89af0196 0x1ba00ac14100a2)))))) (q (q (q (q (q (w 0x273c35383d3074a 0x4242d58021004e 0xfcc6b54021832a 0x3ec39c8a2304da) (w 0x1c426b40218042 0xebc21184871126 0x7b454d85f70952 0x227c6b58a110a76)) (q (w 0x3ec64287391446 0x14400a802101c6 0x359404c876709f6 0x68c41440218196) (w 0x4d45bc402f90de 0x20c202bc5ab1402 0x14a037c8770346 0x6541ab805706f2))) (q (q (w 0xba02bc06f035a 0x16ac27a8057075e 0x35940cb80cb0042 0x26427d89af002a) (w 0x2b5c50b8528805f 0x14c47d8379026a 0x21e44a389691b66 0x9c2448423005e)) (q (w 0x6540cb80210212 0x359406584c1002a 0x13ec04c89af09ea 0x5627d805114fa) (w 0xaac0f481ed0bed 0x545568443004e 0x296200ac4fb0196 0x16146b5863d075e)))) (q (q (q (w 0x223c51187550306 0x1c4013879f0e72 0x8606584c101c6 0x1fb436a83550912) (w 0x35940a08a6b0fe2 0x13ec00a84d90b22 0xe2017c4fb164e 0x2d3402382df0176)) (q (w 0x1df45618afb0c7a 0x65c4748adf0026 0xd5444688dd111e 0xe653987a50fda) (w 0x91c028c3b911e9 0x25dc2f285df04c2 0xd5431e82bf057a 0x15e53987a50fda))) (q (q (w 0x245c480831d0d2d 0x25ec1d983b90d22 0x3092037c8390a26 0x20dc1dc8b01046a) (w 0x19642b9806f0b0a 0x1df4561804700ae 0x38c00980fb036e 0x1ac439389b30f0e)) (q (w 0xa2202bc59114d6 0x7d40fb83b3055e 0x107401c805703d2 0x8400f84870916) (w 0x1fc43f686d506aa 0x13ec06584c101c6 0x133421b83eb0846 0xbc222814114d6))))) (q (q (q (q (w 0x13646b280150b22 0x121c0d383ac8043 0x38c010899f0d82 0x111426684fb0196) (w 0x13ec0658451005e 0x6344404021899a 0xfac0108739004e 0x13340178437088a)) (q (w 0x2b6444340218196 0x29cc3d28b410bbe 0x108c5338488805f 0x13043b38a71005e) (w 0x1ce2017c87710fe 0x133c4e6899f0dfa 0x32c43e8881005e 0x21e4010801509f6))) (q (q (w 0x37945a18400805f 0xe627d8a250282 0xae416d835f0065 0x148c18383090176) (w 0xedc5fe87270a52 0x1db42c187f10d62 0x80c211840b083a 0x130432287d50802)) (q (w 0x21dc43c887310f6 0x133c01c8a67099e 0x21b401080cb01c6 0x289400a887f1aca) (w 0x221a019c02f09f6 0x1ffc43889ed0d26 0xee4500886f0d46 0x22040b584a90c3e)))) (q (q (q (w 0x29ac2d7802d0326 0x289401987670b22 0x32c071886d005e 0x8400a84fb1aca) (w 0x243c1938692805f 0x26d2019c77b12a6 0xcc48386350c9a 0x25543bd89088067)) (q (w 0x23843bd88d88073 0x1ffc01c803300af 0xee421183b30d46 0x5ac2dc861f0ad2) (w 0x12a42c885af0326 0x243c19386968067 0x1ac201cc77b12a6 0xe431a88f31746))) (q (q (w 0xecc0d8803980ae 0x15a450c8c7f0846 0x86c10c83b9011e 0x233410184a90066) (w 0xce4d783e91806 0x86a02bca751585 0xb41dc806f8326 0x15c1d98d3a810b)) (q (w 0x17c53c806f010a 0xcc25f80810912 0x233401681091806 0xbc6b284c101c6) (w 0x542c880cb0ece 0x13ec4d784f507d2 0x275469d402d8042 0x188c58c4033832a))))))) (q (q (q (q (q (q (w 0x108c01980390d16 0x286414483b31806 0x38c00f808f0ad2 0x1d9c3ab802f0982) (w 0x26bc27a83e90196 0xb4535802109f6 0x15e6b280150b22 0x16143f682bd16d1)) (q (w 0x223c3cf87551126 0x130402b844f176e 0x13ec4d783e90196 0x16440168a6b0042) (w 0xb66d98d65002a 0x15e0718cad0ef9 0xe4205818501c1 0x108c1d983eb141a))) (q (q (w 0x7c2b48a19107a 0x274c260877d00e2 0x36cc02b84cf0916 0xbc00a802101c6) (w 0x15e6b284fb005a 0x274c02fcd9b0ffd 0x1be02b802d099e 0x10ec02a8d6d07d5)) (q (w 0x1bc02f80810906 0x42427d802d099e 0x15c0ca80cb000a 0x3ec0db402d9aca) (w 0x1c45464055834e 0x32c07180550efa 0xbc00a802109f6 0x224546402f805a)))) (q (q (q (w 0x84016802f003e 0x1e1200ac4fb002a 0x6940cc8a21006a 0x22404a80110efa) (w 0x32c0718071004e 0x363c2434011802a 0x13ec0088a8d0043 0x224a008c01f002a)) (q (w 0x7541df80970772 0x227c211857f032a 0x13ec2608b2f0902 0x1ce46b2810900e2) (w 0x32c00a8011004e 0xb423e85f6805b 0x32c01381e903da 0x6545d140278022))) (q (q (w 0x1ac400f8a211a56 0x223c4db8b190af6 0x7d40fb81f90d56 0x38c084873903d2) (w 0x127c2528d650196 0x54243815d09e6 0x261a016c4fb004e 0x307466086a706f2)) (q (w 0xee41d982890516 0x2904612402f8b1e 0x5d41bc878b057a 0x6540ed81890c32) (w 0x92c036857b0766 0x129c58c802f0482 0x13cc27a849f094a 0xbe1dc815d099e))))) (q (q (q (q (w 0x8dc1a8868f059d 0x17b41d982891612 0x57c01785b514d6 0x20f42448aad0772) (w 0x57427984a5094e 0xb407d801f090e 0x38c0a08011004e 0x5427d8d650196)) (q (w 0x157c52d84888023 0xee401c40278f7e 0x15ec089868f1102 0x13d427989b7004e) (w 0x184253815d094a 0x15a401084870846 0x14084801f011e 0x359427d80150022))) (q (q (w 0x2b8c06584c101c6 0x5653680a68023 0xeea010c70512e1 0x1ab2013c7810022) (w 0x1d943d284710eba 0xf741ed87f114e6 0x1dc32f402d8bb6 0xf6c1e088730fe2)) (q (w 0xb4150880707ba 0xb60138921003e 0x1bdc5038b9908e5 0x305c40380771182) (w 0xf6c278882d07de 0xc7c082402f87ba 0x2dbc113837f051a 0x1cb439d890b13de)))) (q (q (q (w 0x37f437986f10766 0x6641dc88f50246 0x6000892700ee 0x34c49181211161) (w 0x242c41683930626 0x7640ea820f1266 0x15fc65e862b19e6 0x440384b70542)) (q (w 0x24ac1ef802f10a2 0x9040144001805a 0x248c1c08a310a76 0x1eec22f890b07d6) (w 0xf7c2c58a450766 0x242a014c3b911ea 0x1acc50e402f8766 0x242c01ac38111da))) (q (q (w 0x1f143a286d70766 0xf8401482bd0c7a 0x23d417e83df124e 0x24ac00089250772) (w 0x1a945af4029805a 0x2f843e940398c0a 0xde467181fe80ab 0x18143138dbd0b72)) (q (w 0x9f4562874680af 0x15439d8a8f00ae 0xecc48580391262 0x23d401489330c0a) (w 0x24ac1ef83e10772 0x6a40174029805a 0xf7c1f08ac4805b 0x24940168028805f)))))) (q (q (q (q (q (w 0x9c49040018002 0xf7459240018002 0x4461402987be 0x21cc1e088c28003) (w 0x13644e540018002 0x122c4558806805b 0x248423c847100ee 0x2ff40148923005a)) (q (w 0xf6c5418a070fe2 0x23d41e0887307ba 0x2a0a014c5b90772 0xa42d080398da6) (w 0x449483e107b6 0xa4318802e8053 0x1a3a014c8c300a2 0x28ac2d0402f8cc6))) (q (q (w 0xc9c49887ed0f2e 0x449483e107b6 0x28542ef4051863a 0x281c3d485a108e2) (w 0xf6c3f68a830f2e 0x449483e107ba 0xf4202fc0291256 0x1ac43a280510376)) (q (w 0x12a440386270516 0x16e431284a5124a 0xf6c3f687970b42 0x2a0c3d485df0bf2) (w 0x24a4014892b07c2 0x17c49083dd0002 0x14414f890a80a3 0x177c2dc85f90c4e)))) (q (q (q (w 0x2a0c3cb87a90b42 0xf841ee83db0fda 0x449480291256 0x2372000c92d1186) (w 0x64618001077a 0xa621e8b5d0a5d 0x1460e38215003d 0x1eec5188b0707d5)) (q (w 0x26ac0e383b9050a 0x3594028858b1362 0x28c42ce83ea80a3 0x1a3a02fc0510b16) (w 0x18602f86630616 0x332037c4cf00bd 0x29bc17885c70dce 0x162c321805f1576))) (q (q (w 0x2122040c06100de 0x2f442ec8317153a 0x20430e81fb0a02 0x2aec1f38a310e8e) (w 0x1bc030858b00be 0x1be23d857680c3 0x18400580818896 0x162c0288a3104ca)) (q (w 0x11ec5a583aa80c3 0x15dc2bd83d506d6 0x183433386a719c2 0x17c55d80611566) (w 0x1442c5874704ca 0x15dc0ae815680bf 0x1bc17740618b16 0x162c1a4806107d2))))) (q (q (q (q (w 0xdc43dd406180a2 0x17e02f858b1576 0x17e02f8b7b00c1 0x14602f83fd00a1) (w 0x17e03c81330301 0x18f2030c4af0c51 0xf42037c5a117c6 0x16d2042c1811326)) (q (w 0xd0c0a08b5d0b8a 0x15c2044cbaf080e 0x17440ac4095891a 0x277c1f540978a62) (w 0x32e22187b68133 0x20ac402819f10e1 0x14dc5e240cd836a 0x206a070c0010a72))) (q (q (w 0x162c6c841059c2a 0x5765de8d408213 0x5745188251003d 0x7ec4c6415f8b16) (w 0x2ad41668285042e 0xb4c16888c507e2 0x4240af81e909ba 0x4262c5815d1462)) (q (w 0x16ec2d0840d0d01 0x57e4ec87ca82bb 0x123c02f8cd10571 0x1fc44df87d70daa) (w 0x1034281416b8002 0x63600085650572 0x5fa0c9cb511415 0x6f20cfc305146a)))) (q (q (q (w 0x8e408c41a59192 0x69e06a81cd1b52 0x8420d6c29d1231 0x359447541b18b96) (w 0x2464332811a836f 0x8946938dfc8377 0x150436a82b704b6 0x2b0c59681d70376)) (q (w 0x22044b388ad0fe2 0x66c332885f1206 0x20520dec0011232 0x6644ae81c199f6) (w 0x217c4408cbf033a 0x6ec1808b2c8333 0x23ac33289031586 0x4846cd801f077a))) (q (q (w 0x51c0cc888102aa 0x295c0de414f829e 0x53c26d852e82ab 0x6ee0798500829f) (w 0x22ba0e3c58512ed 0x3cc28f41cb97ba 0x19045e580d283b3 0x23ac1928db31206)) (q (w 0x74c41d89191aca 0x53c2bd8195039a 0x15fa0e9cae31102 0x36a40d38041083e) (w 0x190415e819e8083 0x276c56b41a79206 0x34441dc89030766 0x53c571888103a6)))))))) (q (q (q (q (q (q (q (w 0x34440bf86f30e5a 0x2b8c440814f03a6 0x2b8c0e98199003e 0x7d667d83ee8333) (w 0x26dc00f83b90379 0xfbc0a78d110162 0x74c57188810332 0x6f60ec81b70333)) (q (w 0x7de47583ef1585 0x7e62158c6917d9 0x6f465f8d6503ed 0x74c0a788811a22) (w 0x104c07041bd95c6 0x1a1c2b7835d05be 0x1bc44d187870d0a 0x5fc411819f0dea))) (q (q (w 0x38426e8b8c81c3 0x253c0de895d1302 0x2b8c4408967029e 0x20ea070c6dd11d6) (w 0x38419581d38376 0x1b744c084dd11d6 0x68c0ec883a81c3 0x6f44ae8ae31102)) (q (w 0x6ec4cc40e181c2 0x38626e81bd01c2 0x2d6452384530a4d 0x5fc292836f0de6) (w 0x68c28585110a76 0x3cc262883b1306 0x2c428080e30192 0x2b8c440894f12ce)))) (q (q (q (w 0x53c26e81bd12ba 0x34c48c40b181c2 0x260c5aa8379074a 0x1bc442f878706ba) (w 0x68c074817f1662 0x137407080b103a6 0x53c4a786dd11d6 0x6f44ae8ae31102)) (q (w 0xe00080028163 0x1b32064c0010d95 0x42aa40d38002 0x68e00083e281c3) (w 0x28e20dec0010ea1 0x43a941d38002 0x7ee00086be83ef 0x2bca107c0010d85))) (q (q (w 0x432d42118002 0x85e000846c842b 0x282210dc0010849 0x45fa42358002) (w 0x8e60008c98846f 0x11211fc0011939 0x466840458002 0x92e00085c0848f)) (q (w 0x1a62136c0010a91 0x4163427d8002 0xa7e0008d08853b 0x250209cc0010271) (w 0x42d942ab8002 0xace00082b2855f 0x145a163c0010a0d 0x401f42cd8002))))) (q (q (q (q (w 0x1f6000807c807f 0x269a0c8c0010321 0x45d842cf8002 0xb4e0008b7485a3) (w 0x125216fc0011389 0x468b42ed8002 0xae600082b885df 0x154a178c00117b1)) (q (w 0x32a418340018002 0x9c61dc82708617 0xfa189c17914e9 0x2c513403f833a) (w 0x1ffc430855e833b 0xd2609181d6862f 0x17cc56a88cb0d51 0x52c1dc852d099a))) (q (q (w 0x1f546b2805d0766 0xd460478005088a 0x23a40cb88e5055d 0x78c15b82c110da) (w 0x306410e8b2d16f2 0xfb400282030432 0x23cc5bc88da800b 0xa241458997043b)) (q (w 0x15a42c780f5000a 0xee41a887e30242 0x359402e83b3167e 0x54404784450faa) (w 0x14c42228b930296 0x11ac0074005888a 0x2404507897a811f 0x3d64be88e9122e)))) (q (q (q (w 0x357a002c005003d 0x140f680051962 0xabc4be41518ba2 0x74a1a8c8b912da) (w 0xe45cd435383f6 0x181c54a82548073 0xcc436342558936 0x118c4cb81010722)) (q (w 0x9a21abc9b30e76 0x91c6e44269885e 0x259c481837b0d8e 0x1341b2435d915a) (w 0x2ffc41d436586c6 0x270c0d481a112ba 0xdae48c88810336 0x47406a80370ee1))) (q (q (w 0x2b0a1b7c1c90232 0xf3a1b8cb2d0602 0x199452b819b19ce 0xe8a0cdc9031232) (w 0x16141be86d306aa 0x265c54187ed0202 0x259c4bb8c150bfe 0x3a40d34377915a)) (q (w 0x1243884393864a 0x2cb434487e906fa 0xe9618f8323057a 0x1c9c12287630565) (w 0x1ac434487e90e76 0x25bc1bb83ad9366 0xebe4bb88ad12ce 0x9c49f83ad058d)))))) (q (q (q (q (q (w 0x25dc4568967075e 0xeb41be811a875b 0x19040d380ed129e 0x2de448141a79206) (w 0xdbc40a43ad8c82 0x38c123804300e6 0x22f4456818102fe 0xc7419186c702ff)) (q (w 0x20ec32088ad12ce 0x19941be837b0726 0xdbe48183ad078a 0x22b4363864102fd) (w 0x69a0bfc66512ce 0x34cc5aa81a79966 0xde40bf8347069e 0x24641c089830cca))) (q (q (w 0xe4c5aa417f9206 0xe044c1817f1076 0x5fe1bc89031232 0x5421d9c1fb0d8d) (w 0xeee5d983b98886 0x21220d6c2a10359 0x2ae444043bf8b16 0x23cc0d4886e8783)) (q (w 0x221c0d4891e878b 0xf3e1508ace8353 0x14ca1e9cd65032d 0x19c44a843d5828e) (w 0x30e21edcbcd19be 0x36bc475425184a2 0xf7e074819e87bb 0xf8666482f71799)))) (q (q (q (w 0xcae15e832b07bd 0xf7e56b89f50fa5 0x17c2ac82470571 0x22e44b686d5140a) (w 0x143c1a942b98a76 0x15c4229804b0986 0x60451d86170ade 0x14f436a8bfd140a)) (q (w 0xfc6258868287c7 0x156c4cb86ef0321 0x6463ba87d7137a 0x131c0fb843101a5) (w 0x2cf45b18527002e 0x2ff409289b91586 0x11544de41258fe2 0x1fc43b2848d08ea))) (q (q (w 0x10061548d1c87e7 0xd360c0807b0699 0x23ca205c6a5003d 0x3c2206c90f026a) (w 0x266c03d80f1841e 0x432107c05f13c2 0x14240e944138a76 0x1b5402f824702d6)) (q (w 0x87c148441d8fe2 0x30544f5837b06fa 0xa4c3ff441f8fa6 0xdc17a4293852a) (w 0x136c667429581f6 0xa4e149801e884b 0x10de00186e501dd 0x10ee0568467014d))))) (q (q (q (q (w 0x2562222c57f0ffd 0xf1447d44479ad2 0x360470a80cc878b 0x15ec3ff444b8b56) (w 0x113e5718d9b032a 0xdc2d58e151b01 0xde5718d9b089e 0x47411982930011)) (q (w 0x277c1f5843b052a 0x3ec08b80db0932 0x1ffc69d85ab006e 0x2b8c66081951b36) (w 0xde26d83d48013 0x2401b8b031349 0x34ea07dcd9b1a76 0x258a08bcd9b1956))) (q (q (w 0xa6400f41a98352 0xfac01e80a70527 0x16c21f80d901b6 0x45c4d280650066) (w 0x34ec2d58009032a 0x16e07d8d9b0ffe 0x29e40b980d90355 0x330402d40fb80ca)) (q (w 0x35845bc405b95c6 0x6660cc8770822f 0xa565bc83c91841 0xfa4233839909c1) (w 0xea41d3800c8733 0x19243d588b68753 0x1f1454786d70fba 0x130415e864d0c76)))) (q (q (q (w 0xf261c085010212 0x13ec1df83810315 0xf142d583c901e6 0x6a40cb805b1676) (w 0xf6a0c5cd9b15c6 0x11941f584b90c12 0x12bc06d8a788793 0x16408887b287ab)) (q (w 0x12e42b68a7901f6 0x6540ab878907aa 0x1ffc69d80650b56 0x3cc27d89a5077e) (w 0x35940c589e50792 0x105c004840900b6 0x2b8c6608d9b0b56 0xe6406784e080b3))) (q (q (w 0x4245d284b907d2 0x62c4f280590a02 0x102469d85ab032a 0x16c6b284170012) (w 0x1665718cc11b36 0x122c02c8503186d 0x3304553805b1676 0x1661f68ae31b36)) (q (w 0x32cc07b8bf702ad 0x109a0c5c6ff0792 0x16a445383c3079e 0x30dc0c581570b16) (w 0x2a9c24583ed0a06 0x105c00484091676 0x366c2d58d3b0ffe 0x55e02d8ae31982))))))) (q (q (q (q (w 0x55c23286050971 0xfb46b28503186e 0x16c59d8aa70916 0x105c02c8d9b15c6) (w 0x133c27e40599982 0x38c441829482af 0x36c0ab81950a0a 0x2d5c0cb84af0317)) (q (w 0x1ffc69d80650b56 0x38c61043999b36 0x1746f083ca877f 0x14c0b78379132a) (w 0x44414980148793 0x16ac0ca83c901b2 0x80c3ff8d3b00ca 0x38c4f28327060e))) (q (q (w 0x563588727032e 0xa640528c87023d 0x8643a38c36814b 0x17429482890856) (w 0x12e40b784650242 0x29c01d803d0222 0x16ac0ca807f014a 0x1ffc69d8065154e)) (q (w 0x1fc45fe8015003e 0xe642d58b571676 0x14141e28009134a 0x330427e89af0982) (w 0x16c02c8d9b15c6 0x244d280650316 0x65c1e287ff1a76 0x33042d5805916ae)))) (w 0xacd9b15c6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,517249969361716922252418954640481151582236),(1,1805962143481282566),(2,14698537099),(3,927828394523099279),(4,1105953),(6,98967590600843),(7,9335174030109292625998),(8,14161666199),(10,7711666866598210707489),(15,174),(16,1085496717980836020),(17,1085494517279670422),(18,309521584070535900715876286496),(19,1892559),(20,71032472504116885889171594),(22,129207314800754),(23,136903493353586),(25,67707336141291159668482081),(26,53175488817531951890484530488921219104),(27,120410080518291),(28,517972787999858726),(31,30226724568576032986357789),(32,557121380504172481232619307142),(34,309515236545769524621889232925),(40,1058472921126355058),(41,539798683504857145659517730962),(42,792358098593123057195991621664),(43,626470506329796615209455378464),(44,7711666873747720642593),(45,1794081),(47,10551947481160811274251),(48,1085497266796888209),(51,15100739608),(52,9334831712004035788945),(55,916183833466578105988018880562),(62,23575307942155871548686342),(64,8302016730051875758218),(65,1135044011469906035),(66,19647110820264355939172366),(67,139104932528309),(68,72846303955397148637479047),(69,1035933477008982080),(70,9334597485234819104800),(71,1139547611097325760),(72,1342130966025822218),(73,1058466322848276615),(74,12986944727638216384544),(75,8080583733674698309770),(76,116561924006023),(79,1040418382992457758),(80,8707786551777073176713),(88,131951261270042),(89,309514329630138465305336471574),(90,5030619471559233061865463296565312),(97,1121530463070601422),(98,1121530463808766035),(100,1823976541990764550),(101,1058466322848104562),(102,864778000075456545),(104,139104932995150),(105,1841990940500246534),(107,1139547061341495411),(111,1121525515335147634),(112,307039356319764441765379637276),(120,16321753051493542756696070),(122,6490995069910369124448569723273248),(123,136904701190297),(124,113808983597131),(125,41874576550435946602535983275750596747),(127,8080511673881502826610),(128,35737886392352),(129,9335174021861546049650),(130,1135030811692597264),(131,9335137998014544224463),(132,129208119640178),(134,563016481593196636),(135,7870367244415686452791706793541649),(139,65892287042749350055206967),(141,35738154893344),(146,1282438506385870561152142138621458365651607581),(149,139104395567159),(156,14942272559708702466054),(157,1121528813869990002),(159,864775251229229120),(160,116009685147786),(162,707150362641645626),(164,8043694749126906568850),(166,6490985159134950370192605347315744),(167,16107921555),(168,1058466322848497798),(169,86446239720617418101612566),(170,72542633564358457529622546),(171,14295810162),(173,623979815102172692073891971220),(174,113652235457531251960594505),(175,623997043992400840645837717619),(177,9335137998015349260457),(178,93702598165047054264844328),(179,100955857835763100998164497),(181,16617317566374689056132723329823137815),(184,139104395993202),(189,1058466319492538482),(191,22747295617144129538958239507346587258740269121567),(192,1288047087694594062),(193,1288047087694561294),(194,16980582514),(195,1139543212648210630),(196,1116998272919207993),(198,960673812940915499691307376719),(199,9335174030106943537182),(200,16617317568843617110169848269150330906),(201,9335137998015014060238),(203,12214255649),(204,8855450541172038983735),(205,594269254159224484082668199984),(206,539798683504848137909903155339),(207,16926990841650492131721238),(209,1805998431794724936),(210,127007083249814),(211,2821370974911603770029138122646099838565089311),(212,9298167925029865488417),(213,9298023808194401697969),(214,97318524297280),(215,1139543211574140983),(216,136904701190279),(217,711654509541597217),(218,711652313672458273),(219,1966134),(221,14094114963),(222,1824012830304206920),(224,131956496080912),(225,9187564030580252598417),(226,7018337715373481954060030612308060),(227,1080992561147732067),(229,284745856257174233466464870422),(231,127008761258150),(233,1747451636638908488),(235,32989308600346),(236,10268860530),(243,91819019944070),(244,94018043199622),(245,98416089710726),(246,124804368777350),(248,1819512526527094794),(249,14905419600110310195234),(250,1013389634442616855),(251,1837523629186318408),(252,901329760961706433389148102732),(253,1751918947952836614),(255,36574286156377732552253472),(256,194620672491619),(260,1324087979945549830),(261,1324114368224616454),(262,1121523314097250473),(263,47521746744197034613650580761506676754),(264,63140865398124028221031242144504447048),(265,1058466322915647630),(266,36272091640008665385730100),(267,14942272545964605792262),(269,15089702383366206349318),(270,58035302350015978734583834),(275,11806208973589243486237),(277,1612345298024603689),(280,9150512907648506642489),(282,299613227610234533879222730786),(283,4021867635813772754988),(284,14942425704640249831496),(285,16712106153),(286,32947139713105627372126242),(287,15053106169082507141192),(291,14351814606019314769930),(292,1116992773347090489),(293,14351832620417824284678),(294,9187577556224219463794),(295,436884901674221593),(296,1062978719373975691),(297,65893320177534707198853134),(298,1085496716705767610),(299,1053944578930204810),(306,1058472919582457970),(308,13355924648407215857675),(309,98967926169768),(310,15052993577442286829597),(311,940939013525403965817992208413),(312,132505044115601),(315,9150422813657874776121),(317,76171182140358783877128334),(318,7707625169460216035147098670899272),(319,71335294263840300300902575),(321,14698078355),(323,1400975),(328,30225064172449968842620944),(329,98967925956747),(330,34759015656392787813941270),(334,34456525915544701768908806),(335,1825612476385536330874805383479311),(337,8080196385067437056042),(338,8892168412026620747834),(339,544988887400448032),(341,307042076919304344603996602374),(343,145657469609199642671983077534381105168402),(344,563012631691485213),(345,1115125743146102711470055765401584230054576134),(348,583966414772609378673503750622413647503383),(349,132506252378321),(353,11289668611578937106450),(354,9335137999114055860430),(355,2028436574538595664740951072702495),(356,517972787932479526),(357,1121524415823773900),(358,36271464338120168576712728),(359,1010265462141132823407404638240),(360,3568255355512842314900971159197495528282857478),(361,963203790936997240536834424849),(362,124259512238194),(363,1121524415823536281),(367,1349336658593059352075972695793869213638344736),(368,127008224387187),(369,63779392602162),(370,114859759342597481028821024),(371,3408064),(373,626472924403049035413115551896),(374,20771641853318679663110293528640749585),(375,2535548817784198423395765091368994),(376,16617317561419300461217300369379508230),(378,815239503753166984),(381,1139514620849135674),(389,6288304630892586417713187142393894),(390,136903493369970),(391,70730646814484620961644594),(392,7600923335263932129311),(393,981886983817388059),(394,9187564043225106022514),(395,864777999537676319),(396,1085497266461343889),(397,8892389109850382352534),(400,123617129618052973334986786),(404,11437526317883373985814),(405,299616248301339463385859964953),(410,614054529363309102598229131288),(411,2434136759790973803798492227059736),(412,3357573164031870754841),(413,128657559011467),(414,6752269527285920612497),(415,1666395641519423511),(417,15503376519),(418,74961665795205130460020768),(420,270248416054075421),(421,1008905284121591904),(422,3858418221483236265264885407569734608315736090),(424,343043508290350041451459899711208093335570),(425,247613398103517339262421909510),(426,3449203),(427,960679253881880512021227913248),(430,39880612835032416443015399099943018506),(432,589433529093262897542433812401564720250903),(434,1414163272303001611),(435,7600878292668978028559),(437,131954281529377),(438,9150512881256066441231),(439,4868318102952822983529721699237919),(440,18136064266755552825303066),(441,13208413748962376736809),(442,10551893412126692425745),(443,4868357695575204095682181102698528),(449,11585073224685896048666),(450,14020088512500382261301),(457,4868318102952822983528620644098073),(458,2515266397298923014271456770277404),(461,9187523489386238115992),(462,123158188392481),(463,117279012911864392695742502),(464,7416298266895443984529),(465,33801217365467661710456948560858443338369357676578),(466,156547503083042128428006817740758154731546),(468,1139514620849135755),(470,72543592795026644483366943),(471,21925134060230658921525850692854063571656474050566),(472,1499200),(473,247603725516224686323537100806),(474,9297996782740225589302),(475,58830449360938),(476,129207314800774),(477,129207314809039),(479,680106769611423799),(480,1080969474289180705),(482,8265006138415519318049),(486,1441187618913452064),(488,1441187618644951072),(489,442401),(491,8892339555409530699809),(492,1139547610493149365),(493,9187564043225441599641),(494,1080966177365057587),(495,299616248522722925113529073690),(496,136905372786869),(497,321026965525019457111936381779941646952060755439140870),(503,1013393482733314071),(504,62476170260686007257792003055032827938),(505,436892599731879950),(506,13892763783),(508,8670902071378999722038),(509,1139531116543705242),(512,1085494517749325969),(514,1040445326933483655),(517,136905372786865),(518,8043645209524696244251),(519,108816532174561988472799270),(521,4612231017211466883163),(526,1349331213576606419231832020547063060069867543),(527,435612939698057068420125249652737798570000),(528,74960116142554318387806238),(530,1058466322848129171),(534,2028466290842674116885172300431366),(537,12175256455500821782538),(538,63475173277808086433841299),(539,10276976379467807206752262),(544,16175079636),(546,7674710313763163209761),(547,8486511185786645037089),(549,105563720712225),(550,1053962723422486732),(555,1639378441399263276),(556,1630361895557537869),(557,792729752825061391),(559,1017933924792713330),(560,614091105900292572029103235270),(561,11806479223652350337056),(570,1504246261309063182),(571,2312442301262406305528384630046738),(575,11806208973589042167833),(592,1504317179809054734),(593,104576326593708772664172570),(598,1504325975902076942),(599,132505379938449),(601,1053962723623813234),(602,120408737988662),(605,626470506219332373586554446000),(606,2268361310998258012579972415878424698374096960626364792864),(612,1522266157712302098),(613,1522279351851835410),(615,14295916658),(617,1139547611097555058),(618,1139543210634641553),(620,14698569842),(622,14161174642),(623,120407060537458),(624,981901281160478835),(631,819754099772031030),(632,15100780697),(654,1013396231512383511),(655,10067533938),(656,1121528813870399654),(659,1558296054712582170),(660,1558295504352788506),(661,123707273224246),(666,11437499272096421175334),(673,37783175028475312430604314),(674,136901345615986),(678,12765628834200420999194),(683,563013731606028348),(684,12987052816778052313120),(685,436884902009831455),(686,539804123892523433964757057568),(687,864778000343892001),(688,12765561280206010277919),(691,128108608643282),(693,16175079625),(696,1585320401323032608),(698,792347518684199853932508037176),(702,123708950970513),(704,132506251952273),(707,194621209395299),(708,27808651491856696322809878),(709,129208120270962),(710,15705358563),(711,15436898419),(712,15705333875),(723,1058460275534569614),(725,1008911880251703329),(726,792356587177400500631468638240),(735,12214255646),(743,1121528812326477993),(744,14698496147),(745,76473745650164370754699433),(746,563003285104230429),(747,139100368904306),(750,1053962173465305238),(767,562985691509030944),(768,32947139636544433371283490),(769,475423383278404302773246763041),(776,9187564043224904753297),(777,1121528812595183789),(778,32947139636544433706827810),(781,9298244509318241452204),(784,8043645194137707954209),(790,16712007737),(791,777502511240898437642916806682),(792,371),(793,2535585955985303143781221217329166),(794,9150449853955188408377),(800,1080983769818849307),(803,9187518995683692052594),(811,9150296712870456139806),(812,8634112177563386011744),(814,32947139713105627036581922),(816,1121530463137849554),(817,136905641074802),(818,1080969476168712253),(819,139104664330354),(820,139104664068210),(821,37783212025555599678210098),(825,347),(826,1117027409843110003),(827,1135041810433212531),(828,74962293205176722878677106),(831,309521583406471142754828648480),(832,1693419988130267224),(833,1693419988130267192),(836,517946396431958042),(838,1121530463808970936),(841,309519768837001462063827255318),(843,19647221536770239666315286),(845,1711436585663037500),(846,1711436585662906428),(847,1711436585126035516),(848,544988887132012576),(850,1121528813869998255),(855,9297870661063897899023),(856,432),(857,52174531574135881825911143057186021425),(858,120410617774219),(859,3691708065215589379378009461702673),(860,14020088509750865256508),(861,19647258394216945615552526),(862,309521583406471128460841713695),(866,9187527987488173162550),(867,14315123789751604543522),(868,2312442300355490579888528234397714),(871,15089887040847405711394),(872,3449143),(874,3514655),(875,3547451),(876,1139543212648112304),(879,3481873),(880,3186967),(881,6789217058629136621718),(885,11806461178465904492561),(886,3318043),(888,3383583),(892,9150593972441799458873),(893,309521584070535900715809177632),(894,13960339591),(895,139104932503705),(896,14794739135668052885538),(897,136905372598441),(898,1085496717980852429),(899,916146359274931756155043266610),(900,3186983),(902,3350823),(903,1751932143837470730),(906,1139547611030405333),(907,3186995),(910,3350835),(911,562985691509047338),(913,132506252378272),(915,3547447),(916,75262716653999869247299648),(917,9335174029561348849864),(918,3416379),(919,66196141630987508627423274),(921,7084369466306188484638),(923,2515266397298923009767857142906908),(924,711649014735487006),(930,3547457),(932,1000285777286429109445917474850),(933,3285329),(934,3285353),(935,3318099),(939,119860660609139),(940,1139547610761756872),(941,12212194965348715659298),(943,132504910127280),(944,9298276029017134923869),(945,6491138615640113003696900110884896),(946,3514703),(947,1103501769634365555),(948,129207784562827),(949,127008291520662),(952,131951194357894),(954,235301998436383),(955,1121528812594897041),(958,17594266599438),(959,5534437603311664840718),(961,950328247362216010),(966,1098995421160906905),(967,1116991675178483832),(971,3449191),(972,128108541395150),(974,129207314391179),(976,39216647955993635042601702099306913932),(978,3416427),(979,9187460449436949430387),(981,9298167939323516395550),(982,139103389261938),(984,72846488553454371031695569),(985,554655172533157426116802183201),(988,563003285842886688),(990,3416435),(992,579425458704447166655320440862),(993,1058472916629209118),(997,1135044010866016371),(999,9298280541963685331113),(1001,11806461178467179749408),(1005,708177871660773688811612012558),(1007,126457931743432),(1009,1135012671697158205),(1010,120410818691186),(1011,10551785325185745502233),(1012,409860003831472142),(1013,563016481593065532),(1014,420),(1016,428),(1018,30790016974870),(1020,381),(1022,123617277192009961460531234),(1023,1008911880251637793),(1028,9187564043226246914162),(1035,12482723894),(1042,139104060350578),(1059,120410215104712),(1060,8338874179505261527154),(1076,1794195),(1077,139103993176252),(1092,13651113095330338922551),(1093,7600923336368410181665),(1095,819735405792378934),(1097,837749804301860922),(1099,1040451924674576498),(1101,123709756645490),(1105,14020088509751536082989),(1107,1139547061006008435),(1111,11806208973589243494429),(1112,14698586266),(1113,8670987648569691291822),(1115,14020088512500852293692),(1117,1135006073687965820),(1119,616564261504849560192244039702),(1123,29922832695026112912244742),(1124,15638012054),(1127,9150670557278186627245),(1128,105563720744993),(1129,37781108803955435071840270),(1130,16644497528),(1142,11806479192865622130720),(1154,19647221500728248306376718),(1165,2028471242300489109506482273075206),(1175,74960485185570012660121622),(1192,9187564043223227007144),(1199,542278794823679445675146977338),(1212,8043600154838469697559),(1215,8043708259925788049435),(1218,104576031409769848825667615),(1221,554663030920027897868583698464),(1223,196819561537571),(1224,86446239720617418101612558),(1226,8043618172539877081231),(1227,35738154827808),(1230,13872496542763081728041),(1231,132505379938511),(1232,436899746691670033),(1234,67706930159792552986853409),(1236,8264979067335235330075),(1237,1058473471284658290),(1238,554659706595276793534137548833),(1241,413),(1245,76473708761179823500034248),(1246,53332488618016),(1247,53332220182560),(1248,3383611),(1251,9335169523211465982067),(1252,66527433523256),(1256,1139539913509396685),(1257,116562259992721),(1258,914318695823736971),(1259,3547423),(1261,1080969474154668091),(1262,67706930294907139951525921),(1263,13490135175),(1265,136904701657289),(1266,9150593972440189042721),(1267,1445724207648178236),(1268,15101173963),(1269,11437526296992653131814),(1270,9150449851754554531870),(1272,14295441555),(1273,1117024661869609017),(1275,309514328670813196232205615135),(1276,725165861937872960),(1277,1139543212648366288),(1278,1121528813870293106),(1279,1139543212648317130),(1281,7018293135022669957784852675117087),(1282,3514721),(1287,96718677800160054364004384),(1288,1134987379708313724),(1293,6490985157319089344654892337651744),(1294,11806479192865622065184),(1296,864771402066083904),(1300,986404880519848090),(1302,8634112159971199967296),(1303,3383607),(1304,129207784546474),(1305,1058470170803470504),(1307,3416445),(1309,12765561280205473407007),(1310,1085491219147350155),(1311,139103993348269),(1313,15772377202),(1315,3416411),(1316,139102516641906),(1317,32040223802816536584192010),(1318,679959),(1319,1139547611097473208),(1320,7600896314770914394139),(1321,139104932921458),(1322,6368939089060312379133258705018920),(1323,1080966175754780699),(1326,1085494517078286505),(1327,940931153109499728499986358304),(1329,1630431714076123171),(1330,1139527814250438770),(1336,8633787858466026315806),(1337,416),(1339,7600923335263932358715),(1340,5792971277609987088523),(1341,72846340956976084891861126),(1343,132505111175335),(1344,837768498281513018),(1346,8707800064222940987531),(1348,810742502202261534),(1349,1135039063399211180),(1351,3383667),(1352,37783211921949166198521888),(1353,864790096045736000),(1355,120410684883144),(1356,3039543),(1357,9298240006262598221958),(1359,129207784136843),(1360,9298275992726473170974),(1361,9150639008432972570679),(1362,13651153631026661179442),(1363,8265069192108837552161),(1364,1666466566462398514),(1365,32438948806682),(1367,72846488503903778604712080),(1368,8043618185727237677083),(1369,1139543212648317098),(1371,9335169526511208620205),(1374,139104597450987),(1375,1139539913509036205),(1376,9335137998015349252265),(1377,17594266632214),(1379,111830102944390724457275474),(1381,1085495068646342832),(1382,8265123232005697019962),(1383,1139543212648366256),(1384,16980082805),(1385,1121528813870227632),(1386,16980476085),(1387,11585073225236054728730),(1390,9298276019114752237646),(1391,8634112154473641828406),(1392,1085497268072161425),(1393,159),(1394,9187564032779678744752),(1395,1085466478122352670),(1396,16175079631),(1397,1058466322848080019),(1398,139104932765884),(1399,98967590625448),(1400,12886204480),(1402,1085496717980590253),(1403,116562125750471),(1405,63779392733266),(1406,132505044336841),(1407,12885426206),(1408,8634112156672665083962),(1410,16710967353),(1413,9150670557827942711496),(1415,123709286867094),(1416,14697947250),(1417,15100797081),(1418,126458133069938),(1420,1121530463741853896),(1421,8670902065325511540763),(1422,8892141388778314014750),(1423,1058460275534078091),(1425,1121528812528042168),(1428,14698070130),(1429,129207314784410),(1430,32989308665882),(1431,1058466322915647686),(1433,11806208974138932191257),(1434,9298276025712023183453),(1435,309504657042854804172140847118),(1436,563016481593032760),(1437,8265123235304366096417),(1438,50583642456090),(1440,563003285842837578),(1441,127007620407462),(1442,16980541613),(1443,16926990841650492131688462),(1444,14698102898),(1446,7505387856700126030729720984199195),(1447,1098995420422660244),(1448,139104396075189),(1449,1121528813870252208),(1451,13289054361),(1453,10551803340134145040406),(1455,1121528814205984944),(1456,355801964828901393),(1457,436899196801646618),(1458,1139539913509298381),(1459,8080619762471717273746),(1461,139104932921525),(1462,111838108835827811588194388),(1463,11806208971389213605905),(1464,16643981342),(1465,139104932765865),(1467,355801964828868625),(1468,517946946456313882),(1470,409860003831472150),(1471,626472622171607639805522198643),(1472,1121508470824583282),(1473,30225285546889652440727562),(1474,1013424829016227954),(1475,69521278336081311319507059),(1476,199018853261347),(1477,1139544862318485692),(1478,1720343),(1479,1017928976990388338),(1480,120410281820299),(1481,14698496114),(1482,16980582581),(1483,11585118260681968443421),(1486,13208990287230585815110),(1487,139104932954293),(1488,8634058098081557733406),(1489,8782716688776668839248514517295126),(1490,9298280541963484291187),(1491,12986944727088460570656),(1492,15503794326),(1493,69521278363136448215449715),(1494,8707921672962785788105),(1495,1720455),(1498,132506655146185),(1500,12765628834750780792858),(1501,11584848044704326213661),(1502,14295416946),(1504,129207314800794),(1505,409868250168680467),(1508,136904701657257),(1509,18438295717155610491609113),(1510,136905574195431),(1511,8295815049477050233384640035700768),(1514,109412029908202684592807978),(1517,292766964819165209),(1519,129207314825421),(1520,139104396075069),(1522,30225396254380090508771338),(1523,1121528264047263861),(1524,9298240006267967209642),(1525,856725237389638869256136818714),(1527,623997044324473749823011897524),(1528,6715326496793754263686),(1529,1466515),(1531,124806650757288),(1532,98967590600871),(1533,517973337956999210),(1534,3514715),(1536,1085496717980950733),(1539,14020088509751603241019),(1540,1228883),(1541,1139544862251368652),(1542,104579868404599722252656671),(1543,7505387883296789250697935456788507),(1544,1801502528748806162),(1545,7505387888133931411227947395670043),(1546,544971292731113504),(1547,132506251927697),(1549,132506588029042),(1551,579425458704555253046377447483),(1552,517946396499173398),(1553,1711498158918238268),(1554,11437499272096421175318),(1555,120410550681714),(1556,14698102867),(1557,563003285842821152),(1558,139104395567261),(1560,139104932995279),(1561,132502963167313),(1563,8634085138376321482785),(1565,927840490828922958),(1566,16711614581),(1567,120410079911963),(1570,136905372401833),(1571,1622039),(1572,139104395829436),(1574,16711065657),(1575,76473450479738995181469900),(1576,11585046203638290464813),(1579,1139543211104600252),(1582,1630361895557636173),(1585,981870484633411611),(1589,75264524642109965081100456),(1591,15503401095),(1593,1666456664415027250),(1594,86445058993852977741291542),(1598,10551803352778528759833),(1601,94911671576630870917136428),(1613,1121528814004502732),(1615,1058470171944280203),(1616,1324114368828596230),(1617,139103993151661),(1625,139103992914077),(1628,1522279352187379730),(1630,1085497267669303441),(1632,1843233),(1633,130306826453197),(1635,1085496717511073962),(1636,136905372786872),(1637,15101198369),(1641,792729752825872427),(1642,792729751214448679),(1645,921139219441970303187357696050),(1646,10884029392041627942946),(1647,136905372278937),(1652,1121528813869989997),(1655,549957784193497929607120731413282958934050),(1657,1139543212648169648),(1658,1085495068646301872),(1660,1085494517279613073),(1661,15100747921),(1662,15100797085),(1663,76170370280882236046180384),(1664,9150404801458388541468),(1670,127008761045127),(1677,7563885732483294199953),(1679,62871780292669494613074056),(1685,74960116241692341310070841),(1688,9298280511173198815356),(1689,131953476337832),(1690,72538648572195291275821096),(1691,5050916749743348250800121921994896),(1693,1008911880251736097),(1694,8043645193034236928064),(1698,708177872841491411418101317646),(1701,6862891436128740794384),(1704,76471642491624498616574016),(1705,981883686357368922),(1708,9298140900131283918875),(1712,981871590654828571),(1713,616566985868164850988013240472),(1714,183),(1719,34458075586179676921987095),(1721,2454419169696856929128845819527184),(1723,7084401006901038776476),(1725,1085496716705276043),(1731,9335174029561080586447),(1732,1035948325114331336),(1736,15503999111),(1738,111833718681880553656836146),(1741,193),(1749,14630469686),(1752,94906506713487256108621874),(1753,187),(1755,792729753094307879),(1758,139104396075196),(1762,9298023770806375309376),(1766,16174686381),(1769,1450155),(1771,16174686353),(1772,96768433111182),(1774,10551893412126692392977),(1775,1040451924406165709),(1777,16174686377),(1782,9335137963375833579550),(1790,10551803340134145040398),(1794,1139547611097522389),(1795,1121528813870252205),(1796,9187564045425672847533),(1801,1966110),(1802,15100780689),(1803,1013415479542808592),(1804,12885426230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16400a80f30a09 0x366c5718cc10b56 0x1661d8821c802b 0x543ff84af1231) (w 0x1fe6cd8ae31982 0x130428080fd0439 0x21c41e285ab0ac2 0xaa43d940a59b36)) (q (w 0x14ec0d483a90076 0x5bc1bc8995014a 0x2cec2d5819500a6 0x21c402d840d1222) (w 0x34ec00489a500ca 0x19cc6cd8ae30ffe 0x34ec2d580db13e2 0x155a052cae31b36))) (q (q (w 0x6a43c683790c96 0x299426789f100a6 0xfa406d84b9014a 0x54488807f07ce) (w 0x33042d58d3b1676 0x2b8c02d8d9b032a 0x25746cd83c0802b 0x366c3ff84a900ff)) (q (w 0x157a052c01515c6 0x29425380cd09e2 0x565718d9b002a 0x1112052c01109f9) (w 0x332a053cd9b032a 0x9c400f411f802a 0x29c138836a8317 0x7c6cd8ae3002a)))) (q (q (q (w 0x2b8c6cd844a814f 0x9c65d68b0a8433 0x104c34d83811221 0x9c41b542898c9a) (w 0xa242fc858f002a 0x29c4d987dd0352 0xf1402d8b3b13ca 0x9c66cd811f15c6)) (q (w 0x161431c82bd07a5 0x193417387bd186e 0x6a41388d9b13ca 0x47c6cd83c5088e) (w 0x1b3c0fb427195c6 0x47c571807e8513 0x229c1f38b0a80ff 0x161421585df0bf2))) (q (q (w 0x163c06b8c4f186e 0x111c17387a51676 0x47c138807f154e 0x54571805b1b36) (w 0x1a407d407f814e 0xbd41198995001a 0x106c08e80af0152 0x540ca85050812)) (q (w 0x7644d2806500b6 0x234400480a70432 0x366c57187ff00fe 0x44414980ae80d3) (w 0xa4e03280d904e3 0x11a429d860712b9 0x2cf42158c3707d6 0x2cec26084cf0a52))))) (q (q (q (q (w 0x366c0d487f117fa 0xec01e83a90fbe 0x275409089950152 0x1a4149816f02ee) (w 0x1ffc55389a500ca 0x234400a8009032a 0x76402d8ae31b36 0x15e4053821900fe)) (q (w 0x1a42034c015032a 0x308418e87a70f32 0x2e1c07180fd032e 0xe845d5407f8012) (w 0x3cc06a89f10a02 0x16ac3ff8d3b00fe 0x33c68d407f9b36 0x3544f8850107d6))) (q (q (w 0xfb45ce40a781e6 0x33e28085050ece 0x14c17c83a90355 0x33c08a81110d1e) (w 0xec2c287ed0f2e 0x2c7c68f80ab186e 0x29c4d289ad00ca 0x34ec004807f0eae)) (q (w 0xf142d584470ffe 0x1a46cd81950afe 0x1fe02d8ae3002a 0x9d406d80a107d5) (w 0x3ec00681770292 0x2ac01d803d0356 0x26944d680651a3e 0x1ffc69d85ab032a)))) (q (q (q (w 0x6ac4ca80aa8143 0x33e032805314f2 0x3ea08ac1950525 0x3ee05780a9132a) (w 0x45428284090836 0x26940508065019e 0x1fc0c2854503b2 0x1ffc69d805b0012)) (q (w 0x65400a857f0b56 0x1a60348d9b15c6 0x29a03fc06501f5 0x35407981950742) (w 0x28402087fe8143 0x2b8c0048d9b032a 0x2b8c6cd88d101e6 0xd0416b86908083))) (q (q (w 0x2ac301801e8143 0x27740bb899501b2 0x2444206821d06f2 0x16c00a819510e2) (w 0x2402089a500ca 0x366c08f87ff1a76 0x36c27040a795c6 0xde407181770a02)) (q (w 0x3560ca8b79052a 0x138403f81110a01 0x29e40b980db0752 0x65c05380d50242) (w 0x16c0ca80f70142 0x269403283c5002a 0x1ffc69d80090082 0x2b8c0348d9b023e)))))) (q (q (q (q (q (w 0x77c00e843680ff 0x27ac6128135026e 0x29c15e832701aa 0x10c1e2810b032e) (w 0x2402089a500ca 0x1ac439387ff1a76 0x366c08f805b1676 0xea406740a195c6)) (q (w 0x36c08c805305e6 0x3f419e850109c2 0x34ec00a805b032a 0x10408f89a50ffe) (w 0x29e6cd800915c6 0x366c03f80a113c9 0x1fe053811f15c6 0x9ea050cb4f02ad))) (q (q (w 0x2841f584691bae 0x3417c82f30232 0xec01e82730752 0x17405480ab04ca) (w 0x5bc0198053132a 0x1a402d8015032a 0x2402089a500ca 0x2b8c08f87ff1a76)) (q (w 0x9c2019c07f1b36 0x26940328015032a 0x3643ff80090082 0x366c08f8d3b0066) (w 0x8cc08e405395c6 0x2aa02ec03b015e 0x340d58279150a 0xff41f5805d0752)))) (q (q (q (w 0x540ca80530a0a 0x1044d2806500d2 0x36c06c87ff0012 0x366c08f8d3b0066) (w 0x9d43d0405395c6 0xec01e800d07d6 0x27744ca80a90156 0xcc06c80db00a6)) (q (w 0x34ec3ff89a500ca 0x246cd8195023e 0x10400a8ae300b6 0x266cd8ae30896) (w 0x13b410a40159b66 0x150c33f82e5091e 0x14ec61587b90d72 0x29cc51b8b630702))) (q (q (w 0x2cf2019c9b30e76 0x7c201dcac3149a 0x2e9c20e40418192 0x14e4d9878716fa) (w 0x2ca202dc07b0435 0x30cc4e4405d81c6 0xf9c44b4065937e 0x25f203fc64700d3)) (q (w 0x286325864d0d4e 0x2db429a859f0401 0x1e541368539072a 0x7cc367874f037a) (w 0xad419f8304814f 0x1a0c11482ef014e 0x1f444b288a90142 0x1c9c53987bd1366))))) (q (q (q (q (w 0x245c284850f0d62 0x29e13183791b36 0x1a0c2dc862b12ed 0x26f4050848b0516) (w 0x16b408d8379014e 0x1cec17e8d9b122e 0x28633d89b30fa2 0x6e00c801b0591)) (q (w 0x136026804f076d 0x2f6a027c20d003d 0x2d448840a78702 0x2be2c581928153) (w 0x2d4a026c04d0301 0x1c2a05ac919035a 0x251a067c20b0192 0xf1c35940d59352))) (q (q (w 0x1b8a06dcc2501b3 0x2d4454440fb868e 0x446145806481fb 0xd208ac1fb0f35) (w 0x29cc39689b30e76 0x19a41d38b8a806b 0x47615080608233 0x206208fc3810841)) (q (w 0x4de4838885166e 0x221a0a4ccdd02c9 0x34c3ca411f823e 0xfc47041578b0e) (w 0x239444688d91096 0x26f42378526807f 0x216420f886282df 0x2b3429e82bd108a)))) (q (q (q (w 0x1c9c3a2816f1a7a 0xdfc1ef41738d62 0x23e4487895310aa 0xef40a6803f02e6) (w 0x1b543a2818106ea 0x1fc4358801f148e 0xc4c0bc8d3b05ce 0xfe01f88e282e7)) (q (w 0x14f4265898510b9 0x5bc3b78acd0a6e 0x60402f814d0006 0x1e9436a874514c6) (w 0x1ac407680eb148e 0x34ec56182e70fe2 0x5de01f831302f2 0xc4c56180e30211))) (q (q (w 0x1d141bf87d28213 0x23e4487895310aa 0xfc08481770d62 0x35940b981791a76) (w 0x142403d8352807f 0xa2c20e80650efa 0x18d448381010ab2 0x2ac45d388fd1122)) (q (w 0x3542068135025e 0x1fc436a805f140a 0x30b456a8bf68213 0x5ce30281931582) (w 0x241c46c85590839 0x1fc45028ba711fa 0x5ac123818c82ef 0x25ac477897b032f))))))) (q (q (q (q (q (q (w 0x6a63f886d500be 0x6ae4748c0d0a01 0x1ebc2c981f912c9 0x6ac123841d035b) (w 0x5bc0bb81a90ab2 0x60402f8a05174e 0x2b0c07187f10daa 0xaf420f41f194c6)) (q (w 0x23ec4b088e30417 0x298c0f889571222 0x1a54084837502e6 0xb9c3d28a4708d6) (w 0x1c9c3a287f10daa 0xfe01f83bd0d62 0x15640b9c39107e1 0x1f4c32684630202))) (q (q (w 0x35644488635120e 0x35420681351562 0x1ac43a287f1140a 0x23c20f8c9b30fa2) (w 0x5bc3b0853b0572 0x1fc436a81811586 0x238c5078962841b 0x244447d8961042b)) (q (w 0xfc0f8820d841a 0x1d141738a470b36 0x59a01fc3bd0d62 0x238415e841f0922) (w 0x251c47c890f12a6 0xef401f889d1292 0x1d143f887650daa 0x7c00a86b10e4e)))) (q (q (q (w 0x7c60bb88fa807f 0x74c2158bc303f5 0x1b5402f88e511d2 0x91c0d642198fe2) (w 0x14dc2ac821900a6 0x28145d3816f0352 0x1ec561805f14c6 0x6a63f886d50302)) (q (w 0x33e41bc8a4918ad 0x2584471880d0fa6 0xdd40f881a91222 0x1a541de81091586) (w 0x1d143f886d5148e 0xb9c3d28a630d62 0x7c235803f015e 0x8341de8108815f))) (q (q (w 0x1d141738a47077a 0x5400f80af0d62 0x14141fe8c56815f 0x1a5c1bc80e31492) (w 0x1d1447083270fa6 0x254c47c8d650d62 0x2bc0bc8b3b121e 0x1f4c6d5403f807e)) (q (w 0x255435883810e8a 0x23e44878953007e 0xfe0bc80af1676 0x2be02a83bd11b1) (w 0xfbc5bb8e151005 0x33ec40141ad89e2 0xc4c63a837507de 0x1b541de88d9035a))))) (q (q (q (q (w 0x6b601f801f0fe2 0x83647781f506d9 0x18141b382a11979 0x13c442c421980aa) (w 0xaf41f78bbb083e 0x11ac10c8a630356 0x7c07183bd00ee 0x236c0fa855c8433)) (q (w 0x7c1de820d0432 0x1cb452387a50e4e 0x1fa417386b10e76 0x11ac0bc89b316fa) (w 0x2b5a0fac1ad007e 0x247447789890702 0x8664728a4a841b 0x3c2132c51d0a55))) (q (q (w 0x46c0f182c10666 0x9943f18db1022e 0x1fa403d807916fa 0x45e0bc82e70e5a) (w 0x12dc3f189f90afd 0x236c2ae821d07de 0x7c1de820d022e 0x7d45be82e70e5a)) (q (w 0x11ac0bc81ad026a 0xc5a08bc03f0ac6 0x45c0fac1950b02 0x110208bc03f02f2) (w 0x8761bc86a70cce 0x212c67d8249044d 0xc608426586ce 0x2f0c139c4e704e3)))) (q (q (q (w 0x3d421589851772 0x1ec00f83bd02e2 0x17c0d681350fd2 0x1e9436a874514c6) (w 0xb9c3f886b1148e 0x7d401f811700a2 0x25e208bc03f02f2 0x20c20b8c57509e2)) (q (w 0x18840d081ad89e2 0x1a5a0d0c90f02f2 0xef4470832702e2 0x6843588745003e) (w 0x45c47c890f12a6 0x52201fc179007e 0xe041ef4117843e 0x250c02a88de82e3))) (q (q (w 0x1d1401f8027121a 0xaca0d0cd650d62 0x3b41be821f048a 0xf7c60a86890a6a) (w 0x237c1188b7d0fd2 0x23dc4bf8943127a 0x5e448689391132 0x9c0fac6b10e4e)) (q (w 0x68601f8d650342 0x250c46f8a0f1289 0x242213ac90d11ee 0x9e648386351672) (w 0x1ac43a2802704e9 0x68601f81a11aca 0x43c375837d0e91 0x2fda087c1fb0192)))))) (q (q (q (q (q (w 0x315a0fdcc2d0bae 0xde40718a490046 0x237c118811b0d2e 0x23dc48681a11aca) (w 0xb7414e4023807e 0x2b0c3fa807300ea 0x8a03ac11b0efa 0x8c408d4023804e)) (q (w 0x23dc4a283811aca 0x9c011803f121a 0xfc01389348047 0x13c418840238046) (w 0x62c0bc888b154e 0x8c0bc8317007e 0xfe12386c68047 0x14e029850f02d5))) (q (q (w 0x6864018cfb1051 0x23ac13dc05316f9 0x240c49f895d1aca 0x26044a78967115a) (w 0x7041f742938046 0x2df447580770383 0x253c1498d650fd2 0x9c011893f1206)) (q (w 0x152c2b84023802a 0x13cc2974293891a 0x35c36c83eb157a 0xa661008b6c852b) (w 0x1a6c34e84630cb9 0x1bcc3788a370e76 0x6bc5a88a808553 0xa3c17742b59582)))) (q (q (q (w 0x30542ad89a10a1e 0x241c44888fd04f2 0x23dc484863511b2 0xad400f42b991f6) (w 0x8c46c88030572 0x2d4469542b59aca 0x359456082970202 0x35c3028aaf0516)) (q (w 0x97c0314297803e 0xd8c04e82930db6 0x270436f8a05048e 0x1cec3a087430262) (w 0xe0450e81370d76 0x262415e8491120a 0x22d4477881906da 0x3054478406382f2))) (q (q (w 0x18e031809d8bfe 0x18e031809d1285 0x1b5412fc24705a5 0x36418f87310d8e) (w 0x10215cc28f051a 0xae434989f701da 0xa3409b8131025a 0x20641b68989057a)) (q (w 0x5e44b588b511de 0x275c3b28166826f 0x59215cc6b10fe2 0xb5e3858cef1532) (w 0xd0c28084db1421 0x3b416b80c90086 0xa3c5a380e301d6 0x206c15e8327051a))))) (q (q (q (q (w 0x166c47888b912da 0xae624882b885eb 0x140426d879d111d 0x37f4071884b0686) (w 0xa3414782a91bba 0x176c011888d1002 0x193415a83811aca 0x96c11c82d68553)) (q (w 0x1654114841503c2 0x7fc4fb80251522 0x193415482bd064e 0x8c2cd82f50702) (w 0xad414b8063026e 0x1a4a154c5db1aca 0x1abc193817102fa 0x4dc0bc82a906ce))) (q (q (w 0x359415a829700c6 0xd44a240638bb6 0x176c031893911be 0x18e14b82b51aca) (w 0x13ac20a8a370001 0x2a440ff80018e7a 0xaf450788d3004a 0x1be403b83810c9a)) (q (w 0x24dc406896311c6 0xa5c031895712c2 0x35940118519056a 0xa940b18a8080c7) (w 0x241a09bc1af16a2 0xe340b94163982a 0x9e408d87d10a1e 0x193431a88911366)))) (q (q (q (w 0x58c0b9c9071212 0x166c46c88fb026e 0x4de0318d650046 0x6bc00f8ac10f1d) (w 0x159c55f416391de 0xa845608acf09de 0x4840b183df003e 0x1aa427983790a5e)) (q (w 0x2b841f58abd16a2 0xd20b1c0d70c0a 0x23bc4c4896b0bb6 0x1e4c3b78298835f) (w 0x15642a382390346 0x28dc50288b70526 0x1cec39e8743151e 0x1a6a0d1c64d11ca))) (q (q (w 0x89414882670ff2 0x68c2318a1d11da 0x223447883810c9a 0x176c28c859b11ca) (w 0x1e7401485308347 0x21422d862e8053 0x21940d280290242 0x30945dd820301c6)) (q (w 0x1cec51789c113d6 0xa619382bd07a2 0x87c29a87270d61 0x26c1be837b0522) (w 0x2164b688b9064e 0x87c12d80c905ad 0x27ac6128363003a 0x1f4c39d8a2f1382)))))))) (q (q (q (q (q (q (q (w 0x166c098812d010a 0x22e419382bd0bb6 0x1e4020408592da 0x1b5439681810c5e) (w 0x87c29a87250e42 0xdec07580ed0522 0x2141ef819f06fa 0x176c45c896d0052)) (q (w 0xaf400f82a10136 0x34c11f4029864e 0x784076850f0b2a 0x7fc5488131025a) (w 0x5c44fb8693004a 0xc9c01483810c9a 0x58c0d781a3057a 0x3594031809b026e))) (q (q (w 0x152c48d40298046 0x4c40768aa50a1e 0x1a4c54780251522 0x1cec15e838102e2) (w 0x237c1188add128a 0xa449c889904ea 0x18c09b8163035e 0x2014c0231aca)) (q (w 0x940ff8a910246 0xe043268171141e 0x25844b188e30df2 0x4dc0b1802912ae) (w 0x8c28c8d6500c6 0xd0a012c9030003 0x1dc45178c2501c6 0x66c1e8879d0e76)))) (q (q (q (w 0x27aa014c14f02f2 0x18f43e287271942 0x3243ca870b0402 0x13043b880130436) (w 0x4b452b852f0f3a 0x176c0bc81210262 0x1dc2031c14f115a 0x276c41d879d18de)) (q (w 0xa403183df0656 0x53c1ee88eb13e6 0x35942cd89810046 0x2622000c0250002) (w 0x964b588ef006a 0x60008a430045 0x162c014cd6508bd 0x21608383ba80c7))) (q (q (w 0x110c00f840502a1 0x41e202801e8137 0x6011809b0001 0x288209bc605114d) (w 0x9043ce8cc70132 0x1934022872f109e 0x14b42668137123e 0x244c44a80230ba2)) (q (w 0x23cc46d82bd123a 0x24440bc83b10152 0x136c51040458002 0x2a409f80890a02) (w 0x11421e84490762 0x290c000802302f2 0x9c00089190046 0x2fc427881588003))))) (q (q (q (q (w 0x2ebc28086b50506 0x11041f484cd0a5e 0x35940bc80230002 0x11240a08b42808b) (w 0x14c42978b0f138e 0x240a044c5771162 0x33ec3fb4099808a 0xcac1bf806716c2)) (q (w 0x19a054c8eb07be 0x4fe29581cd0656 0x2a446f8a7707bd 0x2242bd8121027e) (w 0x48c1ef88ea8153 0x2a6a09fc85f0fc6 0x1414203850109b6 0x1e741938c2101c6))) (q (q (w 0x8c000813f0a56 0x8c00080990152 0x1166b280451302 0x18a04cc2bf053d) (w 0x8c04d8023008a 0x2d8470b882a808b 0x247404481210656 0x51c6868a2080c7)) (q (w 0x160c5ef852f0d6a 0x2e5c31c84c1109e 0x18c48f864d154a 0x1fb435883550dae) (w 0xaf448e80230002 0xec402288f311b6 0x6022890d003e 0x162c22f80450761)))) (q (q (q (w 0x2882000c0230002 0x110c00285d1020e 0x5401180450002 0x14bc5c88a968003) (w 0xaf45dd40458296 0x18e48388ef10c6 0x2ed406b8a970899 0xae414840898b22)) (q (w 0x1c7c112831f0486 0x262415e82c711da 0x22d448388ef12c2 0x1cec07a827512d6) (w 0x26e6b280011366 0x23ec46c81731829 0x22e44b6820a8153 0x22346b9410791e2))) (q (q (w 0x23b423188a311ca 0xae4083864d141e 0x1b444d987dd0e76 0x2a410a809d0fda) (w 0x22413a80f50136 0x26cc39d80230b36 0x45a04dc0011aca 0x1f4c29a837d06f6)) (q (w 0x23ac4f983dd182a 0x26cc39d88ad12ce 0x260448187ed0da2 0x542cd809b1aca) (w 0x7dc28482ce8137 0x592054c2930ab2 0xc8434185350446 0x193445180a90e1a)))))) (q (q (q (q (q (w 0x2240114117857a 0x236c08b891f027f 0x1f743f686d10762 0x24344d987870fa2) (w 0x244c479891d122e 0x45e2cd8001112a 0x37f45ad8079048d 0x2462070c0e103a6)) (q (w 0x5404d8911022e 0x45e12183628137 0x89a04dc0270135 0x1cec091837f06e2) (w 0x309c31441419366 0x2d220a3c4d9058a 0xe0447683710242 0x26cc39d81471312))) (q (q (w 0x25ac45a82c70516 0x279404d80231286 0x3594477890702f2 0x29740fd41519302) (w 0x9c0a841598786 0x7ac0f682d482a3 0x58e26c84df0676 0x200c0b8c4d50899)) (q (w 0x23dc60a82b90516 0x27aa0b9c8d909b2 0x2a410f871d0616 0x98c50286d10522) (w 0x1dd43f682b9071a 0x5cc4848c150ab6 0x236447b889111fa 0x35940a880010c6a)))) (q (q (q (w 0x1a5a0b9c09b0046 0x68e193819b80ba 0x117c0b1840702b1 0x58e0d184b482b3) (w 0x5ca0d1c0ed0305 0x54404d802302c6 0x5644b141739aca 0x50408d88570702)) (q (w 0x5cc47d88e30df2 0x26c000802302f2 0x8c0b189031aca 0x546b281510136) (w 0x5661d88151804e 0x58e1e182a102e1 0x16e3be805b1585 0x16c07680eb01a5))) (q (q (w 0x247c0b1891880b7 0x2014134805b0152 0x117c26c82b90b06 0x245c4798913112a) (w 0x5e417387a511b6 0x544d98787121a 0x448e80230136 0x9c0a881591222)) (q (w 0x4fe000813e8137 0x37f467d814106cd 0x1b5431a82491a02 0x359404d87f10236) (w 0x4fe09f87e302a3 0x2b0c448809911ed 0x58461087f50efa 0x13c404cc18907de))))) (q (q (q (q (w 0x8c28c813f0a56 0x54209fcd650136 0x26209fc13f0cca 0x15ec09f852b039a) (w 0x359404d80230a32 0x212c1328dfc8133 0x42598440827f 0x54601180990136)) (q (w 0x1cec09f814110bd 0x4fe3f886d51366 0x4fc29589f30335 0x2646b2809b1206) (w 0xaba04cc1510046 0x239444682db016e 0x48c0a08bbb16b6 0x46c4cb8d01044a))) (q (q (w 0x1b5c3f886d50fc6 0xfbc497413f8d62 0x247c5cb884f09e2 0x26c01182bd0112) (w 0x1ac436b88db11e6 0x2012044cd650002 0x31f41ba882b03aa 0x2ddc40241518246)) (q (w 0x213c27881d107de 0x224259872302a2 0x2434479809b0046 0x35943f886d511b6) (w 0x213a011c0010132 0x2462044c151039a 0x330401380990046 0x15f406640238136)))) (q (q (q (w 0x23ea04cc19509e2 0x26e47c88f71406 0x238c46f8ab10351 0x1e9440b8d6511c2) (w 0x64c3f882e717fa 0x33634a80230b1e 0x75a0a8c37f0691 0x13cc1bc852f0242)) (q (w 0x205c09b8abd0d52 0x163c3028ab30482 0xaba09bc0cd0046 0x156c5fd833106be) (w 0x1a9c35183790bf2 0x18dc16082b70c96 0x2b7c22684c10c7a 0x2394477888d11d2))) (q (q (w 0x205c6b288e711c6 0x35c09b87ed06aa 0x1cea066c023019a 0x241c09bc0551366) (w 0x192c1514159819a 0x64c1208159157a 0x334011858f1566 0x215442c827a82b3)) (q (w 0x1a240a08a7703c2 0x26c0a6806315ae 0x26cc39d82fd0626 0x1ac436b87f117fa) (w 0x1fd412d87368137 0x30543e98bd506e6 0x18d447f8b0103e2 0x224447b89071202))))))) (q (q (q (q (q (q (w 0x1cec17e88f911fa 0x1e943f687971366 0x26c0b0802305ce 0x2ff409a81a88137) (w 0xfcc070414d8fe2 0x156432780771342 0x254c4a58707083e 0xbf40a6889d1292)) (q (w 0x1b544d987870e76 0x1fb41aa86d10fe2 0x7d449a40e1857a 0x25841ba841e829b) (w 0x38406a88a112ae 0xbf404d82bd029a 0x1fc436a89b30e76 0xb9c3d287ed0da2))) (q (q (w 0x9b404a409b8046 0xe2c0f986cf037a 0x194416e8638812b 0x142404a80e1872a) (w 0x1564046837304c6 0x23fc5808c150fa6 0x23dc48388fb0c6a 0xbf434a88fd1122)) (q (w 0x1e5c4d987870e76 0x25ca04ac7ed06aa 0x46c3e98aa30b0a 0x18ec32586a706f2) (w 0x1cec22684c10c7a 0xaf43f683551366 0x56404d80d7012a 0x25634a8023019a)))) (q (q (q (w 0x2c2c1f5847b030d 0x18144ff84430eae 0x254011858f0e0a 0x2b34092884c8137) (w 0x23e447d889111fa 0x3340b080e0819b 0x98c03285090a1e 0x30541b987d30516)) (q (w 0x1a546b288d90c6a 0x240447d889111fa 0x1ac43a28b0111fe 0x1fb41aa8797120e) (w 0x211a066c0230136 0x49621180e195fa 0xde435485f90bbe 0x35c6b288d90fa6))) (q (q (w 0xb9c3a287a5019a 0x241c4808b010d62 0x33604d80950046 0xedc2ef8bc30555) (w 0x5365be87e9002e 0x168417884150599 0x267c1f689bf09c6 0x10c424284890916)) (q (w 0x1e5c3d2814d0846 0xb9c5b18071002e 0x1fa45be85850fda 0x254c4b9897b026a) (w 0x566011896b116a 0x177c51d845d0299 0x82438481d282c7 0xb242d086eb0b76))))) (q (q (q (q (w 0x267c1f6880d09c6 0x10a424284890952 0x1e5c3d281630846 0x2ff43a28071002e) (w 0x1fa45be87ed05ce 0x25844ac87f10d62 0x19644a3895b12ae 0x168428d8ac682c7)) (q (w 0x122c1f682a70d42 0x53421184850912 0x2d8c3cb83550f4a 0x94c03887ed05ce) (w 0x238455888e915be 0x58c0ac8d6511ce 0x25434a802302f2 0x7a0a6c0cd0136))) (q (q (w 0x1fa4344807119a6 0x19f40374163826a 0x58c4a587070b0a 0x27ac03282030142) (w 0x1e5c1aa828b01c6 0x1fb460a86970da2 0x8c0ac8327057a 0x53404d80950d2a)) (q (w 0x1bac03e4065819a 0x90c122873b0566 0x1a244d9801b01d6 0x25844ac87e916fa) (w 0x3544ad88a112ae 0x8c0a68065128e 0x33404d809508d6 0x17e425e88ee80cb)))) (q (q (q (w 0xedc2ef88d50486 0x1e5c1aa87a5024a 0x25ec2c287ed05ce 0x8c4b588b512e6) (w 0x23a2037c0d70d2a 0x13045a6414d9aca 0x38c6b28adf09fe 0x28a424380710306)) (q (w 0x1b5409088b1133e 0x5663f683550fe2 0x17e43518ad50ce9 0x38c6b28adf0bbe) (w 0x4940a681591586 0x914463412581ae 0x38421185df0bc6 0x1aa405080eb0bf2))) (q (q (w 0x23434b801d043e 0x27ac1bc837b06fa 0xaf460a87d3064e 0x1cec36887a5024a) (w 0x8c4d987ed05ce 0x334032806f01ae 0x303a050c0950136 0x48460940d78982)) (q (w 0xa2c6db801e81c3 0x4ac60a853504ae 0x1c46b288e30df2 0xd543d280e10302) (w 0x1fb417386d50da2 0x28432c895b0fe2 0x334032800500de 0x19601180950136)))))) (q (q (q (q (q (w 0x1940db406f9206 0x60422d8688812b 0x27ac14582030c82 0xaf400f8981182a) (w 0x1fc436a8065012a 0x1b1a04ac7ed0da2 0x26e09a824b1292 0xd7204ac09500dd)) (q (w 0xdf410283750262 0x1f4c34b8535083e 0x23ac4f983dd003e 0x22b44b3896f1aca) (w 0x1b544d9873b127e 0x8c3f686d10fe2 0x1be03780651302 0xfd2050c1211781))) (q (q (w 0x23ac3b8869701c6 0x240c002814f13e6 0x254032806f1aca 0x18d44ce8bce80cb) (w 0x19340548d6511b2 0x241c48488ff11ee 0x1f443c388fd1122 0x1be01180651366)) (q (w 0xdd204ac6150d35 0x87c14886c70496 0x27ac1bd837d040e 0x25b445c82bd0fa6) (w 0x1852066c97511e2 0x118c34d888d0662 0x283c149838111da 0x9404e80cd0c9a)))) (q (q (q (w 0x1cec0378d6504ea 0x1b544d987dd0f0e 0x1943f686d10fe2 0x8f2012c0230bb6) (w 0x118c34e869b0662 0x19341c088ed0bfe 0x23ec450896112c6 0x1cec3ee802500df)) (q (w 0x962ed80651366 0x254c59a81350a85 0xef447740cd9312 0xe0406688b3006a) (w 0x176c4b589071312 0x1424287827c819b 0x1f7429d8c2b0f72 0x16f417740e19366))) (q (q (w 0x143c3e98683021a 0x9e446c86350bf2 0x23e42218d650bde 0x242447f864d01c2) (w 0x176c2c788fd1122 0x4964d987d10e76 0xdf40248763007d 0x23c43e9862f06f6)) (q (w 0x35145be8d65013a 0x25546ac896d1172 0x1b544d9873b02f2 0x1b5c3f686d10fe2) (w 0x2274300403f8d62 0x155c198854b04ce 0x23b423186bd0d36 0xfc32683810bfe))))) (q (q (q (q (w 0xfe4d987dd0e76 0x3b40a6c24b0d8d 0x18bc375828d06f6 0x23c408387d301b6) (w 0x301a083c96d1172 0x17e412081070c9a 0x35942f785f7013a 0x334092803f0886)) (q (w 0x1f7439d85db0b1e 0x1b5c3f686d11366 0x1f7403780230d62 0x176c03289b30e76) (w 0x24c4494025804a 0x125a01fc005084a 0x4344de85fb05da 0x1d2c11c80a906ae))) (q (q (w 0x1c6438d871d0e2e 0x8d422c89bc80df 0x1a0c1c882ef0a12 0xc9c3e9837304f2) (w 0x2fc03782c305fa 0x1e94231815d0c72 0x28143e8879706aa 0x26cc3f682e70e8a)) (q (w 0x1ac432687f115f6 0x240448488ff1602 0x1be47e8891120e 0x1b3c0b187730991) (w 0xdf410180eb09d2 0x1fd431e863906f6 0x1f4c29a83730516 0x23c404e82bd064e)))) (q (q (q (w 0x1c9c3cb83551aca 0x1ac42c287ed0e8a 0x26244b688b912fa 0x194012806f12ea) (w 0x17f42f040cd8046 0x97c14841078486 0x83418f81310d8e 0x41c00f83bd11de)) (q (w 0x1b5436b87a5044a 0x1ac417385ff0236 0x25cc4bd87f10b0a 0x3341c0896b116a) (w 0x8c032802500de 0xcbc1988094824b 0x1af408d87dd0a96 0x22a41c089b30bfe))) (q (q (w 0x22340ae8288812b 0x228c56f88e711ca 0x151c193832f0662 0x1f443ee87970a96) (w 0x1fb435e811b012a 0x359432683811366 0x9403780cd024a 0xa22037c02300ca)) (q (w 0x228c1128c5d09ce 0x46c3f5846302ba 0x1f443ee87970f4a 0xe042ff8afb0e76) (w 0x19344d987ed05ce 0x255c4b0895912c6 0x19644ad88fb1142 0x8c032802500de))))))))) (q (q (q (q (q (q (q (w 0xdb42508942804b 0x218c70a8ae90aee 0x108c3f881510eca 0x181455985ef0482) (w 0x115c1db40658b1e 0x1f3466d83590bc2 0xdec1be86cf0f6a 0x1782037c7ed06aa)) (q (w 0xe204ac24304ce 0x1bc11480cd843e 0x4962c2811b0202 0x359403184f10491) (w 0xb9c36b87a5024a 0x94032897b0d62 0x8c4b988b512d6 0x322031c989120e))) (q (q (w 0x6041db80170096 0xb041ad83591586 0x1b3c0f987cd19b6 0x1fc436a837b06fa) (w 0x2602025c7ed06aa 0x1cec057406380c6 0x13c441b40659366 0xa543d840af90b6)) (q (w 0x75c145812119e6 0x2acc1208605132e 0x2dfc0328dbd06f2 0x19601280230b1e) (w 0xb4406480730301 0xa4416980e701ca 0x412072c1f30d8e 0xccc08080e5051e)))) (q (q (q (w 0xdec1be84f11082 0x22e44b689090fc6 0x1fc436a89b30e76 0x5440248a4a81cf) (w 0x210427888650fb6 0x265c19783330662 0x1fc436a80e70236 0x4164b6890902f2)) (q (w 0x4120acc3ef1849 0x9403185db00ca 0x4841fd844080cb 0x13c403b83751322) (w 0x41457488f6820b 0x1fc436a8cfb1006 0x294451e825682c7 0x1f9c1488b771746))) (q (q (w 0xef446c837307de 0x1ac40bc884d0716 0x1fb43cb87f10daa 0x98c414889111fa) (w 0x1fd20b8c2770202 0xdcc1f7839505ba 0x5c40b083bd11b2 0x23f43f68797156e)) (q (w 0x98c58088ff1122 0xde40b182770202 0x359431a4161803e 0x9403181610236) (w 0x209a0b0c02300ca 0x2ba44294163877a 0x13c467d87f7020a 0x1fc436a8163020b))))) (q (q (q (q (w 0x941938333003e 0x3320b1c37f06f2 0x216440e80e50b7a 0x33642e885b108a) (w 0x3340b8c3bd0a55 0x1b544d9873b02b2 0x4043f686d10fe2 0x7c3f886d5020a)) (q (w 0xdfc1bd837d02c6 0x194031802506f2 0x3402066c1610046 0x23940f94105877a) (w 0x5c16080c9077a 0x2eec0f0825b0092 0x4140a88b5b1bfa 0x1ac436b87f10daa))) (q (q (w 0x1cec3e98997003e 0x46c198832f1366 0x7c0b88024820b 0x58406687d3020a) (w 0x33603189b30e76 0x48c5dd82c106a1 0xcc442084f110ca 0x39c08d832f0666)) (q (w 0x33448486b10dae 0x196031802500ca 0xccc41d40cd9206 0x416278866481cf) (w 0xb04020416181ce 0x78412d8049002e 0x5445ad8dfd1776 0x1ac436b87f10daa)))) (q (q (q (w 0x5c6278885e82c7 0x392073c0e702c6 0x20ec70a8815051e 0x1cec33288ad12ce) (w 0xdec3f886d51366 0x4140b0810106fa 0x2eec1608154820b 0x1ac436b817910be)) (q (w 0x5546b2852a82ab 0x9406681050fa6 0x26cc39d806500c6 0x206414680e480c7) (w 0x13c441f847f182e 0x23b4112816310c6 0x25ac45a89070bfe 0x1fc436a89b30e76))) (q (q (w 0x43422a847480cb 0x122c47b85f900ee 0x18ac67a86271006 0x14342dc82351c2a) (w 0x1a0c3f183910516 0x20a408d81011672 0x1f44012869504ee 0x118c32687f10eca)) (q (w 0x224403189b30e76 0x1852066c02311fe 0x1fac34d83310aa2 0x1f8c426811b132e) (w 0x1a5444880cd09e2 0x194231864d0fba 0x26cc39d80250bb6 0x16e44c740cd80c6)))))) (q (q (q (q (q (w 0x117405786270c02 0x58c19985f904ce 0x1fac34d828b044a 0x3341c085ff11da) (w 0x1e5c032864d08c6 0x26cc3f6873b0fba 0x176c01280630046 0x3364f383cc80cb)) (q (w 0xcb407241058bf2 0xe0c19a40e5844a 0x4fc43182fd0246 0x254072883f09e2) (w 0x1b5439d86d70f4a 0x1ac4173811b044a 0x17fc3f889b30b0a 0x25cc483897b0702))) (q (q (w 0x94011896b116a 0x39603280630d2a 0x1c6434d85fd0e01 0xcc427882c30fc6) (w 0x23f434a8277064e 0x317408641559122 0xe4427282350bf6 0x55408d8b390d06)) (q (w 0x1e942318639017e 0x1cec3e887dd06aa 0x26cc3f682e715f6 0x224447f89011602) (w 0x22a430040bf8c9a 0x13c46b2813e82ab 0x1174133806702aa 0x89419783330d36)))) (q (q (q (w 0x17fc08d87eb0fba 0xe0432686951366 0x9403280e5017e 0x46a032c0630046) (w 0x17fc4c0838101ce 0x5742738d34817f 0x2fc4b7858515f6 0xcbc34d845d04ce)) (q (w 0x1f443ee8797044a 0x1fb42ff811b0fd6 0x240c1c0864d1366 0x8c03280251302) (w 0xa6c6a8402580c6 0x10340918295109e 0x36f41bc81d70242 0x2dfc55988cf0482))) (q (q (w 0x8c01288f30b1e 0x1966b28c1e80c7 0x2fe09085310819 0x2cb405b82b7055d) (w 0x35c29740e59586 0x2fe090840d017e 0x2fec1ac8ad1061d 0x35e1bc8917122a)) (q (w 0x35c2fc86a9123d 0x18c01188f306f2 0x23ca06bc025123e 0x1e943f68355017e) (w 0x35c02c80bf85ce 0x8c0318a2d122e 0x243a02cc025123e 0x121c59780710fd2))))) (q (q (q (q (w 0x10342518aaa80c7 0x108c2218241121e 0x2ff447985ef0be2 0x16448c40d78fe2) (w 0x30a457d4059804a 0x3652073c1210c9a 0x484326869b06b6 0x2a402d8e18827f)) (q (w 0x4fc2fc80d7121a 0x22542c7813101ce 0x16448e88f31226 0xd544d987dd0f0e) (w 0x39e01180250fda 0x23cc31c82bd1c31 0x4fe3f683550c9a 0x236c2d283ed16ad))) (q (q (w 0x20ac0f983210442 0x143c2898239047e 0xe1c11a86830d02 0x1a6c1c2854b0a8e) (w 0x23cc4898895021a 0x26cc3ee87d10c9a 0x34a086c7ed0f2e 0x2aac05480790582)) (q (w 0x17c406b8241121a 0x5c09f810d0bf2 0x243c0738ac30302 0x244c44a858f01c2) (w 0x164326891511e6 0x1b544d98787123a 0x176c01180250fe2 0x243403b84ac8153)))) (q (q (q (w 0x14c440284230886 0x1034091884f182e 0x1fc43b288f30242 0x3854574855c81a7) (w 0x5e4487826f109e 0x2ff44d987dd11e6 0x35e3f886b10dae 0x305c31487e31845)) (q (w 0x7c40284b70542 0x39e34a890d06ea 0x35c07384a50425 0x2444069818100e2) (w 0x247402c864d0152 0x1fc436a89b30fba 0x27e42bd40a9804a 0x2a448c40d3909e))) (q (q (w 0x1643268065004a 0x8c01288f3123a 0x1cec02a8816804b 0x241c6ac86411366) (w 0x23dc6b2810880b3 0x1772032c56311f2 0x29245c783eb0022 0x23643e983791892)) (q (w 0x241c01280651aca 0x8c2c689b30e76 0x4602c8d590c82 0x23ec02ccc1b0c81) (w 0x4601280230022 0x27aa032cd651561 0x3b404d80a9840a 0x1a5c131837b06b6))))))) (q (q (q (q (q (q (w 0x227460a83270fa6 0x1b444d9873b026a 0x254c4a580650fda 0x460118011026a) (w 0x121a032c0251691 0x48403240d7933e 0x29ec28240118022 0x31241f589df1192)) (q (w 0xa2c1bc8829177a 0x236460a87d301d2 0x1cec484801f077a 0x240c56180e31366) (w 0x8c4838011004a 0x39e57b850480cb 0x1184084c3f71375 0x4362c687ad133e))) (q (q (w 0xdb40d486050239 0x2ff43f48943003e 0xce441f8a650fe2 0x218c28e896112a6) (w 0x359456188ef0282 0x267c084413f9312 0x1fa4038813f01ae 0x20fc0a0886314ca)) (q (w 0x359447789530672 0xb9c3d289811312 0x19400880250046 0x42620c8b0a81af) (w 0xf0c1b386670239 0x5e43028055157a 0xfac46484ba827f 0xde4624850502ab)))) (q (q (q (w 0x1cec60a87d30516 0x5520aec5631366 0xde462485050882 0x1cec60a87d30516) (w 0x153446f41559366 0x13040aa88e111d2 0x4fc2c687ad1092 0x2ff44d9873b0a3e)) (q (w 0x1fc436a818101c6 0x8c0128d651586 0xfdc5de83ea827f 0x434282825502ab) (w 0x43e039810e821b 0x426302810913f5 0x2b0c071810d027d 0x23aa09fc0250046))) (q (q (w 0x22b44b3894f00a6 0x2572029cac3127e 0x1b541ba88eb0382 0x14c49f8ac30fe2) (w 0x19406b813f1aca 0x43c03e40538022 0x2c43b880eb0086 0x11ac456896711d6)) (q (w 0x9407183f5002e 0x14c03280d7027e 0x6044d9873b1586 0x446b287f10daa) (w 0x9ec2bd89628087 0x255445c896d128a 0x1ac01e83ea80a7 0x14c4e980ab015a))))) (q (q (q (q (w 0x210440d8bbd0392 0x3a41458865021e 0x23c404e814101d6 0x5c39d80e31aca) (w 0x1fa44d98ac300e2 0x10c4b688b912aa 0x194008802501ae 0x38c0128b28807b)) (q (w 0x4601e80111586 0x46a01ec11d003d 0x4d46b288ef06e2 0x44483838112a6) (w 0xca433e82de8087 0x1ee461580e10526 0x1b443c380d503e2 0x23f41938c150fda))) (q (q (w 0x2ac450788f91122 0x176c02c89b30e76 0x1cec5588a0f11fe 0x2fcc21a40539366) (w 0x35ec33c84dd01e6 0xbb437e88031206 0x14ec61583450916 0x23f4189812101aa)) (q (w 0x25fc02c88f91122 0x2ac460a8a0f00a6 0x14e4d9873b02f2 0x1f4c1f784f10fc5) (w 0x224447c88d903e2 0x4434a89b30e76 0x75c198821880b3 0xe0404e88ed141e)))) (q (q (q (w 0x118c2ed807900b2 0x60456189b30e76 0x1b54012804300a6 0x1a540118d650fe2) (w 0x30ac47d40598022 0x10e4242848b170a 0xfdc47c8bbd07d6 0x3c2032c0e30a0a)) (q (w 0xccc44680b70092 0x23b45078b2d03ae 0x16413a80650702 0x2b0c0c08071002e) (w 0x1fc439d86d500a6 0x1a540118d651366 0x10e02180250022 0x2f0c294853f04e1))) (q (q (w 0x2ff403c842b1772 0x1fc436a8181002e 0x11dc18240539586 0x2a436340598652) (w 0x1640768247053a 0xea02cc133025e 0x2e142bc403b8a76 0x20a401d88fb039a)) (q (w 0x14c07180e904ea 0x1f8c1c880591586 0x236431a84630fa6 0x224448388ff11f2) (w 0x3d43f686d111fa 0x1a5401189b30e76 0x946b280430022 0x2ac409a8a1a80a7)))))) (q (q (q (q (q (w 0x1f410788e080b3 0x78c05b8049002e 0x2cb40eb818106e2 0x42c02c86b71586) (w 0x14c1c088ed0312 0x1cec07a87f10daa 0x10c00886951366 0x165c34d40119aca)) (q (w 0x2ec14f40438b32 0x42029c7f50efa 0x2b0c09080251692 0x46008802500ba) (w 0xc6202cc6671579 0x55428240658542 0x169c1f5406b81c6 0x14145de83f7133e))) (q (q (w 0x5ec5b3407d81c6 0x3862005c4d90016 0x244c44a890d04f6 0x2df4071810c813b) (w 0x23cc48e890f013a 0x27601180250022 0x1572054c011123e 0xaec0848063007a)) (q (w 0x18140548911104a 0x23cc0128179123e 0x5ba01ec0110046 0x24343f487f117fa) (w 0x2cc07c858880c7 0x22c03e80a98a76 0x243c479853b00c6 0x2241f7407d881a)))) (q (q (q (w 0x1b541de88db0afe 0x2df43f884b7003e 0x23cc0bc890d0aba 0x1f44888ae9121e) (w 0x940088023007a 0x2cf201ec0111232 0x14ec28785091ade 0x2df4489891f19fe)) (q (w 0x246203ec90f16c6 0x2474012807d013a 0x1f600888f3081a 0x2ee403c80b904e5) (w 0x103444a890d17d6 0x2df43f48017122e 0x1fc45fe88f3121e 0x22457489188113))) (q (q (w 0x9401e807d1222 0x9452180118022 0x940148010807b 0x54011803d0b1a) (w 0xa2c5f089968023 0x170c0af4025959e 0xa2c31681008053 0x170c012802916a6)) (q (w 0x19b4257403d8022 0x2d4a03ec9fb0d16 0x28c0ba408b9bae 0x54c5f7812102b6) (w 0x38c17b84f71586 0x2e942808cc9179a 0x4425787f10daa 0xf403e808b013b))))) (q (q (q (q (w 0xfaa01ec0110b86 0x37345fc40a39c0a 0x2b4c307822d173e 0x4429089e30146) (w 0x29fc14082ac8157 0x2ac0148e0716a6 0x4401e85910a42 0xa841ec8c6a8053)) (q (w 0x381c5a9840112a2 0x381425740ab8b86 0x22c01440ab8156 0xa4055809d0022) (w 0xa6008803d0b22 0xc5201ec5c314a5 0x102c09d408b8e06 0x34ca014c0110052))) (q (q (w 0x3dc33283c7034e 0x20ec5bc82c70dfe 0x22b44b388eb0726 0x44320893f1206) (w 0x2de204ec0291aca 0x260c48188eb0702 0x30ac48440ad8c82 0x359405640b191f2)) (q (w 0x260a04ec029013a 0x24fc059c1350066 0x68a05bc94f1206 0x61405b407b80f6) (w 0x44014809d016f 0x1eba014c02912ba 0x177c0fc82610e1e 0xedc3d28ba700be)))) (q (q (q (w 0x10ac17387870daa 0x2c0448089b30fe2 0x1bc07240bb91ee 0x1e5c3d281250456) (w 0x24f43f682e70b0a 0x19ec49d89391132 0x1e0c3ef40d78022 0x386615877d08de)) (q (w 0x102427180130859 0x1f7c282877f1756 0x4bc07080e302fa 0x2ff4247834d0106) (w 0x14ec3f88c2b0daa 0x23f4448890911ee 0x181c2e68b8081c3 0x39625786290c56))) (q (q (w 0x3352070c0e111f1 0xb1c31783030516 0x22e400f82bd074a 0xec478894512da) (w 0x1b443f4813500e2 0x3c635886d70fda 0x2524470803512a9 0x176c0c980e101e2)) (q (w 0x1d8c0bf40f18b1e 0xb1c344837b06fa 0x259c475836f075a 0x1b444d9873b115a) (w 0x4d407880110fda 0x44078893f0022 0x440788903129e 0x78cd650052)))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9150643533478849101855),(1,1805962143481282566),(2,14698537099),(3,927828394523099279),(4,1523745),(5,8670956105227069120626),(6,98967590600843),(7,9335174030109292625998),(8,136352328269855),(10,33),(13,517972787932028935),(15,174),(16,1085496717980836020),(17,1117019714067316767),(18,9335137998015415459872),(19,1892559),(20,4685791281475193810644015610331167),(22,129207314800754),(23,136903493353586),(25,309514329630133965006055931930),(26,309519770349819128640803627040),(27,120410080518291),(28,517972787999858726),(29,4612122917621169643546),(30,1139547611097522290),(31,71032472508611137990008890),(32,32038157726939636452900870),(33,208915598712892),(34,120409946300555),(37,11327975890574078690025982299762274319761003511839),(38,86442144147048117584379915),(39,136904701427881),(40,1058472921126355058),(41,122514779394514645811241173380281888104470),(42,792358098593123057195991621664),(43,626470506329796615209455378464),(44,1139543212648210546),(45,1012658830597341971164761939978),(46,14697775127),(47,10551947481160811274251),(48,1085497266796888209),(49,34231515354293661120805023704944992282),(50,1085497266461335697),(51,15100739608),(52,1040451924137681010),(53,113813144616983),(55,4036603680928788252923396045226849947414233122),(58,2312355644552888195229675807752209),(61,10551893424771143294983),(62,9335174030111172001937),(63,9187519000631897063538),(64,8302016730051875758218),(65,1135044011469906035),(66,1139543212648259791),(67,139104932528309),(68,4746623651378383402613426933202975),(69,1121528813870252146),(70,9334597485234819104800),(71,1139547611097325760),(72,1342130966025822218),(73,1058466322848276615),(74,13355924648405873598509),(75,8080583733674698309770),(76,8301967183855884673057),(77,4421711386238358975924283461820422),(78,38386002177844787696795803369838215199),(79,1040418382992457758),(80,129207314800667),(81,9335174030110903337160),(82,13893157015),(83,4611978784842451255321),(84,4198810400709563766922617561538582),(85,9335174030110903517329),(86,623994323392626722030972575775),(87,1035951616198672408),(88,76170370253860637745037344),(89,5111761460658886718262940178579487),(90,75264155603627007292874816),(91,41377089686914506615870954458199621663),(93,2609500282237165745602725748290677113033588767),(95,475425194379431181811578036251),(97,1121530463070601422),(98,1121530463808766035),(100,1823976541990764550),(101,1058466322848104562),(102,37783211994006760236449824),(103,30829084315358019092299782),(104,139104932995150),(105,8301899608416835862556),(106,8265123232001669980187),(107,21377026312086861787977529329296133542129640398874),(108,6368961373795884011951493940174897),(109,52178486666293329288804682820804288534),(111,1121525515335147634),(112,2810232856299970637576664249730107115456167967),(114,616566986015675738338425446514),(115,116562125750422),(120,319902647711639516227565214942217350938655),(123,136904701190297),(125,9187293788211378331798),(126,76473450479709305011683358),(127,8080511673881502826610),(128,35737886392352),(129,9335174021861546049650),(130,71633467020638500919115808),(131,13356005718149585920045),(136,72842245180744791612596256),(138,1625818158386462726),(139,11585037196439035723821),(140,9335137998011993661554),(141,35738154893344),(143,623996739915974212867479306270),(146,4036603680928788252924302813378536114420465696),(149,139104395567159),(155,76473450479681260552118304),(156,14942272559708702466054),(157,1121528813869990002),(160,2398342472198974070813),(162,707150362641645626),(163,9335137989217578516594),(164,51509653890049997393332488773183012898),(166,2028387053007461865898507810070534),(167,16107921555),(168,292766414190927901),(171,34458297014635613919461382),(172,767590832042617238132737105951),(174,42041723952361286404434670527105654816),(178,93702598165047054264844328),(179,100955857835763100998164497),(181,16617317566374689056132723329823137815),(183,856683827031219585549185794063),(184,131956496080924),(187,337591016228111690787915248042127814549527),(192,1288047087694594062),(193,1288047087694561294),(194,16980582514),(197,16174932113),(198,960673812940915499691307376719),(199,9335174030106943537182),(200,16617317568843617110169848269150330906),(201,9335137998015014060238),(203,1193225997186932651771756305909334795612250122),(204,8855450541172038983735),(206,539798683504848137909903155339),(207,16926990841650492131721238),(208,1013412174632255504),(210,127007083249814),(213,7018293133813522750213142809591839),(214,1013429773462618136),(216,136904701190279),(217,711654509541597217),(218,711652313672458273),(221,14094114963),(225,9187564030580252598417),(226,7018337715373481954060030612308060),(227,1080992561147732067),(229,284745856257174233466464870422),(231,127008761258150),(236,10268860530),(243,91819019944070),(244,94018043199622),(246,124804368777350),(249,14905419600110310195234),(264,63140865398124028221031242144504447048),(267,14942272545964605792262),(270,1139543211976310845),(277,1612345298024603689),(283,4021867635813772754988),(285,16712106153),(291,14351814606019314769930),(293,14351832620417824284678),(294,9187577556224219463794),(295,436884901674221593),(296,1062978719373975691),(298,1085496716705767610),(303,7890565455356656166736593024065546),(309,98967926169768),(319,71335294263840300300902575),(321,14698078355),(323,1400975),(328,30225064172449968842620944),(330,626472622171607635956560248947),(344,563012631691485213),(348,436892596711972881),(349,132506252378321),(355,2028436574538595664740951072702495),(357,1121524415823773900),(368,127008224387187),(369,63779392602162),(370,114859759342597481028821024),(371,3408064),(373,626472924403049035413115551896),(381,1139514620849135674),(390,136903493369970),(391,70730646814484620961644594),(393,981886983817388059),(397,8892389109850382352534),(411,2434136759790973803798492227059736),(412,3357573164031870754841),(421,1008905284121591904),(426,3449203),(432,589433529093262897542433812401564720250903),(434,1414163272303001611),(440,18136064266755552825303066),(442,10551893412126692425745),(443,4868357695575204095682181102698528),(461,9187523489386238115992),(462,123158188392481),(463,117279012911864392695742502),(465,33801217365467661710456948560858443338369357676578),(471,21925134060230658921525850692854063571656474050566),(473,247603725516224686323537100806),(474,9297996782740225589302),(476,129207314800774),(479,680106769611423799),(482,8265006138415519318049),(486,1441187618913452064),(489,442401),(491,8892339555409530699809),(493,9187564043225441599641),(495,299616248522722925113529073690),(496,136905372786869),(497,321026965525019457111936381779941646952060755439140870),(503,1013393482733314071),(506,13892763783),(508,8670902071378999722038),(517,136905372786865),(518,8043645209524696244251),(519,108816532174561988472799270),(528,74960116142554318387806238),(530,1058466322848129171),(537,12175256455500821782538),(544,16175079636),(559,1017933924792713330),(599,132505379938449),(602,120408737988662),(612,1522266157712302098),(617,1139547611097555058),(618,1139543210634641553),(620,14698569842),(632,15100780697),(656,1121528813870399654),(661,123707273224246),(666,11437499272096421175334),(674,136901345615986),(685,436884902009831455),(686,539804123892523433964757057568),(693,16175079625),(709,129208120270962),(710,15705358563),(711,15436898419),(712,15705333875),(725,1008911880251703329),(735,12214255646),(743,1121528812326477993),(744,14698496147),(745,76473745650164370754699433),(746,563003285104230429),(767,562985691509030944),(768,32947139636544433371283490),(776,9187564043224904753297),(777,1121528812595183789),(781,9298244509318241452204),(792,371),(793,2535585955985303143781221217329166),(800,1080983769818849307),(803,9187518995683692052594),(811,9150296712870456139806),(812,8634112177563386011744),(816,1121530463137849554),(817,136905641074802),(821,37783212025555599678210098),(827,1135041810433212531),(836,517946396431958042),(838,1121530463808970936),(843,19647221536770239666315286),(845,1711436585663037500),(846,1711436585662906428),(847,1711436585126035516),(850,1121528813869998255),(856,432),(858,120410617774219),(859,3691708065215589379378009461702673),(866,9187527987488173162550),(867,14315123789751604543522),(868,2312442300355490579888528234397714),(872,3449143),(874,3514655),(875,3547451),(876,1139543212648112304),(880,3186967),(886,3318043),(893,309521584070535900715809177632),(894,13960339591),(895,139104932503705),(897,136905372598441),(898,1085496717980852429),(899,916146359274931756155043266610),(906,1139547611030405333),(911,562985691509047338),(915,3547447),(916,75262716653999869247299648),(917,9335174029561348849864),(921,7084369466306188484638),(924,711649014735487006),(934,3285353),(935,3318099),(939,119860660609139),(940,1139547610761756872),(941,12212194965348715659298),(943,132504910127280),(946,3514703),(948,129207784562827),(949,127008291520662),(952,131951194357894),(955,1121528812594897041),(958,17594266599438),(971,3449191),(972,128108541395150),(978,3416427),(981,9298167939323516395550),(988,563003285842886688),(992,579425458704447166655320440862),(993,1058472916629209118),(997,1135044010866016371),(999,9298280541963685331113),(1001,11806461178467179749408),(1007,126457931743432),(1009,1135012671697158205),(1010,120410818691186),(1012,409860003831472142),(1014,420),(1016,428),(1018,30790016974870),(1022,123617277192009961460531234),(1023,1008911880251637793),(1028,9187564043226246914162),(1076,1794195),(1077,139103993176252),(1092,13651113095330338922551),(1095,819735405792378934),(1097,837749804301860922),(1101,123709756645490),(1111,11806208973589243494429),(1112,14698586266),(1117,1135006073687965820),(1119,616564261504849560192244039702),(1124,15638012054),(1128,105563720744993),(1142,11806479192865622130720),(1192,9187564043223227007144),(1199,542278794823679445675146977338),(1215,8043708259925788049435),(1221,554663030920027897868583698464),(1227,35738154827808),(1231,132505379938511),(1237,1058473471284658290),(1241,413),(1248,3383611),(1256,1139539913509396685),(1259,3547423),(1265,136904701657289),(1268,15101173963),(1269,11437526296992653131814),(1270,9150449851754554531870),(1272,14295441555),(1278,1121528813870293106),(1287,96718677800160054364004384),(1288,1134987379708313724),(1294,11806479192865622065184),(1302,8634112159971199967296),(1303,3383607),(1304,129207784546474),(1305,1058470170803470504),(1311,139103993348269),(1313,15772377202),(1319,1139547611097473208),(1320,7600896314770914394139),(1322,6368939089060312379133258705018920),(1327,940931153109499728499986358304),(1329,1630431714076123171),(1330,1139527814250438770),(1336,8633787858466026315806),(1337,416),(1344,837768498281513018),(1348,810742502202261534),(1349,1135039063399211180),(1351,3383667),(1352,37783211921949166198521888),(1353,864790096045736000),(1357,9298240006262598221958),(1359,129207784136843),(1360,9298275992726473170974),(1364,1666466566462398514),(1367,72846488503903778604712080),(1368,8043618185727237677083),(1369,1139543212648317098),(1376,9335137998015349252265),(1377,17594266632214),(1381,1085495068646342832),(1384,16980082805),(1385,1121528813870227632),(1386,16980476085),(1387,11585073225236054728730),(1391,8634112154473641828406),(1393,159),(1394,9187564032779678744752),(1395,1085466478122352670),(1396,16175079631),(1397,1058466322848080019),(1398,139104932765884),(1399,98967590625448),(1400,12886204480),(1402,1085496717980590253),(1407,12885426206),(1408,8634112156672665083962),(1410,16710967353),(1416,14697947250),(1417,15100797081),(1418,126458133069938),(1420,1121530463741853896),(1421,8670902065325511540763),(1422,8892141388778314014750),(1425,1121528812528042168),(1428,14698070130),(1429,129207314784410),(1430,32989308665882),(1433,11806208974138932191257),(1440,563003285842837578),(1441,127007620407462),(1442,16980541613),(1443,16926990841650492131688462),(1447,1098995420422660244),(1449,1121528813870252208),(1455,1121528814205984944),(1458,1139539913509298381),(1461,139104932921525),(1463,11806208971389213605905),(1464,16643981342),(1465,139104932765865),(1468,517946946456313882),(1470,409860003831472150),(1473,30225285546889652440727562),(1476,199018853261347),(1477,1139544862318485692),(1478,1720343),(1480,120410281820299),(1481,14698496114),(1482,16980582581),(1488,8634058098081557733406),(1490,9298280541963484291187),(1492,15503794326),(1495,1720455),(1498,132506655146185),(1502,14295416946),(1505,409868250168680467),(1508,136904701657257),(1509,18438295717155610491609113),(1510,136905574195431),(1522,30225396254380090508771338),(1523,1121528264047263861),(1524,9298240006267967209642),(1527,623997044324473749823011897524),(1531,124806650757288),(1532,98967590600871),(1533,517973337956999210),(1534,3514715),(1536,1085496717980950733),(1540,1228883),(1541,1139544862251368652),(1549,132506588029042),(1551,579425458704555253046377447483),(1554,11437499272096421175318),(1557,563003285842821152),(1560,139104932995279),(1565,927840490828922958),(1566,16711614581),(1567,120410079911963),(1570,136905372401833),(1571,1622039),(1572,139104395829436),(1574,16711065657),(1576,11585046203638290464813),(1585,981870484633411611),(1591,15503401095),(1593,1666456664415027250),(1601,94911671576630870917136428),(1613,1121528814004502732),(1615,1058470171944280203),(1617,139103993151661),(1625,139103992914077),(1628,1522279352187379730),(1632,1843233),(1633,130306826453197),(1635,1085496717511073962),(1636,136905372786872),(1645,921139219441970303187357696050),(1647,136905372278937),(1652,1121528813869989997),(1661,15100747921),(1662,15100797085),(1670,127008761045127),(1688,9298280511173198815356),(1691,5050916749743348250800121921994896),(1698,708177872841491411418101317646),(1701,6862891436128740794384),(1705,981883686357368922),(1708,9298140900131283918875),(1712,981871590654828571),(1713,616566985868164850988013240472),(1714,183),(1723,7084401006901038776476),(1731,9335174029561080586447),(1732,1035948325114331336),(1736,15503999111),(1741,193),(1753,187),(1758,139104396075196),(1762,9298023770806375309376),(1766,16174686381),(1769,1450155),(1771,16174686353),(1772,96768433111182),(1774,10551893412126692392977),(1775,1040451924406165709),(1777,16174686377),(1782,9335137963375833579550),(1796,9187564045425672847533),(1801,1966110),(1802,15100780689),(1804,12885426230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x200c072c2a101c9 0x3ce47b8b150572 0x4d415c80331035 0xcc15c880a8067) (w 0xce58a818501ca 0x61407ac03b1289 0x3cc019893512fe 0x359401481790786)) (q (w 0x3d2019c0f10022 0xcc05b40b38166 0x382019c01101e2 0x4447c80bb0d2a) (w 0x164c0c6816a816f 0x1f343898cdb0122 0x91c064837b06fa 0x1a2456b80eb00b6))) (q (q (w 0x17c531816f057a 0x5c01d80d70356 0x4d45be87e901c6 0x1fc45fe86d50cf6) (w 0x1ac436b87ed06aa 0x2dc00882e70f4a 0x18f432580c480b7 0x253415e85850e0e)) (q (w 0x2dc02d894b11c2 0x16e00887ed06aa 0x6ac56b837d075d 0x1ac436b87f117fa) (w 0x2df400b80e3026a 0x240c4a7893f0fd2 0xcc6b2802900b6 0x1ee465c8b4080b7)))) (q (q (q (w 0xc3b781851212 0x1b545e1805f00f6 0x236448087f10856 0x65a048c89111ee) (w 0x25b445c81c500be 0x2ff44be88f1128a 0x1fc45be803b0daa 0x4d42c681790206)) (q (w 0x9646a9405f8122 0xc7c2a28c450136 0x20c418e83710646 0x25541c080a711da) (w 0x26cc39d889d030a 0x24d43f886d500f6 0x17e02f88f911c2 0x4d42c681030165))) (q (q (w 0x17c4a7805f1206 0xa4008803300b6 0x4ac4b140299aca 0x337c07d88ed0696) (w 0x91c4ae81c906c2 0x1dc03c8857101a 0x1fa40a0873b01c6 0x262c4d986b116fa)) (q (w 0x24dc4a380d511c6 0xa447d88a112ae 0xa600881791aca 0x1402019cba50a5d) (w 0x332202dcbcd0cee 0xf940344079863a 0x26e0a58b9080d3 0x170c03e85910155))))) (q (q (q (q (w 0x17540298ac280fb 0x16c245831d01c6 0x375c5a98cc907c2 0xae4401807d1212) (w 0x146446c88f71122 0x2b4c05140538022 0x16442908bb50502 0x962e183c3004a)) (q (w 0xc74325810516bd 0x33245e686a50702 0xc741df407d91e2 0x1f466483e100b6) (w 0x440bc80250786 0x2c8c3cc402580a6 0x70c1f540538d22 0x46c1bc8aed095e))) (q (q (w 0xa8426a8053063a 0xae4401801f00a7 0x274455740a391ee 0x2541d140ab8c0a) (w 0x204c04ac585024a 0x1fec163828b0156 0xae44008811101e 0x1fb41aa87970b1e)) (q (w 0x19ec02980d10d2a 0xb9c3d280a3003e 0x440148d65004a 0x2e0c12d899680a7) (w 0xe4217820517ca 0x16e416c8bfb0bbe 0x1ddc3158a810bf2 0x23f415085cf00c2)))) (q (q (q (w 0x2404580801f095e 0xfac15c8c011006 0x163c47f88f711b2 0xb6414840399b12) (w 0x41c11587770d8a 0x200456f87cb0bfe 0x223447888e9076a 0x1fb43cb88e711ca)) (q (w 0x2ae18f82908147 0x23b42c28107044a 0x203c3fd88130bfe 0x26cc39d881b1022) (w 0x259401a897c8167 0x49412183a2816f 0x25d44b68bfb0b0a 0x2e243f683550f2e))) (q (q (w 0x89412d80aa8177 0x17fc476871f0086 0x2dc5c480bb0702 0x2cc15080610bf2) (w 0xfac60080a3057a 0x26cc3ee873b0cf6 0xe415c801f0b1e 0x18e2021c0831b12)) (q (w 0x161415e88ed189a 0x24f449d88df128a 0xe41f58c010086 0x26cc39d80831b12) (w 0x14c2c787ed06aa 0x4401282e70f4a 0x22fa012cd650052 0x13f407182030982)))))) (q (q (q (q (q (w 0x17241fe8ba90b6a 0x8ec17d8d768073 0x19b4576860d0d1e 0x10e4e883eb0eb2) (w 0x35da029c0251205 0x13e4306868f02d2 0x19b457688b1099a 0x278c051c3eb0eb2)) (q (w 0x6c45fb40ab93a2 0x130433040b383da 0x160c31c863d0c96 0x3164b382c68177) (w 0x53c42f809b0ee1 0x50468689e30e56 0x1fb41aa82bd0176 0xaf405d80ab003e))) (q (q (w 0x14c3f6835511d6 0x4401480251aca 0x36c1ff8c468137 0x259c0a782c70ee2) (w 0x1ac436b87ed0da2 0x14d458285a281ab 0x1b440ef81e5114a 0x28a06bc7ed0f2e)) (q (w 0x4464f89d101aa 0x2541bb40d58bb6 0x3544b7896712ee 0x1e5c34a867b003e) (w 0xb9c3d287ed06aa 0x20ba04ac0110b1e 0xc741a7811b1796 0x27445ca8c3b0ba6)))) (q (q (q (w 0x3560a088531966 0x13046058cc30d45 0x36e31c863d0c96 0x24ec06a893d0b0a) (w 0x14c15e80d7012a 0x1fb41aa802511d6 0x26c2c78d650052 0x1ad40f640958022)) (q (w 0x13342808baf0506 0x26c16587ca8137 0x359401288ea8137 0x96c09683b281ab) (w 0x2de41b28323063e 0x3141c088ed0e3e 0x1cec45689671306 0x1ec35886d71366))) (q (q (w 0x31615e87f10daa 0x9404a80d500a6 0x240a029c025127e 0x31649f88eb018a) (w 0x330c5c986111a6d 0x1a426c86470786 0x51406380fe81ab 0x14645948b110a5e)) (q (w 0x2c440f640c789b2 0x53c42f804501af 0x354063814100d2 0xa40bc84b508be) (w 0x11600880531aca 0x1a611081df019d 0x1fe26c889b00fd 0x309409680690611))))) (q (q (q (q (w 0xc240238019057a 0x215200cc77d1586 0x13a4264404789e2 0xe5c1f1863d0c72) (w 0x1cd43e3876f19b6 0x91c001859905d2 0x9740f082450c72 0x2de415e86890b0a)) (q (w 0x3ac3f887ed06aa 0x102001cac301da 0x3ac0f0804904ba 0x5e00b8b790d12) (w 0x5da020c1e502ad 0x23e444888f70122 0x39a024c58d08be 0x1a61f583f7014a))) (q (q (w 0x2b0c5288ddd1a95 0x2463f886d502f2 0x2a7a063c4db0375 0x14b429884c118e6) (w 0x31e06387390892 0x18f432584c10185 0xaf453880cf8c72 0x1fb41aa886f10fa)) (q (w 0x192c538863881c3 0x1d5c0138b1910fa 0x31a073c7ed06aa 0x30f434e40c798de) (w 0x26cc3ee854f0712 0x29c4550888881e3 0x7a07ac86f10fa 0x2bd400f40f9850a)))) (q (q (q (w 0x3fe13f801e81f7 0x7a082cc9f003d 0x2d400f40938126 0x426128801e816b) (w 0x7a085cac1003d 0x1f400f40f381e6 0x196032801e80fb 0x7a072c0e5003d)) (q (w 0x44440401f807e 0x4e40f9403f9b36 0xb64103820506fa 0x2b9c29a836306d2) (w 0x1cec02b8a2f1382 0x19443b87ff00aa 0x21c443d8867010a 0xa5202bc2bd0c0a))) (q (q (w 0x1cec090805507ae 0x15c0c989b30d12 0x21bc2c785f10482 0x27b4438887d110a) (w 0x181417e8d9b0022 0x2c740304057807e 0x21e40d987ff0232 0x15402c860510e2)) (q (w 0xfc02b89b30e76 0x366c0088871110a 0xe0400a811a80ab 0x545484057910e) (w 0x16644383810f56 0x21c44f6805500ad 0x366c00882fd10de 0x122c615405595c6))))))) (q (q (q (q (q (q (w 0x21c409b888080af 0x44438886f023e 0x6d2030c2fd1b36 0x15fc46884b709e2) (w 0x33040304065832a 0x2dc202acae300aa 0x15602a8d9b0022 0x163c5b2871500d1)) (q (w 0x43600b818080c3 0x1e62087cd9b1231 0x466348868f1552 0x23ea030c06100a9) (w 0x4766cd886f012a 0x4be2cc85930c71 0xc740ac86ff0e51 0x28fc571811910e2))) (q (q (w 0x1a2a099c2bd0b1e 0xb8c3258b191192 0x309407185010982 0x240c15e8119063a) (w 0x1fb41aa86b10e4e 0x21ba030c06100aa 0x1840c2413795c6 0x2c6c561406180aa)) (q (w 0x92c086413996fa 0x98c1bd80ed0d8e 0x275c2ad81010d2e 0x1fb41aa812f0d62) (w 0xd44c1410d857a 0xd54097810f027f 0xaf403085db0fda 0x2b0a0a2c0151206)))) (q (q (q (w 0x221c6a28d59002e 0x275c1aa812f006a 0x5e15e86b10fda 0x1fb41aa812f027d) (w 0x257c0c8413f857a 0x24c3f1884d0242 0x23f4448801f0196 0x110c6cd88f31212)) (q (w 0x243c206803a8197 0x21c4488802d0297 0x24c508402d9b36 0x5044328005084a) (w 0x2841b84153910e 0x54c1c088ed1102 0x260a050c9b30e76 0x19041b8415580c2))) (q (q (w 0x26cc39d88ed0702 0x18405081551102 0x2202050c903021e 0x28452181578052) (w 0x28608781451b36 0x20aa0acc1451485 0x243c19c82b101a6 0x34e2b18d9b123e)) (q (w 0xdc409a81ad18c5 0x5541c080a711da 0x28406989b30e76 0x5644818061028a) (w 0x18600a8ae31102 0x52a04cc09911a1 0xfd4007891f0772 0x184438813901c6))))) (q (q (q (q (w 0x366c479805508d6 0x2866cd891115c6 0x24c3f1895f0d3d 0x24242f785f9003e) (w 0x1846cd80850886 0x5b200fc9b30fba 0x774036868f05e6 0x62c33880dd13e2)) (q (w 0x1da41f58a811126 0x1bf46cd870501f6 0x1d5c01d81210626 0x122c38188f91212) (w 0x21bc00f8c310162 0x18402a88fb0b1e 0x11ac0688152803f 0x30c42ed8017006a))) (q (q (w 0xd5415e812f00c2 0x28400f80550fda 0x14ec52f401f95c6 0x1b64d987dd0e76) (w 0x18423580d10195 0x265a042c86f00aa 0x844300839104ce 0x1ee417284110926)) (q (w 0x21447c853b1856 0x176c0c5880316de 0x26cc3ee873b0cf6 0x366c47988fd1122) (w 0x18402a80d11212 0x7c47d8ae308d6 0x35640358ac2810b 0x34448f888702a6)))) (q (q (q (w 0x154030846b04aa 0xbc572406b9b36 0x17fc476828b063a 0x26cc39d806b005a) (w 0x7c02a806104aa 0xc34034401f810a 0x7e571801e805b 0x126c21c80ff0c51)) (q (w 0x2bac280406b8c0e 0x24c26685f703d2 0x3142042c0050886 0x1a42049c2371382) (w 0xe72050c02f1936 0x1846cd801f0316 0x21ba00fc06115d2 0x366c47d88f3004a))) (q (q (w 0xde43378b8a804b 0x1b641b18de304d6 0x181455987590482 0x36241f540cb9802) (w 0x1ac436b80cb0106 0x9415e858f1802 0x54030801f00aa 0x247c29d806281a7)) (q (w 0x2444438890f081a 0x9400b80639b36 0x163c06981930bb6 0x2b8c00a801f00c2) (w 0x376698811881a7 0x2c5415c80e51009 0x366c488890d10e2 0x1840698ae3003e)))))) (q (q (q (q (q (w 0x3cc43740e580aa 0x282079cae311f6 0x2b0c18e81211656 0x251443a805d11da) (w 0x134c4d9873b003e 0x35a02ec05500c2 0x2e22f800b03b2 0x35e0698ae305fa)) (q (w 0x3fe2ff824f1081 0x21041928bcb1665 0x4e64d9873b110e 0x92c02082ff073d) (w 0x1ec52a8131025a 0x207c191831f06e2 0x23b441b8821106a 0x3fc09c80a70702))) (q (q (w 0x1cec33d85db01ae 0x1ac436b89d71366 0x3cc02e87ed0f2e 0x2b8c26980e5003e) (w 0x106069805500c2 0x258c053800b1065 0x134c07280f30082 0x34c57182fd003e)) (q (w 0x21da005c05500c2 0x21bc443887900da 0x2c0c280e50052 0x34c571801f1b36) (w 0x1572005c01500aa 0x110425b8d8915c6 0x18409980830aee 0x1ac439388f30016)))) (q (q (q (w 0x366c00f87ed06aa 0x32c0c9404180aa 0x64c2b5804280bb 0x6fc3f140439b36) (w 0x59c1e6886f00f7 0x12dc5918803063a 0x1f7c2bd848b0956 0x366c02180830aee)) (q (w 0x7c03088f70b1e 0x26cc39d80410016 0x1fc43b286b113ae 0x1ec2bd404380aa) (w 0x37418e8139079a 0x26cc39d8d9b0232 0xd415e87ed06aa 0x10c15e812f00ba))) (q (q (w 0x1ac43f686d706aa 0x2c00f80550bb6 0x104030858f01f6 0x7e030800b1836) (w 0x2e00f8cc10015 0x4440401f804e 0xd65718d9b0016 0xdec10f81df0291)) (q (w 0x46c080853506fa 0xd5409786b10e4e 0x162020c2bd0fda 0xe9c54440439542) (w 0x156095810b1b7a 0x1cec32b8a8f018d 0x221c0218a0f0df6 0xbf4442873300aa))))) (q (q (q (q (w 0x10e43c82bd10e2 0x80c12081a50635 0x28bc4e089eb06c6 0xf7c39d80e31ac2) (w 0x210c1bf88af0396 0xbf444287330086 0x10e00a82bd10e2 0x156095810b01f9)) (q (w 0x13ac28a845d0125 0x1bec0668a910e76 0x221c5508a0f0702 0x176c278881f00aa) (w 0x320a02ac2bd110a 0x1c2c389816503de 0x27044f5801d0192 0x1cec0948127145e))) (q (q (w 0xdfc45781cb07be 0x166c2ed80551086 0x19415e8867110a 0x1ccc43788710086) (w 0x2c00082fd110a 0xd657180351b36 0x366c0008ae30f85 0x2a000c0350016)) (q (w 0xd60008d9b0156 0x67c07486ff1055 0xaf40008035081a 0x21a01acd9b11e6) (w 0x28fc5498035063a 0x2c0008d9b1792 0x431880ba806b 0x366c47982bd0016)))) (q (q (q (w 0x15661e86388087 0x10c01a40598c62 0x25201acd9b10e2 0x10e0058d9b004e) (w 0x166c021804110dd 0x2a2202ec00b006a 0x17418e8043010e 0x40058bc9147e)) (q (w 0xe40514043806a 0xe600580011b36 0x25c01b8ca30165 0x182c21e810915aa) (w 0x160c000800b0072 0x1762cd8040806f 0x272021c0370085 0x1860058d9b004e))) (q (q (w 0xb841f5866d1689 0x1ee5b983ea80cb 0xd601a804300c1 0x2202021c3250081) (w 0x2e541a54035806a 0x2c0008bc9147e 0x2442043c035006e 0x21e40438d9b00c2)) (q (w 0x2dac4a84035806a 0xd42e1812b0216 0xe201ac00b0002 0x46cd80ab0b06) (w 0xb8403d40398016 0x54571803480c3 0x1ee6cd80aa806b 0x2fe451980810b6d)))))))) (q (q (q (q (q (q (q (w 0x365e48b95001a 0x28c456a8bc915dd 0x28fc03d800d0c16 0x19b45a183ea801b) (w 0x1a4411d8577045e 0x50c1d5407b8b96 0x1ec595886b006e 0x2e540068d9b17ee)) (q (w 0xde000800b006a 0xdc651843d0071 0xe65ca8bf6806f 0x2c000803700c1) (w 0x366c08d855c80c3 0x9c67e8691063a 0x38541bc85cb006e 0x1840fe886b0756))) (q (q (w 0x401a800d0072 0x3600a8d9b0016 0x2c000803700ca 0xdc4f48ca2806f) (w 0x2d3a006c035001a 0x36443b58a9b0182 0x2c1f58105001a 0x16dc0e783eb0ce2)) (q (w 0x2fa45e480f915de 0xd6005800d0002 0xcc4348a9f03cd 0x170c29085af0062) (w 0x2c0068001006a 0x2a7c6c881e88063 0x10f451885310ba2 0x18f2018c00b0062)))) (q (q (q (w 0xd5415e8689187e 0x14c43740338fda 0xd66cd88f311f6 0x160c12085ed0065) (w 0x3404d80308067 0xd201bc0010016 0x240a01ccd9b078a 0x10f401885f50066)) (q (w 0x2b8c01a4033806e 0xd5431e82bd006b 0x546ef84c10fda 0x2c0198a8b1986) (w 0xdc0188583001a 0x331c6e98ad28063 0x2c00080370062 0x366c00b89188063))) (q (q (w 0x2b8c00689030bb6 0xe2019c0150062 0x102c5a94037803e 0xda030c0b10916) (w 0x15c05a403795c6 0x244448f890f0aba 0x2c2ed8d9b002e 0x7c018800d0002)) (q (w 0xf6c3e54017806e 0x2b8c00b40318b86 0x2b8c01885aa802f 0xcc0068d9b002e) (w 0x254200bc0010016 0xc666480f7068e 0xd448c85db027d 0xce6cd800d003e))))) (q (q (q (q (w 0x40198dcd1c11 0x5e00a80170016 0x262019c0471061 0x19a01acae31b36) (w 0x15ec0e6859b0086 0xd5409780d8806f 0x1fb402089970dae 0xdc3f182bd0d62)) (q (w 0x166c2ed8d9b1206 0x43c00b800d0016 0x1dc5c68b46806f 0x160c674866a8087) (w 0xe6c6b187e30466 0x10c4388b13037e 0x247c4868805057a 0x7c17e8d9b11e6))) (q (q (w 0x1f2c5d28bcd0c96 0x12dc664831d0af6 0x2c2e1800d0aee 0x10e00b80370002) (w 0xac0ce80071125 0x17a42f3852d1bb2 0x2f24117804f03b6 0x38245af89510062)) (q (w 0x1e6648d9b0816 0x10c003831d00b9 0x15dc25b8d9b17de 0x332417b87cb09ee) (w 0x345d2857b179a 0x7c01b85c3002e 0x1e571800b0002 0x1e0038cc1002d)))) (q (q (q (w 0x7c6cd804512b9 0x2c00385db013e 0x365718d9b1232 0x4006807f00a1) (w 0x3600a80070016 0x198c1f584170115 0x37c12689ab0042 0x1c2c5800d0b86)) (q (w 0x617e800b0002 0x292003c03f01c2 0x1dc2005c3f50806 0x2e002800b029e) (w 0x245c51680bf0005 0x46cd89151222 0x196406d40038d2a 0x366c003800300a6))) (q (q (w 0xe415e87ed06aa 0xbf4062400d8002 0x366c00689191102 0x2f9c31c400b8016) (w 0x1fb41aa82bd0b0a 0x4941e38b78801b 0x25bc4bb83770c82 0x4bc53987a5115a)) (q (w 0x43f68355057a 0x39c33d86950006 0x240c15e800b007e 0x2b408740178002) (w 0x220400b800b05fa 0x1c0148002802f 0x18a003c0391b36 0x5c01c800702ae)))))) (q (q (q (q (q (w 0x2b8c00a8d9b0016 0x21fc6c38010800f 0x2b8c00380011b36 0x5e2c2896e8017) (w 0xd5406d81c712dd 0x240c15e80010fda 0xc940a080ae803f 0x2a82010c04110fa)) (q (w 0x2de2015cd9b0022 0x19541128013029a 0x6641c088ed020e 0x22b44c1888106ee) (w 0x1cec01085850c72 0x1c53987a51366 0x1fb41aa82bd025e 0x7c08780b7000a))) (q (q (w 0x1657189030002 0x246405b8017019d 0xac15e87ed06aa 0x246405b80170c72) (w 0x43f683551b36 0x1400f8903057a 0x1d5c58c400595c6 0x44009c6390c96)) (q (w 0xd546cd8871145a 0x3200fc0010fda 0x84005803f0eae 0x140038ae3003e) (w 0x2472005c903057a 0x28b460f80130c9a 0x363f68355123e 0x161431c80130055)))) (q (q (q (w 0x2dc3f683550042 0x1c00282bd001a 0x40058d9b05fa 0xfa002cae31206) (w 0x18e4260864b0186 0xaf44bb80170c7a 0x240c00287ed06aa 0x1f4c5b840058002)) (q (w 0x30a005c9b30e76 0x2b8c002400d8c96 0x146608006800b 0x1e00880f4800b) (w 0x4e0088ae301e9 0x366c0118ae313d9 0x5e2cd804105fa 0x6200fcc3d0d35))) (q (q (w 0x22043588727057a 0xb8c260850101c6 0xc7415e868f0c96 0x240c08780170082) (w 0x5457180050b36 0x366c0088136800b 0x860088e128033 0x8e6cd801115fd)) (q (w 0x612010cd9b0041 0x112010c021000a 0x117c0a5402b9b36 0x844c140379b36) (w 0xdc422f86408073 0xbf401c838111da 0x16340878903000a 0x384c00089b30e76))))) (q (q (q (q (w 0x384a01cc027000b 0x43c00280390056 0x5c2002c01512ba 0x43c00289030282) (w 0x4e4053883a8057 0x43c01088810056 0x146608ae31206 0x1b1c37080ee800b)) (q (w 0x366c008800b06fa 0x1ac439389eb003a 0x2e400a82bd0fea 0x19442c282050c7a) (w 0x219c43f87c110fa 0xbf44f687f510f6 0x1c9c4f587ed06aa 0x4444280010d62))) (q (q (w 0x6415e80231b36 0x8600a8016803b 0x6e412785130221 0x140118021003a) (w 0xbf44f688790032 0x2b8c6cd8011110a 0xde456887c0803b 0x44000800b002e)) (q (w 0x6415e80231b36 0x2e571801d1982 0x38c2f183590fe9 0x21d40a3815d1742) (w 0x210c2fc8a6500d2 0x195c14586a91892 0x4043d2837906fe 0xbf45398421011a)))) (q (q (q (w 0x21e44f6887f110a 0x4400082fd10de 0x2c00280231b36 0x108200bc01515c6) (w 0x8c6cd8011043a 0x1417e80170016 0x112005c01515c6 0x2c002886f011e)) (q (w 0x2b8c47d8d9b11e6 0x23cc047811c802f 0x2b8c00580051b36 0x417e858d0206) (w 0x4f200bc0170016 0x2b8c0c74019817a 0x5c005812b0006 0x4344ad4003800a))) (q (q (w 0x1040ef8205024a 0x1e9435887270a6a 0xd5415e812f14e6 0xb1c007401d8fda) (w 0x22a44ad80d9012a 0x4bc35886d71b36 0x743f68355057a 0x19ec00b812b1bda)) (q (w 0x400286950016 0x8608b83a2801f 0x1ac436b85850096 0xd5415e812f0f2e) (w 0x252015c3230fda 0x37b46cd8959011e 0x14005867b0256 0x1d3420740398006))))))) (q (q (q (q (q (q (w 0xac66d81df0f92 0xc8c00780390b0a 0x46f6801d063e 0x1e5c33d812b0d2a) (w 0x2c00287ed06aa 0xe0018017057a 0x1b5c2c2806f0041 0x29cc3d287970d62)) (q (w 0x1fb41aa82bd025e 0x2b8c001400f8646 0x417e858d0206 0xc7434640038016) (w 0x2544101866f0a6a 0x4ac2c88bc90b62 0x4001803d0b86 0x1400b86b10e4e))) (q (q (w 0x2bb422040038016 0x23cc00bc11b06f2 0x1400580031b36 0x265c1c7884c8043) (w 0x684414828d09e2 0x23fc01083250746 0x224447e88f31602 0x19ec34a80011b36)) (q (w 0x1fb41aa87970006 0x302431e40218016 0xd540008d9b145a 0x309407182bd0fda) (w 0x5c01086b10e4e 0x5e0058003000a 0xc740018a4f0009 0x1634081800b002e)))) (q (q (q (w 0xe005800105fa 0xc2e1803105d5 0x1409582fd1b36 0xc3a001c0150016) (w 0x4a005c91d1b8a 0xc3f683551b36 0x1cc02640138002 0x1fd200bc6b113ae)) (q (w 0x81c0648247057e 0x7cc36387a3081e 0xf341c683910ffa 0x1fb43cb89b30e76) (w 0x103c00d81148043 0xafc18082ff0306 0x5c010831d00b2 0x940c5880316de))) (q (q (w 0x275c4d9873b10de 0x19ec3f687970d62 0x23f444880050026 0x2c046cd88f31202) (w 0xc48488ff0002 0x2e34612401b95c6 0x2b0c09684c8804b 0x7cc07483390e9e)) (q (w 0x1304012822b066e 0x194c32a81070c7a 0x2454516891f10e2 0x1c9c44a8917061e) (w 0x29cc3d287970d62 0xd5415e812f0cf6 0x7444340258fda 0x764d9873b11da))))) (q (q (q (q (w 0x3e45c800f12e9 0x1b407880190c79 0x97c43c887d14e2 0x7cc36382910dda) (w 0x2de41b281e104b6 0x3c1c085ff0e3e 0x7418e831f0646 0x1b5c4eb8025016e)) (q (w 0xaf4097867b0d62 0x49200cc7ed06aa 0x1cec47680411172 0x4bc53987a51366) (w 0x763f68355057a 0x366c00d8ae30031 0x5400980010006 0xbf40068c1e8027))) (q (q (w 0xd45788024801b 0x18f400584c1001a 0x366c4798a2d057a 0xc3f683550026) (w 0x5c010400b8002 0x15ec0e8880316de 0x26cc39d83cd0fc6 0x448088fd1122)) (q (w 0x4433d80031212 0x2ba4009400d9b36 0xc0402c4019800a 0x13c400c8cfb0122) (w 0x3418e83251052 0x4c6cd886f0022 0x23fc0008b010016 0x366c003400d95c6)))) (q (q (q (w 0x1f02003c0010006 0x1b1c148825f187a 0x17fc1b281e104b6 0xc8c00783810e3e) (w 0x19ec00e831d063e 0x1b5c4eb8d9b000e 0x4bc00580b70d62 0x1fb41aa800d057a)) (q (w 0x330457180010006 0x85c01d40078026 0x87c22f81f311f2 0xbf43fa830301da) (w 0x224435887270b1a 0xe34080800711fa 0x26cc39d83cd0722 0x23cc00189090002))) (q (q (w 0x3ac364400b9b36 0x26cc39d8b6f00ea 0x8140248306801b 0x3440182910316) (w 0x4041c683910016 0x1cec00382fd079a 0x435887271366 0x23fc47988fd1122)) (q (w 0x146cd80031212 0x184c2a28a808017 0x20a4017899f0e06 0x2c18e88f3064a) (w 0x44002800711f6 0x117c02f400b9b36 0xbf4008800b001b 0x1c000858d000a)))))) (q (q (q (q (q (w 0x4dc47d8d9b11e6 0xfbc03a88028017 0x1f8c2bd84f103a2 0x26cc39d8007079a) (w 0x3e6cd88f30006 0x4e18e802f0881 0x366c0038011001e 0x2e0058137000a)) (q (w 0x244448f803710e1 0x1c2c682fd1b36 0x47a007c0010006 0xc17e8d9b0022) (w 0x151430988ba8033 0x2ef402f899f0037 0xa2c07187cf08be 0x163417e81010d2e))) (q (q (w 0x1400580070002 0x1c0c00d401d8006 0xbc00180a10936 0xc740068007000a) (w 0xbf44b18139003a 0x1c000858d0006 0x2c002800f0032 0x18a42fc801e801b)) (q (w 0x26cc3ee80a10936 0x1d7c1f5401b863a 0x1f9434885cd0a62 0x146cd801b0052) (w 0xc742ff828b000e 0x23b41c083710242 0x3400589b30e76 0x36005800f0032)))) (q (q (q (w 0x21e4036845f10ed 0x3c00c800d110e 0xc003858d05fa 0x12006c00b0002) (w 0x117c044400f95d2 0xbf46cd8871001e 0x3e00380010b1a 0x6e09c84f110c9)) (q (w 0x1c2c682fd08bd 0xdc409a80330002 0x6c1c080a711da 0xc4d9873b0282) (w 0x23b200dc00b001e 0x6400d88870026 0x1cec003800d001e 0x1400580031366))) (q (q (w 0x21ba003c01515c6 0x2b8c6cd80110032 0x14d2005c0150046 0x1644290820300f2) (w 0x3e3588727001b 0x2b8c06a8dd70ab9 0x3c17e80270276 0x14003800b11e6)) (q (w 0x3e00a8d9b0002 0x34404840b0c35 0x1c00585c3001e 0x366c47986b10e4e) (w 0x360008003000a 0xa2c0718ad30ed5 0x1c9c0068101060e 0x164429082030d62))))) (q (q (q (q (w 0x2c00380050002 0xc47d806100f2 0x3e003800b000a 0x166c00780790081) (w 0x2c0038005001a 0xa2c09d400f802a 0x2c00380050202 0x1c0058079001a)) (q (w 0x3600a800f000a 0xf846b1811300b5 0x102c2e18cc91596 0xbf46cd85910af6) (w 0xc003800d0016 0x22a000c0050002 0x2c00089fd0576 0x60068005000e))) (q (q (w 0xe0008d6510d9 0x166b2800111d5 0xfd428084d1111d 0x21447080a901c6) (w 0x163c3b488d911e2 0x11ac068808307d6 0x366c008806b0002 0xfe42fb4007800a)) (q (w 0x1c03882870c66 0x34447883810b1e 0x14436801108d6 0x238c6cd88db11b2) (w 0x44035802d0002 0x40028d9b10da 0x1c5748004800f 0x34403e400795c6)))) (q (q (q (w 0x236c002846b0017 0x1c00088d91b36 0x3600885be800f 0x1e0008d9b000e) (w 0x17ec21982b70eb5 0x41c5fd85e506c6 0x3c1af8054801f 0x1adc18e8225026a)) (q (w 0xd543d28a1d0702 0x1cec47883b50dae 0x1ac43f68a73002e 0x236c56f89b301a2) (w 0x23a4472888d11b2 0x366c008800111ce 0x1adc25a8ab0801f 0x2004007810311e2))) (q (q (w 0x1423580110316 0x23a446c8d9b11b6 0x16fc00380010b1a 0x2c00640078002) (w 0x366c46d800508d6 0x3594003800111b2 0x3862002c00107a6 0x12d2003c0011b36)) (q (w 0x359401488e300a6 0x1c00280011b36 0xb6c1ba82908017 0x2cb44eb825b044a) (w 0x1ac40a8811b132e 0x237c425812306fe 0x446c888d11ca 0x2c000852b000a))))))))) (w 0x240018d65000e 0xdb315c6 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h55 h56 h59 h61 h95 h97 h107 h108 h110 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3901,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R u107 Z1789 107),(R Z2776 u56 56)⟩,⟨⟨Z330,(R Z3977 u56 56),Z330,Z330⟩,(R u95 Z1160 95),(R (R Z2005 u111 111) u119 119),(R Z3092 u59 59)⟩,⟨⟨(R u107 Z554 107),Z4060,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1344,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3491⟩,⟨⟨(R Z748 u31 31),(R Z4163 u56 56),(R Z748 u31 31),(R Z748 u31 31)⟩,Z1504,(R (R (R Z2487 u108 108) u110 110) u128 128),Z3739⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3920,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z972 18),(R Z1850 u108 108),Z2898⟩,⟨⟨Z391,Z3999,Z391,Z391⟩,Z1218,Z2043,Z3221⟩,⟨⟨Z618,Z4079,Z618,Z618⟩,Z1398,Z2294,Z3574⟩,⟨Z783,Z1539,(R (R Z2615 u55 55) u59 59),Z3799⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3939,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1023,Z1888,Z2948⟩,⟨⟨(R u65 Z434 65),(R Z4019 u23 23),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1254,Z2064,Z3318⟩,⟨⟨Z645,Z4111,Z645,Z645⟩,Z1430,Z2336,Z3617⟩,⟨Z808,(R u127 (R u95 Z1599 95) 127),(R Z2673 u56 56),Z3839⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3958,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1083 18),(R u98 Z1937 98),Z2992⟩,⟨⟨(R Z510 u66 66),Z4040,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1299 18),(R Z2115 u97 97),Z3422⟩,⟨⟨Z671,Z4139,Z671,Z671⟩,(R Z1468 u31 31),(R u63 Z2402 63),Z3683⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1669 1) 34),(R (R Z2722 u55 55) u61 61),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3906,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z938 u23 23),(R Z1795 u97 97),Z2783⟩,⟨⟨Z336,(R Z3981 u23 23),Z336,Z336⟩,(R Z1178 u119 119),(R (R Z2010 u111 111) u119 119),Z3112⟩,⟨⟨Z559,Z4064,Z559,Z559⟩,(R (R Z1367 u31 31) u59 59),Z2235,Z3498⟩,⟨⟨(R u95 Z753 95),Z4167,(R u95 Z753 95),(R u95 Z753 95)⟩,Z1510,Z2513,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3924,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z983 18),Z1860,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z401,Z4007,Z401,Z401⟩,Z1227,Z2047,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨Z626,Z4091,Z626,Z626⟩,Z1403,(R Z2302 u61 61),Z3582⟩,⟨Z787,Z1546,Z2623,Z3806⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3943 u23 23),(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1046 u23 23),Z1898,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z446 65),(R Z4025 u23 23),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1265,(R Z2086 u43 43),Z3324⟩,⟨⟨Z652,Z4125,Z652,Z652⟩,Z1437,Z2342,Z3632⟩,⟨Z814,Z1618,Z2681,Z3847⟩⟩,⟨⟨⟨Z287,Z3962,Z287,Z287⟩,(R u18 Z1094 18),(R Z1955 u110 110),Z2998⟩,⟨⟨Z518,Z4045,Z518,Z518⟩,(R u18 Z1306 18),(R u34 Z2125 34),Z3439⟩,⟨⟨Z703,Z4147,Z703,Z703⟩,(R (R Z1473 u31 31) u61 61),Z2450,Z3690⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1739 98),Z2733,Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3912,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z953,(R u34 Z1810 34),Z2794⟩,⟨⟨Z344,Z3985,Z344,Z344⟩,(R (R Z1205 u23 23) u56 56),Z2020,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z593,Z4070,Z593,Z593⟩,(R u95 Z1373 95),Z2241,Z3521⟩,⟨(R u95 Z767 95),Z1515,(R (R Z2539 u97 97) u114 114),Z3764⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3930,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1000 82),Z1872,Z2920⟩,⟨⟨Z406,Z4011,Z406,Z406⟩,Z1235,Z2054,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z632,Z4099,Z632,Z632⟩,Z1412,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3595⟩,⟨Z792,(R u127 (R u95 Z1586 95) 127),(R (R Z2642 u119 119) u123 123),Z3813⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3947,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1065,Z1905,Z2969⟩,⟨⟨(R u65 Z452 65),(R (R Z4030 u23 23) u56 56),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1277,(R u107 Z2094 107),Z3333⟩,⟨⟨Z659,Z4130,Z659,Z659⟩,Z1441,Z2349,Z3639⟩,⟨Z818,(R Z1631 u31 31),Z2692,Z3858⟩⟩,⟨⟨⟨Z300,Z3966,Z300,Z300⟩,(R u82 Z1109 82),(R Z1979 u55 55),Z3007⟩,⟨⟨(R Z536 u43 43),Z4049,(R Z536 u43 43),(R Z536 u43 43)⟩,(R u82 Z1323 82),(R u34 Z2137 34),Z3460⟩,⟨⟨(R Z720 u110 110),Z4155,(R Z720 u110 110),(R Z720 u110 110)⟩,(R u95 Z1484 95),Z2459,Z3704⟩,⟨(R u18 Z894 18),Z1765,(R (R Z2748 u119 119) u125 125),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3916,(R u1 Z100 1),(R u1 Z100 1)⟩,Z967,(R u98 Z1828 98),(R Z2802 u114 114)⟩,⟨⟨Z348,Z3993,Z348,Z348⟩,Z1214,Z2039,(R Z3198 u61 61)⟩,⟨⟨(R Z614 u108 108),(R Z4075 u56 56),(R Z614 u108 108),(R Z614 u108 108)⟩,(R u95 Z1384 95),Z2276,Z3559⟩,⟨Z779,Z1530,(R u34 (R u18 Z2561 18) 34),Z3789⟩⟩,⟨⟨⟨Z174,Z3935,Z174,Z174⟩,(R u82 Z1010 82),Z1881,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z421 1),Z4015,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1245,Z2058,(R u63 Z3270 63)⟩,⟨⟨Z638,Z4106,Z638,Z638⟩,Z1424,Z2331,Z3613⟩,⟨Z796,(R u127 (R u95 Z1594 95) 127),Z2647,Z3830⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3953,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1076,(R u34 Z1917 34),Z2978⟩,⟨⟨Z497,Z4034,Z497,Z497⟩,Z1288,(R u107 Z2102 107),Z3341⟩,⟨⟨Z665,Z4135,Z665,Z665⟩,Z1452,(R u63 Z2390 63),Z3651⟩,⟨Z823,(R Z1658 u128 128),(R Z2699 u114 114),Z3866⟩⟩,⟨⟨⟨Z315,Z3972,Z315,Z315⟩,(R u82 Z1120 82),(R Z1984 u55 55),(R Z3017 u114 114)⟩,⟨⟨Z546,Z4055,Z546,Z546⟩,(R u82 Z1332 82),(R (R Z2166 u108 108) u110 110),Z3465⟩,⟨⟨Z724,Z4159,Z724,Z724⟩,Z1500,(R (R (R Z2483 u108 108) u110 110) u111 111),Z3733⟩,⟨(R u82 Z903 82),Z1778,Z2753,Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3902,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z917,(R u107 Z1790 107),(R Z2779 u56 56)⟩,⟨⟨Z331,Z3978,Z331,Z331⟩,(R u95 Z1163 95),(R Z2006 u111 111),(R Z3093 u59 59)⟩,⟨⟨(R u107 Z556 107),(R Z4061 u56 56),(R u107 Z556 107),(R u107 Z556 107)⟩,(R (R Z1363 u31 31) u59 59),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3493⟩,⟨⟨(R Z749 u31 31),(R Z4164 u56 56),(R Z749 u31 31),(R Z749 u31 31)⟩,Z1506,Z2488,Z3745⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3921,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z974 18),Z1852,Z2904⟩,⟨⟨Z394,Z4000,Z394,Z394⟩,Z1223,Z2044,(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨Z621,Z4083,Z621,Z621⟩,Z1399,(R Z2297 u61 61),Z3575⟩,⟨Z784,Z1541,(R (R Z2616 u55 55) u59 59),Z3800⟩⟩,⟨⟨⟨Z194,Z3940,Z194,Z194⟩,Z1032,Z1892,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z437 65),(R Z4020 u23 23),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1256,Z2070,Z3319⟩,⟨⟨Z648,Z4112,Z648,Z648⟩,Z1432,Z2338,Z3618⟩,⟨Z810,(R u95 Z1600 95),Z2678,Z3840⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3959,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1087 18),(R u98 Z1938 98),Z2994⟩,⟨⟨Z512,Z4041,Z512,Z512⟩,(R u18 Z1302 18),Z2117,Z3424⟩,⟨⟨Z694,Z4140,Z694,Z694⟩,(R (R Z1469 u31 31) u61 61),Z2435,Z3684⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R Z1729 u2 2) 34),(R (R Z2724 u55 55) u61 61),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3908,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z940 u23 23),Z1799,Z2787⟩,⟨⟨Z340,(R Z3982 u23 23),Z340,Z340⟩,Z1182,Z2011,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z565,Z4065,Z565,Z565⟩,(R u95 Z1368 95),Z2236,Z3505⟩,⟨(R u95 Z756 95),Z1512,Z2525,Z3760⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3925,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z985 18),Z1866,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z403,Z4008,Z403,Z403⟩,Z1228,Z2051,(R (R Z3228 u110 110) u125 125)⟩,⟨⟨Z628,Z4093,Z628,Z628⟩,Z1404,Z2320,Z3589⟩,⟨Z789,Z1547,Z2624,Z3808⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3944,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1053,(R Z1900 u97 97),Z2965⟩,⟨⟨(R u65 Z447 65),(R Z4026 u23 23),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1268,(R Z2088 u43 43),Z3325⟩,⟨⟨Z653,Z4127,Z653,Z653⟩,Z1438,Z2343,Z3633⟩,⟨Z815,(R Z1628 u31 31),Z2682,Z3848⟩⟩,⟨⟨⟨Z288,(R Z3963 u23 23),Z288,Z288⟩,(R u82 Z1103 82),Z1958,Z3001⟩,⟨⟨Z524,(R Z4046 u56 56),Z524,Z524⟩,(R u82 Z1316 82),(R u34 Z2128 34),Z3445⟩,⟨⟨Z709,Z4149,Z709,Z709⟩,(R u95 Z1474 95),Z2453,Z3692⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2736,Z3882⟩⟩⟩,⟨⟨⟨⟨Z88,Z3913,Z88,Z88⟩,Z961,(R u34 Z1811 34),Z2795⟩,⟨⟨Z345,Z3986,Z345,Z345⟩,Z1210,Z2026,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z597,Z4071,Z597,Z597⟩,Z1375,Z2242,Z3524⟩,⟨(R Z772 u111 111),Z1516,(R u34 (R u18 Z2551 18) 34),Z3773⟩⟩,⟨⟨⟨Z139,Z3931,Z139,Z139⟩,(R u82 Z1007 82),Z1874,Z2922⟩,⟨⟨(R u1 Z408 1),Z4012,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1236,Z2055,(R u63 Z3265 63)⟩,⟨⟨Z633,Z4101,Z633,Z633⟩,Z1413,(R (R Z2327 u110 110) u125 125),Z3596⟩,⟨Z793,(R u127 (R u95 Z1588 95) 127),(R Z2643 u119 119),Z3816⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3949,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1069,(R u34 Z1906 34),Z2971⟩,⟨⟨Z455,(R Z4031 u23 23),Z455,Z455⟩,Z1280,Z2096,Z3335⟩,⟨⟨Z660,Z4131,Z660,Z660⟩,Z1443,Z2351,Z3641⟩,⟨Z819,(R u95 Z1634 95),Z2693,Z3860⟩⟩,⟨⟨⟨Z302,Z3967,Z302,Z302⟩,(R u82 Z1113 82),Z1980,(R Z3013 u114 114)⟩,⟨⟨(R u107 Z542 107),Z4050,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u82 Z1325 82),(R u98 Z2151 98),Z3462⟩,⟨⟨(R Z721 u110 110),Z4156,(R Z721 u110 110),(R Z721 u110 110)⟩,(R u95 Z1487 95),Z2460,Z3706⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1768 u43 43),(R Z2749 u119 119),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3917,(R u1 Z101 1),(R u1 Z101 1)⟩,Z969,(R u98 Z1829 98),(R Z2804 u114 114)⟩,⟨⟨Z353,Z3994,Z353,Z353⟩,Z1215,Z2040,(R Z3199 u61 61)⟩,⟨⟨(R Z615 u108 108),Z4076,(R Z615 u108 108),(R Z615 u108 108)⟩,(R Z1391 u123 123),Z2281,Z3560⟩,⟨Z780,Z1533,Z2594,Z3793⟩⟩,⟨⟨⟨Z184,(R Z3936 u56 56),Z184,Z184⟩,(R u82 Z1011 82),Z1882,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z423 1),Z4016,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1247,Z2059,(R u63 Z3271 63)⟩,⟨⟨Z639,Z4108,Z639,Z639⟩,Z1427,Z2332,Z3614⟩,⟨Z797,(R u127 (R u95 Z1595 95) 127),Z2655,Z3833⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3955,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1077 18),(R u34 Z1918 34),Z2989⟩,⟨⟨Z498,Z4035,Z498,Z498⟩,(R u18 Z1290 18),(R u107 Z2103 107),Z3372⟩,⟨⟨Z667,Z4136,Z667,Z667⟩,Z1453,(R u63 Z2392 63),Z3665⟩,⟨Z824,(R u34 (R u1 Z1663 1) 34),Z2700,Z3868⟩⟩,⟨⟨⟨Z318,Z3973,Z318,Z318⟩,(R u82 Z1121 82),Z1985,Z3071⟩,⟨⟨(R u107 Z547 107),Z4056,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u82 Z1334 82),(R u107 Z2211 107),Z3467⟩,⟨⟨Z726,Z4160,Z726,Z726⟩,Z1501,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3735⟩,⟨(R u82 Z906 82),Z1779,Z2761,Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3903,(R u65 Z24 65),(R u65 Z24 65)⟩,Z926,Z1791,Z2781⟩,⟨⟨Z333,Z3979,Z333,Z333⟩,(R u95 Z1166 95),(R (R Z2008 u111 111) u119 119),(R Z3094 u59 59)⟩,⟨⟨(R u107 Z557 107),Z4062,(R u107 Z557 107),(R u107 Z557 107)⟩,(R (R Z1364 u31 31) u59 59),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3495⟩,⟨⟨(R Z750 u31 31),Z4165,(R Z750 u31 31),(R Z750 u31 31)⟩,Z1507,Z2499,Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3922 u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z981 18),Z1854,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z398,Z4005,Z398,Z398⟩,Z1224,Z2045,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z622,Z4085,Z622,Z622⟩,Z1400,(R Z2299 u61 61),Z3578⟩,⟨Z785,Z1542,(R (R Z2619 u55 55) u59 59),Z3803⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3941,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1043,Z1893,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z441 65),(R Z4022 u23 23),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1259,Z2074,Z3321⟩,⟨⟨Z650,Z4113,Z650,Z650⟩,Z1433,Z2339,Z3619⟩,⟨Z812,Z1606,Z2679,Z3841⟩⟩,⟨⟨⟨Z275,Z3960,Z275,Z275⟩,(R u18 Z1088 18),(R u98 Z1943 98),Z2995⟩,⟨⟨Z513,Z4042,Z513,Z513⟩,(R u18 Z1303 18),(R u34 Z2119 34),Z3427⟩,⟨⟨Z695,Z4143,Z695,Z695⟩,(R (R Z1470 u31 31) u61 61),Z2446,Z3686⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1735 98),(R (R Z2726 u55 55) u61 61),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3909,(R u65 Z29 65),(R u65 Z29 65)⟩,Z950,(R u34 Z1801 34),Z2788⟩,⟨⟨Z341,Z3983,Z341,Z341⟩,Z1196,Z2013,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z588,Z4067,Z588,Z588⟩,Z1370,Z2239,Z3506⟩,⟨(R u95 Z758 95),Z1513,(R (R Z2537 u97 97) u114 114),Z3762⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3926,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z997 82),Z1867,(R Z2911 u128 128)⟩,⟨⟨Z404,(R Z4009 u56 56),Z404,Z404⟩,Z1229,Z2052,(R (R Z3229 u110 110) u128 128)⟩,⟨⟨Z630,(R Z4095 u56 56),Z630,Z630⟩,Z1406,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3591⟩,⟨Z790,Z1548,Z2630,Z3809⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3945,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1058,(R Z1901 u97 97),Z2966⟩,⟨⟨(R u65 Z449 65),(R Z4028 u23 23),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1271,(R u107 Z2091 107),Z3327⟩,⟨⟨Z654,Z4128,Z654,Z654⟩,Z1439,Z2344,Z3635⟩,⟨Z816,(R Z1629 u31 31),Z2690,Z3849⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3964,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1107 82),Z1959,Z3003⟩,⟨⟨Z529,Z4047,Z529,Z529⟩,(R u82 Z1319 82),(R u34 Z2131 34),Z3447⟩,⟨⟨Z718,Z4151,Z718,Z718⟩,Z1478,Z2456,Z3697⟩,⟨(R u82 (R u65 Z866 65) 82),Z1746,Z2745,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3914 u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,Z962,(R u34 Z1813 34),(R Z2800 u114 114)⟩,⟨⟨Z346,Z3987,Z346,Z346⟩,Z1211,Z2029,Z3177⟩,⟨⟨Z599,Z4073,Z599,Z599⟩,(R u95 Z1379 95),Z2243,Z3546⟩,⟨Z777,Z1525,(R u34 (R u18 Z2557 18) 34),Z3774⟩⟩,⟨⟨⟨Z159,Z3932,Z159,Z159⟩,(R u82 Z1008 82),Z1877,Z2932⟩,⟨⟨(R u1 Z411 1),Z4013,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1239,Z2056,(R u63 Z3267 63)⟩,⟨⟨Z634,Z4104,Z634,Z634⟩,Z1418,(R (R Z2328 u111 111) u125 125),Z3598⟩,⟨Z794,(R u127 (R u95 Z1589 95) 127),(R (R Z2645 u119 119) u123 123),Z3817⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3951,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1070,(R u34 Z1910 34),Z2972⟩,⟨⟨Z486,(R Z4032 u23 23),Z486,Z486⟩,Z1282,Z2097,Z3337⟩,⟨⟨Z663,Z4132,Z663,Z663⟩,Z1445,Z2354,Z3642⟩,⟨Z821,(R u95 Z1635 95),(R Z2696 u114 114),Z3861⟩⟩,⟨⟨⟨Z305,Z3969,Z305,Z305⟩,(R u82 Z1115 82),(R Z1982 u55 55),(R Z3015 u114 114)⟩,⟨⟨Z543,Z4051,Z543,Z543⟩,(R u82 Z1328 82),(R u98 Z2152 98),Z3463⟩,⟨⟨(R Z722 u110 110),Z4157,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1490,Z2461,Z3725⟩,⟨(R u82 Z901 82),(R Z1770 u43 43),(R (R Z2750 u119 119) u125 125),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3918,(R u1 Z102 1),(R u1 Z102 1)⟩,Z970,(R u98 Z1837 98),(R Z2805 u114 114)⟩,⟨⟨Z377,Z3997,Z377,Z377⟩,Z1216,Z2041,(R Z3200 u61 61)⟩,⟨⟨(R Z616 u108 108),Z4077,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1394,Z2283,Z3561⟩,⟨Z781,Z1535,Z2597,Z3794⟩⟩,⟨⟨⟨Z185,Z3937,Z185,Z185⟩,(R u82 Z1012 82),Z1886,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z424 1),(R Z4017 u23 23),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1248,Z2060,(R u63 Z3274 63)⟩,⟨⟨Z640,Z4109,Z640,Z640⟩,Z1428,Z2333,Z3615⟩,⟨Z804,(R u127 (R u95 Z1597 95) 127),Z2656,Z3835⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3956,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1081 18),(R u34 Z1922 34),Z2990⟩,⟨⟨Z504,Z4036,Z504,Z504⟩,(R u18 Z1293 18),(R u107 Z2106 107),Z3385⟩,⟨⟨Z668,(R Z4137 u56 56),Z668,Z668⟩,Z1455,(R u63 Z2396 63),Z3680⟩,⟨Z828,(R u34 (R u1 Z1666 1) 34),Z2706,Z3873⟩⟩,⟨⟨⟨(R Z323 u23 23),Z3975,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u95 Z1157 95),Z1988,Z3085⟩,⟨⟨(R u107 Z548 107),Z4057,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1341,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3488⟩,⟨⟨Z735,Z4161,Z735,Z735⟩,Z1502,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3737⟩,⟨(R u82 Z907 82),(R u107 Z1780 107),Z2762,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3904,(R u65 Z25 65),(R u65 Z25 65)⟩,Z937,(R u107 Z1792 107),Z2782⟩,⟨⟨Z335,Z3980,Z335,Z335⟩,(R u95 Z1169 95),(R (R Z2009 u111 111) u119 119),(R Z3096 u59 59)⟩,⟨⟨(R u107 Z558 107),Z4063,(R u107 Z558 107),(R u107 Z558 107)⟩,(R (R Z1366 u31 31) u59 59),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3496⟩,⟨⟨Z751,Z4166,Z751,Z751⟩,Z1509,Z2511,Z3758⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3923,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z982 18),Z1855,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z400,Z4006,Z400,Z400⟩,Z1226,Z2046,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨Z624,Z4087,Z624,Z624⟩,Z1401,(R Z2300 u61 61),Z3579⟩,⟨Z786,Z1545,(R (R Z2620 u55 55) u59 59),Z3805⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3942,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1044 u23 23),Z1894,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z443 65),(R Z4024 u23 23),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1260,Z2083,Z3323⟩,⟨⟨Z651,Z4124,Z651,Z651⟩,Z1436,Z2341,Z3620⟩,⟨Z813,Z1617,Z2680,Z3842⟩⟩,⟨⟨⟨Z281,Z3961,Z281,Z281⟩,(R u18 Z1089 18),(R u98 Z1944 98),Z2997⟩,⟨⟨Z517,Z4044,Z517,Z517⟩,(R u18 Z1305 18),(R u34 Z2122 34),Z3432⟩,⟨⟨Z700,(R Z4145 u56 56),Z700,Z700⟩,(R (R Z1471 u31 31) u61 61),Z2448,Z3688⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1736 98),Z2732,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3910,(R u65 Z31 65),(R u65 Z31 65)⟩,Z952,(R u34 Z1802 34),Z2793⟩,⟨⟨Z342,Z3984,Z342,Z342⟩,Z1199,Z2016,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z590,Z4069,Z590,Z590⟩,(R u95 Z1372 95),Z2240,Z3517⟩,⟨(R u95 Z762 95),Z1514,(R (R Z2538 u97 97) u114 114),Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3928,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z998 82),Z1868,Z2912⟩,⟨⟨Z405,(R Z4010 u56 56),Z405,Z405⟩,Z1234,Z2053,(R u63 Z3235 63)⟩,⟨⟨Z631,Z4097,Z631,Z631⟩,Z1407,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3593⟩,⟨Z791,(R u127 (R u95 Z1583 95) 127),(R (R Z2641 u119 119) u123 123),Z3810⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3946,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1059,(R Z1903 u97 97),Z2968⟩,⟨⟨(R u65 Z450 65),(R Z4029 u23 23),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1274,(R u107 Z2093 107),Z3328⟩,⟨⟨Z657,(R Z4129 u56 56),Z657,Z657⟩,Z1440,Z2345,Z3637⟩,⟨Z817,(R Z1630 u31 31),Z2691,Z3854⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3965,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1108 82),Z1962,Z3004⟩,⟨⟨(R Z534 u43 43),Z4048,(R Z534 u43 43),(R Z534 u43 43)⟩,(R u82 Z1322 82),(R u34 Z2132 34),Z3456⟩,⟨⟨(R Z719 u110 110),(R Z4154 u56 56),(R Z719 u110 110),(R Z719 u110 110)⟩,Z1481,Z2458,Z3703⟩,⟨(R u18 Z890 18),Z1752,(R (R Z2747 u119 119) u125 125),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3915,(R u1 Z99 1),(R u1 Z99 1)⟩,Z964,(R u98 Z1826 98),(R Z2801 u114 114)⟩,⟨⟨Z347,Z3988,Z347,Z347⟩,Z1212,(R Z2034 u56 56),Z3194⟩,⟨⟨(R Z613 u108 108),Z4074,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1381,(R Z2247 u43 43),Z3553⟩,⟨Z778,Z1526,(R u34 (R u18 Z2560 18) 34),Z3787⟩⟩,⟨⟨⟨Z172,Z3934,Z172,Z172⟩,(R u82 Z1009 82),Z1880,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z420 1),Z4014,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1242,Z2057,(R u63 Z3268 63)⟩,⟨⟨Z637,Z4105,Z637,Z637⟩,Z1420,Z2330,Z3602⟩,⟨Z795,(R u127 (R u95 Z1592 95) 127),(R (R Z2646 u119 119) u123 123),Z3823⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3952,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1074,(R u34 Z1911 34),Z2977⟩,⟨⟨Z492,(R Z4033 u23 23),Z492,Z492⟩,Z1286,Z2100,Z3339⟩,⟨⟨Z664,Z4133,Z664,Z664⟩,Z1447,(R u63 Z2385 63),Z3644⟩,⟨Z822,Z1644,(R Z2697 u114 114),Z3864⟩⟩,⟨⟨⟨Z309,Z3971,Z309,Z309⟩,(R u82 Z1119 82),(R Z1983 u55 55),(R Z3016 u114 114)⟩,⟨⟨(R u107 Z545 107),Z4053,(R u107 Z545 107),(R u107 Z545 107)⟩,(R u82 Z1329 82),(R u98 Z2163 98),Z3464⟩,⟨⟨(R Z723 u110 110),(R Z4158 u56 56),(R Z723 u110 110),(R Z723 u110 110)⟩,(R Z1498 u125 125),(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3726⟩,⟨(R u82 Z902 82),(R u107 Z1777 107),(R (R Z2752 u119 119) u125 125),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3919,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z971 18),(R u98 Z1838 98),Z2897⟩,⟨⟨Z380,Z3998,Z380,Z380⟩,Z1217,Z2042,(R Z3201 u61 61)⟩,⟨⟨(R Z617 u108 108),Z4078,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1395,Z2285,Z3572⟩,⟨Z782,Z1536,Z2598,Z3797⟩⟩,⟨⟨⟨Z187,Z3938,Z187,Z187⟩,Z1021,Z1887,Z2946⟩,⟨⟨(R u1 Z426 1),(R Z4018 u23 23),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1251,Z2063,Z3317⟩,⟨⟨Z643,(R Z4110 u56 56),Z643,Z643⟩,Z1429,Z2335,Z3616⟩,⟨Z807,(R u127 (R u95 Z1598 95) 127),(R Z2670 u56 56),Z3837⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3957 u56 56),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1082 18),(R u98 Z1932 98),Z2991⟩,⟨⟨(R Z509 u66 66),Z4038,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1297 18),Z2109,Z3395⟩,⟨⟨Z670,Z4138,Z670,Z670⟩,Z1464,(R u63 Z2398 63),Z3682⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1668 1) 34),(R (R Z2721 u55 55) u61 61),Z3874⟩⟩,⟨⟨⟨Z329,Z3976,Z329,Z329⟩,Z1158,Z1997,Z3087⟩,⟨⟨(R u107 Z551 107),Z4059,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1343,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3489⟩,⟨⟨(R Z747 u31 31),(R Z4162 u56 56),(R Z747 u31 31),(R Z747 u31 31)⟩,Z1503,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3738⟩,⟨(R u82 Z910 82),(R u107 Z1781 107),Z2763,(R Z3900 u23 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
