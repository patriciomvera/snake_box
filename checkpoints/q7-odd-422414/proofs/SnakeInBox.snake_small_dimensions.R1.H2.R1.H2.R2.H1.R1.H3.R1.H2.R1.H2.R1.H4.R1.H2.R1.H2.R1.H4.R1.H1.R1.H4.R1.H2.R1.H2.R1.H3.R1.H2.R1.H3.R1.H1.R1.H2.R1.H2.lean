import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2404124 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 14630559834) (lf 90119) (lf 90119)) (lf 7315234829) (lf 120410953375891) (lf 3162419)) (node (lf 113809185431691) (lf 12416622741) (lf 14832853205) (lf 3211639)) (node (lf 118208171532435) (lf 175925887434800) (lf 68726792478765) (lf 16241623068)) (node (lf 811043) (lf 981897982156300482) (lf 136905573990584) (lf 12214362166))) (node (node (node (lf 2617368583) (lf 16643981413) (lf 2617368583) (lf 2617368583)) (lf 97318524477583) (lf 16443449557) (lf 3506497)) (node (lf 1187857) (lf 101167352135830) (lf 1859683) (lf 10939924496)) (node (lf 7969822186296669536392) (lf 630851) (lf 132507057856689) (lf 10604068894)) (node (lf 1026919682631073954) (lf 1695823) (lf 16980549869) (lf 117660227125306))) (node (node (node (lf 1812062219) (lf 16644980856) (lf 1812062219) (lf 1812062219)) (lf 97318524526737) (lf 118211594469526) (lf 3293523)) (node (lf 3422773267) (lf 136901614297257) (lf 128108608643271) (lf 85772107743256)) (node (lf 102815008776331) (lf 47834057990151) (lf 133605898215603) (lf 14362632278)) (node (lf 3825541159) (lf 62127843434569) (lf 3457297) (lf 1876035))) (node (node (lf 9887797121271134789642) (lf 133602945163411) (lf 51133398278219) (lf 3359083)) (node (lf 1237015) (lf 846779546229620890) (lf 132506789404841) (lf 136349643374616)) (node (lf 10671579287) (lf 7047094345) (lf 991287) (lf 100067235512366)) (node (lf 58827831894059) (lf 132505178579089) (lf 3195173) (lf 15369617486)))) (node (node (node (node (lf 9518817198302440800262) (lf 131956025983066) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12685025453) (lf 8929206032956583854226) (lf 3211577)) (node (lf 113810124972175) (lf 9002857885867424759956) (lf 16980353237) (lf 3449251)) (node (lf 118209782210711) (lf 21475295280) (lf 139104396091597) (lf 10940039198)) (node (lf 1859747) (lf 6241787981) (lf 2072795) (lf 119858981978166))) (node (node (node (lf 11208302727) (lf 15435907174) (lf 11208302727) (lf 11208302727)) (lf 96768768655502) (lf 9003002018649834406036) (lf 3195205)) (node (lf 10035389090457605750796) (lf 1515577) (lf 827491) (lf 13087408144)) (node (lf 32437673631771) (lf 1679555) (lf 132506990543024) (lf 138549069316126)) (node (lf 100617059377319) (lf 1504245711217672206) (lf 3162371) (lf 126456320278586))) (node (node (lf 9597722763) (lf 132503030849681) (lf 14564384981) (lf 3391835)) (node (lf 12013707411) (lf 833265998702641304) (lf 127558852821190) (lf 100065759117336)) (node (lf 8043618172539944263818) (lf 127008023060679) (lf 68727597867061) (lf 1876131)) (node (lf 11879653543) (lf 62127843385361) (lf 3424537) (lf 868419))) (node (node (lf 17043571204107) (lf 3825639475) (lf 12765561280206010400794) (lf 3506539)) (node (lf 47830836387863) (lf 4094124061) (lf 136905372803241) (lf 95667980976156)) (node (lf 10671595673) (lf 14564335817) (lf 1684412238180040758) (lf 113261375242286)) (node (lf 96218878664843) (lf 16174948497) (lf 3326245) (lf 16242032718)))) (node (node (node (node (lf 1597575) (lf 15435874405) (lf 1597575) (lf 1597575)) (lf 15906218125) (lf 5704933397) (lf 3506491)) (node (lf 113811198697611) (lf 3825655831) (lf 16980353181) (lf 3391869)) (node (lf 7896026202252887867526) (lf 614467) (lf 1080994217999302828) (lf 10603749406)) (node (lf 1417379) (lf 15906480331) (lf 1794235) (lf 12214681654))) (node (node (node (lf 11208417415) (lf 138553901154406) (lf 11208417415) (lf 11208417415)) (lf 3288719401) (lf 5839052823) (lf 3342667)) (node (lf 7674638247921714299016) (lf 8120639541) (lf 1876195) (lf 9664503824)) (node (lf 32437539397643) (lf 1876169) (lf 16443662547) (lf 12215148598)) (node (lf 127005875364007) (lf 114363102478534) (lf 3293443) (lf 136351925076026))) (node (node (lf 10403045515) (lf 1080961228892078224) (lf 14564384921) (lf 3318163)) (node (lf 12013756563) (lf 1531963) (lf 127008761233574) (lf 117657945423896)) (node (lf 10478020865789331144716) (lf 127008023044231) (lf 136905641320629) (lf 1335402)) (node (lf 12416589993) (lf 14027448521) (lf 3522845) (lf 1982531))) (node (node (lf 43433863553039) (lf 4094107701) (lf 121510733439131) (lf 3375473)) (node (lf 84023517546404981246148614) (lf 4094009373) (lf 59930564976683) (lf 13087506460)) (node (lf 10537345169) (lf 1663051) (lf 8121032761) (lf 15369355310)) (node (lf 837765199679471754) (lf 50033618214931) (lf 3326247) (lf 14362124374)))) (node (node (node (node (lf 1335443) (lf 16107044965) (lf 1335443) (lf 1335443)) (lf 1360113478899417102) (lf 14832804051) (lf 3375425)) (node (lf 113811198828687) (lf 101717107957911) (lf 1810649) (lf 3383707)) (node (lf 10268893333) (lf 1663171) (lf 1657386792527921200) (lf 119857371365406)) (node (lf 1876137) (lf 15906611405) (lf 1711436585663037532) (lf 138550679928886))) (node (node (node (lf 756688309946753158) (lf 16912449642) (lf 756688309946753158) (lf 756688309946753158)) (lf 3288702993) (lf 118211661586583) (lf 3490127)) (node (lf 5570207763) (lf 94300641405253634983526424) (lf 1892455) (lf 131951059927056)) (node (lf 87421711769739) (lf 1026937276964864194) (lf 134706483585203) (lf 1335363)) (node (lf 8486285992611741450374) (lf 113813011087502) (lf 3514795) (lf 14362001475))) (node (node (lf 13624369291) (lf 100617462112403) (lf 16711885001) (lf 3342691)) (node (lf 810733705035423890) (lf 1414162721943142426) (lf 62129454243881) (lf 126454038577176)) (node (lf 1302559) (lf 1646665) (lf 9298262528114529304756) (lf 1982627)) (node (lf 1400875) (lf 14027448465) (lf 3473695) (lf 16912449603))) (node (node (lf 43432789794823) (lf 12685058227) (lf 68725718605909) (lf 3539313)) (node (lf 118208171548823) (lf 139100905906333) (lf 1630361895557480490) (lf 15369207836)) (node (lf 86871888822416) (lf 99740291233316286277107722) (lf 136905641107641) (lf 16241770542)) (node (lf 3020251149) (lf 118211795902611) (lf 3408175) (lf 131955757547606))))) (node (node (node (node (node (lf 155655) (lf 15369715802) (lf 155655) (lf 155655)) (lf 11879686315) (lf 133605092909203) (lf 3277107)) (node (lf 96216999387271) (lf 16443187381) (lf 14832853197) (lf 3252619)) (node (lf 118209782145171) (lf 175925887434800) (lf 68727060930637) (lf 136349911810076)) (node (lf 1368227) (lf 981896882577490058) (lf 1121530463204868280) (lf 13087719478))) (node (node (node (lf 2617434119) (lf 16644874360) (lf 2617434119) (lf 2617434119)) (lf 96768768688294) (lf 16443482325) (lf 3522881)) (node (lf 26939175854093) (lf 828762948696850582) (lf 13060754226330580041762) (lf 95667175669776)) (node (lf 1269787) (lf 696387) (lf 132506789224625) (lf 131951999451166)) (node (lf 1368103) (lf 1504246261309063238) (lf 16980549853) (lf 119859250413626))) (node (node (node (lf 5033287691) (lf 16913416316) (lf 5033287691) (lf 5033287691)) (lf 132503030849709) (lf 1777753) (lf 3342675)) (node (lf 5570453523) (lf 136901614297241) (lf 128108608643239) (lf 86871619387416)) (node (lf 120407194820747) (lf 98531217821732469624815622) (lf 1099011914909499570) (lf 14630469667)) (node (lf 7046766631) (lf 44535523123217) (lf 3211543) (lf 1876163))) (node (node (lf 112709673787531) (lf 6863008549520194945170) (lf 1558296054712647754) (lf 3391851)) (node (lf 17044108140563) (lf 1548349) (lf 136904835915977) (lf 138548666662936)) (node (lf 10671579279) (lf 14027399367) (lf 843863) (lf 102266258800686)) (node (lf 58827831861259) (lf 16174948553) (lf 3227941) (lf 126457662455886)))) (node (node (node (node (lf 1138823) (lf 16242131034) (lf 1138823) (lf 1138823)) (lf 11879686285) (lf 1744981) (lf 3359035)) (node (lf 113811198713999) (lf 1499191) (lf 14832803997) (lf 3187075)) (node (lf 118209782145159) (lf 175925887434800) (lf 139104396091565) (lf 95668115193886)) (node (lf 434217) (lf 7315496973) (lf 2072763) (lf 12214640694))) (node (node (node (lf 10134610055) (lf 131956831289446) (lf 10134610055) (lf 10134610055)) (lf 96218677297294) (lf 1761367) (lf 3293509)) (node (lf 10035389090457605750792) (lf 3825655833) (lf 860261) (lf 113259361976336)) (node (lf 50029859676187) (lf 1745091) (lf 132506722107568) (lf 11677319203)) (node (lf 127005338443943) (lf 114912858300615) (lf 3187075) (lf 12483117114))) (node (node (lf 10403029131) (lf 132503030833297) (lf 136903762043093) (lf 3473755)) (node (lf 10403111059) (lf 1116994424628740248) (lf 127558852821158) (lf 102264782405656)) (node (lf 8043618171440365453450) (lf 127008023109831) (lf 13724918087123332661300) (lf 15435874339)) (node (lf 12416524455) (lf 14027448525) (lf 3375389) (lf 1597546))) (node (node (lf 17043571204103) (lf 4094074931) (lf 1558295504352788506) (lf 3539307)) (node (lf 47832447000599) (lf 8389107771) (lf 8855486620552901755048) (lf 100066027552796)) (node (lf 1302685) (lf 15638077641) (lf 2039929) (lf 117659421818926)) (node (lf 102816082649227) (lf 8855378520966094717072) (lf 3162407) (lf 136353267253326)))) (node (node (node (node (lf 1204363) (lf 15436914790) (lf 1204363) (lf 1204363)) (lf 8707709976289488486540) (lf 7852499029) (lf 3522875)) (node (lf 96217938911367) (lf 3691405351) (lf 139103053717661) (lf 3416479)) (node (lf 7896026205551422750854) (lf 680003) (lf 1135037413527748780) (lf 13087522846)) (node (lf 1482915) (lf 13758980237) (lf 138554707230906) (lf 131953610063926))) (node (node (node (lf 13355901063) (lf 16107044970) (lf 13355901063) (lf 13355901063)) (lf 3288719377) (lf 12617969311018801217558) (lf 3359055)) (node (lf 1204243) (lf 3825541145) (lf 1908965) (lf 15369109520)) (node (lf 50031738724379) (lf 1745101) (lf 16443662515) (lf 12482723875)) (node (lf 127005338427527) (lf 936862535504150670) (lf 3326211) (lf 138550948364346))) (node (node (lf 11476787339) (lf 1466419) (lf 136903762043081) (lf 3514795)) (node (lf 14161240211) (lf 1414163272303001642) (lf 1908841) (lf 119856968712216)) (node (lf 10478164998020038606868) (lf 7896134315035445444742) (lf 139104933028053) (lf 16107044899)) (node (lf 15637815465) (lf 132505178595529) (lf 3359007) (lf 1982659))) (node (node (lf 25840603750411) (lf 7852204085) (lf 14698569931) (lf 3408241)) (node (lf 100615582834835) (lf 8389107741) (lf 1630362445917470794) (lf 113260167282716)) (node (lf 1286297) (lf 58829979639883) (lf 13872496542763149099064) (lf 126455514972206)) (node (lf 1417261) (lf 12470386349580669698066) (lf 3162411) (lf 15369683030)))) (node (node (node (node (lf 1597587) (lf 16108003440) (lf 1597587) (lf 1597587)) (lf 1360113478899384334) (lf 16443416787) (lf 3408193)) (node (lf 6420178585566483398790) (lf 101717107859607) (lf 1810641) (lf 83572547584016)) (node (lf 12416393367) (lf 1728707) (lf 1657386792527724592) (lf 10604027934)) (node (lf 1482925) (lf 14832738445) (lf 1711436585663037500) (lf 12482797626))) (node (node (node (lf 900812294115631238) (lf 16242311280) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288670225) (lf 118761685926086) (lf 3539279)) (node (lf 1812127763) (lf 101717107974297) (lf 7047274567) (lf 16241524752)) (node (lf 102814874558603) (lf 1630279) (lf 16309313747) (lf 1597603)) (node (lf 8486322021408760414342) (lf 1712209) (lf 3547567) (lf 14362894422))) (node (node (lf 13624500363) (lf 133602945179827) (lf 16711884953) (lf 3178857)) (node (lf 954848893111279762) (lf 12685107379) (lf 108807751456828358694338600) (lf 10201415704)) (node (lf 157232243359766) (lf 5436416071) (lf 9298276040562678857908) (lf 16643981347)) (node (lf 32438747504683) (lf 132505178595473) (lf 3490079) (lf 16913031292))) (node (node (lf 43433863667727) (lf 12148170901) (lf 68725718605901) (lf 3277173)) (node (lf 100615582834823) (lf 1135011022429913244) (lf 1941613) (lf 126454307012636)) (node (lf 319523) (lf 120410416455883) (lf 136904835801273) (lf 136351119769646)) (node (lf 4094042157) (lf 133605361361107) (lf 3457327) (lf 16242098262))))) (node (node (node (node (node (lf 548871) (lf 126458467762266) (lf 548871) (lf 548871)) (lf 12684992683) (lf 133605361344659) (lf 3309875)) (node (lf 113809185431687) (lf 16443220149) (lf 16980353243) (lf 3342711)) (node (lf 100615985488007) (lf 21475328056) (lf 68727060930605) (lf 138548935098396)) (node (lf 1400995) (lf 1679437) (lf 136904768684216) (lf 113261912113206))) (node (node (node (lf 4765048839) (lf 16912449637) (lf 4765048839) (lf 4765048839)) (lf 792729753094504590) (lf 14832803989) (lf 3547567)) (node (lf 44531361898509) (lf 101167352037526) (lf 1035953273856082082) (lf 100065222246416)) (node (lf 17044376608787) (lf 11953940565911115726914) (lf 132506990739664) (lf 16241639454)) (node (lf 56628540203047) (lf 1504246261309063182) (lf 16980484317) (lf 12483076154))) (node (node (node (lf 2885902347) (lf 138555109113976) (lf 2885902347) (lf 2885902347)) (lf 97318524493969) (lf 48934106603545) (lf 3424599)) (node (lf 10134659219) (lf 136901614280857) (lf 128108608413863) (lf 10939990040)) (node (lf 120409073901723) (lf 118211393167559) (lf 2007157) (lf 14631067738)) (node (lf 3825606697) (lf 62127843434513) (lf 3277079) (lf 15435874371))) (node (node (lf 918828892453732493) (lf 8929061900174174208146) (lf 1558296054712647706) (lf 3441003)) (node (lf 17044108140551) (lf 4094124085) (lf 136904835915945) (lf 86871887822876)) (node (lf 10671546511) (lf 14564270279) (lf 843831) (lf 11677491246)) (node (lf 90067113590792198824411146) (lf 14027399313) (lf 3260709) (lf 13825294414)))) (node (node (node (node (lf 1204359) (lf 136354072559706) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 6241820755) (lf 3391803)) (node (lf 96217938911371) (lf 3825655859) (lf 16980353229) (lf 3219847)) (node (lf 6715326495144419672198) (lf 1597507) (lf 132507057627309) (lf 100066161770526)) (node (lf 10773348927599370633250) (lf 14027432139) (lf 1990875) (lf 15369420854))) (node (node (node (lf 11208351879) (lf 16242229350) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 5839151175) (lf 3342661)) (node (lf 9731956873) (lf 8120639543) (lf 893029) (lf 117657408552976)) (node (lf 32437539397651) (lf 1679561) (lf 1085497268139327664) (lf 11678277678)) (node (lf 127005875314855) (lf 114912858300559) (lf 3195139) (lf 131953878499386))) (node (node (lf 11476770955) (lf 132503030800529) (lf 14564384969) (lf 3490139)) (node (lf 12013723795) (lf 1116994424628641944) (lf 1044962122311188646) (lf 13087473688)) (node (lf 8043618172539877081226) (lf 118211393151111) (lf 139104933028083) (lf 15436374118)) (node (lf 11342766217) (lf 132505178595533) (lf 3391773) (lf 16107044931))) (node (node (lf 25840603766799) (lf 3557187605) (lf 121510733439179) (lf 3260781)) (node (lf 47830836371475) (lf 68723570860061) (lf 9150634525732254580904) (lf 102265050841116)) (node (lf 1302681) (lf 15638143177) (lf 8121131113) (lf 119858445107246)) (node (lf 837765199746654370) (lf 1728595) (lf 3211559) (lf 138552290541646)))) (node (node (node (node (lf 1335435) (lf 868453) (lf 1335435) (lf 1335435)) (lf 1433647) (lf 7852433429) (lf 3277117)) (node (lf 113810124955783) (lf 3691405335) (lf 139103053652125) (lf 3473789)) (node (lf 1253401) (lf 811075) (lf 1974385) (lf 113260301500446)) (node (lf 1417385) (lf 14832771277) (lf 2072701) (lf 16241836086))) (node (node (node (lf 13356032135) (lf 1982570) (lf 13356032135) (lf 13356032135)) (lf 7583703087) (lf 119311441748119) (lf 3408207)) (node (lf 1543675923) (lf 8120639529) (lf 1941733) (lf 126453501706256)) (node (lf 50029859659787) (lf 1876173) (lf 134706483716307) (lf 12483584058)) (node (lf 127005875298439) (lf 114363102478478) (lf 3350935) (lf 13825065027))) (node (node (lf 13624270987) (lf 11289650596080848748562) (lf 136903762043033) (lf 3195235)) (node (lf 14161436819) (lf 1414163272303001626) (lf 66528037642343) (lf 10201374744)) (node (lf 10478164998020038606860) (lf 8486430125394151096454) (lf 139104933028021) (lf 16107462768)) (node (lf 15637881001) (lf 114912858284177) (lf 3408159) (lf 16643981379))) (node (node (lf 43432789794827) (lf 7852171285) (lf 990912328639266970) (lf 3457393)) (node (lf 118207768879251) (lf 95509714816837451367415836) (lf 1630362445917470762) (lf 117658213859356)) (node (lf 1286289) (lf 58829979607051) (lf 136905641238745) (lf 11677810734)) (node (lf 3288703019) (lf 120410953392339) (lf 3244331) (lf 126458199326806)))) (node (node (node (node (lf 873787397950750854) (lf 1982565) (lf 873787397950750854) (lf 873787397950750854)) (lf 1360112928808026126) (lf 14295916693) (lf 3440961)) (node (lf 7600770206283894702214) (lf 100617327796375) (lf 1777873) (lf 85771570872336)) (node (lf 12416393353) (lf 1859779) (lf 1657386792259289136) (lf 15369224222)) (node (lf 1876141) (lf 15906480269) (lf 1711436585662906428) (lf 13087752250))) (node (node (node (lf 900812294652502150) (lf 136355548954736) (lf 900812294652502150) (lf 900812294652502150)) (lf 7583703081) (lf 118761685926038) (lf 3162451)) (node (lf 3422740499) (lf 136901614297269) (lf 7047274535) (lf 136349106503696)) (node (lf 120407060603019) (lf 47834058006599) (lf 16309313715) (lf 13825761358)) (node (lf 1384489) (lf 62127843434573) (lf 3383707) (lf 14630469699))) (node (node (lf 7453250302387237781643) (lf 102816619585683) (lf 136903761928345) (lf 3211625)) (node (lf 954862087250813074) (lf 12550824107) (lf 136905372803303) (lf 131951596797976)) (node (lf 157232243359758) (lf 7047028807) (lf 991335) (lf 16644333688)) (node (lf 58827026571307) (lf 16174948557) (lf 3522847) (lf 117661569302606))) (node (node (lf 87420906365067) (lf 16443154611) (lf 68725718605853) (lf 3309941)) (node (lf 118209782161559) (lf 1135011022429847708) (lf 68727060930667) (lf 10469851164)) (node (lf 352291) (lf 113813212455051) (lf 136905574121688) (lf 138550143057966)) (node (lf 4094009357) (lf 133604958691475) (lf 3506479) (lf 136353804124246))))) (node (node (node (node (node (lf 155659) (lf 14630600794) (lf 155659) (lf 155659)) (lf 15906218155) (lf 8043744303020015894674) (lf 3326259)) (node (lf 96217938927759) (lf 16443154581) (lf 14832853149) (lf 3375481)) (node (lf 118208171532423) (lf 21475328048) (lf 110016382146554406048989228) (lf 10603487262)) (node (lf 1466531) (lf 6241755211) (lf 2072819) (lf 117659958689846))) (node (node (node (lf 9597689991) (lf 16913309820) (lf 9597689991) (lf 9597689991)) (lf 96768768688270) (lf 16443416725) (lf 3178821)) (node (lf 10035244958226898321416) (lf 100617260679318) (lf 1089996469384528034) (lf 102264245534736)) (node (lf 17044376608779) (lf 1646787) (lf 132506990739632) (lf 136350046027806)) (node (lf 88859811120682653817520134) (lf 1504246261309030414) (lf 1139544861982818492) (lf 15369453626))) (node (node (lf 5033517067) (lf 132503030849705) (lf 48934106505241) (lf 3359067)) (node (lf 10403094675) (lf 136901614182553) (lf 127008828350631) (lf 95667712540696)) (node (lf 8043618172539944263826) (lf 127007486189767) (lf 68727597867093) (lf 1876003)) (node (lf 7046897705) (lf 62127843418129) (lf 3375385) (lf 15436636262))) (node (node (lf 1171471) (lf 1482805) (lf 1558296054712582170) (lf 3457387)) (node (lf 30238650343447) (lf 4094124077) (lf 136905372803273) (lf 10940022812)) (node (lf 87421510402190) (lf 15638012103) (lf 712759) (lf 13087653934)) (node (lf 90068884532266470469812234) (lf 132505178546321) (lf 3309861) (lf 131955220676686)))) (node (node (node (node (lf 1335431) (lf 138553095848026) (lf 1335431) (lf 1335431)) (lf 15906349229) (lf 7852433491) (lf 3473723)) (node (lf 113810124955787) (lf 3825655847) (lf 14832738461) (lf 3375485)) (node (lf 7895918115861830975622) (lf 581699) (lf 1135039063399366828) (lf 102265185058846)) (node (lf 1384611) (lf 14832738507) (lf 1990843) (lf 126456051843126))) (node (node (node (lf 13355835527) (lf 136354877866086) (lf 13355835527) (lf 13355835527)) (lf 3288719405) (lf 5839151127) (lf 3342663)) (node (lf 11879456911) (lf 3825639449) (lf 958565) (lf 119856431841296)) (node (lf 50029725442067) (lf 1745097) (lf 16443662563) (lf 12214255651)) (node (lf 100617059360903) (lf 114912858267791) (lf 3260675) (lf 16241868858))) (node (node (lf 13624254603) (lf 797232803100295312) (lf 16711885015) (lf 3539291)) (node (lf 14161207443) (lf 1116994424494424216) (lf 127558852591782) (lf 113259898847256)) (node (lf 1286173) (lf 127007486173319) (lf 136905641320661) (lf 868387)) (node (lf 15637749927) (lf 114912858316945) (lf 3490077) (lf 16107724912))) (node (node (lf 43432789811215) (lf 7852171315) (lf 14832853203) (lf 3285391)) (node (lf 47832447049751) (lf 8389107765) (lf 9150666052578913616040) (lf 10469531676)) (node (lf 1302673) (lf 8560262142083443769480) (lf 8121131065) (lf 11677769774)) (node (lf 837764100167843978) (lf 50033618231379) (lf 3309863) (lf 119861129461846)))) (node (node (node (node (lf 1597579) (lf 1876074) (lf 1597579) (lf 1597579)) (lf 1360113478899417126) (lf 14564368595) (lf 3350935)) (node (lf 113811198697607) (lf 101717107957927) (lf 9298154428528259072156) (lf 3539325)) (node (lf 10330573028832560988180) (lf 1630403) (lf 1657386792527921232) (lf 117658348077086)) (node (lf 1482921) (lf 15906513101) (lf 68726792364093) (lf 136351656640566))) (node (node (node (lf 13745036271623) (lf 16643981418) (lf 13745036271623) (lf 13745036271623)) (lf 62125695688721) (lf 119311441649815) (lf 3457359)) (node (lf 3422724115) (lf 8120639513) (lf 2007269) (lf 9664544784)) (node (lf 50031738740763) (lf 1876181) (lf 134706483716275) (lf 1597475)) (node (lf 6715398561535624495238) (lf 114363102445710) (lf 3482023) (lf 13826023502))) (node (node (lf 11476885643) (lf 102816619602099) (lf 16711885013) (lf 3309923)) (node (lf 15944596496403) (lf 1414163272302936090) (lf 62129454243913) (lf 15369175064)) (node (lf 8117414155484147122316) (lf 8486466154191170060422) (lf 136905641074869) (lf 1982499)) (node (lf 15637749897) (lf 16174948559) (lf 3440927) (lf 16644595832))) (node (node (lf 25840603750407) (lf 12416622771) (lf 1810525) (lf 3482023)) (node (lf 100615985504407) (lf 139100905971869) (lf 1630362445917274154) (lf 119857237147676)) (node (lf 1253521) (lf 99740291179273090748661770) (lf 136905641238713) (lf 131953073193006)) (node (lf 4094009387) (lf 133605092925651) (lf 3359023) (lf 14362165334)))) (node (node (node (node (lf 1543626759) (lf 1982693) (lf 1543626759) (lf 1543626759)) (lf 97318524510375) (lf 14832836821) (lf 3473729)) (node (lf 7600842271574514024582) (lf 101167352135846) (lf 14765719760) (lf 86871082516496)) (node (lf 14564139161) (lf 598083) (lf 132507057856721) (lf 126454441230366)) (node (lf 1876149) (lf 8707854109071898132620) (lf 1711436585126035516) (lf 113262180548666))) (node (node (node (lf 1138699) (lf 138554572243056) (lf 1138699) (lf 1138699)) (lf 7583703057) (lf 118761685827734) (lf 3277139)) (node (lf 5570224147) (lf 101717107875993) (lf 6912794663) (lf 138548129792016)) (node (lf 102815008776339) (lf 56630151028807) (lf 16309182643) (lf 14362001443)) (node (lf 3288670247) (lf 44535523155985) (lf 3293453) (lf 14631329882))) (node (node (lf 1155085) (lf 133603213631667) (lf 1794139) (lf 3342697)) (node (lf 954862087519248530) (lf 12550824091) (lf 132506789404873) (lf 16241590296)) (node (lf 157232243326990) (lf 4899528713) (lf 991319) (lf 16912769148)) (node (lf 58827831877675) (lf 14027432081) (lf 3178789) (lf 119860592590926))) (node (node (lf 96216999387275) (lf 12685090997) (lf 68725718556701) (lf 3342709)) (node (lf 100615985488019) (lf 4094107697) (lf 62129722712109) (lf 131951865233436)) (node (lf 417827) (lf 120410416439435) (lf 136905574121656) (lf 102266795671606)) (node (lf 7315365933) (lf 133605361377491) (lf 3522863) (lf 138552827412566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a8a423c3ff0875 0xce2424c23f046a 0xd8c1da484b86d2 0xcec21d484d8772) (w 0x214634c85d2909f 0x21560ad88538c32 0xc1a42bc6990c31 0x16ec311485990a6)) (q (w 0x188242dc3090c47 0x21762ed83090b72 0x182a42fc6990bed 0x215c2fb460b8d32) (w 0x218615482a08bef 0xeda431c1cf09dd 0xe3442548658056 0x19c2434c3b710cf))) (q (q (w 0xf5419c486b8d32 0x16ec2ee43cf879e 0x177642f867087ab 0x1762436c2350611) (w 0x1bfa437c5fb0cee 0x384150487185d2 0x15742af87f490e7 0x20bc2b187fc90eb)) (q (w 0x4dc0ae487590ea 0x1dec2af876a90ef 0x157c2b3879690f3 0x1ff42b0878690f7) (w 0x21a41dc487d90f6 0x15742b0878e90d3 0x1e5c2b2882e90ff 0x78410c487f90fe)))) (q (q (q (w 0x220e385870f1103 0x1802442c3d9076d 0x9542ef86018d16 0x4240b34887831a) (w 0xd9c26284ec9113 0x223617583029117 0xf2447c2830ab5 0xda421f40298052)) (q (w 0xf3419c403d86c6 0x572448c36306aa 0x9dc131489390de 0x225e3058618912b) (w 0x132a44cc4dd0a4d 0x11542c2489b8362 0xc1c429815e913b 0x1eec3a0801c913f))) (q (q (w 0x16f62de868e9143 0x18e231bc6770c6d 0x174a2fec5fd0ca6 0x1a4c30d45d38b7a) (w 0x1a6432346398d22 0x22962dc86109147 0x1754453c6930c19 0x2296452864c9153)) (q (w 0x1d163df87450039 0x72455c8a30d1d 0x72456c75f0fb6 0x18b239ac79d0e6a) (w 0x22be2f483250b6a 0xce2458c34b0761 0x17ea244c48d0912 0x187c10d85fb8b6e))))) (q (q (q (q (w 0x52400981469167 0x5261e58338828f 0x1d2619c87490039 0x2112322c6890c89) (w 0x19e245ac7ff0abe 0x1e1245bc51d0b76 0x1c5a45cc7eb0ac2 0x7245dc70d0ace)) (q (w 0x17fa398c7830e62 0x6c415348bd8b76 0x1a463498690917f 0x16022dcc5b90bb5) (w 0x73c0d045db88aa 0x182434685e09183 0x2641134609831a 0x1fcc3a081a09187))) (q (q (w 0x231631383248e83 0x1d7e413875f0341 0x231e3d0855f0f61 0x232638b855f0e4d) (w 0x232e228845b10f9 0x233638685610e4d 0x16d60c685b50bd1 0x23022f4c54d0b01)) (q (w 0x16042c284b70aa2 0x100421e48c18306 0x60c0c382a68803 0x23460468166919f) (w 0x234e18b831b0881 0x18ca46ac09902cd 0x22cc18345bd8b7a 0x236634c863291af)))) (q (q (q (w 0x127a46dc6930c91 0x139c244833907ba 0x23762c085850aa6 0x237e41884dd107d) (w 0x1762470c54d0af9 0x23961d388e38c6e 0xedc1d880550135 0x23a618b835691cf)) (q (w 0xe3c241814700b9 0x23b60d884ce91d7 0x16c477c1b10455 0x2441db83b506ae) (w 0xbac174870491e3 0x1ea417486fa91e7 0x1c0417487ae91eb 0x1ba4179877c91ef))) (q (q (w 0xc5c18e84d091f3 0x14a4103822291f7 0x57a47ec3d70486 0x182415c48ff90ba) (w 0x1cb43b3801c8573 0x234c467801c8c13 0x1edc39e801c8e5b 0x233e13d80de8e7b)) (q (w 0x240604881eb044d 0x240e10d886f02bd 0x13b20dcc1830371 0x2416294852706d6) (w 0x14ce13e853304c9 0x15fa483c5630ff5 0x14aa484c4b3096e 0x19d2485c36906da)))))) (q (q (q (q (q (w 0x1a64330490d8b6e 0x1a6610182508cc3 0xb5a487c34f076d 0xb2a488c2ed03c2) (w 0xc22165c2cd032e 0x22cc18442cd8466 0x149c1cb85129227 0x24560cc81d50a56)) (q (w 0xc1248bc1d1049d 0x12d428949198c72 0x247644b82d49237 0x1a2c2d4491f860a) (w 0x24860c680090bbe 0xc1a491c22d0a51 0x22492c2190bee 0x23a22d4c5ab0b52))) (q (q (w 0x1a4433945ab86c6 0x249e01983b68ce7 0x16ae1dc85ab0769 0x7ba494c897060d) (w 0x1a4c2fc492b8406 0x1b82306c60d0bf3 0xb5a496c2ab055a 0x24c6182892f912e)) (q (w 0x24ce3d881e10ef5 0x184a49ac3d30671 0x13ec2cf45bb8b76 0x24de305868e8c27) (w 0x187a319c86b0c65 0x76411545b78b6e 0x16de2db867490d7 0x199a33ac51b0612)))) (q (q (q (w 0x72411349398cee 0x24f634986629277 0x198a2eec5dd0431 0x1a2c31e45f98bf2) (w 0x127a313c6270c7b 0x8cc35c466387ae 0x85411a893f8eee 0x24fe424893e9283)) (q (w 0xce24a1c4fd0b3d 0x110421e83450892 0x11341a2843e928b 0x127c1d5843e928f) (w 0x251419c84170832 0x13f428d4949928e 0x6e40e582a09297 0x253e1a583b8929b))) (q (q (w 0xce24a8c0510769 0x120c19c4953868a 0xc401a844092ab 0x256620f833892af) (w 0x256e1ca803d087a 0xec24aec0990769 0x66c128495f868a 0x14a40e984ec92c3)) (q (w 0x113419c49638a4a 0xd3422049658892 0x25a61eb852892cf 0x248a4b5c4590671) (w 0x94c153492389f6 0x25be0ca82ce92db 0x15624b8c4190671 0x25ce2be85850506))))) (q (q (q (q (w 0x16124aac48112a9 0x13aa4bac2a909a6 0x25de2be858103aa 0x9440e881d30b09) (w 0x25e6114822b03d2 0xee20a4c3d10291 0xf5c1d8497b8132 0x17fe45b85fe92fb)) (q (w 0x7245bc94d054d 0x72362c6cd0d8a 0xf8c19c418f831e 0x97e12f82a6929b) (w 0x1bd2457c8af0319 0x167a4bfc7ef0266 0x12924c0c4fd08fa 0xd941a944a58962))) (q (q (w 0x26161ff843c9307 0x261e2be81d50b01 0x17524c4c0e902b5 0x22a40ae498b8d26) (w 0x133a4c6c2eb05aa 0xb5a4c7c36b06c6 0x4a44c488a99152 0x264e227843c9323)) (q (w 0xfaa4cac2f30609 0xccc197849f02ea 0x144e1cc8512932f 0x14aa4ccc4fd09e5) (w 0x4dc0ad499b89ba 0x19264c58648933b 0x262e09b8467133a 0x25324b5c45712d5)))) (q (q (q (w 0x4ac233494d87ba 0x834289499f86e6 0x192a4d0c52b0a4a 0x13e423186670cee) (w 0x149c28683388ccf 0x4a40ad49a39216 0x15f42608542934b 0x26a61a58440934f)) (q (w 0x239a49dc93b0455 0x25424d5c3b7005a 0x2124184495180b2 0x6b427084ca935b) (w 0x26c60e481b8935f 0x167a316c62d0649 0x147c2be49b38c72 0x26d631189948a3f))) (q (q (w 0x10f24dbc2ed0dd1 0xec24dcc43b0066 0xb524ddc3b5005e 0x5bc12749bd85da) (w 0x26e41aa843a937f 0xec44dd83569383 0x270e227897686af 0x1c2a4e2c44f093d)) (q (w 0x6e24e3c6e902d6 0x272614f82a10062 0x127a4e5c16d0e15 0x1b1a4e6c399072e) (w 0x272c36349cf82ee 0x132c0e585849397 0x6b426549d189ca 0x16624eac4e513a7))))))) (q (q (q (q (q (q (w 0xd4a4ebc5170ce6 0x276626484cb006a 0x13424edc34f09a1 0x15f2431c4c910c6) (w 0x4dc16c49dd89ba 0x277e2c3877c85b3 0x1a8a4f0c1cf09d5 0x27961e289e382ea)) (q (w 0xc924f3c13708cd 0xadc182462b8c56 0x27ae22789c093d3 0x1932313c6270649) (w 0x215c323464d8ca6 0x215e2ae87728c8f 0x27024f6c3d712c5 0xd2c21d49ef8892))) (q (q (w 0x27ce26e852493e3 0xe9a4fac06f02b9 0xaac18449f78676 0x1bc472815c93f3) (w 0xa60e6802891cb 0x1292064c0c9119d 0x61c13241cd8312 0x6de0c181b684cb)) (q (w 0x1562203c31b080d 0x62425344a5896e 0xd4e18b8352894f 0x7b2204c31b0811) (w 0x6140f741ed830a 0x6ee0c181ba83df 0xd522acc4b31115 0x61c1314355862e)))) (q (q (q (w 0x222e25b888e84c7 0x7c22adc4b70ab5 0xc641c141f1830a 0x144625a85108707) (w 0x219a1c0c3190701 0x12cc27548678632 0x13be25984ee89d7 0x13b2287c4b50a1d)) (q (w 0x61c44a44ed8966 0x14ce0c38532911f 0x260a44ac1851255 0xc3c1a148cf862e) (w 0xde618883788687 0x79a1bbc31106ed 0x12ac26d41e782fa 0x152e257854a89b7))) (q (q (w 0x141a12ac17f04a9 0xc4c1f94507895a 0x7960be81e487e7 0x128a0d3c17b034d) (w 0xc5c44841818302 0x221e0bf88868947 0x265a448c8d312b5 0x123c475492b8916)) (q (w 0x23c600b88f091d7 0x23724a2c8d31289 0x234c4a448dd9212 0x256e04689789293) (w 0x222d8c5b10011 0x16b400445b38b66 0x262d780088b5b 0x6322d7c5df0319))))) (q (q (q (q (w 0x178c0c645df8bc2 0x178e2f2818c8bc3 0xc920c6c5e70319 0x1a042b443258c52) (w 0x15a634285688bcb 0x17222e6c6930b99 0x19dc2e045c98d12 0x173e32985ce8b83)) (q (w 0x17aa2e8c6250ba1 0x1a2c2f945e78d16 0x17ce34686548bd7 0x177a2d6c68d0b59) (w 0x1a3419245df8d1a 0x178634185e0864b 0x22312c66f0cd9 0x19bc2f140098cde))) (q (q (w 0x16fe32885be8bc7 0x16c2314c6510c81 0x194431545b18ca2 0x17c630b85f08c57) (w 0x16ca303c6170c0d 0x60c00e45b38c2e 0x64e0c9801c8307 0x720c4c1890039)) (q (w 0x61c00e4185830a 0x6460c8801c830f 0x7230bc7390039 0x1d3400e46418e12) (w 0x194e3ac801c8ca3 0x7232ac7550039 0x1d7400e466d8dce 0x19de3a8801c8cdf)))) (q (q (q (w 0x68200ec6a10039 0x540d0400f801e 0x6600c81a0802b 0x6020d0c73b0341) (w 0x7320c0c4a9062a 0x12c42534681863a 0x15660e78558894f 0x185a0c4c31d0311)) (q (w 0x1f0c0d04617861a 0x190638986408343 0x194a328c7c70ca1 0x1f3c32a46538fa6) (w 0x19b6378866c8cab 0x19da337c7d70cdd 0x1aa400e46778f96 0x1a0e1cd88ea803b))) (q (q (w 0x277a342c00b11e1 0x1dd426a851709fa 0x1a2646d86348a2f 0x14aa345c8a705a9) (w 0x246c106819509da 0x26f2349c9630d1b 0x158c3b546a18266 0x1d82373c7730d53)) (q (w 0x13ec4f647098212 0x1a3c4c0859f0eee 0x4cc17682d50c16 0x1dc423b848b0dd2) (w 0x19e41ea899c8e73 0x1ddc0b585170e16 0xeec08c827b01b2 0x1ce424f84290cc6)))))) (q (q (q (q (q (w 0x94c3b987750ef6 0x223a08cc0cd01c2 0x4642c085178532 0x112421e89c1019a) (w 0x1db43b883390dce 0x1d8c2c3877d0a86 0x4663b381cd0b1e 0x4642a7855d0ef5)) (q (w 0x1d9c3b883390ee6 0xce41fb86a88233 0x4643b987670ee2 0x3c0c341198b1a) (w 0x4dc4c446e7802a 0x5cc0b586c70e16 0x1cee17483048e73 0x123c23281330dd1))) (q (q (w 0x215c3bd474d88ee 0x1a8417689288ea3 0x123c29486e9045a 0x25dc1ee849f0732) (w 0x113c35447558ee2 0x1df43b187550eb3 0x150c2c3858f04a6 0x4643b381cd0ee6)) (q (w 0x167a0e6c7510eda 0x1a4416b846909e2 0x186430d860b1146 0x8b41768133060e) (w 0x1df42c785290ec6 0xe6424784890dd2 0x25dc1ee849f08ee 0x1dd408c87670ee2)))) (q (q (q (w 0x1d440e6875907da 0x14a20e6c76d0ee6 0xadc18444698732 0xf2c4e086a88eab) (w 0x18a430246a9893e 0x158c208825507e6 0x2dc451874d0aca 0x16ec0a986a104da)) (q (w 0x167434b868f0ba2 0x123c374813305da 0x1d9c354876d08ee 0x1df42a281190ee6) (w 0x1d8c0e687510a9a 0x26dc2ce41198b1e 0x462208c477091e 0x4663b987510eb2))) (q (q (w 0x18a600680cf116d 0x4660e685310231 0x146a0e6c623060d 0x16c430246a98b6e) (w 0x163408c474d84aa 0x1a2e34585d48233 0xea43a8c8e302b9 0x1d7602a83828eb3)) (q (w 0x246a447c3b70762 0x23ae292852b041a 0xeec1ec88490a35 0x212447c830691e3) (w 0x5bc05286a29253 0xea44c581550e16 0x10f419d80e10746 0x1ddc4ee88790876))))) (q (q (q (q (w 0x18dc347859f09fa 0x193c32588a30ba2 0x1ba4176813308ce 0x107c24584190846) (w 0x2961b9876308ee 0x4cc2cf88ab08cd 0x21e24bcc2ed08fa 0x24ac4c0c44912d6)) (q (w 0x1ddc27e89790dd2 0x1db43b483730ec6 0x163c2c3877d0b1a 0x1dd43b387710672) (w 0x260e2a789dc9257 0x26742b087090e15 0x3841d1863b07aa 0xfdc21d843d0676))) (q (q (w 0xeec4c1877b10f2 0x2944958981093e 0x4643ba876906e6 0x1df43b387710672) (w 0x1db42c787630b0e 0x23c41d840a58b1a 0x1a8443c8253134e 0x1a5c34a85bb121a)) (q (w 0xbb43bb84fd0b3e 0x1c263ba837113e2 0x11dc384898310f1 0x1df420c89f10846) (w 0xc1a384c48b0dd2 0xf5c294892b845a 0x13f432787770c46 0x1c244bc846709f6)))) (q (q (q (w 0x122c37482ed0266 0x1c263be877508ee 0xc1a4cbc5d30b3d 0x23c44d3c2eb0b6e) (w 0x27c2478c3d91092 0x13f447849b787ee 0x1c2424f86630eee 0x2944c0877d0eea)) (q (w 0x1d9c3b883390232 0x1db42c787630b0e 0x11f44cf40a58b1a 0x23c6486851a8e13) (w 0x13cc19d84a110c5 0x19c446c86610746 0xeec1ef88490a36 0xadc1e2867489e7))) (q (q (w 0x5d436386a31092 0x26ac267467582e6 0x26f64d983069303 0x101a4efc9e50dd1) (w 0x1aa418349e5819e 0xdcc45887688d53 0x71444349ed86e2 0xfcc2d9864293f7)) (q (w 0x1d463a883a48c87 0x1d424fec00d0295 0x26223a8c06f078a 0x24dc16b49ff8256) (w 0x27b443c4a018b3e 0x2232502c3951407 0x14a4208822d0ade 0x228c3bb86230d1e)))))))) (q (q (q (q (q (q (q (w 0x25e423384fd0c9e 0xe6423b877b140a 0x123c3748133072a 0x1df43ba80a50232) (w 0x10462c787630b0e 0x13ca502c1370ea1 0x1ddc3b484fd06e6 0x4643b883dd0796)) (q (w 0x161c3be8775014a 0x464501877489e7 0x8b40e64a0389e6 0x73627d85290c9e) (w 0x1c2c004806b02b9 0x5d40b5863f0d46 0x11f406186e907e6 0x119c23581e308f2))) (q (q (w 0x1cac3b282d705aa 0x4dc09989c68e57 0x214430588a30e56 0xbac15b83050c32) (w 0x21e421584510d8e 0x1044279849f1406 0x161c3be87750ef6 0xa82208c58f0ec6)) (q (w 0x1c2a279c26101fe 0x25e4374816b140a 0x1ddc3b484fd06e6 0xf7c1ee83cb0d46) (w 0x163c3b1877d0eea 0x265a395c0a50b0e 0xbb44c8815d09e2 0x271e26e89a0932f)))) (q (q (q (w 0x1a8c501c23f060d 0x19c4cb870b0112 0x4cc1b98769076a 0x13f42cf86970c46) (w 0x5744e54a0785da 0x167c34b83d5140e 0x1ddc09982ed09fa 0x11dc24789c70dd2)) (q (w 0x27b43b5877d0ee2 0xdcc3b483b500ce 0x21824e5c3710eea 0xc14087886184a6) (w 0x26c00982eb131a 0x11844cb86e902ea 0x191430c87610866 0x5742eb88510ace))) (q (q (w 0x1dac385813701d2 0x26f2230c6c700ce 0x149429584fb045a 0x281c3bb499789ba) (w 0x1ba4175847d132e 0x116c363846102d6 0xcec4e5849f0886 0x1dac1da83b11376)) (q (w 0xdc41b989ed0ed2 0x25e2230c77d0eea 0x1ba43bb89bd89fa 0x1dd43b8848f138e) (w 0x13f43bb49cb8efa 0xbac23e8979132e 0x27b61598886932f 0x77c1f882ab055e))))) (q (q (q (q (w 0xb5c16a846b060a 0x4dc45388db0c32 0x1ce438585d510a2 0xbac4cb86e902d6) (w 0x271422d876b0d8e 0x1cac23089cb093e 0x163c3be87630822 0x4643ba876f0b0e)) (q (w 0x16343b640a5814a 0x1102052c0a50233 0x115c4c1441186a2 0x16642de83a288c3) (w 0x1de22dec4fd06e6 0x18dc1d4472b814a 0x1a5c311830a8e73 0x2c47483b68617))) (q (q (w 0x265e1c1876f80aa 0x38421f49cb86ae 0x28260168182940f 0x22ba439c25310e5) (w 0x1602281c5050a06 0x16dc28e45058a8a 0x11f423248af8612 0x3543144a0b8256)) (q (w 0x1b1a506c4090c53 0x5d40b988490eaa 0x283e01784408eab 0x10f2313c62707e5) (w 0x125419c4a1181f2 0x161c3bc44938926 0x166627e8598892b 0x10fc21d80cf0811)))) (q (q (q (w 0xd2426f84c89427 0x285e1a484c8942b 0x149a50cc4fd0ee9 0x16ca50dc52906d6) (w 0xe9c1d18043003e 0x28762c687788087 0x197a208c10b0821 0xd9c2654a1f8b6a)) (q (w 0xd4421f4a2189a2 0x34606882a09447 0x24a44e788f913d1 0xad411e83029253) (w 0x16742a485470a06 0x1d5449449cf8b3e 0x127c1f1872a8eab 0xcbc1a48a129253))) (q (q (w 0x1ba403789e293d3 0x4243858a0b02be 0x10ec21f83ed01c2 0x15843b987610692) (w 0x186442888a30aba 0x24a43b687770eaa 0x11343be877b0b1a 0x1ba643c8779014a)) (q (w 0x1d5619684df11d5 0x1de4052877b10ae 0x19d242bc6e90936 0x1ddc2c684971432) (w 0xcb419786e910ae 0x1df43bd8779014a 0x1ba62da867e8ceb 0x288a33ac4950ce9)))))) (q (q (q (q (q (w 0xd40db477b820e 0x99242bc4cb0992 0x278e15382a504ee 0x59c21f806713ed) (w 0x219e20b88669433 0xce2512c4e70671 0x1322513c4530896 0x138c50b4a2989c6)) (q (w 0x28ae0858a22942f 0x28b6264836513b1 0x2774517c42312e5 0xe544254a3189ba) (w 0x139c4b9484b883e 0xbac1824a33865e 0x28de1758306946b 0x28e62aa82bd0afd))) (q (q (w 0x7962d785eb03c9 0xa9a2f5c06f11fd 0xaf42c04a3b84ba 0x28fe1608584947b) (w 0xcbc3954a4189ca 0xe341c789c49487 0x269e4d3851c948b 0x291e27581970949)) (q (w 0x18ea4efc47d13bd 0x154451e485b90b6 0x292648c859c947b 0x1a8a525c0e702b5) (w 0x5ac0ba870b140a 0x1d8c3ba849706e6 0x294196858f093e 0xdac521870b88be)))) (q (q (q (w 0x19d43bc80a508b2 0x1dca08cc7790232 0x16f426489d70976 0x1c2c3ba836309fa) (w 0x15143be8a430a5e 0x29422c81190afa 0x16f63b686750ef2 0x16f2385c8f91491)) (q (w 0x1c2a2dec7790b1a 0x16f41e286a302ea 0xaa42be85450efa 0x29422c81190b0a) (w 0x23aa08cc6750ef2 0x1ddc4a685bd89ce 0x290c3b887670232 0x19d43bc80a5065a))) (q (q (w 0x11641b5849e8233 0x1a8e33a8779014a 0x1c2e24f83e51359 0xf9430f884911e1) (w 0x1dd427e849f0e16 0x277c35185850552 0x29423b867508b2 0x4643be876d0ef2)) (q (w 0x29422c89288d47 0x1ddc2c686a28e17 0x1de408c84770e16 0x4663bc85870cea) (w 0xd5a33ac34b0991 0x10fa351c3b106ca 0x25da385c34d10ca 0xee23b1c32f0aa6))))) (q (q (q (q (w 0x106c19c476d8102 0x21404086088eeb 0xcbc1a28a128c13 0x1df602983b48eef) (w 0x221a432c1031351 0xdc41da48f184d2 0x18ac33e854a91f3 0x24a603383b48cfb)) (q (w 0x10f2374c6e90a95 0x275e20189ad8206 0x24d24efc3910a49 0xf4c2de4935879a) (w 0xf4c4af45bd8672 0x2816201843c92bf 0xeda526c1d10a55 0x1d761a588b10eba))) (q (q (w 0x223a346c3910d19 0x98a527c345108e 0x277c4754a5184f2 0x1a36346896293bf) (w 0x1634447836711d5 0x25c2529c3d3065a 0x137433a4971871e 0x276e0da89da94ab)) (q (w 0x295e0da834f099d 0x27c252cc4170811 0x296e1a5843f019e 0x218e264836d10c5) (w 0xb1e27282c70b09 0x15fa514c3471451 0x10ea52ec4e50582 0x223a52fc3450806)))) (q (q (q (w 0x2941968a6186ca 0x1da452181490ef2 0x28743b387710232 0x1da45218149093e) (w 0x28763b387710232 0x298e1a2870b11cd 0x1dcc1a384e31301 0x298c3b5856310f2)) (q (w 0x2874395849902d6 0x4643b48a430292 0x1cae0ba87670ee2 0x127a3b9c8a505ad) (w 0x290c0a4849714c2 0x1d9c3b881190ed2 0x1de4052832d0e56 0x46624a87790b1a))) (q (q (w 0x125619c83990a49 0x25aa395c4dd0991 0x108425247678796 0xa16142857e8ed3) (w 0x16723b8c13308c9 0x33c0c145058a0a 0xd3421f48798062 0xc142b7859c914b)) (q (w 0x2876228843e9303 0x89a521c2b70f2d 0x105c4344a6183b2 0x298e4b3834d087e) (w 0x252a532c9b3146d 0x17dc10c4a678b6e 0xc14139859c94d3 0x24bc51b4a6b85de))))))) (q (q (q (q (q (q (w 0x122c19c4a6d85d6 0x29c624f8a6f891e 0x29ce17282af0609 0x1e3400c80150e61) (w 0x20c1144a75801e 0x29de12482268107 0x1e5253cc243044d 0xee253dc7890b1a)) (q (w 0xf5c1da4a7d8122 0x2a0620b840694ff 0x2a0e49d81bb0455 0x8aa542c0c3110d) (w 0x88a543c229112a 0x161c3cc4a8983de 0x162c0f74a8b8f2a 0x2a3e1248228951b))) (q (q (w 0xe0a4f2c41713c9 0x1e3453a4a91871a 0x2a4e0e781ba94eb 0x244254ac2090a51) (w 0x4ac0ae4a978266 0x244449b89429533 0x2141db493785da 0x28bc2be4a9b869a)) (q (w 0x25cc5238976945f 0x10ec43c843e948f 0x17fe2ff821a953b 0x17764a581e10bb9) (w 0x10fa54fc92f060d 0xd344b38a5994b2 0x2a86066818692cf 0x25ec548ca91076d)))) (q (q (q (w 0x8ac02b8a869547 0xedc433843e954b 0x2a9e1b2835490cf 0x2482554c441087a) (w 0x299c51b492183ee 0x6c41524a67847e 0x2ab62c687fa9557 0x2abe0c281830455)) (q (w 0x25ee18b831912f5 0x2ac608381010e89 0x132426881cf036d 0x2ace30682d6836f) (w 0x243a55ac2e9060d 0x18341694ab7812a 0x17e62fc84f68c1b 0x2ae636881010d89))) (q (q (w 0xce255dc34b09a1 0xd2c0db4abd8692 0x12cc33a8812957f 0x8d44fc4ac18962) (w 0x253c43389a89587 0x17dc10b48678696 0x2b161be83b48bef 0x133a563c37109f1)) (q (w 0xd9c21f4ac98696 0x84402e4acb86da 0xbc5534211840e 0x1342553c441087a) (w 0x10f2566c02d005e 0x107c21e4acf81aa 0x8cc51b4ad187f2 0x41407f88a095a7))))) (q (q (q (q (w 0x2c009811095ab 0xa7c0828aa095af 0xd9c1db4ad9854a 0x132a56dc3d311d6) (w 0x68c4b64add89ba 0x2b861c7838295bf 0x52571c36711d1 0x35c0a942138426)) (q (w 0x139c29240d7825e 0x1c403d869e95cb 0x1c5403686aa95cf 0xf1428e4ae795ce) (w 0x1c8c09486fe95d3 0x3c3294aeb8f5a 0x88a576c81f002a 0x68400a800f030a))) (q (q (w 0x2bbe00a800f0306 0x1e9c00a800f0e69 0x2bbe0d08aee95e3 0x2822344c6890749) (w 0x2826113822300a2 0x2bba578c01915e1 0x10642044aef8032 0x54320447188e2)) (q (w 0xe92579c71d001e 0x6457946338c66 0xc2c4a14af38e3a 0x246a185c2f308fa) (w 0x2bd6293852b072e 0x88a57bca2106a5 0x101a57cc1d10396 0x24c0b34afb8832)))) (q (q (q (w 0x2bfe0d7822a95fb 0xb3a553c411154d 0xdcc4bc4b01889e 0x2c164a6852a9607) (w 0x19662da86590301 0x2aa2583c3730745 0xd452c4b098806 0x41c57e495792ae)) (q (w 0xcec39c864a94b3 0x424396473988c6 0x2c2e0d782a695fb 0x1022586c3f90671) (w 0xbc0b34b0f8b1e 0x2c42589c43f1623 0x105c5874b11820e 0x522587c441087e))) (q (q (w 0x179c32d4b158a9e 0x125a58cc1a7162f 0x1c8258dc32d065e 0x26e40864b1d89fa) (w 0x129c2654b1f887a 0xf9419c4b218b1e 0xc411443df87be 0x90c57940318056)) (q (w 0xdb44f04b23848e 0xa7a592c57f0b02 0xb0c386421f843e 0x2c9e38b88c90ace) (w 0x2ca604080850c81 0x2be4114805303dd 0x2be60e881cb032a 0x2cae125824d15e5)))))) (q (q (q (q (q (w 0xcbc193894d0ea9 0x2cb6260843a8eab 0x127a526c4e91499 0x161c3924b2f929a) (w 0x2cce1b987189663 0xce259ac37308cd 0x137438f4b3787ce 0x24404b8aa09673)) (q (w 0x2cee114829f054a 0x1024509800d06a9 0x7541b684ee967b 0x62c12a4b3f8af6) (w 0x16c42f78605034e 0xb4c16b80210182 0x217c30582170432 0x62e0f083030c32))) (q (q (w 0x182c10c804105ad 0xc0c0c5861910be 0x78427a404183c2 0x2d0627284ca8317) (w 0xed25a1c8bd0c9d 0xbf25a2c3d90116 0x223a17dc2fb0336 0xbf61ab88e9071e)) (q (w 0xbe624982f90b4d 0x992249c0351539 0x2d1e13e853901aa 0xdac2758523044d) (w 0xcbc19983ea8a47 0x28bc4b9849f07d7 0x2d2e1b988389693 0x228213ec27d053d)))) (q (q (q (w 0x40c3204b4d8e5a 0x10ec1b389c0969f 0x2d4e029822296a3 0xa9414f80cd04c9) (w 0x2d5e1dd849e96ab 0x2ce25a9cb530451 0x2ce638688cd0aca 0x73e0e981cf0451)) (q (w 0x22240a0813f1699 0x148c1db4b598212 0xcb456d4ae395c6 0xcb41c1884c95b7) (w 0x2d6e2748af4909b 0x2d7621d83670b09 0x179c1928005034d 0x70c26d865b0cba))) (q (q (w 0xc7425340058956 0x129e18d8878864b 0x11c232dc43513c9 0x12d4289447181a6) (w 0x197625989e08a27 0x2b52304c08b0c11 0xc6c4b848798212 0x27860448b2892e3)) (q (w 0x2b92373c0190dcd 0x42c58543d387a6 0x2b5622989e893cb 0x2d72519c3311465) (w 0xc4c3134b0b88a6 0x1d8e19b87628c4f 0x2c9233ec4af0cf9 0x67417c4b259212))))) (q (q (q (q (w 0x2a9e0158aa685f3 0x268a594c19516b5 0x12b428149a3833a 0x298e0088a628a07) (w 0x1b9a08fc11f1601 0x114c3bb46e78342 0x2c062c88b0e88a7 0xc2a551c0991545)) (q (w 0x24ec571430b847e 0x1446103851095c7 0x283a578c7a715e1 0x9245824a0f8056) (w 0x2d6e1798a48961f 0x2a4a4fec00b13f9 0x7ba549c035098a 0x2d761118b53040e))) (q (q (w 0x6e25afc32d1235 0x149a0dcc265001a 0x13b2132c4b3096a 0x6c45924b5f96be) (w 0x3fc13082a6964b 0x213642688e896c3 0x2c941524aa39546 0x282602b8a08964b)) (q (w 0x28862658a2109dd 0x136a5b1c58d1019 0x6bc0c14a1f943e 0x2443204b6595b2) (w 0x96414f4b67812e 0x2da600c8aae84b3 0x3c00a80190cdd 0x2bdc2684b6b9046)))) (q (q (q (w 0x34607f80d095ef 0x234a5b6c9d504a1 0x2dbe00888a110f2 0x13e25b8c6810a85) (w 0x22ac2ce4b7386e6 0x2dde2c6878896eb 0x25925bcc0fd0541 0x645764b7b891e)) (q (w 0x640c44b7d903e 0x2dfe258800f002a 0x1b9a5c0c1b11441 0x640c14b8384ae) (w 0x2e1e20d84a4970b 0x2e2635d83c50fd1 0x2e2e381847d1019 0x291a30ac5e30c29))) (q (q (w 0xc5c1d84b8d8846 0xffc4dc46a38d46 0x49c09285b2971f 0x250c339894a824b) (w 0x19ce58e8722824f 0x1c3a58ec32509a1 0xd944ac4b918b1e 0xd9621e844111a6)) (q (w 0x16124acc9e5169d 0x43a1b4c36b06d2 0xa825a7c44f08b6 0x32e12e82e10196) (w 0x2bd212ec0fd0d85 0x40c1504b5f96be 0x2e560d8829e9727 0x2dfa5cbc1091555))))))))) (q (q (q (q (q (q (q (q (w 0x26e25ccc2bd0582 0x12963b484a50836 0x2ae23b4c4fd0db5 0x57a55cc42b020e) (w 0x3c0c244318862 0x3c39e4b9b8032 0x2e763f08019002a 0x21dc5cfc1290ded)) (q (w 0x17e44404ba182ba 0x137442b45f983c2 0x642c38aec90af 0x2e7e09b8b9e95db) (w 0x2bb25d1c3731315 0x207a576c4b50a16 0x1c43f44ba58b0e 0x2ea62b2882c974f))) (q (q (w 0x2eae07780e70da1 0x2eb63bf81e10f21 0x124e00580110925 0x2ebe09981370dc9) (w 0x1e825d8c12b0dd9 0x2ece365870f01d2 0x2eac36480e90f0d 0x8644378876976b)) (q (w 0x2ee600a801c976f 0x5400c800f0ca1 0x17f41d24bbb9026 0x1b45db45fd8432) (w 0x2efe1ed852a977b 0xdb61b3836d108d 0xc1a5e0c4211115 0xaac1824bc3846a)))) (q (q (q (w 0x12f40e184da978b 0x2f2603d8902978f 0x2f2e119806d11fd 0x9542a586070cfd) (w 0x159c3fd460784de 0x12dc259857c979b 0x14c0248212979f 0x1e440d288288427)) (q (w 0x20e20d2c21b1102 0x26cc4464bd1911a 0x2f4e5a98ad89367 0x119a4b7c19b12dd) (w 0x21442e347738ee6 0x4dc036815c8b8f 0x2ef60f08bbc97ab 0x1962306c60d042d))) (q (q (w 0x69a2a4c59b0a92 0x196610b82190042 0x2f5e26581cf1441 0x243a5ecc37113cd) (w 0x1a145434085810a 0x2f762b7859a97b7 0x2bda5efc091044d 0x18bc1a14be1959a)) (q (w 0x18be04b8a868687 0x14a25f1c4dd0afd 0x25ac22c84eb07ba 0x16025f2c57f0b02) (w 0x6ac5a04be788b6 0x167c49183069683 0x22641038af497d3 0x1ab41f4852897d7))))) (q (q (q (q (w 0x91c121874097db 0x2fc61f4852a97df 0x182c16a82951339 0x1e1c182861910a2) (w 0x26725f9c13705d6 0x2fcc148828d0d16 0x1e1c2c687ef026e 0x1e843fd871705d6)) (q (w 0x2fce0b5897e8d17 0x1fd25fac23f15d1 0x1b423fac7870aca 0x119a368c2ab02da) (w 0x1bd25fbc59f09e2 0x2fdc5fcc47d02d6 0x228c3488bf305ae 0xc1430c861b0c16))) (q (q (w 0x1e1c36887ef05d6 0x1a2c3d087f70b1a 0x11844a6468b8ff6 0xb5c0338a608da3) (w 0xf542dd878782ba 0x2ff6148830497f7 0x2ffe428860b0f0d 0x1a2e34585870ffd)) (q (w 0x1fea600c149093d 0x161c3fd468b8d16 0xc1414682d49807 0x85c14982d2980b) (w 0x268e21089a28527 0xa4e42f860b0525 0x2234146828f0c19 0xa4e17582930c32)))) (q (q (q (w 0x1836119816f0d59 0x13ec27e89690ff1 0x30265da8716980f 0x29b2605c86f0431) (w 0x2fdc16b4c0d83b2 0x182c4518691181f 0x304e30c861b1823 0x1fdc327837313cd)) (q (w 0x279e3d0813717f6 0x289260ac0c30c0d 0x2896294852b0a1a 0x28941f0c3e1166d) (w 0xa7432d8542966f 0x30660f082d2982f 0xb5c16980c111e1 0x306e070899c8183))) (q (q (w 0x307603381d911dd 0xa7c5a980311541 0xb5a018c1b11556 0x307609b8877183a) (w 0x182c4ce887305a9 0x4dc183861910a2 0x2a265a98a8890e7 0x274a60fc0f31141)) (q (w 0x182c06049d383aa 0xc1c0208619056a 0xf9c29542b583c2 0x15c428c43e789be) (w 0xad402084ff1843 0x8d4183861f121a 0x138c22e85849847 0x4dc3c3445d8586)))))) (q (q (q (q (q (w 0x9e413f829e8f0f 0x8b4154803084f3 0x30961758a37060a 0x2f6e1eb809917b5) (w 0x1e845f98c0d11dd 0x14f41534c0d8d16 0x234049887915ee 0x307438b8bdb181a)) (q (w 0x6c4175858d0fde 0x309430c860b10a2 0x21e63dd87a10d16 0xb5c4b7816912fd) (w 0x1e1c0ec81ef0e2e 0x1fbc018822316a6 0x1d5443c858d045a 0x182c3fd81b10fe6))) (q (q (w 0x1a2c612861910a2 0x1ffc17588750f76 0x5ac38b47878f42 0x1fbc23e8c1d0dea) (w 0x1e1c3fc858d1286 0x182c34887f70ff6 0x309430c861b10a2 0x1ffc17587bb10ea)) (q (w 0x1e1e3b5868b0f42 0x1fbc09b8bf30e2d 0x2fb243cc7a10b1a 0x140415a822d0466) (w 0x1cfc3f887b909f6 0x1e84175868b0516 0x1a3c2a4818a856b 0x182c118822f1272)))) (q (q (q (w 0xbac16b8a6d0c1e 0x1fe415a887903c2 0x1fc43dc87f71846 0xbac345828b0e7e) (w 0x21d425c87fd0f42 0xad63fd87ff0f0e 0x1ab2280c07b10ed 0x1fe22a4cbd502ea)) (q (w 0xaf42cd8bef09fa 0x8b405e88730c0e 0x1a4423c899d05aa 0x304c428860b17fe) (w 0xbac14586190c36 0x1e8409b868b0ad6 0x1d9c1c883568c1f 0x2f942c0896b08b2))) (q (q (w 0x2cec2cd81a90a8a 0x1e1e3dd87f3180e 0x77c3fec2691509 0x190a4bfc2d705aa) (w 0x267403a8079017e 0x25fc30885b910ee 0xdcc4f3846b08f2 0x1a3c32787870fba)) (q (w 0xaa40e28bff17f6 0x28dc1828c25045a 0x1fc43dc81370c1e 0xbac14587bb0e7e) (w 0x1fdc15a87a10ffe 0x2fcc3d040758d16 0x183e11f894a80f3 0x190e1758bf91825))))) (q (q (q (q (w 0x23040b38551182d 0x89c0f480570e82 0x2f4c5b281a9011a 0x8b4154868109e6) (w 0x190c51b8305184a 0x164c03a871700f2 0x1e843ff82eb0f76 0x1fbc3fb868b056a)) (q (w 0x14a423e861280eb 0x1ab42a483e90dea 0x8cc2dc868f0ff2 0x1844305822d046a) (w 0xbac09b82d714da 0x29b443c859280f3 0x78403c87170c1a 0x1e843f780750ed6))) (q (q (w 0x300c55687f70ffe 0x1e603d8bb680eb 0xad60f08ab31101 0x8722a4c55f1081) (w 0xbd2306c15f10de 0x24449d42f58c2a 0x185602681568c27 0x2262321c06d113d)) (q (w 0x8aa39fc20f0412 0x8cc321476b812e 0x1e3c26e87928c87 0x139627284ce8f0f) (w 0x1e862b385630f1d 0x14aa3f8c1d10451 0x9361ed84e9049a 0x21be4968a430d91)))) (q (q (q (w 0x10ac5da80eb0d85 0x21e603d815e81d7 0x6a4114497f81d2 0x545cd49e7848a) (w 0x37c0904a438342 0x8cc0388924950b 0x1af415686a4955b 0x2cee0c1829e9567)) (q (w 0x37a5cdc3730eb1 0x20fa063c0c7084e 0x202206fc6ff05e6 0x2a62213c6ff0256) (w 0x4cc3794bb787aa 0xaa41524bd38fbe 0x86c18481a317b7 0x1bac2b0870297cb))) (q (q (w 0x2fbe26e858497db 0x3be3f780ef0f11 0x2fce18e83170991 0x2fe6182886d01bd) (w 0x2ee600780191771 0x2fee005800d0299 0x2ef25ffc1370efd 0x61c59d4bbd8466)) (q (w 0x300e49988369677 0x3012603c00b06a9 0x175442888a70c32 0x30361b986fc980b) (w 0x6222a4c5490ff5 0x1602609c681036a 0x3a60bc2c50aa2 0x13f43f342c5858a))))))) (q (q (q (q (q (q (w 0xab43f54c1d8fca 0x1e843fa4c238f0a 0x3096483882c8feb 0x309e393855d0e3d) (w 0xb62614c5510afd 0x14244f942d983c2 0x4d41ba846a9857 0xdd61018a42826b)) (q (w 0x1f925d4cba90f29 0x2edc3274c2d80f6 0xdcc0958750985f 0x1c845ea86b69863) (w 0x78441b4c338f56 0x15843c44c358f62 0x2a5c4064c37901a 0x1ec441b88450e06))) (q (q (w 0x244609489109873 0x30ee3d681e11065 0x30f63d988770e51 0x30fe3cc85611089) (w 0x1c3a617cc2f0e11 0x1ec2620c79f00f6 0x1faa621c77f0ac2 0x30cc4034c458abe)) (q (w 0x1e4c2b0883c9867 0x1b242b286d8988f 0x157c07486e09893 0x2ee63598bb89897) (w 0x2a623a0c55f0e81 0x313638287ed00f6 0x20123eecc450fb9 0x20c2622c7ef0ac6)))) (q (q (q (w 0x1fba627c7ff0ac6 0x1bd23f7c80d0abe 0x1aba628c7030abe 0x86a629c7df00e2) (w 0x20243578c53046e 0x1fe42af883c98ab 0x3166015825e98af 0x203a61ecc3d101d)) (q (w 0x14a262dc7b3026e 0x31763ae88b10722 0x317e3d4855d0f61 0x1b435781370d4d) (w 0x622630c15f02b6 0x20b2631c1030216 0x4f423a4c658aba 0x1ecc0f08838827b))) (q (q (w 0x3196632884088eb 0x284a264c4b30991 0x319e1a589f10836 0x2e12634c34b087d) (w 0x2e1600a81a1001e 0x1ec62081370fbd 0x21a2635c15f02b6 0xd2c4a788698632)) (q (w 0xcc21b88ce98db 0x233e2c686d2886f 0xe9a434c8690771 0x22f446c821b097e) (w 0x8dc57486790ce2 0x27240dc8b54897f 0x26944ce86f68373 0x1ec43387e898df))))) (q (q (q (q (w 0x74c2654c7180ce 0x224c10c4c73835a 0x31d62ae88129127 0x1fde41485630fed) (w 0x1fe263bc9431011 0x1bd263cc82b0ac6 0x2b6237ac6fb0ac6 0x203263dcb3b036a)) (q (w 0x219a63ec8050aba 0x157441b4c7f811e 0x283e1ff8a0e9903 0x320e35e80710fd5) (w 0x59a5d3cba70d75 0xa1c0634c85811e 0xa1e2c38a52818f 0x2ae2529c09916cd))) (q (q (w 0xa2c0754ab981f2 0x1d56198875481d7 0x2d625b3c01716dd 0x4244ac4b598856) (w 0x2416132890492b3 0x792255c4ab143d 0x67451241e582fa 0x28960ce8b36943f)) (q (w 0x26ca59bc01b16cd 0x92c51249b385d6 0x5144ab8b588497 0x290a4abc10902c6) (w 0x2e9c10d4a25840e 0x1ab42af86bc9487 0x1d063a08b6a8d5b 0x1c125acc58f0d4d)))) (q (q (q (w 0x11f43764b678266 0x1b454c4b6b8f46 0x1c9435d880b0e02 0x17761e285dc96df) (w 0x2bda643c133126d 0x3c00a80190306 0x4cc4024c898342 0x4a44c44c8b8df6)) (q (w 0x2bac4c48722991b 0xc2647c7f90dba 0x2412648c1b111f6 0x14f414f490596be) (w 0x281e19d8a0696bf 0x1772649c5911015 0x4a416a45dd846e 0x321a64bc2ed192b))) (q (q (w 0x1c84372871908fa 0x2dba643c7230e1e 0x244441a4c998b22 0xce2488c7010f5e) (w 0x326e24084830eaa 0x221c2f68003034d 0x62a001c17f0bbe 0x6fc00184a9095a)) (q (w 0xb5c10e81fb04d6 0xe0f0888105b2 0x95428386250c05 0x16740ed838b04ea) (w 0x5540a980d70b3e 0xbb464b847d05ae 0x62e41c86fd0db6 0x229c49e85fb0005)))))) (q (q (q (q (q (w 0xe09b85d50bb2 0xee20dfc40310c9 0xc5c00b83190136 0x220c39041db8022) (w 0x9ae0ec82d283f7 0x1c6216cc58716f9 0x14021c5cbaf173e 0x2d4a254c07b0006)) (q (w 0x9845c944ad8352 0x100608184008a0f 0x35615380d513c5 0x307a312c97b155d) (w 0x17dc183486581fa 0xc242b8851c8bef 0x9ee13d81569107 0x222260fc5871089))) (q (q (w 0x161c5e04c97811a 0x162c4214bc18a86 0x1df602d877c993b 0x12b203fc07f14ed) (w 0xe444b144ad848e 0x223c1d8832d066a 0x327e17482d694ef 0x328602c80510b55)) (q (w 0xb525e0cbc11725 0x1884308830510c2 0x21860b5814a8c43 0xee2651c1e114d9) (w 0xb7c1534ca59522 0x329e1298c1885bf 0x2ad2654c37b12d5 0x18ba655c1e1125e)))) (q (q (q (w 0x290c3bc462f835e 0x32b62c787fa9487 0xb7a4b3c00d12cd 0x2cfc15142df92ae) (w 0x255e55d8541099e 0xeda312c0990c49 0x2040bc4caf80aa 0x32ce2a789c29963)) (q (w 0xf2c0a483f71289 0x6c5868944996b 0x113c5e74945928e 0x1dde2268776961b) (w 0x32de18b83190761 0x32e618d83170875 0x32ee1168227127d 0x2cec15380f7059d))) (q (q (w 0x64c0c78183030e 0x1a3425989de997b 0x23ac25986928d1b 0x14921ccc3990d27) (w 0xa8a65fc4b3096a 0x8d445940c98192 0x121464d48b390da 0x132626488629937)) (q (w 0x1d2431c3191951 0x62455d4ca9995a 0x296e1a58a5b153a 0xa9a660ca670f45) (w 0x10f421f853f098a 0x33161fa81489987 0x22ba266c1a30999 0x8b41114cc7847e))))) (q (q (q (q (w 0x46e08d810c9993 0xce2075c0eb1811 0x113c22688230fae 0xece23683b29813) (w 0x11b6458838f0eb9 0x25da3aecb8d12ed 0x2e3620c842313e2 0x1dfc665c3c514cd)) (q (w 0x1e643c287910d4a 0x1c42ee4ccd8f26 0x1c417482b48bbb 0x1e4435287610efe) (w 0x207a3b0c7850dd6 0x120c24083390b1a 0x59429d89a8999f 0x28160808a0499a3))) (q (q (w 0x2882667cccf093d 0x49a669c183031e 0xbcc4a14127847e 0x211c65c8abc99ab) (w 0xaa42a28a48957b 0x242266bc5850afa 0x33660cf81990592 0x10ea66dc4dd1459)) (q (w 0x33543d943b38766 0x337637687ab0f5a 0x132c66fc1c91651 0x27aa42bc85709ba) (w 0x3386227898307ee 0x13742ab82c90b09 0x150a671c9dd13a2 0x1a2a672c4190846)))) (q (q (q (w 0x2f3c5c6468b995a 0xe0c1dc4b8d889e 0x339e1b1843a995b 0x33a611f82ab115d) (w 0xce2093c2f3024d 0xc0a675c81b0f9e 0x2540b345b78b6e 0x1ec46018a6c99db)) (q (w 0x8b41158561108a 0xa2c4d085291526 0x228c2328c3699df 0x33bc65d83090c32) (w 0x24b623b828b125a 0x2a4c116822b0ec1 0x161c4d085291986 0x31523b0c43f0b1e))) (q (q (w 0x186442f88a308ca 0x46415481a30612 0x32ec47782a1054e 0x11dc4968761199a) (w 0x14fc1f6843f0b1e 0x10f420c8497066a 0x314c44047618b0e 0x1a442328cdd100e)) (q (w 0x186430d885f1146 0x21b406f8300925b 0x4644a080df925a 0xaa46618a9312b6) (w 0x1d844ee85810afa 0x2c02b89cd06aa 0x1064298814b092e 0x10f421f83ed0806)))))))) (q (q (q (q (q (q (q (w 0x5bc0b181611636 0x161c23b816b02da 0x1dca0b1c1230b1e 0x1a9c1b981e105d6) (w 0x1aac35b86af0d7e 0x8b411381190466 0x24b62b087908ec3 0x314e41b8c830569)) (q (w 0x1e4435280710569 0x314e62985610f0a 0x211441e89370e05 0x24dc3c94c55906e) (w 0x24de3cc87910dd6 0x20e43f68b35101d 0x58e24d81629907 0x4cc08c87611945))) (q (q (w 0x19b45578677115a 0x41c5588735030a 0x19ba336c1650202 0xbc558c7310ac2) (w 0x10f421f81670806 0x328e2c785870cda 0x4244eb8b130e59 0x2c4c0b78ca29627)) (q (w 0x261c0c982c89947 0x100c298802f0b02 0x19b421e843f02ce 0x11dc0b6816f1946) (w 0x58c589858f0b0e 0x764497466d82d6 0x14a402e822d0612 0x126c4e6839b071e)))) (q (q (q (w 0x24741844b1391e6 0x33945a98253045a 0x106421d84c10ab2 0x73c2768b13092e) (w 0x126c65f89a11636 0x7b2276c58711e6 0x1d84294805b0422 0x13b408c8c53045a)) (q (w 0x163c2c3847711e6 0x8462c78c430936 0x9aa589cb67101d 0x9ae144805d04a6) (w 0x125c06d839b071e 0x19413540db8026 0x36c19984250702 0x36e0e78243002a))) (q (q (w 0x172135c38f0701 0x36c127820b0406 0x167c27d852903a6 0x186430d860b0d22) (w 0x2c4c52483050a8a 0x2684135847711e6 0x21bc1088c43197e 0x163c2c382fb0936)) (q (w 0x82c11340db8596 0xe6c62980650232 0xb5c0ec805d0ec2 0x196479826b08ee) (w 0x19461b813317d9 0x23cc18286190c16 0x1bb418587ac80cb 0x1e8c3d586a70f66))))) (q (q (q (q (w 0x21bc06d80650423 0x163c2c3810902ca 0x30e2032c16d02de 0x217c3058881125a) (w 0x310c47983010c32 0x8b4294894081b7 0x244a144c86f01b6 0x268415481a31282)) (q (w 0xa2466182a1054e 0x29424b8335139a 0x106429f835500ce 0x10f421f816711a2) (w 0x5bc005858f00ca 0x5b424d85871636 0x1e243b886ea80cb 0x228c16b8c8b0aca))) (q (q (w 0x23cc18086190c16 0xb2e2b287a88513 0x76414482fb8efe 0x14a402e82a9045a) (w 0x14c44e6839b0b02 0x33844e0849707da 0x2c6c1358477138e 0x1945e7849b0b0e)) (q (w 0xc062c781630cda 0x89c49d820b04a1 0x31dc403430b80ba 0x118c0998c0c866b) (w 0x186c4518691066a 0x10ec1f683050c32 0x24c42628bd31626 0xb240dd85510afa)))) (q (q (q (w 0x7640f488c10396 0x23cc005895b0616 0x1bf402f81548617 0x24c40ec81e100ba) (w 0x250c37f405f91e6 0x2c4c19a81330dfa 0x186c2e6869100be 0xc2c052893f0606)) (q (w 0x5bc108816f11e6 0x1a6c66586ca80bf 0x1b6c37186cf0dba 0xc04666805f0556) (w 0x5bc135858f08ee 0x1940b685871636 0x1ada02fc1630cda 0x24340f08c3b15d2))) (q (q (w 0x2f4c181861f124a 0x250406f821111e6 0x15f44ee82a909a6 0xfb429883550b02) (w 0x23421e843f014a 0x11dc02f806702ca 0x2c6c0b7800b0b1e 0x58c33680650b0e)) (q (w 0xd54661857c80bf 0x42421e843f0a62 0x2c0b1806500be 0x17e2c38b1b0cda) (w 0x320c032c4650669 0x17a052c69111b6 0x2a4c54e405f82d6 0x13444e6896281bf)))))) (q (q (q (q (q (w 0x10ec20c853b092e 0x58e65f85871636 0x36c394807b0fd9 0x11dc43788f31492) (w 0x3d42a2858f0232 0x10e42a1855b0326 0x2c6c1aa84c119ca 0x2a8424d8cbf1342)) (q (w 0x310c11680330b0e 0x339424b89cd0a52 0xcc55083550982 0x268406f81631636) (w 0x17c24d8587197e 0x288c55840db8b1e 0x106424b89cd12c6 0x161c58d843d0806))) (q (q (w 0x2d74294426b997e 0x2a1c04e80af0603 0x58c135803301b6 0x268406f858f00be) (w 0x36e24d8587197e 0x69442f86191119 0x7846168b3882c7 0x1e20b1c1630512)) (q (w 0x1ca43f6880f08ea 0x27203cc2fb02c6 0x90c1248179058a 0xaa403c8119150e) (w 0x14c42948581045a 0x125c4e089cd07da 0x36c67089c709d2 0x11dc65f89a101be)))) (q (q (q (w 0x161c58d805f0b1e 0x292461f40798936 0x150c2a2886f11e6 0x131c21e8aa101ea) (w 0x124c0c183550806 0x2c6c23b8a87153a 0x315206dc58f0b0e 0x23345cf89370ac2)) (q (w 0x161c23b80db0232 0x178a06dc07900be 0x7d4257863f038a 0x103c1f98a3714d6) (w 0x320c0b1c3050b3a 0xb5416b80c302fe 0x236c34880a50c32 0x2e842ea8851114e))) (q (q (w 0x310c47988cd173e 0x10fa0bfc5870b1e 0x5fa017c02f0056 0x310c06d826b80ce) (w 0x17c2c784770856 0x14043f240db80f2 0x18640f08851100e 0x24c2144c30714da)) (q (w 0x5dc36e8c3b0556 0x24dc1448941046a 0x2a1c08c8c87173e 0x37e4798cd701be) (w 0x193c4c5862317f9 0x203c5898c8306e6 0x1ca43cc88390fda 0x2c0a06fc8f301be))))) (q (q (q (q (w 0x2cd437e428989fa 0xb5c17686f30dee 0x31bc2ea88a711b6 0xa2439142c5973e) (w 0x1c6438a87210dca 0x163c2c380de8513 0x5f4061816281bf 0x23cc16b80a505aa)) (q (w 0x214430c8691114e 0x2e7c5d081638baa 0x192461e430b8512 0xc2c19acb131906) (w 0x161c21580df00ce 0x292c36540df8b1e 0x1a9c327817707aa 0x4ac618899f0703))) (q (q (w 0x1e7c3d586ed0f5a 0x37c387877f0f46 0x17c23b807901b6 0x7643b040798b1e) (w 0x229c30c82d7146e 0x2aca06dc5d510a2 0x4642768c2313ea 0x11dc06d8ba115ce)) (q (w 0x23345cf858f028e 0x125a06fc58711e6 0x10640a3c1d90d06 0x5dc4378b1f1262) (w 0x23cc4668b9f01be 0x30fc009858f0b0e 0x18645f440df8b0e 0x2e842ea88510d22)))) (q (q (q (w 0xcd42c388f3119a 0x163c23b80df00ce 0x160206fc49b0b0e 0xd54298843f0236) (w 0x32fc2c389c71382 0x46c06f8c428237 0x17c24d85871636 0x1e4009800b0b1e)) (q (w 0x308c0378ab281bf 0xfb4052861b060a 0x36c63780e1087a 0x186a08dc8f3173e) (w 0xc141f680a5814a 0x46c0bb886f163e 0x161c21588f302fe 0x46e1448b9f0b1e))) (q (q (w 0x182c326868f00c9 0x46a032c2d70c22 0x10ac135801308ee 0x46e2c38c3f08ee) (w 0xfb4549886b00c9 0x464070843d087e 0x2e7c06d8ae718de 0x19206dc8f30512)) (q (w 0x1961f68419028e 0x335c06d8177163e 0x11dc21588f30616 0x46c009858f0b0e) (w 0xc2c0338289173e 0x36e2c384770856 0x1afc07381770dc5 0x20fc1b98c311316))))))) (q (q (q (q (q (q (w 0x20e43f6880f0e0a 0x11dc06d87290f32 0x4ac1c040db8b0e 0x1bb43d68c310e12) (w 0x1e8c3cf87ab0f66 0x37c06d870f0efe 0x17c2c7858700f2 0x14fc2ac82a680f3)) (q (w 0x1d1206dc43d087e 0x190433b873d1746 0xa9a06fc0e10216 0x2d3429f811b8926) (w 0x275c21580df087a 0x188c3478980828f 0x2cd4176864f1146 0x1c843728727175e))) (q (q (w 0x201a0bfc7190e2a 0x2e7c08c81e10316 0x62c03f81788317 0x7642e688a70d22) (w 0x5fc63782c50baa 0x161c06d80e101fa 0x1fe28a81470516 0x92c0bfc0fd02f1)) (q (w 0x13a41aa8015087e 0x2c67089c7147a 0x126c2c38cbf1342 0x1fb45d1880e8317) (w 0x1fc07087291072 0x32fc4d0818b01b6 0x51c24d85871636 0x1fe23b805f00f2)))) (q (q (q (w 0x31bc07080650879 0x23cc185806702c6 0x163c2c384770856 0x11dc0a38289173e) (w 0x14fc45f835480cb 0x313421e843f0232 0x193c4c583d501c2 0x203c5898c8306e6)) (q (w 0x19439488390fda 0x11dc0a3800b00fe 0x1e42c38b1b00be 0x36c070815a80cb) (w 0x46a03fc58f0e1e 0x270439a853f0216 0x268403f89c70316 0x1e9c4eb849b0b0e))) (q (q (w 0xf543478cdd0b1e 0x4ac4cf864f1146 0x1e8c3cf87ab0dda 0x11dc03c80650e1e) (w 0x161c58d805f0b1e 0x139c3aa887e80cb 0x126c65f89a114de 0x262a03cc0650b0e)) (q (w 0x332c34f407f81c2 0x36e38a87210e46 0x200c3f08ba3102d 0x308c11f89b28237) (w 0x51e60e87e70d56 0x33341b98561106d 0x51e0a38c371316 0x25042ec85fb0349))))) (q (q (q (q (w 0x58e08c8ae718c2 0x15f42a882c915f2 0x163c1a483670b0a 0xac54381628317) (w 0x43450b800b0926 0x62c21d84030a76 0x38408d8a6f028e 0x5cc2c7858708ee)) (q (w 0x1e4032817501b6 0x39c36b411b80be 0xd2443f41638f1a 0x11dc0a3816314de) (w 0x15f41b38a6e828f 0x10fc2988147179e 0x5d406d811b087a 0x17c032858702e6))) (q (q (w 0x119208dc0790b1e 0x1d4435f4147826e 0x1bc35f416382ea 0xdcc09b81628317) (w 0x20e43f6880f107e 0x1e408d81638e52 0x1e602f80650b0e 0x1e9c53787550595)) (q (w 0x39c15585ea8237 0x5d436586a7047e 0x46c3d6824b82e6 0x1e4387877f0f3e) (w 0x19402f858f0b0e 0x1fac2ae87e280f3 0x267432481468237 0xfb46138c7d04d7)))) (q (q (q (w 0x139c26f843b01c2 0x268453783671596 0xa2623b849b197e 0x1f8440b8ccb0d65) (w 0x26ca162ca7119d6 0x1fac367823f056e 0xb2e60e87e70d56 0x20dc41982eb139d)) (q (w 0x1a4430c874f102a 0x1754428831306e6 0xc2e4ce826b1316 0x1adc35c82eb1285) (w 0x228c1ea868f13ea 0x10f41f681470c9e 0xc2e09b830b01c2 0x201c3578ccb1011))) (q (q (w 0xb2e165830b066b 0x8fc4d982a910e5 0x1f9c3ef86ab05d6 0x8fc5e8430b983a) (w 0xdcc30c88330d6e 0xaa44ce898b10a2 0xe0621e8b0b01c2 0x9ac2be80e11595)) (q (w 0x161c1c083ed0a62 0xd64165830b066a 0x5cc0ba80db058a 0x123c24584770936) (w 0x17c032828900f2 0x161c14481630b0e 0x317a03cc06500be 0x25343aa89a109ce)))))) (q (q (q (q (q (w 0x36e3d38a6f0916 0x1bc1e286331295 0x1eb40ba86a7047e 0x1eac3d9837301b6) (w 0x1e438787a30f3e 0x163c2c3805f00ca 0x10fc017835480bf 0x2cd2032c1091112)) (q (w 0x126402f40799146 0x4cc176877280bf 0x27e20b1c37301b7 0x24b441b426b847e) (w 0x5c08480de8513 0x158439840df8036 0x234c3ce8c0901be 0x5c00d83291972))) (q (q (w 0x163c02f80110656 0x39c42a405f88ee 0x15444ee40df978a 0xb2e3248b34858b) (w 0x11a2185c2a90a09 0x15943c44335872a 0xe6e2748a3e8703 0x103e41485650f21)) (q (w 0x2de2066c0cd0a2d 0x2f3c4bb44258586 0x250c4558b3488cb 0x20ac2b2879288d3) (w 0x123e2b286a48917 0x302249c55d1055 0x2662060c2d3051a 0xe0440242d386e6)))) (q (q (q (w 0x12662b287988703 0x23d4174855d0e05 0x137e6408828898f 0x4240a58c07087d) (w 0x124c41e44ed80ca 0x131e16884c68927 0x208a158c2b10b5d 0x8b4181450598ea)) (q (w 0x17ae20c89ee8a2f 0x37a093c3c5024d 0x18e45e1463f8256 0x20e0d980828c73) (w 0x1ce2165c2cb02b9 0x19b621e843f07da 0x1ace325893905a5 0x1fb43f28c1d09e9))) (q (q (w 0x6ae0d584e48e73 0x6ce1a881b309a1 0x1ca439082d30e45 0x18e631c894289cb) (w 0x1bc3a7c23f11fd 0x205659987208ec3 0x1a261b9868908c5 0x2cf242ac65b0541)) (q (w 0x17ae02f89c10bd6 0x27a2435c5611081 0x612455ca6f16f6 0x230615389e50206) (w 0xa9c1548253123d 0x2bfa469c1b11556 0xe444cb492d8056 0x24c61eb852906ae))))) (q (q (q (q (w 0x28c42f5c9550bd5 0x1fec22789c51466 0x2df249bc7d3103e 0x147c17c85a705ee) (w 0x13da17bc7d3130e 0x3ac38642f986e6 0x32fc43140eb976a 0x1a8e22783d70d46)) (q (w 0x336a42ac8550a85 0x36a395c72b062e 0xdcc0f080db88fa 0xd5c0058ae092ef) (w 0x5bc35f498185fa 0x1bec17687a8930f 0x265e01681ba9317 0x2ec24cfc955093d))) (q (q (w 0x125a4d9c15b133a 0x125e65c8b2f066a 0x12aa4e3c06f02bd 0x273e28e851b03fe) (w 0x1eba4f2c06d02bd 0xac54849e99926 0x2ea45e6834b12ce 0x2aea4f7c00b0516)) (q (w 0xdec5138325153a 0x27bc1a587d3103e 0x2ea45e6886b0016 0x113c43549ef8516) (w 0x8b411349f9979a 0x22bc15485809523 0x6dc02a805b1522 0x20ec192867509a6)))) (q (q (q (w 0xeec4358c6713ba 0x27bc3e98a5b111e 0xd2c4fc8a130666 0xdfc1458ba9179a) (w 0x2ea43e989f914b6 0x6de4f78bcd0516 0xd2c53e8325157d 0x2ea45e6800b036e)) (q (w 0xbc52d49ef8516 0x253c4fc89ef1523 0x2ea45e687d3036e 0x31c09041b78516) (w 0x3e40b48a190076 0x23644e387250ef6 0x19e4338829107aa 0x2e2411f8bf5115e))) (q (q (w 0x20ec0db87e90d76 0x2ea45e6845517de 0x1672063c86b0516 0x5dc06340f985e6) (w 0x138c2698581058e 0x21ac5e684550b0a 0x247a063c28b1752 0x26940b4c2950522)) (q (w 0x1c0447b8129180a 0x265464e491f8f5e 0x202c384883493df 0x228c2c588430b22) (w 0x1fa448f89ef0c32 0x1c924f7c701036e 0xaa40b989ef02da 0x281c1d340c7818e)))))))))) (q (q (q (q (w 0x2fbc1418b8693df 0x121c45549f993ba 0xe9a455c7d3103e 0x2cbc31b841b109e) (w 0x271c41d85d913ba 0xeec35d806f0ec2 0x207c455849f02ea 0x1fa41458ba90fa6)) (q (w 0x1b7c15580e7036e 0x2f34435844f018e 0x202c179863e909f 0x1c042c585911086) (w 0x31c36f884f123e 0x213e14182c88c7f 0x284a31fc63f0e49 0x122419d849f07d6))) (q (q (w 0x20d44058ad5160e 0x1fa43e9881f0b12 0x134c674491f889e 0x2841e2891f1692) (w 0x1fa41458ba9103e 0x145406386df036e 0x6de5e6886b089e 0x6dc48fc16f0d75)) (q (w 0x5bc31f41b78c7e 0x18ec311826b0d76 0x6de0db80c70dbe 0x17f2135c9f7099d) (w 0x2e222fec37303c2 0x337c590463f82de 0x74458249f789ba 0xa0e14185530592)))) (q (q (w 0xa0c4b9832519c5 0x137422789dd17de 0x2ea406381b71076 0x207c145886b179a) (w 0xa6c21e40c78fa6 0x198c19284cb13b2 0x16144fc8a331462 0x31c3ca87d3103e)) (q (w 0x2bc12741b789ba 0x336c4d7820d076a 0x2c144f989df1136 0x25ac22b83dd064a) (w 0x1f4c40f81b7089e 0x6de26e80c70f2a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,5821316506247402456388216608251918),(2,297137347494770285183347638311),(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(20,109962371203209),(23,118761685377159),(24,8523269561548874842287),(30,118211527385238),(32,17780493412829043520404109742081171490),(33,8296332496021207130562548075782162),(47,1094496220117393614),(50,569517707998561919610821795994),(58,14362820694),(60,15237492540627860709402),(63,5571331091458748276767),(65,1040428282691068039),(66,1040445877024596103),(82,6511277477095578922831610944913434),(96,777456570030584210928213245992),(99,1982519),(100,64079857665644473118539925),(101,6936818046012461760659),(102,102266997989527),(104,828762947421692051),(106,8929174493463661822102),(107,85837127803408787347546131),(109,4612095886679368613917),(111,270246216292581401),(117,963870386419859479),(119,8043744286519219970071),(124,1711436585662906397),(140,1425454),(141,136354878570574),(143,977399329055998120),(146,123615100178952994481725446),(147,37783101309053563033591825),(154,12765628834200420605963),(158,8117553796212875042955),(163,12765561280206010277919),(164,1026937277300465858),(177,309517351981630540618521722909),(180,270248416926449687),(191,7932924197298804809872),(192,23757373539),(193,873790146729820294),(194,873792345753075846),(195,873796743799586950),(196,124804368777350),(197,9297807599670978142223),(198,14905419600110310195234),(199,873791246241448070),(200,873793445264703622),(201,873797843311214726),(208,107214464712872),(210,91282385702865980080119822),(211,10847144912192706764806),(213,1121523314097250473),(217,1040455773166362759),(219,1135044011537342695),(220,599232499111769452597506064552),(221,1035927981128999046),(223,8966158069548157690003),(230,1562881575808245820),(231,128104850071694),(237,932352336927637648),(242,247605539200129040543652315146),(243,10994736881380184383498),(246,102266259734699),(247,102266125508746),(248,102266259726474),(253,91280762353413122446049294),(264,623994323392626707739267514424),(265,584376614251204040031361687691),(271,6789226075725338370219),(293,56220843398669593917972511),(294,1121528812259319953),(298,1378131176279400466),(300,828762948898177171),(302,7932924197298468274200),(303,1094477526070509718),(305,837769598330101906),(306,16175112368),(309,100953866267494516076961806),(316,103916131229862),(317,66497856869826268782346380),(318,1103483076057931942),(322,1121523863249158325),(323,133606837706953),(324,16644489322),(329,4611951761045194137642),(344,117270269065076169429549090),(346,32340979549718945017839630),(348,2434136757675242939008448914014232),(354,9187573055923462799541),(355,1121523315305160857),(357,32342160285471891861487630),(358,175925618925585),(361,109412398870107956041179215),(364,139100301918376),(367,599227965676834869090075197586),(378,2515266397298923014271456770277404),(379,42041886290877161822192274570087039133),(380,13355929156955451023402),(381,126456320933946),(382,4665501444231601647912746288169094),(384,8892267494516890919078),(389,114857140314784724117061689),(402,1982691),(410,132505983885488),(417,15053002578592818323462),(425,963883583378350214),(426,1035941177416278150),(427,69521130771167260737863874),(434,8412710711340798935190),(436,136903225057464),(438,1094502817254269129),(442,1026919682966642856),(443,12175328513094859710474),(444,12175328519691929477130),(448,126458468417626),(449,119860459298954),(453,981871590654828571),(460,623996742093045888656351035592),(461,1121528812863414441),(473,547235694022723810578241470606),(487,8412670175645416308881),(489,1121528814205788361),(490,3547423),(495,1026937277300359313),(496,8892357580805304238225),(499,1085494517279621265),(501,1080981022584717456),(505,1522263958689046546),(512,986407080079843475),(515,981902380739747986),(516,1089990970819895442),(519,15436529770),(520,1040449725516931207),(530,1121514516997619865),(531,8855419025868774957083),(536,1288077326948753422),(539,119310837670039),(553,9187568539678377894089),(558,1121523314298642585),(560,1121529914053157077),(562,9187577558973267247304),(564,309519165923766794971609792538),(566,8523391177432659263695),(568,133055739748507),(570,1135009369000632363),(580,1139536064882999490),(581,131956831862896),(583,100065222647824),(585,136355549855856),(586,596757225045801650684908077250),(587,5111763976135971971472940265242780),(588,138550679928935),(593,72846267160992591470190726),(594,9298262528113656627335),(595,116009685147786),(596,264949999373134790097285537823),(597,297137347494716228791800496162),(598,1085468127255666827),(607,279805884750195533073965260814),(611,1117019161894559803),(612,9150666051479267909830),(614,1044962122311188519),(621,13282196222757367775272),(623,16644882538),(626,896344759624399818668859056158),(629,1080992019110232232),(630,313096003411681376216554038223465289580690),(631,1117024664621220008),(633,1094475876803010707),(640,10551947481162623344671),(641,2535581007851665260734022372622370),(642,16644882661),(643,1094492919300546707),(647,138554573168812),(648,131957301805227),(649,138554371711148),(651,175933739204664),(655,9187577559523492823249),(657,70428415436174596618125454),(665,134702658117778),(676,16644980950),(677,1675405039931916340),(684,136355079839911),(685,1135043461982617780),(692,1837534625510637622),(716,14020088509751939129436),(724,14351864145614343323654),(725,8486466158039661658246),(726,14499438098204019736582),(727,14315123789751604543522),(728,14942159955973048975366),(729,15089733908562725388294),(730,15089887040847405711394),(731,202863922315312),(732,3514655),(733,3547451),(734,623997044324460250020454170818),(735,3318029),(736,3481873),(739,2351385),(740,3449113),(742,3416349),(743,3514653),(744,3547421),(745,3121439),(749,1121530462063755417),(750,37783101309046414865981457),(751,14499591230488700059682),(752,14647165183078376472610),(753,14794739135668052885538),(754,1765477031472709686),(755,3186983),(756,1139547611231617208),(757,569521334997426736627015286978),(760,3350823),(761,3219811),(763,270242369075757094),(764,32644945066125572801159182),(765,3481903),(766,264946674421302480245042307086),(767,34155991687194967395319822),(768,3186995),(771,4427745545029807398930),(772,932325396946477102),(773,3383611),(774,1734183115005848895502),(775,13577366650333239574545),(777,932341341543014539),(778,66497856824778177679360139),(779,80273610948675),(784,15791237168294584082458),(785,3547457),(786,7637740263871517638790),(787,30226318708694410943070226),(788,1035943925054292115),(789,14942313105852063088706),(790,15052993570294320398402),(791,7637789816663504404615),(793,1661872248267030542),(795,3481935),(796,4612194984015327363119),(798,3187027),(799,1089984370192556113),(800,711649014735487006),(801,270241818246037521),(802,3449175),(803,2842945),(804,2842911),(806,3514715),(808,1035908187906162790),(809,133050705985670),(810,1080944184179867760),(812,747804643539490373091471999016),(813,119861331779735),(814,1080992019110232231),(816,3383659),(817,132505916866767),(819,32342381650910976496189482),(822,534855082268526168386226962446),(823,1116972981198831736),(825,1080950780377014302),(826,1044962122311327951),(827,80273610948714),(830,36272091504896278249619508),(832,1884387),(833,66800715536541482602315915),(834,64685206127272410331078795),(836,32342160285473544417697806),(837,14362787926),(838,76171477306276165937881288),(840,3416445),(841,76171477306276165937889480),(844,1080961228824969360),(848,11585118278274758623261),(849,9187564042676088807631),(852,508966136889966640),(854,136353804320784),(857,104878927046553096636031055),(866,684627416971264024),(872,75264598474125008059375810),(883,1026919683100868776),(884,297140974198442139580014854178),(890,126458199769116),(900,104576695564619044209549341),(901,972895730972352647),(917,75264524642109967430238414),(918,7932924192900087103622),(920,819735405792378934),(922,837749804301860922),(924,109417084915114256768811050),(925,175925820325917),(926,927821796849270862),(927,1121528813870096557),(928,1117010367413059752),(930,981864992377716826),(932,64080595611984007657504902),(934,163424407602926079720237907974),(935,4169216379281398177806),(936,4169319985712931749905),(938,138554640228553),(940,2914918868503522131982),(942,5111783787408652626005326196048072),(943,1135006073687965820),(944,4169319975817327067153),(945,9335174029561080512725),(947,9187505488733436240066),(948,684615870421245976),(949,932341341542989959),(950,932356186828841099),(951,69521130771167260804972683),(952,12765561280206010277917),(953,27808651491857247890653210),(954,9039931532844889342146),(955,1089990971021189321),(957,1040450275608092807),(958,114363102224523),(963,9187527987483609186358),(976,15436529751),(1006,136353804828750),(1015,136354073329754),(1016,833262149673730190),(1018,15436791990),(1019,15436791914),(1022,30226207906616834150203432),(1034,981871585487577118),(1059,1094495120471548102),(1060,95667176218673),(1061,1026942225639678146),(1062,569518312424582741825109966982),(1063,1103483625746530456),(1064,3383583),(1065,2629919),(1066,604188189753717388217981264050),(1067,76171514199764864320585902),(1068,19260735536),(1069,22481928240),(1070,19260702768),(1071,3383599),(1072,8043618173089632895114),(1073,9187505489833484738763),(1074,6752197464743073595478),(1075,8523422700980246069390),(1076,8412692695292820635790),(1078,175929444204591),(1079,136351656902713),(1080,1080949679992578107),(1081,55617339620464475131740191),(1082,16644882646),(1083,1288079525166702606),(1084,1288072927291629590),(1085,16644489303),(1086,16644751542),(1087,16644882614),(1088,11142315338119512449038),(1089,13578244856659025985584),(1090,113812742217870),(1091,30225137972940911122120722),(1092,968374535870169230),(1093,1135043461982617785),(1094,1441220604195176496),(1095,981899081869263046),(1096,8412710711340798976150),(1097,1771099123350428139534),(1098,102266461053066),(1099,2629947),(1100,1121528814205984944),(1101,1044962122311065775),(1102,1121523864993988761),(1103,270242368001851406),(1104,963850593868234838),(1105,3383643),(1106,972895730904776839),(1107,3416379),(1108,1292566082363932698),(1109,1089998118249488541),(1110,1134987379708313724),(1111,508963937866678320),(1112,1040449725382910154),(1113,508937547372871694),(1114,138555109851260),(1115,8486326530506415587462),(1116,136353267761230),(1117,117659959279646),(1118,3547439),(1119,1040432131183337622),(1120,532372856547274895651708911754),(1121,932341891634380959),(1122,14315123807345938333762),(1123,136353804664890),(1124,136353804435486),(1125,14564114585),(1126,136351656951838),(1127,133600864059416),(1128,788217356300238987),(1129,69822218379288214724108314),(1130,932341340804694166),(1131,270242369075724302),(1132,3383631),(1133,3416411),(1134,9335174030109896622264),(1135,9298280537558256320614),(1136,1139547611231748312),(1137,2744607),(1138,2951834874649078087697),(1139,62871780463815627174445190),(1140,1035945575462789254),(1141,1135039612819472588),(1142,1044962120432017583),(1143,1040432130981970062),(1144,30225248662412552634171410),(1145,138548934582331),(1146,1035930179346415677),(1147,133053390487613),(1148,114363101986891),(1149,15503745190),(1150,1085481321395232934),(1151,252227969492369422),(1152,932347939015483531),(1153,1771099121151404851214),(1154,76171477306276163790143656),(1155,16242098279),(1156,16711983288),(1157,132505715417264),(1158,3481969),(1159,1040445877024571527),(1160,94909605901635366624288799),(1161,252227970566242318),(1162,9298244482376448442537),(1163,833263249520951440),(1164,25568968760),(1165,138554371571884),(1166,1445688469694595098),(1167,16241647632),(1168,16616688737389691836617105506075492358),(1169,132505110683697),(1170,270242369075757070),(1171,936862532081139847),(1172,114363102478351),(1173,21476286524),(1174,824254950485975175),(1175,1445688469694529562),(1176,596756620213925433949422108848),(1177,9150422825756194070571),(1178,8892357580805304344770),(1179,76171514204273960298332246),(1180,3481963),(1181,96218677321870),(1182,3416427),(1183,131953073455153),(1184,131951059410991),(1185,14020088508102268911676),(1186,8412683685344585105555),(1187,118211393167510),(1188,8412683685344585539734),(1189,13577366650333239574576),(1190,1085492868750647490),(1191,1040449725315760270),(1192,114363102093451),(1193,68916704772862492213305538),(1194,1026942225773822146),(1195,330794342172799683370721218246018749218966),(1196,64986515114354246910296094),(1197,616566683083077915697698963595),(1198,936862535503962271),(1199,1085485721589465289),(1200,1080963428250878096),(1201,74962293209726508034818248),(1202,1026940026482163906),(1203,8929206034605582499975),(1204,132506990534832),(1205,1121521666105114818),(1206,100616455241779),(1207,136351858401432),(1208,1026942225236975816),(1210,136903694032953),(1211,37782879876059936313434141),(1212,4612172457219889520669),(1213,113812541137055),(1214,132505044336838),(1215,10551929466763308425241),(1216,569519219266552935536223912130),(1217,9187573055923462799573),(1218,1094495120471548054),(1219,138549136424976),(1220,1288077324264357913),(1221,8486340029207381065789),(1222,4611951758295274045454),(1223,127007620407462),(1224,26296350451642499535708185),(1225,136903627784342),(1226,175930249510941),(1227,1035927981128999055),(1228,13356005721448725102666),(1229,1121528813870252208),(1230,1288079525166702614),(1231,8412701704691165757634),(1232,9298244508218461757648),(1233,74055598826993988536762541),(1234,1288061931101593622),(1235,4612194982365254606896),(1236,1040449725517127830),(1237,62871780463815627778539664),(1238,972895731106373779),(1239,1085494518957400233),(1240,1035925232752582790),(1241,10552375365460568563734),(1242,238052656480285),(1243,8966158070098450620623),(1244,118761685926023),(1245,114363102478471),(1246,37783101309053012942479389),(1247,797232803100295327),(1248,69521204589670402503540930),(1249,75264635363109006095343816),(1250,136903963369680),(1251,1288072926217814033),(1252,8486331036855090659496),(1253,569518312424587249826945106114),(1254,15906570445),(1255,500915584819723041118006952914951292125218),(1256,1121523315976634537),(1257,1040455771153162409),(1258,1121523315976364201),(1259,1094493471136735379),(1260,70126220951341723301773506),(1261,1040455772629557383),(1262,1121530463808970968),(1263,1135039612819472587),(1264,932325396946477086),(1265,8929061901822569136274),(1266,1288055334031769617),(1267,824254950418817166),(1268,16241082426),(1269,75264118741673954950840514),(1270,247605237042488138627318751250),(1271,100953275899579284265820174),(1272,1040450275608510671),(1273,1121528814205984976),(1274,1288072926217846801),(1275,76171514199764862173143209),(1277,247605237042488138627654451218),(1278,981886983818403975),(1279,10551947485558790660121),(1280,37782916774041237999403034),(1281,175929444237329),(1282,1094493471136538771),(1284,7158129430351393734795),(1285,12765709898993713274909),(1286,73148498570860252624249006),(1287,1094495120403849351),(1288,972895731106177177),(1289,8929206035155875692742),(1290,1085494518957662409),(1291,1121523315976626377),(1292,827009236169709322316370542671),(1293,132506990485680),(1294,118210788794518),(1295,75264524556531677361733805),(1296,9150666051479267508390),(1297,1040450275608019079),(1298,1067478468093370536),(1299,9187505488733838868674),(1300,1121523315976560841),(1301,1040450275608289415),(1302,70126220951343373106135234),(1303,76171514204269013838307544),(1305,9298280542513911234761),(1306,175930249535544),(1307,175930249535536),(1308,1139547610493149365),(1309,842273746773524627),(1310,1121529912375042229),(1311,1121523865061089449),(1312,1121523315305275561),(1313,91282828532873368527306790),(1314,136903627743435),(1315,5111783787408652626005325860470984),(1316,563013731270230072),(1317,1288059732078313497),(1318,1121528812326559913),(1319,73450213503416847876849865),(1320,851282596369686674),(1321,932341339932188702),(1322,9187564043226314367183),(1323,1044962121035997319),(1324,968370137823658119),(1325,69823436044572409723961478),(1326,1121530463137489065),(1327,8966090515553747280019),(1328,96768768458795),(1329,8412683685340961161351),(1330,4612172457768705810480),(1331,4612194984014522048529),(1332,1445681871819456526),(1333,1711543788650594357),(1334,562982392235900954),(1335,1026942224498704541),(1336,8412688189493700214941),(1337,175925820301337),(1338,819754099772031030),(1339,74962293182698311858643142),(1340,1085463729074946190),(1341,12214550582),(1342,932356186829086859),(1343,132505044336782),(1344,981904030141407378),(1345,8486322025257252274310),(1346,4381525416582647045594305558364296),(1347,837765749099577482),(1348,837766299459616934),(1349,12214829110),(1350,139099765039242),(1351,1085463728604979342),(1352,69823436044572409724002442),(1353,128106460790951),(1354,1085497266528559277),(1355,94905289007702009469853725),(1356,1288079523287638030),(1357,968388282986668167),(1359,270248416456818714),(1360,873796744135131270),(1361,4665494015382181712954255909929094),(1362,837765749099683982),(1363,7933045820878834753671),(1364,8486470663288824971398),(1365,1040432681274695830),(1366,355817359065563153),(1367,7158124910807975280774),(1370,175925820260381),(1371,1040445877024710791),(1372,968361341193633816),(1373,1040455773166624934),(1374,601708682971479263127449272524),(1375,69823804979453883109982342),(1376,125908511481958),(1377,1441214006856900633),(1378,936862535705018507),(1379,1630414672719790122),(1380,1044962121573064870),(1381,128107534688406),(1382,127008760782983),(1383,972895729025728659),(1384,995413729444282515),(1385,1441220604195102737),(1387,963870386017198219),(1388,7158165463547197513866),(1389,1135039611141693582),(1390,1121528813870399654),(1391,100615380688935),(1393,576949579437753854169768378502),(1394,1121528814205796553),(1395,927828394320977935),(1396,13577312602188029493265),(1397,8855274911783164182555),(1398,1139543212782157992),(1399,8412526042313250930856),(1400,837768498281513018),(1401,810742502202261534),(1402,1135039612819210412),(1403,8523413693231168536710),(1404,102266997956777),(1405,995415378779332754),(1406,7932924197847889428614),(1408,968382784086392978),(1410,8892375604000108069040),(1411,12322906976431257542726),(1412,73450730012249808406995078),(1414,16711983319),(1415,72846340947968885301567633),(1416,968383331963191431),(1417,9298140883638609731611),(1418,75264672270106851609796802),(1419,2957607),(1420,13319008618069786681350),(1422,133056410730662),(1423,65289927304997658451706002),(1424,1044962120163614886),(1425,8892141388779454971934),(1426,75264635363083714307678358),(1427,963872035687309342),(1428,1135044011469701289),(1429,8892141388778314014750),(1430,8597223194671640666322),(1431,8892357585203820658882),(1432,16979836958),(1434,12765628834750780792858),(1435,107214665932886),(1436,1085495615516033054),(1437,7158165463545855164550),(1439,131957033476281),(1440,1121523315976298665),(1441,2842927),(1442,113813010899089),(1443,134704335896755),(1445,1134975281925840971),(1446,6752183951195412414550),(1447,9187455916698049331334),(1448,70428415467721786926940354),(1449,96768768655499),(1450,8929061902373466046630),(1451,14765719633),(1452,133600326926352),(1453,563013731270197277),(1454,1067455378080784550),(1455,1094499516370313382),(1456,1094475325906346131),(1457,136355750281306),(1458,58639691477383589835980938),(1460,4624869764775942602002249773301894),(1461,8043618171438351753274),(1462,616566683636709930837038432400),(1463,86447125308449252069998639),(1464,1099011915177935026),(1465,13355924648408021327914),(1466,1562817797959680060),(1467,133602877325366),(1469,8412710712440646025373),(1470,133052987965608),(1471,124806650757288),(1472,74962256293718160435437736),(1473,8412557571359201657000),(1474,1026919682631073959),(1476,1089984369185923153),(1477,9150566931049000927325),(1478,75264487703579776154984648),(1479,1094495120471548039),(1480,133601266450462),(1481,968375087236792467),(1482,1040432681274720431),(1483,8523364137141049614495),(1484,1121521114201645228),(1485,32342123337935601111613454),(1486,927840490828922958),(1487,981870484633411611),(1488,10552519480646496935950),(1490,2072805),(1491,1089984369185382415),(1492,16242229430),(1493,963853886832238615),(1494,837769589873303595),(1495,711654509138894875),(1497,7896044219949998620695),(1499,1950108668511100942),(1500,810742502202146832),(1501,1035926881885814886),(1502,3948013091778682150929),(1503,1085495067438088337),(1504,5030639288877022623496438497558675),(1505,175929444237359),(1507,1621361843598065703),(1508,2914801762269296582678),(1509,252227419736555537),(1511,16711983320),(1513,8043708243427744768027),(1514,10551947470166701629457),(1515,74962256293718159898493070),(1516,12766061180315008196639),(1517,100616455241785),(1518,14020088512500382269497),(1519,932341891634380939),(1520,8523413693231168536719),(1521,1121530463808970936),(1522,96725208226832052948164622),(1523,136905573728409),(1525,76171514199765414411894955),(1526,136351656935452),(1527,1121528813870317752),(1528,132506721845393),(1529,15571148995),(1530,1657386792259280913),(1531,7708172341677700124820318760296474),(1532,11807051246232075173935),(1533,981886983952621703),(1535,6863008500583537827867),(1536,8412706208291061620930),(1537,1116994973847191595),(1538,1292566082364039194),(1540,977399330868134008),(1541,1292559484488859662),(1543,63145348290970494991996903881989120026),(1544,8458787380978076171463203540656154),(1545,1022417731935420554),(1546,4427745545031753580595),(1547,1121529912375025817),(1548,11585037196439035723823),(1549,1288112512663248927),(1551,136355750314104),(1552,13577348635934797013040),(1554,16242229462),(1555,136354878177310),(1556,1121529913448792245),(1557,9335174030110903369933),(1559,37782879876059934434238478),(1561,86446239720618525130047535),(1562,1116994970222714923),(1563,136354073067610),(1564,777502516148421481818412220463),(1565,1080966172666880043),(1566,86447494243346119557873678),(1567,138555109589116),(1568,7600896314764337471503),(1569,136351925583930),(1570,126458468679770),(1571,136355549462640),(1572,126456052252696),(1573,1116976276310319127),(1575,138553901891708),(1576,136353804419100),(1579,136355549724784),(1580,8965959893569615552647),(1581,9298140900131283918875),(1582,72846304009446391815987376),(1583,136354878406714),(1584,86446239720610822038478870),(1585,1022435325195247754),(1586,16644980966),(1588,1040450275608486038),(1589,708167596529302829295919685654),(1590,69823878775441777262977166),(1591,10552519480646496935958),(1592,599232802892890451883982053391),(1593,1040455771018895529),(1596,131956832125040),(1597,69822624248208381566926986),(1598,136354878668890),(1599,69823878766430176404488331),(1602,932332544376094859),(1603,594277112177051979172974813214),(1604,571997215260455925765106925736),(1605,8486484144393913065499),(1606,10551929455767118389273),(1607,708174245916458614943049252976),(1608,1040432681274704047),(1610,11584825526706189361181),(1611,7932924206644854997131),(1612,86447125168837663621513263),(1613,8892371100401084883138),(1614,16241877116),(1615,1414162721406165018),(1616,8486466158036507517062),(1618,981898531508961418),(1619,11585361481450796834863),(1620,1753174),(1621,32340979549718945017864218),(1622,8043712773423704948874),(1623,936862535571259531),(1624,7637663701028987592843),(1625,616567590663134074275762970824),(1626,73450656225275166661820566),(1627,13960339651),(1628,14497276099),(1630,74960558977053760920043654),(1631,16175112400),(1632,539798076791232864127835308049),(1634,68916852360328080130695362),(1635,508963937866678289),(1636,96218677297201),(1637,4612194984014454939665),(1639,986407079610220738),(1640,73450766959786102982172815),(1641,614090803558139176332473483398),(1642,14020088508102268911645),(1643,9187523502576551821372),(1644,136904567079064),(1650,1094498969097773234),(1651,972895731106586825),(1654,932332544376094855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404124,get4 s2404124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27ca141c3dd1855 0x154c5be894d0a16 0xa0c4b589dd0736 0x207c26e81b71472) (w 0x6de06387950fa6 0x207c4e28ae50911 0x237415e8b7d0a16 0x3094227839b0fa6)) (q (w 0xa0e0638795036e 0xbdc2c584ed02f1 0x27ac2a9858907f2 0xfa41f1894d0936) (w 0x2374161828307ae 0x309422787d3103e 0xa0e0638795036e 0xb2643b88531469))) (q (q (w 0xbbc11d81e509ed 0xc2416681350b2e 0x188c46d893d060a 0x1a241d2863b0c6a) (w 0x20d403782c906e6 0xb7c2764135903a 0x1c94084816b00ca 0xaf45be81f3026a)) (q (w 0x106c40585810552 0x1aec1f683f507f2 0xfa44a689eb0fd2 0x1f4c40f83bb07ae) (w 0x210c06387950736 0x309422782831466 0x25745064135836e 0x42421e89710832)))) (q (q (q (w 0x193c0338bb683cb 0xfb44b88a0b076a 0xdc465883b485bf 0x194c2ea88db08ce) (w 0x38408180fd02b6 0x1c9409582df087a 0x2554380880b03ca 0x2714538870b08ee)) (q (w 0x210c5198135126e 0x30942b1844f0506 0x1f4c40f81b7105a 0x2a1209ac0c70f2a) (w 0x13ac20d819703ae 0x251c21e8be7113a 0x26c07e82c30026 0x6de227802f02f2))) (q (q (w 0x2b44229848d148d 0x27142008103128a 0x207c04083d90ca6 0xbc09a80c70f2a) (w 0x168c4e241d7889e 0xccc1e589c3148e 0x1004081894508a6 0x75c0db80910ca6)) (q (w 0x4d40638795103e 0x5fa0dbc44f005e 0xd2c548843f0102 0x31c3ca87d3036e) (w 0xf640bc41b7889e 0xd2c43383b701fa 0x6dc0638795103e 0x106c0bf843c83af))))) (q (q (q (q (w 0x207c1e881491386 0x4d406387950fa6 0x1d720bfc1d7089e 0x7963e9881f0912) (w 0x7941a283b308a5 0x5fa141c44f138a 0x6dc0eb828307b2 0x186451b417f826a)) (q (w 0x56c3d781b790a2 0x140a09dc1230276 0xc2426c84d7055e 0x243430c851d0a36) (w 0x2df20ebc5d910a2 0x7ac02e86130416 0x1ebc03681191202 0x4ec0eb899d02be))) (q (q (w 0xeac329813d1016 0x10ec0708103075e 0x106c42184a5087a 0x270c20587630aae) (w 0xeec1e881490936 0x1d5c3e887d3103e 0x1b7c22780c70f2a 0x5d435d823f02e6)) (q (w 0x4ee41681351076 0x2714538848708a5 0x4f622787d3103e 0x15f415484d3115d) (w 0x4ec4f8841b0b02 0x8fc09e83bb0292 0x207c0bf81750d76 0x1c9409a883b0fa6)))) (q (q (q (w 0xc408c413b889e 0x21ca09ec2a9045a 0x162c40587af11ee 0x5fe06387950b12) (w 0x214416e89a50f5d 0xc1c033861911de 0x5fc42182f3113e 0xc4070829f045a)) (q (w 0x1e543e98aab0362 0x27a20bfc701018e 0x14720ebc9ff191a 0x2dbc269895516ae) (w 0x117422d81770b0a 0x214448681d70dbe 0x1f4c40f86190c3e 0x1de411a80c70f2a))) (q (q (w 0x4ec61287fb02fe 0x1c0409a883b0e4a 0xa0e64e88f682ff 0xb7e38082dd85e6) (w 0x214416181d70dbd 0x31c3ca861902fe 0x1c04392813b0ff6 0x2f0c09e830482ff)) (q (w 0xb7c0bf813d860e 0x20ec06387950fa6 0x5fe09d8c25026a 0x75e101832516d9) (w 0x19c0d888ef0452 0xbde321889f0232 0xaa412c80cb16a9 0x19c04888ff0ca6)))))) (q (q (q (q (q (w 0x1e540d8876b11de 0xebc24f40cb818e 0xc41148a6f167e 0x75c514889b09a2) (w 0x207c0d880cb064a 0x8fc17b82e30fa6 0x1e5409a86bb1076 0xf1c03040cb818e)) (q (w 0x401b80ab014e 0x6342f385bf034e 0x17ec10c81f70b5e 0x9c415985d90b82) (w 0x1b45e5815f1206 0x8fc17b80cb0ef2 0x5d436f86bb01d2 0x30940bf814f02e6))) (q (q (w 0x207409d87fb120e 0x20ec06387950eae 0xe9a01bc725026a 0x18dc4e780ab06be) (w 0x9c4159890d0b82 0x25fc3b086430bb2 0x18611a807b01d2 0xf5446c8431074d)) (q (w 0x134c5fa86790ce2 0x1b7c161845b0b0a 0x1d5c35d8b8900c2 0x20ec2b580c70f2a) (w 0xdc3f4807b026a 0xb7444f40618e4a 0x5d436f870101d2 0x1fa403d806102ee)))) (q (q (q (w 0x20ec11a8725006e 0xde2030c7fb026a 0x1114278843307de 0xef426d862d0a32) (w 0xd041d383a90782 0x197c2f381a70002 0x7dc2da85af0c62 0x24342fd86370432)) (q (w 0x17640e082710c8a 0x2f2444f88ff0bae 0x8d403d80e912fe 0x70413882b8814f) (w 0x86c183830903fe 0x24342fd86190a32 0x2ae11a85d910a2 0x16d2030c4b900c1))) (q (q (w 0x23fc13882f10566 0x11c44940cb913e 0x4942d9833b0eb2 0x38407280e3087e) (w 0x2dba023c07b0196 0x22744aa84d30156 0x1b7c22e82c302ee 0x207c4558701008e)) (q (w 0x1d5c3e8881d0fa6 0xdc3f4807b0f2a 0x15a409a883b046a 0x12e4063856b0856) (w 0x2ae3928061089e 0xfac26280c90241 0x5dc44e843f0076 0x1b7c22e80fd0586))))) (q (q (q (q (w 0x1f4440e8701008e 0x8d401b87e90eae 0x10ac2b481351076 0x290451584b90ad6) (w 0x1c9422780c70f2a 0xee03080ab138a 0x16d432c81f7060d 0xabc1598623117a)) (q (w 0x8d45fa88af0cf2 0xcec02140478be2 0x38407188d9087e 0xaa41848bcb0c32) (w 0x1aec02384d30b0a 0xec0b981750dbe 0x15a405589c50776 0x8d4030842b089e))) (q (q (w 0x31c3ab87d1103a 0x1c9409a883b0ad6 0xee25c80370fd2 0x271a021c3251135) (w 0xf54555804781c2 0x2fd445786790552 0x1aec5c4804309a6 0x4d441d80c70f2a)) (q (w 0x46401b87e90e4a 0x2e0c29940618076 0x160414f81030482 0x29040d88aab0062) (w 0x23040818ace8157 0x1f4c5a982230ca6 0x2df2064c0c70f2a 0x1840558241057a)))) (q (q (q (w 0x28ac52080c9045a 0x6c43e9881f089e 0x31c3ca803b0232 0xaf413e858080c3) (w 0x32e1928af68157 0x24b2090c2410106 0x95c087800b112a 0x2aac018829f08b6)) (q (w 0x1f4c15e82590156 0x1e5401d81190362 0xc2055c061018e 0x4845be82c1048a) (w 0x31c3ca81b10fa6 0x2aac01983528243 0x290416081ab08b2 0x80c49680ca824b))) (q (q (w 0x32e0d88aab0062 0xb0c3b080e90dbd 0x4945be80cb0552 0x1fec05581210d76) (w 0x31c3ca87d300c2 0x1fa439281351076 0xee01d8119006e 0x19742aa858b16a9)) (q (w 0x1e5440f8369148e 0x1862c28581018e 0x2ae1b3846f1425 0x106c03089c503ca) (w 0x1f4c2c0858516a2 0x30942278037026a 0x2ac5a840618076 0x79419780370fa6))))))) (q (q (q (q (q (q (w 0x4d401d8c25089e 0x15f42d18a2e8157 0x3094227881f0156 0x3843b040ab8076) (w 0x32e1f2803d0d76 0x12ec090c8d9074d 0x8fc18488af0c32 0x106c1ef86bb00de)) (q (w 0xeec06589eb1386 0x18415480ab138a 0x1fa401d882d184a 0x1f4c40f8725006e) (w 0x278a01bc1351076 0x34c01a8409028a 0x106c0a4806506aa 0x1f4c40f803d1386))) (q (q (w 0x42421e843f026a 0x113c01b80c70f2a 0xaa442d403b984a 0x1fa42c2823f1432) (w 0x251c56586bb1712 0x27140f2847102de 0x113c084843d0076 0x1e5409a883b184a)) (q (w 0x22ba01dc037018e 0x18626984c517b6 0xc245d381210c31 0x161402182a90ef2) (w 0x18fc35d823f00c2 0xcec1a5816f0fd2 0x20ec2278109087e 0xdc0638795026a)))) (q (q (q (w 0x2e9c3bc40438076 0xc9446c889b074e 0xf1411f83090c32 0xec09a883b0142) (w 0x1e542c282a90fd2 0xcec0b786bb018e 0x133410d4061806e 0x1c430c885f064a)) (q (w 0x1de411a891f059a 0x1614154806111da 0x31c3ca81351076 0x1863f4803b006e) (w 0x22ba032c16f006d 0x17fa050c23f0552 0x2aac0d18779174e 0x1e5411f80a1054a))) (q (q (w 0x2865c486bb018e 0x20ec03084d300ca 0x282030c03b026a 0xec09a883b09a6) (w 0x10c1928a2c8143 0x1843e9803b0142 0x68c0d88a4280c3 0x9aa050c0c70f2a)) (q (w 0x2ae05087e9174e 0x18601b816f00c1 0x24345fa84d30155 0x186430f885f11b2) (w 0x1aec11f8b890fd2 0xbcc0b587008157 0x5ac2c588f68197 0x2ac5e180cb1086))))) (q (q (q (q (w 0x19409a883b0076 0x1a6447740ab806e 0x6c4092808d16a6 0x4d403280ab0232) (w 0x3fc32980430076 0x31c3ca8061020a 0x10441a4043806e 0x28ec030c2a90f5e)) (q (w 0x194c46b81a3054a 0x23c0b280950ef2 0x1d5c3e880670132 0x182055c0c70f2a) (w 0x3fc0b380d1027e 0xb7c05587570fa2 0x19435d823f02d6 0x31c3ca81351076))) (q (q (w 0xdc01d84b90086 0x6d41a78b1c80c3 0x4fc46987ae8197 0x1840b381190246) (w 0x5ac16f80ab01fe 0x20ec03286bb047e 0x10c0638795026a 0x18601b803b0972)) (q (w 0x6c45a981d711dd 0x13fc15980c081a3 0x146441a804103c2 0x31c3ab87d1103a) (w 0x7840d185f68183 0x134c19288350996 0x182c0b686df0182 0xc1c30f890d0c32)))) (q (q (q (w 0x18432980d10ef2 0x5ac16f80ab0196 0x12e441d86bb047e 0xdc01d804300ca) (w 0xee0638795026a 0x210c41a847d19a9 0x1ebc2c8858b1016 0xc1c30d86910076)) (q (w 0x8fc0b5870105be 0x20ec01b80650d76 0xb7c0554037826a 0x1de435d816b0466) (w 0x207c43380990112 0x1e540848c650972 0xee01b8549018e 0x754021c3250995))) (q (q (w 0x152408482a518ca 0x1860638795006e 0xdc632816f0141 0x184167403b8076) (w 0xec15382a504ee 0xadc184861910be 0x1524084816d0dbe 0xdc42080c70f2a)) (q (w 0x9dc2708aee8077 0x5b4153804312de 0x20ec08c81b1172e 0x319440f823f0466) (w 0x152406387950212 0x10e48f822d006e 0xea030c2f31939 0x184380403b8086)))))) (q (q (q (q (q (w 0x2e0c0de81a68087 0xa9415385ef12de 0x86402281a30b62 0x214442f815d0436) (w 0x186407080e301ca 0x1b411983091796 0x2e0c19289d280c3 0x6c455582a712de)) (q (w 0x28603388fe80cb 0x2d4c0f5822d11de 0x38408581030ca6 0x18408c81b100ca) (w 0x1f4440f86df056e 0x319425c88410eae 0x31c3ca80370a92 0x2c82030c03b0e4a))) (q (q (w 0xafc5be824309de 0x6c455580c90576 0xd242288a230fa6 0x31c3ca80fd143a) (w 0x19601b854918ca 0xc1c30c88511931 0x10c03287790466 0xec35d806102e6)) (q (w 0x27d42dc86208087 0x23dc1a581290fd2 0x5cc07e8a1d0e02 0x1e5401b854918ca) (w 0x1ebc01d8725018e 0x1964b78a8880c3 0x8b408c80310362 0x214430c8309059a)))) (q (q (q (w 0x1b7c15b8c650fa6 0xdc42080c70f2a 0xb3c04e87f08157 0x9dc00680131352) (w 0x2aac15389e301aa 0x220441a40c18362 0x8cc166861910be 0x3194060877900da)) (q (w 0xadc3d7803b0e4a 0x31c3ca85490dbe 0x30601b86bb1082 0x19c405837f129d) (w 0x57c4ce86530fd2 0x3840858103138e 0x1ebc03080ab0182 0x152435d8c650086))) (q (q (w 0x1c940638795006e 0x1860bb80438076 0x8b411a8bf11075 0x15643f4807b1226) (w 0xec39280430696 0x68c4208549056e 0xdc63281b10ef2 0x2442055c0c70f2a)) (q (w 0x4c30c8b010c16 0x22c4421809f132a 0xe4428487010162 0x20ec2948175073a) (w 0xec392822d046a 0x1de40da8841056e 0x31c3ca8c650362 0x1f4c22483df12ca))))) (q (q (q (q (w 0x1134014881f0086 0x152436f80ab087e 0x244a04fc061006e 0x1c9440f809f18e2) (w 0x18436f82b70076 0x1de40d188410a92 0x1e5401b8c650362 0x22143f4409f818e)) (q (w 0xeda060c06700f6 0xb8447b40c98102 0xb8c05881750096 0xb840ba88f68097) (w 0xa4171804b00a2 0x18641f383e9060a 0x8d442881d91076 0x244c0af860d045a))) (q (q (w 0x40c14e86530182 0x1de4055809f01c2 0x31940d181b1036a 0xadc01d87250086) (w 0x1e542a480610dbe 0xa601b8841018e 0x1c0418289950505 0x2a6409489e88097)) (q (w 0x12c30c885102ba 0xadc01d87250e02 0x10c0ba80371082 0x19c025c0610dbe) (w 0x3041a587e880c3 0xc94510409f80f6 0x4644f382290492 0xa4030804b013e)))) (q (q (q (w 0x152463280c70f2a 0x10c01d8725006e 0xde08588a48053 0x16142c084e70ee9) (w 0x10e56584ea8077 0x1b4025cc0b02bd 0xaf413e8be280c3 0x2c009810e813f)) (q (w 0x8c0e089208157 0x86c10c80bb008a 0xf5445e815f02ba 0x1142d940b184e2) (w 0x86c10c80bb0046 0x214442f887902ba 0x142c54a402380f6 0x2ee273852a808b))) (q (q (w 0x266a060c55313b9 0x12aa063c9f3041a 0x2c418340d1838e 0x2f92058c6230612) (w 0x29e206ac623117a 0x4c5044121811a 0x4ee0588678826b 0x134209fc6b30e11)) (q (w 0xf5c06341458362 0x636324846a82ff 0x2da20d5c06f0d71 0xe7a0dec015001e) (w 0x12220e3c37d0b46 0x198c24285870eee 0x1df454641d7979e 0x142427389ca83cb)))))))) (q (q (q (q (q (q (q (w 0x32dc294899b0a56 0x15dc4c085a683d7 0x32dc27384dd0a42 0x19c15a41eb83d6) (w 0x7fe526858483ef 0x2fca106c12311a9 0x32e43dd424189ba 0x27cc25b894c848b)) (q (w 0xe9447189f484af 0x9ae5f989d884b3 0x13a4470832513a1 0x4dc0c6887684fb) (w 0x277406082568507 0x127c1dd83a484af 0xb2c2ec84770c6e 0x95a15cc37302ba))) (q (q (w 0x13745f98b9d0a16 0x95e4ee855504fa 0x3c2848a290e91 0x27cc5bf8019002a) (w 0x155412b8935018e 0x13745f9827d096e 0x15f2060c9dd0182 0x2bb212bc5250b42)) (q (w 0xb6213ec25709d2 0x169a15dc25709d2 0xafe27385770912 0x16042a981c70671) (w 0x114294820b057e 0x95c273827d0576 0x71e15d8191197e 0x2d5431489ad03d5)))) (q (q (q (w 0x26c42c3858b0b12 0x161c5d442bf8a52 0x6960d282fa85b3 0x90c0e382bf05b1) (w 0x14a415d804504ae 0x2604331404584fa 0x1c2c12b84e70b12 0x75c0f54045808a)) (q (w 0x15542c0827f0b12 0x32dc0608257008a 0x31bc4d987a2808b 0x1161eb80448183) (w 0x32b20e3c00b1949 0x161c3f441d78016 0x8fc28d4045808a 0x95e217815a83d7))) (q (q (w 0xa1213ec12b1495 0x13042be428584fe 0x15f442785848577 0x21b403d8a68857f) (w 0x265c11142d9846a 0xdcc23542dd844e 0x966037825885bf 0x2e40ad85c7022d)) (q (w 0xac205cc3f3017e 0xc1c18282390476 0x271422785ea817f 0x9c08e80388563) (w 0x133c1db81cb015a 0x138c1a3858506de 0x163c41d402788b2 0x20e423e86fc8073))))) (q (q (q (q (w 0x4766438728815b 0x72e40481370f59 0x11aa170c235042d 0x18cc28d42f187da) (w 0xd061de862a85ef 0xea21a3c0fb10c9 0x1b4481435380f6 0x8fc42c89f486bf)) (q (w 0xdbe2c6885486cf 0x252a1bcc2430dcd 0x238c1a9439b846a 0x8d428e439d90f2) (w 0x4ac12b8a0a873f 0x19cc12bc8a310a2 0x186430d86910b3e 0x253429243ab88fa))) (q (q (w 0x277426e84fb08ae 0xbcc2a283ab0b3e 0x1c74389871f01f2 0x186c12b86910e4e) (w 0x11f42af85630c32 0x2fbc4d18af48757 0x4f439184dd17c6 0x8b421588bb0e26)) (q (w 0x4f439743b3860e 0x19ec2f187370ea6 0x12bc2a2854b17c6 0x29ac2cf8201082a) (w 0x1a3c0aa815301f2 0xecc09582570b96 0x11f42ca855f0ace 0xbcc18381c50552)))) (q (q (q (w 0x105437443b3932a 0x3e4535822f077b 0x172c347811902a6 0x1f5c09582570062) (w 0x1c9c3cb88210eb6 0x11f42af85670766 0xc1c0e2822d0552 0xef21d9c99505e6)) (q (w 0x3e4535859f0402 0x172c347815502a6 0x1c7c408812b04ae 0xc1c0e283b30e96) (w 0x157c2b182f3132a 0x572100c3ab08fa 0x95e09b80038006 0xeae0ce86d1018d))) (q (q (w 0x3421d3c3c5074d 0x13f41cd851906c2 0x17d40d3800103ce 0x7042ef85e10bda) (w 0x2f0c025890305de 0x1764486823510da 0x60af88510c32 0x2dfa025c58f0051)) (q (w 0x2e640d684c31852 0x1dfa0d6cb9916be 0xa429e8567053e 0x1a9c1dd8cc683cf) (w 0x15ec3d6817514e2 0x1e7426984e309ba 0x22fa177c2a90f4e 0x1a9c5e581190a7a)))))) (q (q (q (q (q (w 0xb0c5d982a902ea 0xa42b3877f03ce 0x1bb4387855f0f62 0x12c2b187a90402) (w 0x1e741d543b38856 0x4640338a86877b 0x188c1ea886d02be 0x252c66481188783)) (q (w 0x1d3c35343e58736 0xeec1da817500ce 0x1e7c0ec837107ca 0x19e416984f51332) (w 0xecc05583c10cd6 0x2ecc1de87ad09fa 0x1c3c0f382a90586 0x1ec40d687ab0942))) (q (q (w 0x1ea410086ed0abe 0x12c2b3877f0ac6 0x1a9a0f3c42b0052 0x2ecc5e583b382ea) (w 0x1ec438782a90586 0x10ac10086ed0abe 0x1dfc0f381b10232 0x158c02587a90ace)) (q (w 0xece03683b2877b 0x1ccc2b185670002 0xf0608c87a50abe 0x38415085370afd) (w 0x1c3c2b3877f0782 0xf06014855f0f62 0xef41e083ab0f59 0x7cc0f381b10986)))) (q (q (q (w 0x159c3bf8029035a 0x80437685630f52 0x12c2af87b10f3a 0xaf42a88be2835b) (w 0x79c1d58af083cf 0x21dec79d135e 0x5d45d986a700da 0x1e94399870f08b6)) (q (w 0x157c3d883bd0f5a 0x226c08c842b0052 0x159c3bf85630f52 0x15f458a8a708003) (w 0xa43d3879d0002 0x1ea42af87b11452 0xbbc3d840018ac6 0x158c3d4889b0abe))) (q (q (w 0x23ba177c5670efe 0xa7c1018aa10122 0x1e7417780311556 0x1dfc0d884d1069e) (w 0xc62b187a90ace 0x96c2a8836f1479 0xa40188af1057a 0x1dfc2af87b113aa)) (q (w 0xc62b187a90ace 0x96c2a888551479 0x15d442a4203857a 0xb0c22d858485df) (w 0x1dfc3cf80a70d96 0x1e6c3d887330e1e 0x7cc57840a78f4a 0x464053800113aa))))) (q (q (q (q (w 0x1ea41de87ad1136 0x157c3d882030ac6 0xa422f85670efe 0x310409d85188003) (w 0x1e6c399870f046a 0xecc05840a78f4a 0x1e6c39985190cf2 0x4ee3d682350f4a)) (q (w 0x4621b7c4fd0f55 0x1c3c1b7813b0062 0x426983bd0f5a 0x157c3d885630f52) (w 0xc601485670efe 0x2bdc0058acd150d 0xdbc053413b8362 0x134c018813b0232))) (q (q (w 0x6b41de87ad0002 0x1dfc3d486ed0f62 0xa42b3842b0096 0x6100855f0ac6) (w 0x13c4219833d06ed 0x152c316859b088e 0x51c235847908f6 0x18c433f800707e2)) (q (w 0x7140fa85b5110e 0x186451a8a3714e6 0x214446d86910c8a 0x3a44c485d50bae) (w 0xbac09b855f0ace 0x175445382d705aa 0x1bd40b986d91312 0x10ac09b820105d6)))) (q (q (q (w 0x204438f87c50e96 0x10844a640078ac6 0x9945f18bef1336 0x29e0058ca08063) (w 0x4ee01580910e61 0x6b657781a91511 0x158c62280071061 0xc5c18c83b8800f)) (q (w 0xee41c683b6838b 0xcf62c6802883eb 0x31621b7c1e10fc9 0x242c5974377805a) (w 0x13a4295438d8672 0xef625a8a248767 0xf0620283ff021d 0x30221f2c0c911cd))) (q (q (w 0xf4401343e78892 0x4d600b8134804f 0xeaa090c1e90241 0x11f40b143ab8482) (w 0xfae1978b8c82c7 0x26821f8c58b13ed 0x32fc4b143f3997e 0xfe665c89c087eb)) (q (w 0x1dbc1abccb706ad 0x10165f98a2c8803 0x32ca204c15918d5 0x6840de440b865e) (w 0xee18d803a8343 0x2a8a0dec00b07c9 0xf1425f43e58132 0x10864ab89a8882b))))))) (q (q (q (q (q (q (w 0xbba217ccb90bd5 0x2241da42ef8af6 0x9041f8408987b2 0xcde19b840a87e3) (w 0x1082205c0710829 0x21640ae44158696 0x182210c06d0466 0xf3c54d44458466)) (q (w 0x114e29a843a888f 0x1c3a22ec53513e1 0x3a436944718bf2 0x62e0c58728891b) (w 0x1c5a252c0710d71 0x1602255c71f0ac6 0x824294849d0a66 0x66c0dc8261041e))) (q (q (w 0xb6c39f81951392 0x6e639f81951392 0x25aa16dc5630ca1 0x1d416d801707ba) (w 0x6bc39f819d1552 0x82429482050446 0x98429f83d7041e 0x163434082ef053a)) (q (w 0x81411185270e7e 0x82410781b90a52 0x13cc1f0809c853b 0xb6c12243e18036) (w 0x16042a783e11676 0x1c3d443e1835e 0x5c4a644af8ac6 0x16042a7896907c2)))) (q (q (q (w 0x88c39f819d053a 0x6e4294820514f2 0xa762c78209041e 0x1cfc14e844f1849) (w 0x309401d843a87c3 0xf841eb83dd06aa 0x88c0d7819d1436 0x6e414e82050a52)) (q (w 0xee39f820f0412 0x20e440784a90f65 0x1ec20dcc7ed0e52 0x1e7a102c6cb056e) (w 0x82638a87df026e 0x2e82107c13705bd 0x1ad214ecb9f1152 0x1440a642df891e))) (q (q (w 0x5361b9828280a3 0xf7600680130139 0x20c21f0cb4b101d 0x2e6c26f448f8932) (w 0x28d224cc1370236 0x7845b944bb855a 0x1c5438c870f0e42 0x1c8c11f869e897f)) (q (w 0x1c8c03d87e68983 0x135e3238708899b 0x23cc37682f30f65 0x124028815689b3) (w 0x14612383788093 0x1df21bcc2eb14c9 0x113424f44db87ae 0x212c24a44e187ea))))) (q (q (q (q (w 0x8d408c441f883e 0x13ae4b58584892b 0x1c9a1d9c2470765 0x972276c6c3056e) (w 0x32bc4af425d8212 0xc0a277c345126a 0x1a54311890d1842 0x10940bc44f58d2e)) (q (w 0x127c5388b2b1302 0x1c942c682ef0406 0xbbe34087130e3a 0x1c32176c2ed181d) (w 0x267a27fc71f0aca 0x182c60c45038d46 0xc1c08c82530c32 0x14941168b2305de))) (q (q (w 0x1a0410187210a52 0xbac38e87130a06 0x161c394858f0e1e 0x12aa177c4ff0e4a) (w 0x14841f98509938a 0xd9406685808a17 0x287c20c8ce50846 0x2bcc4e2844f0a1a)) (q (w 0xbbc2858b291262 0x1c942c785870406 0x1a04389871d0a06 0x169424f42ef89fe) (w 0xcbc1e984590b7a 0x27c45d4365865a 0x220408c8b230442 0x8b451b861910be)))) (q (q (q (w 0x88412743d380ce 0xf4c3878b2107e2 0x2cc439484dd0e26 0x277c4e283b5015e) (w 0x27cc0638b310a26 0xd94177899b09ba 0x88639087130e3a 0x14bc2bf8b991175)) (q (w 0x127c4e2872b064a 0x27cc0638b310a26 0x12ac177c22109ba 0x14942d283f286cb) (w 0x139c158836487a7 0x884177850907a6 0x150a110c7130e3a 0x275c13085070af2))) (q (q (w 0x100c0df86811782 0x2492177c9d704c2 0x46434f81e10466 0xd960338a5313c2) (w 0x309c39081bf18da 0x1c3c38e844f0892 0x32bc45843d38b1e 0xd2c4f884190292)) (q (w 0xedc1c7895287e3 0x1c4c38e8149076a 0x1c3c26c836489ff 0xd96390858f05de) (w 0x113c38f83f11521 0xd9438688cd0aca 0x255402f8a6f0912 0x13fa1b2c71d0e26)))))) (q (q (q (q (q (w 0x25c44f843eb87d6 0x253c1db83d11096 0x1c741f58c270696 0x113452743eb8e26) (w 0xfac1b2832d07a2 0xaa42a28b5a86cb 0x1b9461385850afa 0x1ca4226836d157a)) (q (w 0x25542418481090e 0x1c741b2805f090a 0x1b921b2c4770e26 0xd04583436d932a) (w 0x60421683ef0cae 0x1c641b982d308c6 0x228c330836d090e 0x1a5c347862311b2))) (q (q (w 0x1ca415485450b32 0x138c47085850afa 0x11dc38d871106b2 0x2e421a0c7210ac6) (w 0x1b941b984fd12f2 0x122453787190e52 0xdb6389871d12aa 0x1c841b684590681)) (q (w 0xdb610086e48683 0x122453787190e52 0xd0438a802712aa 0xd9438b84ab1192) (w 0xd0639187130e3a 0xeac20f8a3f15e5 0x1c741a081e709ba 0x296a1b2c7250e26)))) (q (q (q (w 0x17c1e98a2b07e2 0xbcc1b287251192 0x1b94244872912aa 0xd9638e871314de) (w 0x15f402f845d14a9 0x2ce445d88cd083e 0x1c4c4aa87130e3a 0x1c941a083650e3a)) (q (w 0xf4e1618be686cb 0xfd2110c49b0441 0x1c4c24483650732 0xd0424d82210e3a) (w 0xdcc1d242218e4a 0x4ac5d786ec86cb 0x1be437884888257 0x4ac3d143998922))) (q (q (w 0xba4379412b973e 0xfc622d8bee87d7 0x146a20fcbff0f11 0xf140f5444d8b6e) (w 0xedc02a8a5a83d7 0x27ea22cc70b1162 0xc1c0fc80b704da 0x188c0aa8153060a)) (q (w 0x163402f40b78ba2 0x5560068b0882a7 0x7e635e856f1329 0x2de358828b016d) (w 0xb7c14685171131 0x16740fc80b70d4a 0x188c2dd868f0d42 0x13ec32788a30d72))))) (q (q (q (q (w 0x4cc4bc8b3508d2 0xbcc23e837302c6 0xbac2c386be816f 0xe5c4cd41f996b2) (w 0x24d405d426d9132 0x12f406840bb8672 0xba4497873a851b 0x120609b80de88bb)) (q (w 0x71a149c1e10525 0x2641158a83006a 0x120e4a88c84838f 0x12161ec83d71281) (w 0x11aa243c3730ee5 0x4146764489826e 0x8cc03680b08937 0x163c0658c2489ff))) (q (q (w 0x14261b5888e8197 0xe3e1ca838f1375 0xa2285c4dd14ad 0xad408c45178b0e) (w 0x2140338097127e 0x146e1a783cb03ea 0x160403382a90591 0xe0c4b5854f0772)) (q (w 0x44005851b0672 0xbac4048833069e 0x138c0e58517107e 0x1eb452b84b30052) (w 0x329228dc50b0196 0x2c28d8723012a 0xc9228dc34f0a16 0x259a292c9db0b1a)))) (q (q (q (w 0x2c6318a23082a 0x30ca299c9db036a 0x11d442886611332 0xc1c492851b0c32) (w 0x24fc2c3815705c6 0xa8c08c825b01ba 0x2fec4ed84a1164a 0x115c29285330196)) (q (w 0x2cfc63d8179071e 0xf4c006800b0a16 0x243c03380850aea 0x1d9c4dd839306e2) (w 0x295c25981b512d6 0x1d9c487802b0022 0x21652b84b30022 0x37624f838f111d))) (q (q (w 0x25c49f88af0a35 0xe0c2c083b90552 0xf640a483cb0a9e 0x4404280dd0776) (w 0x295c25984d3069e 0x142c29285330016 0x12ba042c9db064a 0x37603a80850b0e)) (q (w 0x6d651a88531339 0x3092192c00b0c5d 0xda042c0dd010a 0x218424d40dd889e) (w 0x374006800b010a 0x21606e80cb067a 0x249a065c2a90611 0x12bc03a40dd8056))))))))) (q (q (q (q (q (q (q (q (w 0xe0e2388720869f 0xdf4031877d00b9 0x2582031c08112a2 0x3f45554197832e) (w 0x132c0ea8a208727 0x115e48e8a3483ab 0x1e82238c0bd11e1 0x166c07884fb1132)) (q (w 0x170c1398a730f2e 0x16a42d685af017e 0x1e04397878b05d6 0x2fe11c823b045a) (w 0x219c0dd8b2910fd 0x2fc076807514c6 0x8943c286190d1e 0x19c037806b0c16))) (q (q (w 0x78c238898d05aa 0x4642ca82d103b2 0x1e343c582eb0842 0x8e411d822d01c2) (w 0x5440b986ea81db 0x2fc07180b50d92 0x574034806b0146 0x173c2dc86190d1e)) (q (w 0x3b416b86110c16 0x9a43a640a385d6 0x57416a806b017a 0x18640f188510c16) (w 0xbac051830714da 0x29d2051c7810e5e 0x13ec2938243048e 0x1374133826f0b36)))) (q (q (q (w 0x2d643d87a104aa 0x1d453188671505 0x181a05ac78d016a 0x104c11f85190ada) (w 0x1e4c27e89430b36 0x2f42d88605016a 0x19c034806b03b2 0x57416b82d50f0a)) (q (w 0x182c348890d13ea 0x186430d861f10a2 0xbac210811905a2 0x1a607087810e5e) (w 0xc1411f80a30f25 0x1a61758069146e 0x1e0c594803105b9 0xc62ca82a903b2))) (q (q (w 0x166c278846b16ed 0x30c01887970ade 0x1e4c300802904aa 0x8b411d823f0b5e) (w 0x28dc18281df04d2 0x1a4430c82d705aa 0x175442888a711b6 0x1e2c397806902b6)) (q (w 0xc617584210232 0xc4602816902b5 0x300c243403185d6 0x3042034c7b1106e) (w 0x1ec430c861b0266 0x2e2c2c7899505e6 0x5b40b5886f17da 0x30dc0148587187e))))) (q (q (q (q (w 0x158441b828b067a 0x28e2b0872700d7 0x1a7205ac3bb1389 0x19b423e80ad0c1e) (w 0x2364338844f02d6 0x117c02f80b5074a 0x159c34583a10052 0x2fe05185950516)) (q (w 0x48c4688ac30231 0x5b423588ad0dc6 0x10fc41883ed06a2 0x15945028587087a) (w 0xa2c2b3868b0052 0x236c31d8623089e 0x17c05a83a50c6a 0x1a2c1d0802908be))) (q (q (w 0x28c05f828b0ace 0x1ecc4798a02817f 0xa435f858f02d6 0x18ec31180290b0e) (w 0x117c02f80b5074a 0x159c34583a10052 0xa3c5fc40ed8516 0x14540b588490436)) (q (w 0x16120a8c1190b2a 0x32e28e84d30196 0x13da0b4c23f0d6d 0x8b40b484fd14c2) (w 0x18d449e81650196 0x22f446c867102a2 0x2d41d2863b0c46 0x113c14585670d16)))) (q (q (q (w 0x3b414585670d16 0xe8402f80a3017e 0xa2c2b3868b08be 0x113c03540bf8052) (w 0x32e14585670d16 0x3b62b3844f0d15 0x9b419c852f1429 0x114c50a41518482)) (q (w 0x78e475833906c6 0x277429a8a11057d 0x8965f781d109ba 0x132c42b82431709) (w 0xb145f781d1044a 0x5445e784dd11c2 0x32c4c189dd179e 0xa2c2b3868b00d6))) (q (q (w 0x23840f1406b8052 0x9b4513898313ba 0x54626e824104ca 0x78e5c28b7f15b9) (w 0x78c121852f10ad 0xb144708bcf03a2 0x113c26e8bef13ba 0xa2c2b3868b02a2)) (q (w 0xbac60241518052 0xa541488456844b 0x4dc1758225133a 0x1ac2b08727186e) (w 0x161c0a8828b187e 0x5dc370406b8052 0x8ee0fa83388473 0x1ae014858d00d5)))))) (q (q (q (q (q (w 0x26da123c46d00bd 0x17c12389351096 0x16040668b7084df 0x212c44889350a9e) (w 0x90c149811884e7 0x3342a1428f845a 0xa3c19a42dd8b02 0x153c2a883391776)) (q (w 0x1a041f984e905ba 0x1141a28831081e 0x9cc1d0843b087a 0x204c3e3833d00be) (w 0xb44035887f0aca 0xa2c2b3868b0052 0xa2c035887f01da 0xe3c513870a81db))) (q (q (w 0x51c5a181a484e7 0x23c048871f0232 0xcd41da822d00ce 0x1944277833912e2) (w 0x100c1fb893504e6 0xe0402f80ed07da 0x159c3458477067a 0x1f1c40982d10052)) (q (w 0xa2c035887f0aca 0x1a2c1e689c481db 0x1ac145887f0ace 0xb7421e41a581da) (w 0x16f4139c3f70a9e 0x69451380450d02 0xb4401485670d16 0x21fc2b287c71026)))) (q (q (q (w 0x6961d0828b00d6 0x1a2a0ffc4e903fd 0xa2c43f8567138a 0xfe2076c06b01da) (w 0x25341f1828f87ee 0x112c14742f3889e 0x339c1fc428f865e 0x1f1c17980ec86a3)) (q (w 0x21fc0d285651026 0x159c345802900d6 0x2dd43b8406b8516 0xb4437d898b08fa) (w 0x5ac3b0871e81db 0x3842be854501da 0xda401e836b0552 0x1f8c1c0806b0916))) (q (q (w 0xd441f685871062 0x17c4e283df05be 0x21fc14787c7067a 0x204c2b3868b0052) (w 0x12020d2c28b0aca 0x5cc38f8c4905d6 0x270c2a280ed02d6 0x27141a883ed034a)) (q (w 0x20c41c0881300d6 0x1a2c19e805f0b0e 0xa2c43f80290ace 0x1a2c43f844f0aca) (w 0x21fa076c28b0ace 0xa2c2b3868b089e 0xb7e073899c834b 0x15f419683450a11))))) (q (q (q (q (w 0x159c34581a508ca 0xcf4145887f00d6 0x23c56241a581da 0x5221b1ca050ca2) (w 0xda62b287c71026 0x1bec2cc85d31349 0x1c7c6008a7108ee 0xd1419c836906c6)) (q (w 0x10f421d89b901c2 0x159c3458531081e 0x1f1c409806b0916 0x159428b883101da) (w 0x21fc0d2854f0a8a 0x21fc22780290516 0x3b614585670d16 0x6962588cd118d9))) (q (q (w 0x9ee1318a5104f5 0xc2441f823f0d7d 0x299c34d4363946a 0xd2c560823a86d3) (w 0x21c1b980be8477 0x564557874500ce 0x27c41fb823a810f 0x7a4262822a817f)) (q (w 0x28442a881a1057e 0x2d0421e843b05ba 0x55a11dc08d179e 0x2dc34e42bf8502) (w 0x1afc35580b78d5e 0x5ac457823f02d2 0x17c4e2816f0776 0x16342b2808d017e)))) (q (q (q (w 0x16041548245142e 0xa4298857d09a6 0x3b414585670d16 0x2fe06581590146) (w 0x21e33b80870e79 0x1dec50280bf14b6 0x3b42c680cb048a 0xa2c2b3868b0052)) (q (w 0x4cc23e80a4817f 0x253c37f887106c6 0x2914046816b02de 0x2fc41f88090caa) (w 0xfb429885810552 0x1634035877b140a 0x2f3c16882730672 0x3b40ac80a3142e))) (q (q (w 0x159c34580cb048a 0x1952052c0290516 0x2944f8823b010e 0x32c122877b140a) (w 0x163403581590146 0x1a2c01482d101da 0x10ea043c28b0ace 0x21c29d852f0576)) (q (w 0x3b40ac80a30b0e 0x159c34580290196 0x2cb413940878516 0x24c54340a587ee) (w 0x222443a40bf8312 0x30c16a416991de 0x11ec23c88a70c4e 0xb2c14185d5067e))))))) (q (q (q (q (q (q (w 0xe841b988770932 0x19ba061c1370856 0x30a11dc2ef0122 0x1ec4422880d05d6) (w 0x1c9c2c785870b1a 0x19c41b882f1042 0x30e420823b0fd6 0x23408481550cdd)) (q (w 0x30e420823b0186 0x1fac1f6814d1019 0x2a9c50787270f62 0x30c0498377012e) (w 0x25e41b884100ce 0x6bc085825f150d 0x25c11340c38016 0xc1c0ec8933045a))) (q (q (w 0x2144453861905ae 0x25e16888370baa 0xfb41ff820f1019 0x30c3108aa90c9a) (w 0x1c9c3f5807b0232 0x2592061c067106e 0x208c3eb8cb5158a 0x536070843d00ce)) (q (w 0x24cc30982cf0541 0x186430582d703b2 0x95408a826714e6 0x242e2860301e2) (w 0x1f543ad8253017a 0x384168828b0856 0x32d447c4009807e 0x20340a683ed08d6)))) (q (q (q (w 0xb54308864d0b1a 0x208c3eb866f0012 0x298c070801f00ce 0x19c07080c305de) (w 0x208c04b815d02b6 0x2642088370e4e 0x307a00fc13716c5 0x1c9c00f800905d6)) (q (w 0x7e47c84f68013 0x329201fc277117d 0x2faa04bc3b900b6 0x2a4c1db40bd89ba) (w 0xb22061c52b0452 0x72426740f180de 0x3cc4b7411583a6 0x142079c1ef0322))) (q (q (w 0x1465ca8c9104b6 0x1b64227855d0dc1 0x6462c386e2829b 0x4643618bbd0d35) (w 0x1b141928ab7088e 0x1b5c2c781bf0d96 0x1b4c36786db0d9a 0x74e2b086c8835f)) (q (w 0xdf41bd8029035e 0x1b844b2814d1162 0x1b343678149089e 0x1a6a0d7c4490dae) (w 0x2ab4360823b82ea 0x1b6c0d781e102c6 0x734233425585d6 0xbac23e89790266))))) (q (q (q (q (w 0x3c41548050839b 0x1b0c11d81370062 0x4640e686c102d6 0x12c365859304aa) (w 0x6bc19e86d306e6 0x253428b86e30db6 0x8ee36b86cd0892 0x113212ac2470051)) (q (w 0xbac11f84f517ba 0x1b040ba869b078a 0x8ec36e84fd12f2 0x1b4c1b985170dc6) (w 0x1b8402586cb067a 0x6be0d786db089e 0x166c34b86230279 0x6bc0a6423b8ade))) (q (q (w 0x1b842ae86d8829b 0x2cbc1fb8350835f 0x1a4a12fc663093e 0x17c1eb83f5139a) (w 0x534014825f0b1a 0x1b12133c6d70d9a 0xcbc139ca5f09de 0x17c1eb870b04ce)) (q (w 0x1b5c014825f0b1a 0x13ba133c14d0d9a 0x97c01442bb865e 0x53436686d704bf) (w 0x10bc0a98a3285bb 0x99c0a686d705ba 0xcbc1398a3285bb 0x5e2139c6cd0dae)))) (q (q (q (w 0x28140bc433f811e 0xed4057833f0d8a 0x29bc19c8497148a 0x1c2c13985030cc6) (w 0xb7436683d7029a 0x3392139c2670dae 0x163c066433f8d02 0x108c4c98581067e)) (q (w 0xb7433182730832 0x5e2066c267029a 0x334014426792ba 0x9ce1a58458819b) (w 0x211c13742dd87ae 0x9bc64d8a1284df 0x9be24f843b0832 0x9bc1a4895504a9))) (q (q (w 0x53406686d7093e 0x94c5ca42558d9a 0xf544e3825c84df 0x2c1c2b0863b0d92) (w 0x1b3c36d858d0da6 0x10f421d833b01c2 0xa44c183f70dc2 0xeec1f4894d0d36)) (q (w 0x1b5c06682dd04aa 0xa42c3814d0d9a 0x9565028028819b 0x642017c02f0d89) (w 0x1b1c11a86db0526 0x33436e80870052 0x976364804b0d96 0xeec35484f10db5)))))) (q (q (q (q (q (w 0x11ac3b88477093e 0xba430c8a9f1146 0x1b4c360823f156a 0x50c09c869b07da) (w 0x22240b7843d0246 0x12c365825d0212 0x9760a680cd0dba 0xcf436985fd0db5)) (q (w 0x1b3c363893f078a 0x1f4047808d0d36 0x33436e825d00ce 0xba03ec04b0d96) (w 0x1f40a68029140a 0xbe03e8ab902ce 0x1b140a58b8f0051 0x2ae40b5843d01a6))) (q (q (w 0xbc0a6804b00fa 0x14742488b56805f 0x53417482ff0d82 0x64203ec0cd0dba) (w 0x38409b899d044a 0x28ac51186d30d92 0xe5412340d3971e 0x294271833912aa)) (q (w 0x59e175847719ae 0x1b3c34d80f1119d 0x153c1548c0107be 0x1b3436b857d0b0a) (w 0x1b2c014802f0d86 0x1a6a123c14d093e 0x2944d383df047e 0x127c1dd824709a6)))) (q (q (q (w 0x1b5c2c386e302ce 0x1b7401486cb0d9a 0x1b82052c14d019a 0x1da428c416783a6) (w 0x187c5a9890d045a 0x275c09e81b10d8a 0x1b7436682eb02ce 0x334069819109a6)) (q (w 0xbc36186cb0052 0x233a0e9c0a5029a 0x198436d86cf05a6 0x226c30c8ac90942) (w 0xbac0b3813d0362 0x1b340e985170dc6 0x33436e80290d96 0x3844c240a5814a))) (q (q (w 0x59e28088790da6 0x3841e0899d0da5 0x59c3678c6913e2 0x1b8c51b861910a2) (w 0x29436382350a2e 0x1b2c01786c301a6 0x53406686dd0052 0x271423b8146814b)) (q (w 0xf6421e86e107da 0x267434d80e10aba 0xbc36186d317aa 0x29436c814d0d96) (w 0xa42c688a310a2 0x1f426a86e081a7 0xc2437182a90bd2 0x18643388a371786))))) (q (q (q (q (w 0xa4365823501a6 0x1b640a680cd0dba 0x2940d7407d814a 0xbac1858a3481a7) (w 0x300423b8191028f 0x186434780d3066e 0x3340a686cd0dae 0x34e05280290d96)) (q (w 0x2443698bd90769 0x1c2c4eb86c50b1a 0x30040a48c4908ee 0x1b0c36686d7066e) (w 0x33401486cb005e 0x1f408c80a5029a 0xda2017c0d31146 0x127c37183bb07be))) (q (q (w 0xbc36d81530b0e 0x1b5c2ae86e1066e 0x33436e86cb0d9a 0xa405286d9029a) (w 0x1462017c0290b1e 0x187c2cd890d0ada 0xa203ec30709ea 0x27bc4e3405f80be)) (q (w 0xcdc01440a580de 0x5361fb802881a7 0x1faa0b3c249177d 0x20e20c8c6bd00de) (w 0x39c01741af8a2e 0x74e5a3843c81cf 0x1eda123c5510051 0x97618b831912fa)))) (q (q (q (w 0xc9c169c44f07f1 0x153c01442dd8636 0x39e0738baa85ff 0x78a0aac1550051) (w 0x2022162c0c7058a 0xc2e40786af1982 0xb5218cca67106d 0xb5a19bc13705d6)) (q (w 0x12943f3433f85d6 0xda628b87ec8693 0xa212dc25b0051 0x14dc014436b8a86) (w 0xdee2a0802886ef 0xa21c7c53b0051 0x14bc01443958a7a 0xf062a68028876b))) (q (q (w 0xa21f1c3fb0051 0x100c01443f587fa 0xfe629c802887ef 0xa21fdc53f0051) (w 0x98401443fd8a62 0xffe230802884c3 0xa2201c4f30051 0x28f4014440f93ae)) (q (w 0xa1e14380288833 0xa2211c5070051 0x32d40144415882a 0x79e0f38028885f) (w 0xa21d5c3ab0051 0x6fc01442038406 0xd061a08028837f 0xa20a9c1530051)))))))) (q (q (q (q (q (w 0xbbc01441f983f2 0x6960d2802885df 0xa2004c0090051 0x261401442f385e6) (w 0xa3e1478028888f 0xa2225cb610051 0xb14014405180a2 0xa660b8028858b)) (q (w 0xb82226c8710f59 0x1e8c404880703c2 0x3f422a81d288a7 0x74e16185db084a) (w 0x2452212c1b10895 0x110c2c14455832a 0x116657e873088af 0xbb6099847d05d9))) (q (q (w 0x24aa22fc13911a1 0x4d609c813509b2 0x19aa230c0570c29 0x1bb41b984f7136a) (w 0x127a233c7ab0f3e 0x2d7429088ed086e 0x29b2236c1b1117e 0x8b42038889175e)) (q (w 0x11b4340890506d6 0x222c1cb80130a1e 0x119c13b891b0666 0x9fc289828108c2) (w 0x7b428b8af9077a 0x81c0f7805700a6 0x13ec0ec804b067a 0x119e23e8bec80a7)))) (q (q (q (w 0x136423389190b3d 0x144c140846100a6 0x145c57c83bd04fe 0x12c10381ef03da) (w 0x188c39d405389f6 0xf8438284f70cd6 0x14c3d988390fda 0x118419e81d909f6)) (q (w 0x7bc28b85130502 0x7b457c83bd04fe 0x2012029c04b040e 0xe5c287846d0aba) (w 0x144c02982771236 0x7b457c83bd0a2e 0x30dc19e804b040e 0x87a13bc33d00a6))) (q (q (w 0x1441de890504b6 0x7b40f784b5095a 0x81c28b850f0096 0x87c19e8c36843f) (w 0xfb4107427f84ee 0x119e46884410e1a 0x15ca236c65b093d 0xdac21d85450886)) (q (w 0x19a4326846708da 0xdcc37584f704f6 0x22e461f887d02c6 0x12c2b08c430512) (w 0x130c0098517067a 0x134c2908b531526 0x144c0f681d909f6 0x7bc02680570a1e))))) (q (q (q (w 0x145c48d83970096 0x9fc13b821f040e 0x223461f427b8d0e 0x9ec57a822d1886) (w 0x145c287804b0c32 0x9ee13b821f040e 0xbe614482f91171 0x76427d827b0cc2)) (q (w 0x21fc13f8277043e 0x166a13bc277043e 0xbe4330868f05d6 0x13ec6218c3f0ade) (w 0x87c28b804b03b2 0x1e2213dc2770552 0xaa410f827b055a 0x14a13bc33d04ee))) (q (q (w 0x1ac3cb821f0552 0x143c13b87b1101a 0x12c19e8517040e 0x79c340820280a7) (w 0x2f8c14282be843f 0xac43fa427789ba 0x1e140b186eb04ee 0x12d403587990f22)) (q (w 0x15c00b851303b2 0x91c19681ef009a 0x7b41d983bd043e 0x14c48d83970096) (w 0xcf410385170a1e 0x9b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,711637466708893754),(1,2170470394863982308192167242448910),(2,297137347494770285183347638311),(3,76170813119897921515085883),(4,74961887286755451028308027),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(15,109415461452981798924279850),(17,1022662088029662530512739385375),(19,136904701501641),(20,136903694655641),(23,14429650968),(24,55010736960401652639285265),(27,972895730905047175),(28,16107659376),(29,9187564020133751349421),(30,118211527385238),(31,8523229028602338467990),(32,17780493412829043520404109742081171490),(33,8855486620552029077654),(34,1139547611097399374),(35,1288112511857713169),(36,36558191914900458220800452084559372427),(37,187),(38,1067466372860829755),(40,8892371100398601560239),(41,136355348332715),(47,121510666363086),(48,1771099123350428106769),(49,936862535705043083),(50,74960263838165128617181336),(52,5030498147992929212796438984491034),(53,16173719607),(58,14362820694),(60,15237492540627860709402),(62,4612231016111954952240),(63,5571331091458748276767),(65,1040428282691068039),(66,136903090692231),(67,96217938223159),(68,113813010768017),(75,981898531509198990),(79,9187564043223428407462),(80,644045536261038102),(81,16643448862),(82,827030392408698227366784393233),(83,1035945575932190859),(85,963857191877664907),(86,1134992875118633051),(88,1072086299601816100144589037582),(90,136903963369553),(91,539789010548616072404778049552),(92,6855672349476183378771021119307801),(93,616566985757421332853243265200),(94,9298280541963484004523),(95,68613403240146830544224394),(96,10552519497145680912406),(97,72845455409661261185933454),(99,1121528813870252205),(100,936862535235281035),(101,14563926071),(102,132505580797976),(104,297137347494716231541116469282),(105,1121528264047386837),(106,15975704609030874193934),(107,85837127803408787347546131),(109,4612095886679368613917),(110,114363102060679),(111,270246216292581401),(115,83566574952471),(117,963870386419859479),(118,15435522103),(119,8043744286519219970071),(120,37782289526195386761601041),(121,5030517958662733724325858524610694),(124,1711436585662906397),(138,127006882013353),(140,1425454),(141,136354878570574),(142,623994323392626708839584358430),(143,977399329055998120),(144,1085463729074856075),(146,75264155630656302175609001),(147,37783101309053563033591825),(149,8043618172539943247899),(154,96723363565949232220430475),(157,62568626568112847784632374),(158,11806956645352945360956),(159,309519165923793816569373777949),(162,1040455772025577647),(163,114859759901112008570535995),(164,1026937277300465858),(166,14430150867),(168,136905372786743),(169,14832820430),(170,1035946125620854931),(177,37782879876059936313393181),(179,1085495067438080145),(180,74960153112661390477443214),(191,1121528813870244013),(192,23757373539),(193,873790146729820294),(194,873792345753075846),(195,873796743799586950),(196,124804368777350),(197,9297870661063897899023),(198,1292583126337929242),(199,873791246241448070),(200,9150512881256066441231),(201,873797843311214726),(203,131953543487632),(208,8412526041763293757582),(210,69823841881953629843873951),(211,10847144912192706764806),(213,8855085735304879136783),(214,68915634731086982579347628),(215,1015914),(217,1040455773166362759),(218,4612095878432829988886),(219,157788307677232),(220,5111707024243891983220303483813935),(221,1035927981128999046),(222,7674777888649368551563),(223,1040449725315604627),(226,13893132430),(227,69521278340602505079373983),(229,8855419042361449373723),(230,72845455040316057116434461),(231,128104850071694),(233,1121514517198987417),(234,9150666051479267647654),(235,8043712773423704948871),(237,932352336927637648),(241,75264524642111064458494120),(242,1139525068826968235),(243,1121528813870047413),(245,1657386792527716369),(246,102266259734699),(247,102266125508746),(248,102266259726474),(250,113813212414094),(251,43223045924703183296651290),(252,9664176144),(253,91280762353413122446049294),(255,1121528812863619241),(256,711637466708893725),(257,1121520566660423861),(258,1116994972370288697),(260,8043708259925788049435),(262,932341340804661275),(263,104576031409769848825667615),(264,623994323392626707739267514424),(265,584376614251204040031361687691),(271,1121528812997632181),(272,121509457936414),(274,1292601816491941914),(284,136349173612568),(285,4685716994491747073863872605028409),(288,136905372786883),(290,14497112150),(293,56220843398669593917972511),(294,1121528812259319953),(298,118761685508243),(299,264949999373044715355489165326),(300,2951834876848101343249),(301,12282405043),(302,16174833742),(303,72846267160996989986595010),(304,12282388627),(305,837769598330101906),(306,16175112368),(307,62871780481830575305588880),(309,8560329705974331457736),(310,1121528813870227632),(311,1040432681274695731),(313,8523368657784785199298),(316,103916131229862),(318,10551947467966604615705),(321,3357676757270472679438),(323,16174932169),(324,16644489322),(326,297137346387844030374816833570),(327,1121522765482598606),(329,4612167936026800947247),(334,65892212823396703455666190),(346,32340979549718945017839630),(348,65285942272292748158779406),(349,72846193315466752160186507),(354,75264524642111066874708136),(355,1121523315305160857),(356,4612095878432829988878),(357,32342160285471891861487630),(358,175925618925585),(361,9187514494833246453960),(364,4169319975818400972831),(365,1035908187906162775),(366,1121522765482541251),(367,10551947470167238500377),(368,1360149213027319846),(374,940939013525403961419945697309),(375,118211393020051),(376,1558361475654434842),(377,616566985831280371140501553346),(378,2515266397298923014271456770277404),(379,34156139261164601313984526),(381,126456320933946),(382,4665501444231601647912746288169094),(383,16712114389),(384,8892267494516890919078),(389,623994323392626701139714981968),(396,74958013042619519280308241),(402,932347389729431687),(410,132505983885488),(411,11585118278274758623263),(414,219),(415,1414199006430838810),(416,131956227686430),(417,15053002578592818323462),(419,824242854582894678),(420,8855364976076176875535),(423,9298194960925039476894),(424,8486475169637500330190),(425,12322780866295170981919),(426,1035941177416278150),(427,8486466158589753508040),(431,1771099121151404851217),(433,11807051246231269892152),(434,12322906976431257542670),(435,4169319978016350355473),(436,13825441870),(437,134155586912434),(438,5829873757559672463390),(439,927784408151613483),(442,1026919682966642856),(443,16443531443),(444,563009333223710768),(445,15235440819),(448,126458468417626),(449,460561451168866252799997100046),(453,981871590654828571),(454,72846193337987499277435056),(455,1859795),(457,8523364137141049614489),(458,1859763),(460,139103053611036),(461,13577366650333239574575),(462,2914918868504595914774),(463,1657386792259289135),(467,12322933991431280402446),(469,136905372786861),(473,1121528812326477993),(474,2007267),(478,130304208887976),(480,16980582645),(487,8412670175645416308881),(489,136905573720217),(490,3547423),(494,927828394523099279),(495,1026937277300359313),(496,1135026961186938955),(497,14698586323),(498,569518312424582728632111284358),(499,119311441690744),(501,927827290380279867),(504,1121528813870055577),(505,1135039612819579088),(506,14295916691),(507,14430134419),(508,16443400371),(509,1728691),(510,2007251),(511,136905372786901),(512,8486466158589753491595),(513,101167351980179),(514,8560329705974532849870),(515,981902380739747986),(516,86446239810705904330072086),(517,4169432591649756012561),(519,118761685704851),(520,1040449725516931207),(522,594281042329920592507984724118),(524,136903694672053),(527,8043618185727237677083),(528,270241818246070289),(529,118209849516179),(530,1040432130981879955),(531,8855419025868774957083),(535,8412683686444298420374),(536,1288077326948753422),(539,119310837670039),(546,211692274311151633),(547,120411020517526),(549,100616455315603),(550,1080966175620202557),(553,91282754799946862663426086),(554,1135039609665093801),(555,1121530463204606041),(556,7932816104309470052406),(558,265743167159246874),(559,788217356501565579),(560,8117414163180929843339),(562,9187577558973267247304),(564,309519165923766794971609792538),(570,1135009369000632363),(577,936862532618076299),(578,114912857038895),(580,12765556771658043711519),(581,131956831862896),(582,8043465012764586795031),(583,138553901629564),(585,136355549855856),(586,11677868081),(593,72846267160992591470190726),(595,116009685147786),(596,264949999373134790097285537823),(597,126458199785502),(598,1085468127255666827),(605,1441220608355950647),(607,896334482500680631084009250846),(608,1080950781651591198),(611,1117019161894559803),(612,9150666051479267909830),(614,8855364983772758269967),(619,97020909192027611867635741),(620,138550948626493),(621,132505044082827),(623,16644882538),(624,74962293209726507498004688),(626,896344759624399818668859056158),(629,9187523509178924023992),(630,1116979579207491614),(639,130869909619361766283927569),(640,10551947481162623344671),(641,5050916747929848818396837545836738),(642,16644882661),(647,138554573168812),(648,131957301805227),(649,138554371711148),(651,253),(655,9187577559523492823249),(657,70428415436174596618125454),(685,1135043461982617780),(692,1837534625510637622),(724,14351864145614343323654),(725,8486466158039661658246),(727,14315123789751604543522),(728,14942159955973048975366),(733,3547451),(734,623997044324460250020454170818),(736,3481873),(740,3449113),(742,3416349),(750,37783101309046414865981457),(754,1765477031472709686),(761,3219811),(763,270242369075757094),(765,3481903),(766,264946674421302480245042307086),(772,932325396946477102),(773,3383611),(777,932341341543014539),(779,80273610948675),(784,15791237168294584082458),(785,3547457),(786,7637740263871517638790),(787,30226318708694410943070226),(795,3481935),(796,4612194984015327363119),(798,3187027),(800,711649014735487006),(801,270241818246037521),(802,3449175),(806,3514715),(808,1035908187906162790),(810,1080944184179867760),(816,3383659),(817,132505916866767),(819,32342381650910976496189482),(822,534855082268526168386226962446),(825,1080950780377014302),(826,1044962122311327951),(827,80273610948714),(830,36272091504896278249619508),(832,1884387),(833,66800715536541482602315915),(834,64685206127272410331078795),(837,14362787926),(838,76171477306276165937881288),(840,3416445),(848,11585118278274758623261),(849,9187564042676088807631),(852,508966136889966640),(854,136353804320784),(883,1026919683100868776),(890,126458199769116),(900,104576695564619044209549341),(918,7932924192900087103622),(920,819735405792378934),(922,837749804301860922),(924,109417084915114256768811050),(925,175925820325917),(928,1117010367413059752),(930,981864992377716826),(936,4169319985712931749905),(938,138554640228553),(940,2914918868503522131982),(943,1135006073687965820),(944,4169319975817327067153),(950,932356186828841099),(952,12765561280206010277917),(958,114363102224523),(963,9187527987483609186358),(1006,136353804828750),(1015,136354073329754),(1018,15436791990),(1019,15436791914),(1022,30226207906616834150203432),(1034,981871585487577118),(1062,569518312424582741825109966982),(1064,3383583),(1065,2629919),(1070,19260702768),(1071,3383599),(1072,8043618173089632895114),(1073,9187505489833484738763),(1075,8523422700980246069390),(1076,8412692695292820635790),(1078,175929444204591),(1079,136351656902713),(1081,55617339620464475131740191),(1082,16644882646),(1083,1288079525166702606),(1086,16644751542),(1087,16644882614),(1089,13578244856659025985584),(1091,30225137972940911122120722),(1092,968374535870169230),(1097,1771099123350428139534),(1099,2629947),(1101,1044962122311065775),(1103,270242368001851406),(1104,963850593868234838),(1105,3383643),(1107,3416379),(1108,1292566082363932698),(1110,1134987379708313724),(1111,508963937866678320),(1112,1040449725382910154),(1113,508937547372871694),(1114,138555109851260),(1115,8486326530506415587462),(1116,136353267761230),(1118,3547439),(1119,1040432131183337622),(1121,932341891634380959),(1122,14315123807345938333762),(1123,136353804664890),(1124,136353804435486),(1125,14564114585),(1129,69822218379288214724108314),(1130,932341340804694166),(1131,270242369075724302),(1132,3383631),(1133,3416411),(1135,9298280537558256320614),(1138,2951834874649078087697),(1139,62871780463815627174445190),(1140,1035945575462789254),(1142,1044962120432017583),(1143,1040432130981970062),(1146,1035930179346415677),(1149,15503745190),(1150,1085481321395232934),(1151,252227969492369422),(1154,76171477306276163790143656),(1156,16711983288),(1158,3481969),(1163,833263249520951440),(1165,138554371571884),(1169,132505110683697),(1170,270242369075757070),(1172,114363102478351),(1176,596756620213925433949422108848),(1178,8892357580805304344770),(1180,3481963),(1181,96218677321870),(1182,3416427),(1183,131953073455153),(1184,131951059410991),(1185,14020088508102268911676),(1187,118211393167510),(1188,8412683685344585539734),(1190,1085492868750647490),(1196,64986515114354246910296094),(1197,616566683083077915697698963595),(1202,1026940026482163906),(1206,100616455241779),(1207,136351858401432),(1210,136903694032953),(1211,37782879876059936313434141),(1212,4612172457219889520669),(1213,113812541137055),(1215,10551929466763308425241),(1219,138549136424976),(1223,127007620407462),(1224,26296350451642499535708185),(1225,136903627784342),(1226,175930249510941),(1228,13356005721448725102666),(1229,1121528813870252208),(1230,1288079525166702614),(1236,1040449725517127830),(1237,62871780463815627778539664),(1239,1085494518957400233),(1240,1035925232752582790),(1246,37783101309053012942479389),(1247,797232803100295327),(1249,75264635363109006095343816),(1250,136903963369680),(1251,1288072926217814033),(1258,1121523315976364201),(1263,1135039612819472587),(1264,932325396946477086),(1266,1288055334031769617),(1270,247605237042488138627318751250),(1272,1040450275608510671),(1273,1121528814205984976),(1278,981886983818403975),(1280,37782916774041237999403034),(1294,118210788794518),(1295,75264524556531677361733805),(1299,9187505488733838868674),(1306,175930249535544),(1307,175930249535536),(1314,136903627743435),(1316,563013731270230072),(1321,932341339932188702),(1324,968370137823658119),(1326,1121530463137489065),(1329,8412683685340961161351),(1331,4612194984014522048529),(1334,562982392235900954),(1335,1026942224498704541),(1336,8412688189493700214941),(1337,175925820301337),(1339,74962293182698311858643142),(1340,1085463729074946190),(1341,12214550582),(1342,932356186829086859),(1343,132505044336782),(1344,981904030141407378),(1345,8486322025257252274310),(1347,837765749099577482),(1348,837766299459616934),(1349,12214829110),(1351,1085463728604979342),(1352,69823436044572409724002442),(1355,94905289007702009469853725),(1356,1288079523287638030),(1357,968388282986668167),(1359,270248416456818714),(1362,837765749099683982),(1365,1040432681274695830),(1366,355817359065563153),(1367,7158124910807975280774),(1370,175925820260381),(1373,1040455773166624934),(1375,69823804979453883109982342),(1379,1630414672719790122),(1385,1441220604195102737),(1387,963870386017198219),(1388,7158165463547197513866),(1389,1135039611141693582),(1390,1121528813870399654),(1391,100615380688935),(1393,576949579437753854169768378502),(1395,927828394320977935),(1396,13577312602188029493265),(1397,8855274911783164182555),(1401,810742502202261534),(1403,8523413693231168536710),(1404,102266997956777),(1405,995415378779332754),(1406,7932924197847889428614),(1410,8892375604000108069040),(1411,12322906976431257542726),(1414,16711983319),(1415,72846340947968885301567633),(1416,968383331963191431),(1417,9298140883638609731611),(1419,2957607),(1420,13319008618069786681350),(1423,65289927304997658451706002),(1425,8892141388779454971934),(1427,963872035687309342),(1429,8892141388778314014750),(1432,16979836958),(1435,107214665932886),(1437,7158165463545855164550),(1442,113813010899089),(1446,6752183951195412414550),(1447,9187455916698049331334),(1449,96768768655499),(1453,563013731270197277),(1458,58639691477383589835980938),(1461,8043618171438351753274),(1469,8412710712440646025373),(1471,124806650757288),(1472,74962256293718160435437736),(1477,9150566931049000927325),(1481,968375087236792467),(1482,1040432681274720431),(1484,1121521114201645228),(1490,2072805),(1494,837769589873303595),(1500,810742502202146832),(1501,1035926881885814886),(1502,3948013091778682150929),(1505,175929444237359),(1507,1621361843598065703),(1509,252227419736555537),(1511,16711983320),(1513,8043708243427744768027),(1515,74962256293718159898493070),(1519,932341891634380939),(1520,8523413693231168536719),(1521,1121530463808970936),(1526,136351656935452),(1529,15571148995),(1530,1657386792259280913),(1531,7708172341677700124820318760296474),(1536,8412706208291061620930),(1537,1116994973847191595),(1545,1022417731935420554),(1546,4427745545031753580595),(1548,11585037196439035723823),(1549,1288112512663248927),(1555,136354878177310),(1559,37782879876059934434238478),(1561,86446239720618525130047535),(1562,1116994970222714923),(1563,136354073067610),(1564,777502516148421481818412220463),(1565,1080966172666880043),(1566,86447494243346119557873678),(1567,138555109589116),(1568,7600896314764337471503),(1569,136351925583930),(1570,126458468679770),(1571,136355549462640),(1573,1116976276310319127),(1575,138553901891708),(1576,136353804419100),(1579,136355549724784),(1581,9298140900131283918875),(1582,72846304009446391815987376),(1583,136354878406714),(1584,86446239720610822038478870),(1585,1022435325195247754),(1588,1040450275608486038),(1593,1040455771018895529),(1596,131956832125040),(1598,136354878668890),(1599,69823878766430176404488331),(1602,932332544376094859),(1604,571997215260455925765106925736),(1605,8486484144393913065499),(1607,708174245916458614943049252976),(1610,11584825526706189361181),(1611,7932924206644854997131),(1615,1414162721406165018),(1618,981898531508961418),(1619,11585361481450796834863),(1620,1753174),(1621,32340979549718945017864218),(1622,8043712773423704948874),(1627,13960339651),(1630,74960558977053760920043654),(1634,68916852360328080130695362),(1637,4612194984014454939665),(1639,986407079610220738),(1641,614090803558139176332473483398),(1644,136904567079064),(1654,932332544376094855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dfc2b389c500e9 0xef410f8513009a 0xe5c02581ed0766 0x145c28780531236) (w 0x1e22026c33d040e 0x87c02687a300d6 0xe5c02983b3077a 0x145c0f6891b0a1e)) (q (w 0x136103804b067a 0x14e07088bf01dd 0xf343be804b03dd 0x145c02682071236) (w 0x143c1cb81e481df 0x81c02680ef0a22 0x6c42298118809b 0x5b443740ef8346))) (q (q (w 0x13f41b982f683cb 0xa622d802883db 0x17f2103c14d0291 0x2364052424780e2) (w 0x1a442cd427790a2 0x13f451b82eb0c36 0x9ee2a283c10f32 0x2a2a13fc13714f5)) (q (w 0x5ac386827f0062 0x1dfc3c881750d4a 0x113c3fa427f8096 0x1ac621428590fe) (w 0xac61cc85a6855b 0x203215fc1e917bd 0x146217bc7030266 0x2f0c11a861f121a)))) (q (q (q (w 0xcb6348859c85f3 0x9aa0e7c1cf0341 0x9ae25883310966 0xb0415e8b991911) (w 0x1a3c0a3426b84d6 0xac441341478c46 0xcc417182eb05d2 0xbb2158c4b5096e)) (q (w 0x186c30588a30d22 0x5ac37c89950c32 0xaa45d2875f102e 0x12c3d388031212) (w 0x1d040cc819f033a 0xcc60ce819f0332 0x8cc29683e91771 0x6740cc819f045a))) (q (q (w 0x9921cbc4b50966 0x2c34282889b137e 0x12cc0ce81990962 0x8ec02042658662) (w 0x2e943af881709fa 0x1f043a38b0d1046 0x1e9c158828b0f86 0x12c0ce819f0332)) (q (w 0xcc425c82651036 0x12c4259889b0232 0x2c342828b81092a 0x12c419882651036) (w 0xe5c40d423b8332 0xad440b4265846a 0x1e9c03d82b1026e 0x1d0433a804b0fc2))))) (q (q (q (q (w 0x6740cc84b1033e 0xac613288030966 0x1e9c1758041102d 0xaa45d2804b0ebe) (w 0x46413282b11212 0x12cc25884b91136 0x2bcc14587c10e8e 0x67c0ce81990476)) (q (w 0x158c58687f28477 0x67c11d8bbb0a0a 0x2f3a0ccc19d0332 0x208a0ceccd908b6) (w 0x6643c6819d0ac2 0x2144644199867a 0x30020cec0cf021e 0x2d3c1e9834105fe))) (q (q (w 0x3ec4648b2707e2 0x33c18d84ab033a 0xaec1a0419d8332 0x66461389c50442) (w 0xdc320814904e6 0xc6c0ce8435019e 0x6760ce814d0332 0xec40cfc1990291)) (q (w 0x23fa11dc14d0636 0x88c1548265845a 0x4dc0c642739676 0x1abc3538c61031b) (w 0x741bf804b0563 0x220c146401d86e2 0x24d41ac8c3b0a3a 0xeec18d814d0672)))) (q (q (q (w 0xd7c025819902fa 0x24345e58271088a 0x2a40fe88510c32 0x1b44f285d90b82) (w 0x7432182330776 0x6741db81f507da 0x10d401b80e1019e 0x6344ce401d8476)) (q (w 0xc6c2758c5e80db 0x2a61f6806d0332 0x53449a85170615 0xeec18d88070096) (w 0x12c054418d8332 0x184c29181f5031a 0x23bc115829b076e 0xc6c557837f00b6))) (q (q (w 0x4640678435006e 0x67411d8371003a 0x9cc04d401d81c2 0x19c02a84a7030a) (w 0x33c18d80e1003a 0x8ec21a8037033a 0x5341c880ba803b 0x8b411a86550a52)) (q (w 0x19c1d6860911fe 0xf3a054c1990636 0x2ee18d83b7029a 0x64c16780a90332) (w 0x33c18d80e1031e 0x3f421a8037033a 0x2a6154801d0476 0x7600e80810175)))))) (q (q (q (q (q (w 0x72040c1990152 0xdc0408b3b0332 0x76067831b086a 0x33c087808510e9) (w 0xb6c1a34037803a 0xde067803701f6 0x20620383331959 0x7d44c783e30671)) (q (w 0x664015831b01ba 0x13440c4802b0102 0x129c00e80cf006e 0xa6c2c18874806f) (w 0x23bc11586130a46 0x106c1978a810d0a 0x16c067801d080e 0x327a02ac03700aa))) (q (q (w 0x201c3d186f703c2 0x175445388db08d6 0xac2040c0c10256 0x55c0b882e30c86) (w 0x16402a81190102 0xfb40708371009e 0x107457d819d0156 0x7401b804b080e)) (q (w 0x417a404f819e 0x111413881c103ba 0x190c1198bcb06be 0x1ccc3d5876d0d4e) (w 0x46403a87a30f4a 0x784222405594fa 0x2b4c0d740598232 0x186453e811900b2)))) (q (q (q (w 0x7e416b405990a2 0x1adc35781e1026e 0x31842ea88a700b2 0x53c02a8a7d0232) (w 0xf4c61c40558eda 0x29f408c855f0a2e 0x15406085d5114e 0x1d402784070836)) (q (w 0x33c00e80ab0096 0xcf4070819d006e 0xba40b98c50803b 0xde4288619027a) (w 0x231a027c1730181 0x12c0278c57006e 0x2a0418d866307a6 0x23a4203841b15f6))) (q (q (w 0x38419e8407065e 0x33c019810f033a 0xee200ec01d0872 0x44c015803308e6) (w 0x75a01bc01d019e 0x74089802b0066 0x33c01b84070666 0x13e07682fa806f)) (q (w 0x2a4409d85650ca1 0x74067831b0056 0xeda02ac037086a 0xc6c02a8ca5198a) (w 0x1560cc80370872 0xc6c02cc207076d 0x5dc04d40818332 0x154040802b021a))))) (q (q (q (q (w 0xdc21c801d019e 0x66418d8206803b 0xdc00e8439037a 0x154048805880ab) (w 0xc6c01b8439003a 0x2b5c656401d8332 0x741e5816d02ca 0xc6c0a483e3029a)) (q (w 0x5b408880330332 0x5240a6801d019e 0x442019c1990636 0xeda01bc0cf02da) (w 0xcc00e843902ca 0x15406e803680ab 0x2bea019c033003a 0x424067849f08de))) (q (q (w 0x2a0201bc01d0066 0x4240678037067a 0x29b201bc01d0066 0x231c45a8c0305ee) (w 0xf8c02585170abe 0x424654405582d6 0x2a5c4044059803a 0xf8c30587ad11be)) (q (w 0x1bfc30c804b0a2e 0xaa445783091066 0x15f42c084b909a6 0x5ac20d805508ca) (w 0x4642428119082e 0x5241eb83d10776 0x5a202ac1990636 0x106c2d5805b08ca)))) (q (q (q (w 0x20618d8aaf082e 0x6c44ad838f17ad 0x16402a8aaf0102 0xf5c20b816502c2) (w 0xdc1e883d90292 0xc6c01981050212 0x760cc801d019e 0x10ea019c2a9053d)) (q (w 0x1a041b54037803a 0x1660cc833880ab 0x2522040c1990945 0x6644b240a98332) (w 0x33e0cc894c8177 0x270a07dc19910d1 0x66400c410d8332 0x560cc80148033))) (q (q (w 0x16f2007c199001d 0x664513410f8332 0x44e0cc8a708223 0x219a09dc19914c5) (w 0x66437341498332 0x55e0cc83de829f 0x2c120b0c1991269 0x66410941658332)) (q (w 0x5c60cc8c7e82d3 0x218a0c6c199085d 0x664587418f8332 0x6760cc8b7a8327) (w 0x6820d7c19914dd 0x6641ba41a18332 0x6b60cc81ac83af 0x13aa0eec1990a05))))))) (q (q (q (q (q (q (w 0x6640f141f58332 0x7e60cc8c0083c7 0x97a0fec19905e5 0x6641c642078332) (w 0x1460cc80508427 0x73a11dc1990589 0x115448241998332 0x97e2608306839f)) (q (w 0x764f8801d18d1 0x1ae035804b0f35 0x9c618983110911 0x9c4235820d0e21) (w 0x1f62106c3130622 0x113c00e42738a2e 0xac60b586ee851b 0x266413942b58266))) (q (q (w 0x24f44cc87c88577 0x27141dd83a30c6a 0xc54188830f00be 0x743da806b0f9a) (w 0x1ee422785170fb2 0x1f142b087d50ace 0xaea035c33d0aca 0xaee3e483150622)) (q (w 0x33a162c3ab03c5 0x2c1c3e442db861a 0xb8e19e87bd061e 0x4cc158c2b10e21) (w 0x18d446d846b04e2 0x1ed4025879b05c6 0x1ef4189831107ae 0x1bba171c3bb067a)))) (q (q (q (w 0x127c3aa81af039a 0x12c3cd85170fb2 0xcf43de830d0622 0x9c43cd42e385c6) (w 0x19340b5804b0e22 0x13e423e86690dde 0xc4c18a83110cce 0x1f2419e87bd0fb2)) (q (w 0x1e6c3e4876503c2 0x9c415842f38096 0x182c451869105da 0x8b418186190c36) (w 0x6c402883010552 0x12c3cd82eb05e6 0x1ef43ec806b0f02 0x1ee2158c7c9067a))) (q (q (w 0xb6c17184490abe 0xffc06742db8562 0xc3415882db0faa 0x158c3dc42b18a2e) (w 0x51a16dc2b10f8a 0x11dc231864f1146 0xc34188844f040e 0xac419e87bd0626)) (q (w 0x51e28b87d905b6 0x1f140a3855d0fa9 0x51e025879b0562 0x19c158c2830e21) (w 0xb6e30b8a870896 0xcf43de83130622 0x1e04042804b0f36 0x7a400a42e380d6))))) (q (q (q (q (w 0x80c171809111de 0x1e040d8833d13aa 0x66422b42e380d6 0x38412d83770866) (w 0x19945558b950c8a 0x7640f484f91732 0xc44187809111de 0x158c3e28313062a)) (q (w 0xb8c16d806b0f02 0xc4c18881b10f92 0x12c3cd833d0f7a 0x1f140358781010a) (w 0x9ca0ccc7b90ac6 0x85c002851909fa 0x19ac33088bd0ce2 0xc5418881e109f2))) (q (q (w 0x1e6c191831f0642 0x1f3403582350096 0x6643b287c9028e 0x1ee42af87d50ac6) (w 0x23c15841998f6a 0xc4c188821780ce 0x12c3cd833d0f7a 0x222438842738f6a)) (q (w 0x193423582710246 0x185c27c82730cd2 0xc443e482ef03c2 0x12c3cd8313062a) (w 0x2140cc833d0f7a 0x9ce3da806b0f02 0x193437782e90c41 0x325c106845f0246)))) (q (q (q (w 0x1ef4025879b0212 0x1e040cc87b5067a 0xaec3e6420d80d6 0xac63258939028e) (w 0x1e6c106871104e2 0x83619e87bd0096 0xbbc30b82730eca 0x1ed40358781010a)) (q (w 0x9c438842738332 0x19a40a4864d0212 0x7842ae84f90f8a 0x1ac3c083150622) (w 0xcf43de804b0f36 0x9cc3ea81990f6a 0x85c10687c90eca 0xcf43de83130622))) (q (q (w 0x8363da804b0f36 0x1ef418983110505 0x85e025879b067a 0x185c13081bf116d) (w 0x1c440848099012a 0x1ac3c08067042e 0x85e10681990f6a 0xd2c0a48c630991)) (q (w 0x85c2ae87c5003a 0x66413987d5041a 0x51c03587810f6a 0x1f640ec833e828f) (w 0x16ec09b851711de 0x18dc1a987650c9e 0xcf43de82710c96 0xc3c0a3804b0f36)))))) (q (q (q (q (q (w 0x1ae03587810622 0x1f543dc805f1389 0x1ac3e2855d0ac6 0x192c31b83a30776) (w 0x1ef4188830f04e2 0xe84025879b067a 0xad43de406b828e 0x1c44025879b067a)) (q (w 0xac4235406b80d6 0x1ef4189831100d6 0xad4235406b867a 0x236c13887110626) (w 0x1ac03383a90c6a 0x1ef4188830f028e 0x1ae025879b067a 0x3ea0a3c2e91929))) (q (q (w 0x3ee1a5801d0892 0xc120ccc1571389 0x572106c15b10a6 0xe43d6421790ba) (w 0x9c61ed8a9a8073 0xb441c588a90181 0xac6454815a84e7 0x5d435f42b5826e)) (q (w 0xb6e28b883e8577 0x37a171c8bf0231 0xd9441942f3889a 0xbbc24542f58fce) (w 0x20ca181c3f71352 0x1934305869105da 0x1cec31086190c36 0xbac0b586ff0266)))) (q (q (q (w 0x145c201883f0552 0x1e4a185c33d1012 0x1fe4185830d8ace 0x3fc18643038606) (w 0xc0e18181010ff2 0x20cc08c893f0081 0x124c15b855d084a 0x1d4c207844f107a)) (q (w 0x1b74168844d0516 0xc2e035816d02d6 0x109408c8c3b1559 0x1f9c35c830b18f2) (w 0x5ac168844d0606 0xfdc4c9430382de 0x4061818101188e 0x1e4c08085670ff1))) (q (q (w 0x10f201cc0390606 0x3d41fb810188a2 0xbbc3fc40f58ff2 0x3c410687e701d2) (w 0x1c8c19e880905d6 0x1eb40e582db0072 0xe4391833d0096 0x5d435c81730dba)) (q (w 0xbac06f43038552 0x20fc02587ad0396 0xc0c185c7930a2e 0x1b7401c8723067a) (w 0xbac16d430382e6 0x2e545c98c78861b 0x72c18684210232 0xe4391833d0f5a))))) (q (q (q (q (w 0x98418181750d72 0x5cc36e830b0096 0xc0e01c8723067a 0x3d428b8201107d) (w 0xe418186ff1012 0x1c2416d40f5867a 0xe418187230dfe 0x1f9c19e88091066)) (q (w 0x38413082e28617 0x2a640ad879300f6 0xc2c32783d504fa 0x1c8c21386ff1012) (w 0xe418186dd067a 0xc2e63c827d8fce 0xc2c0aa81030915 0x103a13ec0f504fa))) (q (q (w 0x122c2498c79089e 0x1e4c02582f28617 0x221c0a342f3884e 0x77c45382b3055e) (w 0x3a44c885d5041a 0x1eb422687f9191e 0xbcc145804b037e 0x1b7413e830b1066)) (q (w 0x1bfc40c80b301ea 0xe43918303084e 0x1ac2d840b3867a 0x9f603588c481eb) (w 0x19f2159c06b0b51 0x1ac02042f380d6 0x2c603580b08083 0x13fa011c06b0045)))) (q (q (q (w 0xb4403a406b80d6 0x13e145804e85a3 0xab2095c1590255 0x1c16842ad8516) (w 0x4e0098048800f 0x1eaa024c3d703f9 0x7f63d687b30c72 0xb4639084210d6d)) (q (w 0x46434f823303f5 0x6560ca81ba83f7 0x1dfc3cc8a670d49 0x1a0ddc7930f22) (w 0x1042181c15900be 0x10fa185c68106f6 0x2a1c08c430f889e 0xa9c1fd89928623))) (q (q (w 0x42c18780350216 0x8cc0388218806b 0x27e0d8809e8433 0x1ffc21f814d0101) (w 0x15ec2bb836b0ac6 0x1a0441885290a4e 0xa5c53c802d0536 0xb043af82430446)) (q (w 0x147c50f402d857a 0x44421e83fd029a 0x88c016829b0a1a 0x158c3ff848f0fb6) (w 0x90c418855d108a 0x22b42bd840e805b 0xb402681e90a4e 0xd4160875f0486)))))))) (q (q (q (q (q (q (q (w 0x157442285630ffe 0x84a016c48f1062 0x5a40a9828f0a1a 0x90c01d8a79057e) (w 0x2cec256801503d2 0xd410f802d0846 0x158c3ff87db067a 0x20c42ae8845091e)) (q (w 0x50409c84d8805b 0x264c1fe857c806b 0x80c12982a1023e 0x1ffc42282d50086) (w 0x158c2ae802d0c16 0x1ecc09181350c32 0x50449d8831006a 0x23447786810286))) (q (q (w 0x158c3ff403580ae 0x23bc41880350212 0x1eca01ac057011a 0xd43cc8141010e) (w 0x211402489c4806b 0x20c4181855d000e 0x27b201dc7290fb6 0x51c39d80d703e6)) (q (w 0x136423b84190ebe 0x113c539824d0e0a 0x18644228175138a 0x157400385cd114e) (w 0x20940ae85d510a2 0x316c40787b30516 0x5dc37183e90096 0x2a2021c8310e52)))) (q (q (q (w 0x2714522847700fe 0x1ca42ae8007108a 0x29fc1b88831101e 0x12c3d9804300ce) (w 0x22c547404387d2 0x3a4139404d8362 0x3ec0ba87ff09b2 0xa02bc7290f66)) (q (w 0x46423a805700ce 0x10c25c8839009a 0x1ecc14581770dc6 0x1ca40258c5b101e) (w 0x6c412483008007 0x10c0dc81188087 0x12e4025828b07d2 0x18f405c86e28087))) (q (q (w 0x9f422184510552 0x103415c80510ffe 0xf0c1df8119085a 0x6e416587590506) (w 0x10c35f818b04b2 0x209425c883907c2 0x316c40787b30516 0x10e3f687290096)) (q (w 0xee025803b0f65 0xec0018bbd0d7d 0x203c02587b30e52 0xe01681191072) (w 0x1c1426c8b131955 0x261c0b582330f66 0x20e401681190006 0xbbc0aa40038096))))) (q (q (q (q (w 0x43d9402d81fe 0x1c3c4bf86ca8003 0x19cc1c1403b8f3e 0xacc2d7404d902a) (w 0x15d42b3824480af 0x66c131836b0ab6 0x62428b8bf303de 0x614195831b0e62)) (q (w 0x190407082b480ff 0x7c2040cb37169a 0xc5c0c4807f028a 0x20203fc04b030a) (w 0x158c076878305d6 0x145c19e88ad0e8a 0x1fc32881d90e6a 0x1f6a03fc04b030a))) (q (q (w 0x1f5a040c2eb0a2e 0x158c2ae88a105a6 0x2a6328831b064e 0x2e60f78195150d) (w 0x46201fc03f1555 0xf9c12240d791da 0x17f207fc3290856 0x7440eb411f878a)) (q (w 0xa4a09ac2290456 0xbfc02a4141846a 0xda0a1c14d00ab 0x46201bc947068a) (w 0x92408c41478116 0x5a6070862082a7 0x4620c2c2430231 0x3d42f7418b8766)))) (q (q (q (w 0x59e26e816681eb 0x6560be817b0439 0x2aaa007c00f15ed 0x98445f419b826a) (w 0xfc0cd40f381e6 0xadc39d419b8362 0x384033819a83a3 0x1bc070826483df)) (q (w 0x25bc353803f1512 0x6c40b98175059e 0x26520f8caf90552 0xaa40f886ed09ae) (w 0xd0a0f8c7ab00a2 0xd4c1b2802306b6 0x2f2c31d861901ca 0x1a9c03582cd0466))) (q (q (w 0x5cc0ba86cb040a 0x46403d8c2f0dda 0xdcc28b87b303e2 0x1ec43d58c430abe) (w 0x1ae25c87a50e66 0x6d4072c0e111a5 0x14402182a905d6 0x732021c13702b2)) (q (w 0xdcc3528bed07d2 0x30fc144803104fe 0x4dc1d085170086 0xadc0bb802e8087) (w 0x6e417582c905a2 0x20dc2af80750a2e 0x10c08c807b0952 0x564156806b026e)))))) (q (q (q (q (q (w 0x142021c3a10972 0x1aba032c1b100ca 0x394060406b82ea 0x11c01f40c18256) (w 0x5cc0ba82cf0d5e 0x28d430c88510182 0xbac02882a915f2 0x1e8c61b8517101e)) (q (w 0x2ab403540478086 0x46403d81e1053a 0x145c40782eb008e 0x10e02188070f46) (w 0x6d419b82a904dd 0x3944ce85d5114e 0x1bf2023c13705d6 0x3cc03f40e582e6))) (q (q (w 0x2d4c041822311f6 0x1fe12481b100a2 0xd2c62e80af1355 0x20e1eb80fb1576) (w 0x1fac3c284bb0fd9 0x11c08c40f38f3e 0x7ce0bb8c4a83e3 0x76e65b83db03b5)) (q (w 0xbc0f082b708b9 0x5d40bb87e50de6 0x1f7408c84210d56 0x1fb417587eb008e) (w 0xbb40b986f28407 0x182c45186910fca 0x37c30c861b0d9e 0xbac101878501e6)))) (q (q (q (w 0x5643cf82090fda 0x23ba079c5170086 0x1cd404bc091012e 0x32439a4203864a) (w 0x93a064c3db04e2 0xc2c151811512de 0x6f447389ab18c6 0xf5c041845118ba)) (q (w 0xd2c0df82030192 0x3260798159003a 0x1a1411680a1150d 0x32446340a18602) (w 0x51404b81888193 0xc2c1514097864a 0x93c04d8c6312de 0x6f46098115015e))) (q (q (w 0x3ec041845118ba 0x6fc1a5801d07ae 0xd2c0df80970107 0xfa04dc0f302b2) (w 0x23f4050875f01c2 0x2be402383d70eaa 0x2be0d880510552 0xad20dec55f106d)) (q (w 0x1ab445a82eb03e6 0x4640de81e1177a 0x32404d8075015e 0x85a04dc51701e6) (w 0x3174033886f045a 0x741eb80fb08a2 0x26c0798c43026e 0x4ac26c820c815f))))) (q (q (q (q (w 0x2bc04d887c8193 0xd2c0df80968137 0x5cc24680a0812f 0x25c03a83d70eaa) (w 0xc1430c88510182 0xbac0d880510552 0x2863ef87a3101e 0x2843f781590105)) (q (w 0x26c02187df0a2e 0x342021c09b186e 0xb944868bf506ba 0xd9c2ec821705ce) (w 0x21dc11f83c511ca 0x1d6c09b81910d7a 0x214460d819a8137 0xc2410b861900ce))) (q (q (w 0x11c16d40a1826e 0x158425480af8232 0x20cc41e84b9188e 0x10c3f387ad1012) (w 0x3460cd81188183 0x4aa079c2eb06d1 0xe4c102419182ea 0x5d406441bd8552)) (q (w 0x145c0de87610d4e 0x3f450e41bd8182 0xe7447f833b040a 0x6f408c8c41046a) (w 0x1eac1b980c102b2 0xdec08082ce837b 0xfc45f81d515f2 0xbc2080c1b11556)))) (q (q (q (w 0xcec35384410322 0x193c1d28353078a 0x310411a80b10c76 0x6f407081010232) (w 0x1ccc46387ab06e6 0x10c06081590f4a 0x6f615d84d88323 0x23ec1f0813d0ea2)) (q (w 0x3040d880470a2e 0x1b6a023c191026e 0x20dc15b82e901ca 0x464254886d1786) (w 0x12e44288619008e 0x11e0c8828b0182 0x21dc4ce81ef0231 0x11e0c880470a02))) (q (q (w 0x784072c1010231 0x182c4ce82d701c2 0x3cc09e861910a2 0x1e7c10487dd0fca) (w 0x10c0ac80470f6e 0x8b403e40478182 0x1d1417584fd16a6 0x145c081810b101e)) (q (w 0x20343d181b10202 0x2ba403540f3900e 0xb6433c812b0ae2 0x1ec0f080b11126) (w 0x1fbc0798119046a 0x1f7c3d1880d100e 0x30402387431002 0x1cec38140478086))))))) (q (q (q (q (q (q (w 0x18640bb817510de 0xb7c11c406b90a2 0x22e43cb809b00d6 0x145c4de879880d7) (w 0x1ac2b0827f0dd6 0x30dc45c8c4306e6 0x12e406080470512 0x1ae28b8844808f)) (q (w 0x19c03dc2570231 0x315c41980fb012e 0x26e14584b90f5a 0x23fc0d180e10829) (w 0x46410288b3046a 0x3ec04b845100ce 0x1aa060c8c7003a 0x66c60140f385d6))) (q (q (w 0x267416b806701c2 0x1864428860b10ee 0x4dc3eb80f3027a 0x8d415b821681e7) (w 0x11440338119005e 0x1d400e80fb012e 0x30409b80f30abe 0x26e02380430136)) (q (w 0x2c4458866b158d 0x3ec2248067033e 0x25c08c823503c2 0xd2c26484a1100e) (w 0x1e8c40487ef003a 0x26c3a188010f7e 0x30fa021c0470086 0x19c43782c90a2e)))) (q (q (q (w 0x310c00e80fb1196 0x10c0238c3710fa 0x11e0a281188087 0x26e477805b150d) (w 0x10a060c0f5034d 0x1fc08c4043867a 0x5ec170875280ff 0x6bc0ce803681e7)) (q (w 0x145c2ae883081eb 0x462035c04300d6 0x1a3453f4101864a 0x6460218c5e828b) (w 0x220cdc13718f9 0x3c435a400982b2 0xbc37d82b702ea 0x81c228849d039a))) (q (q (w 0x5d437d40f18f8e 0x13f41b389790d6a 0xdcc02f80f10926 0x157440282eb0742) (w 0x19c048807a81e3 0xd141a681450ca2 0x1ee40283d714ee 0x2d14113805b155d)) (q (w 0x1ad408c8609064a 0x1f4116823f046a 0xbbc03d849309fa 0x15743e380f10236) (w 0xa2c2ca84df0012 0x10c0c8819b05d6 0x2b6c0a2400980d6 0x2443a406b87ae))))) (q (q (q (q (w 0xcf4021887f0086 0x96c0d4814e8013 0x1aa021c2a1054a 0x7fc11d407b8a2e) (w 0x22f40ca80b081e3 0x51608181548163 0x21cc19b823d0ff9 0x175415481df114e)) (q (w 0x26740da82b100da 0x572036c2eb0516 0xbb4379414f9152 0xcf420f41558fca) (w 0x236c453815482bb 0x22c06141558d22 0x5543f6408b87b6 0x86a061c79f0fbe))) (q (q (w 0x102c11b8071097a 0x4642ee86f282ab 0x1a740658087003a 0x159c03a86ed0e0a) (w 0x65617688048323 0x20e437e86a1100d 0x127c27383f28337 0x6761eb86a303ba)) (q (w 0x4620c4c18919a5 0x88c08c40938126 0x6d611481188353 0x4620dfc215049d) (w 0x6c408c41d58456 0x23604681188363 0x462048c0910231 0x7a408c40998132)))) (q (q (q (w 0x77e10a88e683bb 0x26aa0f4c215122d 0x2a0c08c41ef842a 0x7fe10a88b683e7) (w 0x2afa101caaf0231 0x25ec08c420d842a 0x85e59181188427 0x46210dcaf90231)) (q (w 0x2d4c08c421d968a 0x89e52981188447 0x462114c8d50231 0x23bc08c422b96ca) (w 0x8e61f28118846f 0x46211dcae30231 0x325c08c423d92b2 0x91625681188487))) (q (q (w 0x462124c2151361 0x6cc08c41938326 0x49609281188367 0x4620d0c1a10231) (w 0x230c08c41218242 0x6b60d68118849b 0x1a2127cb950231 0x21c08c4069842a)) (q (w 0x71e0e38118810f 0x46205fc0bf0231 0x14408c425794b2 0x98e133811880a3) (w 0x462029c0530231 0x189408c4265857e 0x9be552811884cf 0x462138c4250231)))))) (q (q (q (q (q (w 0x8540fd4035806a 0x27e04f811883f7 0x4620b3c1670231 0x2e408c4135826a) (w 0xfe01f81188173 0x20a032c0650231 0x8540ed4083842a 0x22e045811883b7)) (q (w 0x46204dc09b0231 0x25c08c40438086 0x2860508118812f 0x11a2007cb7f001d) (w 0x93208cc13308fa 0x22a0ecc1d9045a 0x27f4676408b82a6 0xbac12f415381ba))) (q (q (w 0x5f407942158e52 0x5f61a482f481e7 0x13640958b6b08d1 0x1e8c3d987ab0496) (w 0x6445b581268497 0x1c3c0b7816b0d4e 0xa3419e879f0496 0x159c17d8c430d16)) (q (w 0x1eac14585170f66 0x69400e41918f5a 0xf1427883a4834b 0x7ae10c81eb00e2) (w 0x96210cc0090145 0x1ca43f686bf07c2 0xb5444b83628497 0x1c8a126c2950522)))) (q (q (q (w 0x966390869f14ce 0x92c112824d02b6 0x5dc0b984d90716 0xeec043815b8a2e) (w 0xa3402f844f093e 0x1a2c0c880ed067a 0x89610c828b0ace 0x92e3948c5b0495)) (q (w 0xb7c10489c70d5d 0x186442880e701be 0x89401782ab06c6 0x127c1dd824b05d6) (w 0xcf4146805f089e 0xa2c2b3868b01da 0x64428b80870432 0x21c28b824b04b2))) (q (q (w 0x17c227849f0776 0x644076833d051a 0x86414585670d16 0x264c0628b1e81bf) (w 0x55c17f814d0852 0x17c24f822501be 0x3fc19e828d089e 0x21c2b380ed0d16)) (q (w 0x64414582190ad6 0x27141dd815a810f 0x3b419e828d00be 0x159c34582190322) (w 0x18641b140c58516 0x1024064885102ea 0xa34155851701ce 0x8640c880ed067a))))) (q (q (q (q (w 0x1a2c062802f010e 0x1ca2062c28b0ace 0x31439187210282 0x31604381910a2e) (w 0x32641c81eb0d7d 0xa4c52480ad100d 0x134c2be85450192 0x186446c885f073e)) (q (w 0x37e183861f121a 0x30c06f817d1011 0xaac30c861b11b2 0x5ac4a084d9060e) (w 0x5b41dd802f02de 0xcf4146805f138a 0x28c065868b0a2e 0x3140ac856701da))) (q (q (w 0xbe0c8828b010e 0x862043c185143d 0xbe017804f02a2 0x6b2027c0b903e5) (w 0xdc410e40a384ca 0xcf41c089790d4a 0x145c3cc84fd0062 0x1e4413f86eb0252)) (q (w 0x2e6017877f0f26 0x11f411f84fd06f1 0x145c3c486a50f32 0x2e4386833d02de) (w 0x1e4c13f87910dd6 0x309a05cc02f0efe 0x1df434140c58012 0x80c0fc819f00b2)))) (q (q (q (w 0x113c17780d3006e 0x71406280b90202 0x32e4268ca480b3 0xcf428b8059069d) (w 0x60c01982c880b3 0x89c39a88ad030e 0x40407f82ef0e8a 0x19c19e856b0a2e)) (q (w 0x1641a780338122 0x2e428b80c5067a 0x99c0c6848280b3 0x37e10982ef0212) (w 0x8ec14d81f510e9 0x16c1be822903aa 0x37c2d58239014e 0x16404c8213067a))) (q (q (w 0x333a02cc0b90202 0x1e2410e83d9031e 0x1e6401882010d4a 0xa3401380750a2e) (w 0x16438680090252 0x1dfc13f86eb0f06 0xde202dc02f0f22 0x4cc23e8a0103b2)) (q (w 0xcf43cc878909fa 0xba43c8805b0a2e 0x1dfc3c9827f0dd6 0x21dc246405b805e) (w 0x51c0da40a782be 0xbac03e822d0982 0x1c8c28b87290ce6 0x6c400487270e1e))))))))) (q (q (q (q (q (q (q (q (w 0x1e8a05cc05900b6 0xb1c0d040018002 0x2ac0ee802908b6 0x6c406882370622) (w 0x284154824e8053 0x1afc456823f04c2 0x227a050c83f101e 0x1abc130823f00a6)) (q (w 0x7c417588090e8a 0x9d408b40538142 0x44c17986c30886 0xaa416180e10b36) (w 0xf1c1e486e508f2 0xb8c34885c90776 0x8041758379049e 0x98430d861d14ce))) (q (q (w 0x130438c872909fa 0x1c8c11382150d3e 0x51c04880530e42 0x145c000802900ce) (w 0xa340138075067a 0x6c447d80b90ad6 0x9e02d810100b2 0x86c029c395049d)) (q (w 0x77410e825118e6 0x75418881b50136 0x16c0d880270132 0x574018402780b2) (w 0x22c35285170f32 0xbc3c8877f004e 0x136c0a9804e8063 0xcf40e383d704fe)))) (q (q (q (w 0xbc018870d0132 0x116c1314031804e 0x9fc28b80f113be 0x243c3816707ae) (w 0xbc01385150e1a 0x732018c0310972 0x9fc53f86eb06e2 0x1e243cc804f87ae)) (q (w 0xc404c833d0a2e 0xc6013802f0efe 0x91400a81850145 0xbbc1014059804e) (w 0x15202dc1c50196 0x62c00c405587ea 0x98402a8161010e 0x6619e821f0036))) (q (q (w 0x6439a8033000d 0xcf410f805900b6 0x9c28b80c5010a 0x1ec01340338062) (w 0x87c02c40558132 0x21400c833d04ce 0xc4013803300aa 0xcf404b88c88033)) (q (w 0xce00c80310012 0x2640ea84db0621 0x9c00c81b10066 0xebc06340338062) (w 0x2b745cc80d7026a 0x14401984dd013e 0x9c01880190362 0x33b419e88608033))))) (q (q (q (q (w 0x36005800d020a 0x2a7a013c0f701a9 0x32140918139098e 0x784177810908b2) (w 0x124c62f8875046a 0x21fc26f80c5005e 0x21fc062800d0032 0xc60bb869e801b)) (q (w 0x1aa019c07b0019 0x145c1778459011e 0x21fc006802f10ea 0x254019400d818a) (w 0x1052006c0c5001a 0xf2c0f781df01ba 0xbbc07d80bb13c2 0x1c4c464834b003a))) (q (q (w 0xcf404140338e1a 0x3400c80331192 0xce004802f0e1a 0x5c40a480950e59) (w 0x83402ac10905de 0x3ec2248095034a 0x642af8075003a 0x7a00ec033001a)) (q (w 0x186403383bb0cc2 0x13f451b89250d52 0x145c02a88b505d6 0x7e41b883d046a) (w 0xbdc500892314d9 0x22d40b582eb1716 0xf5c28b8055067a 0x1ec43cb8c35003e)))) (q (q (q (w 0x3400c802f003a 0xabc02b400d8066 0x8c403b807301c6 0x53c158845d045e) (w 0x5dc3648bad153e 0xba409484210d4a 0x1e2c386827f0dd6 0x64017877f0e5e)) (q (w 0x30cc0ba86fc803b 0xcb423a401f8032 0x7f45e18a9f0c36 0x3d42a284d90256) (w 0xdc0fc846508ee 0x15ac22780d301fe 0xd3c00c8235001a 0x3e2019c33d0a2e))) (q (q (w 0x11dc37f868f0a8a 0x7e40ba860b08ca 0x34c35c82d7006e 0x31e45de82eb089e) (w 0x20cc0e58809107e 0xcc3e787ad1876 0x3428b8019067a 0x1d428b80008067)) (q (w 0xcc19e800d051a 0x2a7c5de81bc8003 0x316c40784751072 0x80400f40558032) (w 0x341468075100e 0xbca00fc033067a 0xe1c13483610826 0x10417c84f70b36)))))) (q (q (q (q (q (w 0x13f431c8c190736 0x2434079801f03c2 0x217c30586610d22 0x186430d861f10a2) (w 0xbc02a82eb146e 0x12e400685170ad6 0x8d40008033067a 0x5d437f401f8032)) (q (w 0x20fc53682011282 0x7c61d81cb1012 0xa3403a833d0002 0x6400685170066) (w 0x69c58b8bc68003 0x70c1b08021097a 0xbe435489250bee 0x145c394867305d6))) (q (q (w 0x1c8c390823503c2 0x15ac01780010e1e 0x10f2000c019001a 0x16040a1814d0532) (w 0x7e087811105fe 0xce33b806305a1 0x8b44ef89291249 0x15626e826d079a)) (q (w 0x1a9a02bc0671249 0x136409580630842 0x7c01b81130e6a 0x2141a7844f05de) (w 0x340ce83d7003a 0x400c81db0a2e 0x8b40fb803280b3 0xcd426c812b14fe)))) (q (q (q (w 0x7c01b8113148a 0x1c22782ef138a 0x21428b819d00b2 0x3400c81db003a) (w 0x2972019c00107ae 0x1660f189af076a 0x74019817f03ce 0x88200ec001001a)) (q (w 0x12ac22789c5006e 0x3400083d7003a 0x78417580548067 0x2cc4390891b0e52) (w 0x1c3c019817f13e6 0x6400683d7003a 0x41c09d40018002 0x13640fe401d812a))) (q (q (w 0x1561b080048067 0x116400f83cd0905 0x10ac08482ef166e 0xdc086401f810a) (w 0x8d413d87f5050a 0xbc3bf87930f22 0x43202dc00d0032 0xdc4c981ff07f2)) (q (w 0xde042844f0212 0xd841c4847f0009 0x1aa41bc85f70df6 0x7840b5823505f2) (w 0x313c3d484fd05d6 0x1d43fb8c790ac6 0xbc02d8517006e 0x4006856b0032))))) (q (q (q (q (w 0x1e64047804e800b 0x95402287890e62 0x1fd4142833d003a 0x341d0802f0efe) (w 0x2b6200ec0050002 0x277c33182490af6 0xd5c20082fd1262 0x145c19e8287003e)) (q (w 0x9741eb801d010a 0x641d0802f000a 0x302002c00d0002 0x4b409881c10042) (w 0x2a7c49285f70082 0x8d41748bad0f22 0x1cbc3c9827f0dd6 0x12e400c802f0efe))) (q (q (w 0x2dac019401d800a 0x145c00c87b302d6 0x17da00fc001067a 0xbe423d847900aa) (w 0x13f44a1839b03c2 0x8d438286f70dfa 0x11d45898a9e8043 0x136400f833d0032)) (q (w 0xfbc60a40338a2e 0x66c05687710b3a 0x3bc14f4037900e 0x306417682a904a6) (w 0x8401980370082 0x228c348890d01e6 0x186c30f885f0c16 0xbc11a813d0c32)))) (q (q (q (w 0x1d425c856b0032 0x136400f833d051a 0x400e851702d6 0x250200ec00d000a) (w 0x36c53683710112 0x202437f8c3b0266 0x640b5801d107e 0x7c0008517067a)) (q (w 0x7841758056803b 0x1f2c3ed81c5046a 0x145c00f801d0f9e 0xed456e401d8032) (w 0x7a40df8be30392 0xf5c0bf899b02de 0x3400c8005003a 0xdbc3cf40018002))) (q (q (w 0xfac54f40058002 0x43cf8bd3000a 0xb8c1ca8be0801b 0x61a00cc1b101a2) (w 0x3441718093011a 0x7745cc8052803b 0x2bdc05f808d046e 0xce084801c803f)) (q (w 0x68c3058ca7053d 0x1042fb86190552 0x1160f082351786 0x88c0da80930ca9) (w 0x17c0cc40398072 0x1a943fa804f81a6 0x1bac174836700a7 0x9fc3c28009083e))))))) (q (q (q (q (q (q (w 0x1dfc3c1870d0f26 0x15619e8001005e 0x1eac11f806f03d9 0x1c3c3cf87a30d4e) (w 0x299c3f240578002 0x5a4036405b8d56 0x4dc10783730c9a 0x1a7c35786b10d6e)) (q (w 0x9dc30c406385d6 0x8fc5338a370e42 0xfb402b805b00c6 0x271405a824b06a2) (w 0x17c16e804f0a2e 0x15419e8001089e 0x1542b1807480ab 0x6ac15c4063818a))) (q (q (w 0x1f9c3e7844f009e 0x20cc0e58c791012 0x406280630e46 0x145c0034063867a) (w 0x20ac3d4800900aa 0x1e19e80630e3e 0x2cdc65e814b04ad 0x332c05b40558856)) (q (w 0x18c28b803480c7 0x5ac26f80550486 0x124c62f802d02de 0x443f811b10ea) (w 0x6ea01ac33d000e 0x17c28b804f016a 0x401787830fea 0x2bf2035c035067a)))) (q (q (q (w 0xbb4627406d84ae 0x1b462287f70dea 0x182c45186910422 0x5bc18286190c36) (w 0x1364115814b0552 0x1c19e816b0a2e 0x13c353406d80d6 0x2dac2b1812700ea)) (q (w 0x1ea43d586ed0f66 0x13e00087ad0f3e 0x271421f803d06a9 0xf6227805f0212) (w 0x158c3f1806318f1 0xf403a87f7189e 0x145c027800b02de 0x1ac003816b0002))) (q (q (w 0x1f8a005c33d006a 0x313c0b7856300c6 0x51405980750fee 0x145c027800b00da) (w 0xcf4003800102d6 0x2a2005c03500d6 0x4600880170036 0x14a005c0010016)) (q (w 0x217c19e887f02aa 0x1bac1748bc30c32 0x1e4c13f87850f1e 0x4017877f0f06) (w 0x5bc00340178016 0xd60b580068037 0x13e2ae81550d79 0x1c416a8adf11ad))))) (q (q (q (q (w 0x182c02786b51916 0x131c5e1861910be 0xcf411a816f006a 0x46c2498c5f0212) (w 0x1c005800110ea 0x5ac4fe404f802e 0x111c21f803d1622 0x158c03a844f0212)) (q (w 0x70c58c403d8002 0x2ba41ae8025178e 0x187c46c890d074e 0x23d45e188d70c32) (w 0x25042b5802f006a 0x1f8c00d86b500e2 0x5c003804f007a 0xf4415800b0002))) (q (q (w 0x1e0038017009e 0x5d4005c51709b1 0x35431d83a4802f 0x1e7c35383c500e2) (w 0x1eaa00dc2350002 0x1f2012c6a703d6 0x1ca411682eb0ce6 0x6c428b81890446)) (q (w 0x1c3c07281030216 0x1c9c464870d0e46 0xd60038009005e 0x1e443c481190f31) (w 0x1bac19e851705d2 0xbc3bf827f0f0a 0xf1418c404f8002 0x231c35688b50abe)))) (q (q (q (w 0x7408480750fba 0x13c0b782710a2e 0x13e01a80070002 0x1e4c059803318ad) (w 0x1c0178035009e 0x1b9417480408067 0x1c1c0bb817509da 0x2b9c08f869e806b)) (q (w 0x8d43908719006a 0x1c8c3878715067a 0x1c25c8001005e 0x2a7a01ac0330012) (w 0xba43c48bad0266 0x9fc11a86eb067a 0x6a020c02f0efe 0x1e8c3d5837302de))) (q (q (w 0x1e7c463833d0212 0xd200dc0410002 0x25b416a404f82de 0x186446b860b0346) (w 0xba455a813300e2 0x14e37e86b7100e 0x8d4022817b0bed 0xf14123406b83c2)) (q (w 0x1ac174869d0dee 0x8d4017800d00a6 0x12e419e810902d6 0x5ac628406d800e) (w 0x1d6c41b804505d2 0x13c03680750abe 0x12e401780410036 0x6e01a8033000e)))))) (q (q (q (q (q (w 0xd2461d830d1249 0x6c3d6816f1282 0x6e0008033006a 0x17cc3cc8181027d) (w 0x12e421585e50a2e 0xce13f86eb0ad6 0xcc03a82011515 0x1bac3c8833d0f12)) (q (w 0xbc13f87850e1a 0xce003801b0002 0x55c0a682ff0851 0x74c20c89c501b2) (w 0x4227805f081e 0xdb438c403582ea 0x384033815f187a 0xd403a80190052))) (q (q (w 0x5c09e861910a2 0x6c19e800102ea 0x5e01980070a2e 0xd605281f10d5d) (w 0x198401a84e50e31 0x4f430c885111b2 0x60402b82eb00b6 0x179405a85f30496)) (q (w 0xbc215844f00be 0xcf42b584b90002 0xcc00385170036 0xf4c0554035802e) (w 0xac5f0809d076a 0x5c01a80190052 0x1c00080330362 0x4ac15c40178036)))) (q (q (q (w 0x1c3c62087a30f56 0x140440340198002 0x18640f088510e42 0xa611a8bc3153e) (w 0x19c443689750a39 0x1439c402b8c32 0x198407984bf0046 0x8d41dd802b10be)) (q (w 0x17c2f989c50302 0xcf42f285690a2e 0x4017842b089e 0x6c2b580070972) (w 0x3a40304023802e 0x400286cf0d56 0x19e42fd81ea800b 0x1eac05885d90c76))) (q (q (w 0x2b9c3d2803b0d4e 0xe9a015c0050002 0x1b5434d80b10c76 0x322019c43112fe) (w 0x18dc30c8a370a2e 0x1764428890d0bf6 0x2b9c002802b0066 0xe2c01440058002)) (q (w 0x2f0c30c88510076 0x5d40bb800d0016 0x8d401180750002 0xb42005c017067a) (w 0x136400c80630256 0x2c11a800d023a 0x12e400085170372 0xcf400b8007005e))))) (q (q (q (q (w 0xac0db80a68033 0xa60008ae7046a 0x5cc014804d0e29 0xbc28b81b90032) (w 0xcf411a802300ea 0x2c57380070972 0x1c8200cc001002e 0x1c5438c869f023e)) (q (w 0x140008ae70e1e 0x8d4005801908b6 0x5c0118075067a 0x2bc40440058036) (w 0xbc3c98007067a 0x2e00287230f5a 0x53c35c817515d5 0x30ec41f82eb155a))) (q (q (w 0x1c8c3f387ad0a2e 0x4002800b099a 0x1e7a005c16f000b 0x1e6200bc001004a) (w 0x9fc3c2879100c6 0x66000802f0efe 0x740828109003d 0x145c00c81b104e2)) (q (w 0xba455640198002 0x1e1435286eb175a 0x4017877f04fe 0x8e0b58004803f) (w 0x1b4010803700e9 0x3cc00b80c9008a 0x23644518691121a 0x186c30f885f0c16)))) (q (q (q (w 0x13640068bc30c32 0x12e401785170046 0x6400f89410ad6 0x2c003833d0036) (w 0x9bc02e400d800a 0x2340eb820b0136 0x65c32a8125001e 0x7401c81050212)) (q (w 0x6c00380010362 0xbc00687930166 0x1132007c00b000a 0x3c61d8aad02d6) (w 0x343f3800b0d72 0x1aa002c001000a 0x1f3c02387cb0102 0xc7418b87830f3a))) (q (q (w 0xbc00384b9000a 0x61c18581b2800b 0xb8c10b83dd0446 0x407e803f01a2) (w 0xbc38681b1000a 0x11840098236800f 0x96c13c8281047a 0x232410b81af007e)) (q (w 0x145c19e80650eaa 0x140d8817300a2 0x24062802f0e1a 0x186442f81fa8017) (w 0x2b9c0b984ed059a 0x240ba869f0016 0x1fc002400b8002 0x5dc00388c8801b)))))))) (q (q (q (q (q (w 0x5e2003c009018a 0x314017870d001a 0x1e004800b000e 0xc2006c33d0715) (w 0x1c5439081e1155a 0x1c3c37282e90002 0x3416b400f8012 0x1864305872103c2)) (q (w 0x1c00784ed0e76 0x1c3c00586e505d2 0x17c10340078012 0xcf41a7400b867a) (w 0x14000800a801b 0x3e003800b889e 0x3600785170019 0x5e40f181e704fd))) (q (q (w 0x137401781930316 0x33c078845b0756 0x3e003800507fe 0x2eb43cc82eb04e5) (w 0x1dfc13f80eb067a 0x10dc1514013805e 0x2f8c0e4811506ee 0x4c0f3826b03c6)) (q (w 0x116c2028517001e 0x33c0b280f1089e 0x137400083ff0756 0x3e002800d000e) (w 0x85c28b80bd0351 0x266a009c1e70362 0x2ab434f8b2b07d2 0x784598872905d6)))) (q (q (q (w 0x1c5439081e70026 0x34007870d0e1e 0x1c0028001005e 0x3611986b6800f) (w 0xb32007c1e11559 0x9a009c6a7040a 0x1a9c00980710466 0x1a009c0010f3e)) (q (w 0x65437d401782d6 0x2e2c30586910aba 0xde432686190c36 0xaa41168621146a) (w 0x13ec02181cf0246 0x15427081210486 0x131c084802d09be 0x127428b800318be))) (q (q (w 0x402f816b040e 0x1443a833d000e 0xc05b800f10fe 0xcf40b584c70a2e) (w 0x137c08d8c5f02de 0x1c002800110fe 0x188c5698012801f 0x228c3488bf68027)) (q (w 0x186430d847d02c6 0x79428b83050f32 0xcf43c487910266 0x1e1413f86eb05d2) (w 0x1c000802f0efe 0x157c17680368033 0x314430588a30d22 0x1d445a87ef118e))))) (q (q (q (w 0xc1408486190c36 0x14413882a9003a 0x5c26c833d005e 0x64002800f0a2e) (w 0xf0c313400f800e 0xd94231812f070a 0x193c34b8bf70176 0x2ab42a3866d0c76)) (q (w 0x2d6c1b980710026 0x1ecc5b586a7040a 0x1e7c3d186ed0f56 0x5c26c87a50f62) (w 0x5bc215800f0a2e 0xcf4000816d0212 0x742009c0070032 0x1fac37980c30c36))) (q (q (w 0x34029401b8002 0x2ab405b86be801b 0x4c00d800d03c2 0x5bc084816d019a) (w 0x145c00b84d9067a 0x3c0038019000a 0x4cc23e8068801b 0x1fbc4638c510abe)) (w 0x3403a87dd116a 0xcf400b84d9001e 0x6c0010a2e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1695930),(1,9298244507118278729852),(2,1966266),(3,13020643486),(4,16644522015),(5,1121522765482442938),(6,16644587706),(8,15436726467),(10,98967590600843),(23,1523767),(30,9187514478888515526759),(36,9187564042675820306626),(37,187),(44,9187564043223428399276),(60,15237492540627860709402),(103,132505379938498),(144,1085462628623540270),(230,72845455040316057116434461),(271,1121528812997632181),(277,58639691477374792870477870),(288,136905372786883),(290,1085468126852767790),(354,1121528813870022824),(414,219),(469,136905372786861),(511,136905372786901),(513,101167351980179),(620,138550948626493),(651,253),(890,126458199769116),(1018,15436791990),(1019,15436791914),(1211,37782879876059936313434141),(1435,107214665932886),(1570,126458468679770),(1605,8486484144393913065499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404124 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0x33c1ff80490fe9 0x145c0e68798801f 0x1c0b586eb0efe 0xcf43c4879106e6) (w 0x3c01780010f0a 0x52007c005001a 0x8aa009c121048a 0xf43d440158806)) (q (w 0x5e007800d000e 0x1f8c645847d00f1 0x31143fb86f50c32 0x5ac26c8305007a) (w 0x87c00980150552 0x145c001800b0002 0x34007833d002e 0xb041628007000a))) (q (q (w 0xcf410f8013002a 0x14007800d000e 0x20a44bb86fa8017 0x5c01e87e3100a) (w 0x2c00780010006 0x1c0b5833d0a2e 0x162001c005001a 0xcf410f80030756)) (q (w 0xe002800d001e 0x2cda000c0010022 0x243eb87130abe 0xc3c180010482) (w 0x25802f000a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h57 h59 h64 h80 h96 h112 h117 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404124 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4125,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1095 18),Z2103,Z3553⟩,⟨Z330,(R u82 Z1328 82),(R u112 Z2356 112),Z3852⟩,⟨Z551,(R u32 (R (R Z1627 u16 16) u31 31) 32),Z2762,(R Z3958 u57 57)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1899 u117 117),(R (R Z3120 u123 123) u128 128),Z4036⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4149,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1161,(R u98 Z2157 98),Z3618⟩,⟨Z353,(R (R Z1390 u95 95) u123 123),Z2488,Z3899⟩,⟨Z615,(R u34 Z1715 34),Z2898,(R Z3976 u117 117)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1958,(R u125 Z3208 125),Z4054⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4165 u57 57),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1211,(R (R Z2222 u111 111) u123 123),Z3704⟩,⟨(R u1 Z423 1),Z1429,Z2623,Z3918⟩,⟨Z658,Z1764,Z2958,Z3996⟩,⟨(R u18 Z972 18),Z2017,Z3395,Z4088⟩⟩,⟨⟨(R Z272 u2 2),Z1277,Z2281,Z3801⟩,⟨Z512,(R Z1494 u95 95),Z2680,Z3938⟩,⟨(R u80 Z751 80),(R u34 Z1811 34),(R u63 (R u59 Z3025 59) 63),Z4017⟩,⟨Z1038,Z2053,Z3489,Z4107⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4129,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1113 82),Z2115,Z3582⟩,⟨Z335,Z1337,(R u112 Z2367 112),Z3861⟩,⟨Z557,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z2793,Z3962⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1916 34),(R u127 (R u125 Z3153 125) 127),Z4040⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4153 u117 117),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1180 u95 95) u119 119),Z2166,Z3633⟩,⟨(R Z377 u16 16),Z1394,(R u34 (R u18 Z2551 18) 34),Z3905⟩,⟨Z621,(R u98 Z1731 98),(R (R Z2909 u119 119) u128 128),Z3980⟩,⟨Z948,(R (R Z1984 u47 47) u55 55),Z3317,Z4059⟩⟩,⟨⟨(R u65 Z221 65),Z1218,(R u112 Z2250 112),Z3735⟩,⟨(R u65 Z440 65),(R Z1441 u96 96),(R (R Z2641 u119 119) u123 123),Z3923⟩,⟨Z668,Z1780,Z2978,Z4004⟩,⟨(R u82 Z997 82),Z2030,Z3434,(R Z4093 u117 117)⟩⟩,⟨⟨Z302,(R u18 Z1290 18),(R Z2301 u61 61),Z3808⟩,⟨Z519,(R u32 Z1503 32),Z2691,Z3943⟩,⟨(R u80 Z804 80),(R u98 Z1836 98),(R u59 (R Z3042 u57 57) 59),Z4022⟩,⟨Z1052,(R u112 Z2057 112),Z3496,(R Z4111 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4141,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1121 82),(R u34 Z2126 34),Z3595⟩,⟨Z342,(R u59 Z1351 59),(R u112 Z2371 112),Z3874⟩,⟨Z562,(R u34 (R u1 Z1666 1) 34),(R Z2802 u117 117),Z3967⟩,⟨(R u82 Z902 82),(R u98 Z1937 98),(R u127 (R u125 Z3166 125) 127),(R Z4045 u117 117)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4157,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1187 32),(R u59 Z2190 59),Z3670⟩,⟨Z402,(R u32 Z1407 32),(R u98 (R u82 Z2577 82) 98),Z3910⟩,⟨Z626,(R u98 Z1737 98),(R u125 Z2944 125),Z3984⟩,⟨Z961,(R (R Z2005 u111 111) u119 119),Z3325,Z4063⟩⟩,⟨⟨(R u65 Z231 65),(R Z1234 u96 96),(R u112 Z2256 112),Z3756⟩,⟨(R u65 Z449 65),Z1447,(R (R Z2646 u119 119) u123 123),Z3929⟩,⟨(R Z692 u16 16),Z1792,Z2995,(R Z4008 u117 117)⟩,⟨(R u82 Z1007 82),(R u112 Z2042 112),Z3458,(R Z4097 u57 57)⟩⟩,⟨⟨Z310,(R u18 Z1299 18),Z2309,Z3826⟩,⟨Z536,(R u32 Z1514 32),Z2710,Z3948⟩,⟨(R u80 Z814 80),Z1852,(R u59 Z3080 59),Z4027⟩,⟨(R Z1075 u117 117),Z2077,Z3506,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4145,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2148 98),Z3614⟩,⟨Z346,Z1370,(R u112 (R u80 Z2474 80) 112),Z3881⟩,⟨(R u80 Z592 80),(R u98 (R u65 Z1692 65) 98),(R (R Z2881 u55 55) u64 64),Z3971⟩,⟨(R u82 Z909 82),(R u98 Z1948 98),(R (R Z3198 u61 61) u64 64),Z4049⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4161 u117 117),(R Z188 u66 66),(R Z188 u66 66)⟩,(R u32 Z1196 32),Z2211,Z3686⟩,⟨(R u1 Z415 1),Z1418,Z2594,Z3914⟩,⟨Z646,(R u98 (R Z1745 u66 66) 98),Z2948,Z3991⟩,⟨Z966,(R (R Z2010 u111 111) u119 119),Z3337,Z4081⟩⟩,⟨⟨(R u65 Z238 65),Z1264,(R u112 Z2266 112),Z3774⟩,⟨(R Z506 u66 66),(R (R Z1473 u31 31) u61 61),Z2654,Z3934⟩,⟨Z724,Z1799,Z3016,(R Z4012 u57 57)⟩,⟨Z1023,(R u112 Z2046 112),Z3464,Z4101⟩⟩,⟨⟨Z318,(R u82 Z1319 82),Z2335,Z3832⟩,⟨Z545,Z1546,(R (R Z2726 u55 55) u61 61),Z3954⟩,⟨(R (R u80 Z824 80) u96 96),Z1877,Z3113,(R Z4031 u57 57)⟩,⟨(R u18 Z1082 18),Z2094,Z3538,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4126,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1103 82),Z2106,Z3559⟩,⟨Z332,(R u82 Z1329 82),(R u112 Z2357 112),Z3854⟩,⟨Z554,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2767,Z3959⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1903 u117 117),(R Z3121 u123 123),Z4037⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4150,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2160 98),Z3619⟩,⟨Z356,(R Z1391 u123 123),(R Z2512 u57 57),Z3900⟩,⟨Z618,(R u34 Z1716 34),Z2904,Z3977⟩,⟨Z917,(R (R Z1979 u47 47) u55 55),(R u125 Z3209 125),Z4055⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4166 u57 57),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1212,Z2223,Z3706⟩,⟨(R u1 Z426 1),Z1430,Z2624,Z3919⟩,⟨Z659,Z1770,(R Z2962 u123 123),Z3997⟩,⟨(R u18 Z974 18),Z2018,Z3424,Z4090⟩⟩,⟨⟨Z277,Z1282,(R (R Z2297 u47 47) u61 61),Z3803⟩,⟨Z513,Z1500,Z2681,Z3939⟩,⟨(R u80 Z752 80),(R u98 Z1826 98),(R u63 (R u59 Z3035 59) 63),Z4018⟩,⟨Z1043,(R u112 Z2054 112),Z3491,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4130 u57 57),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1114 82),Z2117,Z3589⟩,⟨Z336,Z1341,(R u112 Z2368 112),Z3866⟩,⟨Z558,(R (R u32 (R Z1632 u16 16) 32) u64 64),Z2794,Z3963⟩,⟨(R u18 Z891 18),(R u34 Z1924 34),(R u127 (R u125 Z3154 125) 127),Z4042⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4154,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1181 u95 95) u119 119),Z2170,Z3639⟩,⟨(R Z378 u16 16),(R u32 Z1400 32),(R u34 (R u18 Z2557 18) 34),Z3906⟩,⟨Z622,(R u98 Z1732 98),(R (R Z2910 u119 119) u128 128),Z3981⟩,⟨Z950,Z1985,Z3318,(R Z4060 u117 117)⟩⟩,⟨⟨(R u65 Z225 65),Z1224,Z2252,Z3738⟩,⟨(R u65 Z443 65),(R Z1443 u96 96),(R (R Z2642 u119 119) u123 123),Z3924⟩,⟨Z669,Z1789,(R Z2989 u57 57),Z4005⟩,⟨(R u82 Z998 82),(R u112 Z2039 112),Z3451,(R Z4094 u117 117)⟩⟩,⟨⟨Z305,(R u18 Z1293 18),(R (R Z2302 u47 47) u61 61),Z3809⟩,⟨Z522,(R u32 Z1504 32),Z2696,Z3944⟩,⟨(R u112 (R u80 Z807 80) 112),(R u98 Z1837 98),Z3071,Z4023⟩,⟨Z1063,Z2060,Z3498,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4142,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1126,(R u34 Z2134 34),Z3596⟩,⟨Z343,(R u59 Z1356 59),Z2374,Z3875⟩,⟨Z564,(R u34 (R u1 Z1668 1) 34),(R Z2804 u117 117),Z3968⟩,⟨(R u82 Z903 82),(R u98 Z1938 98),(R u125 (R Z3175 u117 117) 125),Z4046⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4158 u117 117),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1190 32),(R Z2192 u47 47),Z3680⟩,⟨Z406,(R u32 Z1411 32),(R u98 (R u82 Z2583 82) 98),Z3911⟩,⟨Z628,(R u98 Z1739 98),(R u125 Z2945 125),Z3985⟩,⟨Z962,(R Z2006 u111 111),Z3327,Z4064⟩⟩,⟨⟨(R u65 Z232 65),Z1235,Z2257,Z3763⟩,⟨(R u65 Z450 65),(R (R Z1469 u31 31) u61 61),Z2647,Z3930⟩,⟨(R Z694 u16 16),Z1794,Z3003,Z4009⟩,⟨(R u82 Z1009 82),Z2043,Z3460,(R Z4098 u57 57)⟩⟩,⟨⟨Z314,(R u18 Z1303 18),(R u125 Z2319 125),Z3827⟩,⟨Z541,(R u32 Z1516 32),(R (R Z2721 u55 55) u61 61),Z3949⟩,⟨(R u112 (R u80 Z816 80) 112),Z1866,(R Z3097 u64 64),Z4028⟩,⟨Z1076,(R Z2088 u57 57),Z3517,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4146,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),Z3615⟩,⟨Z347,Z1375,(R u112 (R u80 Z2476 80) 112),Z3895⟩,⟨(R u80 Z597 80),(R u98 (R u65 Z1694 65) 98),(R (R Z2883 u55 55) u64 64),Z3973⟩,⟨(R u82 Z910 82),(R u98 Z1949 98),(R (R Z3199 u61 61) u64 64),Z4051⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4162 u57 57),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u32 Z1199 32),(R (R Z2217 u111 111) u123 123),Z3688⟩,⟨(R u1 Z417 1),Z1423,(R u59 Z2602 59),(R Z3915 u57 57)⟩,⟨Z652,Z1746,(R u125 Z2955 125),Z3992⟩,⟨Z967,Z2011,Z3339,Z4082⟩⟩,⟨⟨(R u65 Z239 65),Z1265,(R u112 Z2268 112),Z3793⟩,⟨(R Z507 u66 66),(R u125 Z1480 125),Z2671,(R Z3935 u117 117)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 Z1800 34),Z3017,Z4013⟩,⟨Z1025,Z2047,Z3465,Z4102⟩⟩,⟨⟨Z320,(R u82 Z1322 82),Z2337,Z3847⟩,⟨Z546,(R Z1549 u96 96),Z2753,Z3955⟩,⟨(R u18 (R u1 Z833 1) 18),Z1880,Z3117,Z4032⟩,⟨(R u18 Z1087 18),Z2096,Z3540,(R Z4121 u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4127,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1107 82),Z2109,Z3560⟩,⟨Z333,(R u82 Z1332 82),(R u112 Z2358 112),Z3857⟩,⟨Z555,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),Z2768,Z3960⟩,⟨(R u82 (R u65 Z862 65) 82),Z1905,(R (R Z3122 u123 123) u128 128),Z4038⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4151,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1178 u119 119),(R u98 Z2161 98),Z3620⟩,⟨Z357,(R (R Z1392 u95 95) u123 123),(R Z2537 u117 117),Z3901⟩,⟨Z619,(R u34 (R Z1729 u2 2) 34),(R (R Z2906 u119 119) u128 128),(R Z3978 u57 57)⟩,⟨Z935,(R (R Z1982 u47 47) u55 55),(R u125 Z3211 125),Z4057⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4167,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1214,Z2227,Z3719⟩,⟨(R u65 Z434 65),Z1436,Z2630,Z3921⟩,⟨Z660,Z1777,Z2965,Z3998⟩,⟨(R u18 Z981 18),Z2021,Z3427,Z4091⟩⟩,⟨⟨(R Z299 u66 66),Z1286,(R (R Z2299 u47 47) u61 61),Z3805⟩,⟨Z517,(R u32 Z1501 32),Z2682,Z3940⟩,⟨(R u80 Z755 80),(R u98 Z1827 98),(R u63 (R u59 Z3036 59) 63),Z4020⟩,⟨Z1044,(R u112 Z2055 112),Z3493,(R Z4109 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4131,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1115 82),(R u34 Z2122 34),Z3591⟩,⟨Z340,(R u59 Z1345 59),(R u112 Z2369 112),Z3868⟩,⟨Z559,Z1659,Z2795,Z3964⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),(R u127 (R u125 Z3162 125) 127),Z4043⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4155 u57 57),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,(R u59 Z2184 59),Z3641⟩,⟨(R u80 Z384 80),(R u32 Z1401 32),(R u34 (R u18 Z2560 18) 34),Z3907⟩,⟨Z624,(R u98 Z1735 98),(R Z2911 u128 128),Z3982⟩,⟨Z952,Z1988,Z3319,Z4061⟩⟩,⟨⟨(R u65 Z226 65),Z1227,(R u112 Z2254 112),Z3739⟩,⟨(R u65 Z446 65),(R Z1445 u96 96),(R Z2644 u123 123),Z3927⟩,⟨Z670,Z1790,Z2992,Z4006⟩,⟨(R u82 Z999 82),Z2040,Z3452,Z4095⟩⟩,⟨⟨Z308,(R u18 Z1296 18),Z2307,Z3814⟩,⟨Z525,Z1510,Z2697,Z3945⟩,⟨(R u112 (R u80 Z810 80) 112),(R u98 Z1839 98),(R u59 Z3073 59),Z4024⟩,⟨(R Z1071 u117 117),Z2064,Z3500,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4143 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1129,(R u34 Z2137 34),Z3602⟩,⟨Z344,(R u59 Z1357 59),Z2375,Z3877⟩,⟨Z565,(R u34 (R u1 Z1669 1) 34),Z2859,Z3969⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),Z3177,(R Z4047 u57 57)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4159 u57 57) u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1191 32),Z2200,Z3682⟩,⟨(R u1 Z408 1),(R u32 Z1412 32),(R u98 (R u82 Z2586 82) 98),Z3912⟩,⟨Z633,(R u98 Z1740 98),Z2946,Z3986⟩,⟨Z963,(R (R Z2008 u111 111) u119 119),Z3328,Z4079⟩⟩,⟨⟨(R u65 Z233 65),(R Z1259 u57 57),Z2259,Z3767⟩,⟨(R u65 Z452 65),(R (R Z1470 u31 31) u61 61),Z2652,Z3932⟩,⟨(R Z695 u16 16),Z1795,Z3004,Z4010⟩,⟨(R u82 Z1011 82),Z2044,Z3462,Z4099⟩⟩,⟨⟨Z315,(R u18 Z1308 18),(R Z2324 u111 111),Z3829⟩,⟨Z542,Z1525,(R (R Z2722 u55 55) u61 61),Z3950⟩,⟨(R u112 (R u80 Z818 80) 112),Z1872,Z3111,(R Z4029 u117 117)⟩,⟨(R u18 Z1077 18),Z2091,Z3521,Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4147 u57 57),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2152 98),Z3616⟩,⟨Z348,Z1381,(R u112 (R u80 Z2479 80) 112),Z3896⟩,⟨(R u80 Z608 80),(R u98 (R u65 Z1695 65) 98),(R (R Z2884 u55 55) u64 64),Z3974⟩,⟨(R u82 Z912 82),(R u98 Z1950 98),(R (R Z3200 u61 61) u64 64),Z4052⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4163,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u32 Z1200 32),(R (R Z2219 u111 111) u123 123),Z3697⟩,⟨(R u1 Z420 1),Z1424,(R u59 Z2603 59),Z3916⟩,⟨Z653,Z1751,(R u125 Z2956 125),Z3994⟩,⟨Z970,Z2014,Z3341,Z4083⟩⟩,⟨⟨Z244,Z1273,Z2269,Z3794⟩,⟨(R Z509 u66 66),(R u125 Z1491 125),Z2678,Z3936⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u34 Z1802 34),(R u63 (R u59 Z3023 59) 63),Z4014⟩,⟨Z1027,(R u112 Z2051 112),Z3467,Z4103⟩⟩,⟨⟨Z328,(R u82 Z1323 82),Z2339,Z3848⟩,⟨Z548,(R Z1550 u96 96),Z2755,(R Z3956 u117 117)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1882,(R (R Z3118 u123 123) u128 128),Z4033⟩,⟨(R u18 Z1093 18),Z2100,Z3542,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4128 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1109 82),Z2112,Z3561⟩,⟨Z334,(R u82 Z1334 82),(R u112 Z2359 112),Z3858⟩,⟨Z556,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2776,Z3961⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1910 34),(R u127 (R u125 Z3151 125) 127),Z4039⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4152,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2163 98),Z3632⟩,⟨(R Z374 u16 16),(R (R Z1393 u95 95) u123 123),(R Z2539 u117 117),Z3902⟩,⟨Z620,(R u98 Z1730 98),(R (R Z2907 u119 119) u128 128),Z3979⟩,⟨Z941,(R (R Z1983 u47 47) u55 55),(R Z3229 u128 128),Z4058⟩⟩,⟨⟨(R u1 Z213 1),Z1215,Z2232,Z3733⟩,⟨(R u65 Z437 65),Z1440,Z2636,Z3922⟩,⟨Z667,Z1778,Z2977,Z4002⟩,⟨(R u18 Z985 18),Z2027,Z3432,Z4092⟩⟩,⟨⟨Z300,Z1288,(R (R Z2300 u47 47) u61 61),Z3806⟩,⟨Z518,(R u32 Z1502 32),Z2690,Z3942⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1828 98),(R u63 (R u59 Z3037 59) 63),Z4021⟩,⟨Z1048,Z2056,Z3495,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4132,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1120 82),(R u34 Z2125 34),Z3594⟩,⟨Z341,(R u59 Z1350 59),(R u112 Z2370 112),Z3873⟩,⟨Z560,(R u34 (R u1 Z1663 1) 34),(R Z2801 u117 117),Z3965⟩,⟨(R u82 Z901 82),(R u98 Z1936 98),(R u127 (R u125 Z3163 125) 127),Z4044⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4156,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1184 32),(R u59 Z2186 59),Z3651⟩,⟨(R u80 Z387 80),(R u32 Z1406 32),(R u34 (R u18 Z2561 18) 34),Z3908⟩,⟨Z625,(R u98 Z1736 98),(R u125 Z2943 125),Z3983⟩,⟨Z960,Z1991,Z3323,(R Z4062 u57 57)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1229 u96 96),(R u112 Z2255 112),Z3741⟩,⟨(R u65 Z447 65),(R Z1446 u96 96),(R (R Z2645 u119 119) u123 123),Z3928⟩,⟨Z671,Z1791,Z2994,(R Z4007 u117 117)⟩,⟨(R u82 Z1000 82),Z2041,Z3456,Z4096⟩⟩,⟨⟨Z309,(R u18 Z1297 18),(R u125 Z2308 125),Z3823⟩,⟨Z531,(R u32 Z1513 32),Z2699,Z3947⟩,⟨(R u112 (R u80 Z812 80) 112),Z1850,(R u59 Z3075 59),Z4026⟩,⟨(R Z1074 u117 117),Z2065,Z3505,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4144 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2145 98),Z3613⟩,⟨Z345,Z1369,Z2380,Z3879⟩,⟨(R Z588 u16 16),(R u98 (R u65 Z1689 65) 98),(R (R Z2880 u55 55) u64 64),Z3970⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),Z3197,Z4048⟩⟩,⟨⟨⟨Z146,(R Z4160 u117 117),Z146,Z146⟩,Z1192,Z2205,Z3684⟩,⟨(R u1 Z414 1),(R u32 Z1413 32),(R u98 (R u82 Z2587 82) 98),(R Z3913 u117 117)⟩,⟨Z634,(R u98 Z1742 98),Z2947,Z3990⟩,⟨Z964,(R (R Z2009 u111 111) u119 119),Z3335,Z4080⟩⟩,⟨⟨(R u65 Z237 65),Z1262,(R u112 Z2261 112),Z3773⟩,⟨Z460,(R (R Z1471 u31 31) u61 61),Z2653,Z3933⟩,⟨Z722,Z1796,Z3007,(R Z4011 u57 57)⟩,⟨(R u82 Z1012 82),(R u112 Z2045 112),Z3463,Z4100⟩⟩,⟨⟨Z317,(R u82 Z1316 82),Z2329,Z3830⟩,⟨Z544,Z1545,(R (R Z2724 u55 55) u61 61),Z3951⟩,⟨(R u112 (R u80 Z821 80) 112),Z1875,Z3112,Z4030⟩,⟨(R u18 Z1081 18),Z2093,Z3536,(R Z4119 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4148 u57 57),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1156,(R u98 Z2154 98),Z3617⟩,⟨Z352,(R (R Z1389 u95 95) u123 123),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3897⟩,⟨(R u80 Z610 80),(R u34 Z1714 34),Z2897,Z3975⟩,⟨(R u82 Z914 82),Z1955,(R (R Z3201 u61 61) u64 64),Z4053⟩⟩,⟨⟨⟨Z194,Z4164,Z194,Z194⟩,(R u32 Z1202 32),(R (R Z2221 u111 111) u123 123),Z3703⟩,⟨(R u1 Z421 1),Z1428,(R u59 Z2614 59),Z3917⟩,⟨Z656,Z1752,(R u125 Z2957 125),Z3995⟩,⟨(R u18 Z971 18),Z2015,Z3378,Z4084⟩⟩,⟨⟨Z247,Z1274,Z2276,Z3800⟩,⟨(R Z510 u66 66),(R u125 Z1492 125),Z2679,(R Z3937 u57 57)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 Z1803 34),(R u63 (R u59 Z3024 59) 63),Z4016⟩,⟨Z1032,(R u112 Z2052 112),Z3488,Z4104⟩⟩,⟨⟨Z329,(R u82 Z1325 82),Z2348,Z3849⟩,⟨Z550,(R u32 Z1617 32),Z2757,Z3957⟩,⟨(R u18 (R u1 Z838 1) 18),Z1893,(R (R Z3119 u123 123) u128 128),Z4034⟩,⟨(R u18 Z1094 18),Z2102,Z3543,Z4123⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
