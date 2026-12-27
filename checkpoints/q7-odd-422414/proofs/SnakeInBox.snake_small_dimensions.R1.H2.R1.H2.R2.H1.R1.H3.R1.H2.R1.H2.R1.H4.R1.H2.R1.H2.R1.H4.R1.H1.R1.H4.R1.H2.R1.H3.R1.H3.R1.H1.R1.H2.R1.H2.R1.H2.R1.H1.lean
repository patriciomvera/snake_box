import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2535698 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 3020251149) (lf 990912328639266970) (lf 3309941)) (node (lf 1187857) (lf 101717107875993) (lf 128108608643271) (lf 131953073193006)) (node (lf 7969714099905612644488) (lf 1663051) (lf 16443662515) (lf 7969714099905612644488)) (node (lf 53328528793625) (lf 133605361377491) (lf 3383707) (lf 53328528793625))) (node (node (lf 13355901063) (lf 97318524510351) (lf 123709890977997) (lf 85771570872336)) (node (lf 14161191059) (lf 68723570860085) (lf 1117024664621220008) (lf 133053390143546)) (node (lf 87421711769739) (lf 7315529805) (lf 1135041812513849524) (lf 87421711769739)) (node (lf 725166411895472272) (lf 16443416725) (lf 3326245) (lf 725166411895472272))) (node (node (lf 10403045515) (lf 1466419) (lf 8265136760400524181660) (lf 136349643374616)) (node (lf 1237015) (lf 1745097) (lf 139104127639725) (lf 131955757547606)) (node (lf 8043492070650799079562) (lf 13557612686) (lf 1693419988130267192) (lf 8043492070650799079562)) (node (lf 127005338427527) (lf 53332287348809) (lf 3178821) (lf 127005338427527))) (node (node (lf 25840603750407) (lf 12685058197) (lf 123709823844512) (lf 102265185058846)) (node (lf 100615985488007) (lf 5436416071) (lf 132507057856689) (lf 136354877866086)) (node (lf 1288047087694594070) (lf 132505178579089) (lf 139104127525053) (lf 1288047087694594070)) (node (lf 1400875) (lf 123709622395033) (lf 3318163) (lf 1400875)))) (node (node (node (lf 9799024774) (lf 12684992683) (lf 1810525) (lf 3424633)) (node (lf 114910844690577) (lf 1414163272303001642) (lf 15504007335) (lf 119858981978166)) (node (lf 7969822190145161560200) (lf 13758980235) (lf 2007157) (lf 7969822190145161560200)) (node (lf 53328528777233) (lf 1089988771796639890) (lf 3522841) (lf 53328528777233))) (node (node (lf 110511187370119) (lf 96768768688270) (lf 121510733455517) (lf 123154966773776)) (node (lf 12013756563) (lf 103916399665309) (lf 129207851638955) (lf 1785946)) (node (lf 120407060603027) (lf 13758980237) (lf 2040023) (lf 120407060603027)) (node (lf 1417385) (lf 12617969311018801217558) (lf 3408183) (lf 1417385))) (node (node (lf 13624369291) (lf 133603213615283) (lf 9298167940976408625308) (lf 1277980)) (node (lf 47832447000599) (lf 56630687883271) (lf 1080994218401956012) (lf 128657491050586)) (node (lf 85837127663781805736280076) (lf 62128917192721) (lf 16712114361) (lf 85837127663781805736280076)) (node (lf 3825541159) (lf 66526426865689) (lf 3162443) (lf 3825541159))) (node (node (lf 96216999387271) (lf 1396146674501828646) (lf 194620672491619) (lf 123155906297886)) (node (lf 7896026205551489900690) (lf 5436416009) (lf 132506990739632) (lf 136355146301546)) (node (lf 88521357615255) (lf 132506252353681) (lf 139104060407996) (lf 88521357615255)) (node (lf 129204361732267) (lf 9150562459341049888920) (lf 3490145) (lf 129204361732267)))) (node (node (node (lf 79187223900077411688054791) (lf 15906250925) (lf 53332555816989) (lf 3219847)) (node (lf 7674638256168252850312) (lf 103916399583387) (lf 1908841) (lf 136351656640566)) (node (lf 50031738724379) (lf 14698504331) (lf 139104664576213) (lf 50031738724379)) (node (lf 123705863954589) (lf 14564368595) (lf 3359007) (lf 123705863954589))) (node (node (lf 900812294652502150) (lf 132503030849709) (lf 139103322218709) (lf 100065759117336)) (node (lf 86321931657363) (lf 139100906021021) (lf 129758144315562) (lf 1966192)) (node (lf 102815008776339) (lf 14027415751) (lf 1990839) (lf 102815008776339)) (node (lf 1368103) (lf 119311441748119) (lf 3211577) (lf 1368103))) (node (node (lf 112710479093899) (lf 1089973376486105234) (lf 1585320401323098144) (lf 126454307012636)) (node (lf 118207768879251) (lf 13490512007) (lf 925799) (lf 126458870415456)) (node (lf 121506572181645) (lf 15101206729) (lf 1121530463204868280) (lf 121506572181645)) (node (lf 11342766217) (lf 123709622509769) (lf 3424599) (lf 11342766217))) (node (node (lf 11745239183) (lf 12282290327) (lf 16242262243) (lf 133051511095326)) (node (lf 1253401) (lf 13490512009) (lf 1990771) (lf 1253401)) (node (lf 87971601793166) (lf 63228026200147) (lf 3187075) (lf 87971601793166)) (node (lf 129205167055019) (lf 1558296054712647706) (lf 3342691) (lf 129205167055019)))) (node (node (node (lf 10134610055) (lf 8707709976289488486540) (lf 68725987057741) (lf 3506557)) (node (lf 1812127763) (lf 103366643761306) (lf 136905372803273) (lf 119859250413626)) (node (lf 50029859659787) (lf 5436448843) (lf 139104664330421) (lf 50029859659787)) (node (lf 88521223381137) (lf 14832836821) (lf 3522847) (lf 88521223381137))) (node (node (lf 5033385995) (lf 132503030833297) (lf 139103322218653) (lf 123155503644696)) (node (lf 117108525703317) (lf 1135011022027194524) (lf 139104396091627) (lf 119861129461846)) (node (lf 120409073901723) (lf 13960298694) (lf 1117025763931635894) (lf 120409073901723)) (node (lf 127005338443943) (lf 14430134423) (lf 3506491) (lf 127005338443943))) (node (node (lf 1171471) (lf 16443154611) (lf 123709890896033) (lf 136349911810076)) (node (lf 100615582834823) (lf 14430036103) (lf 843823) (lf 138553498501216)) (node (lf 8117414157133615939724) (lf 15101206673) (lf 1711436585662906428) (lf 8117414157133615939724)) (node (lf 15637815465) (lf 136904298930389) (lf 3391835) (lf 15637815465))) (node (node (lf 96217938911367) (lf 66524279136281) (lf 7047274535) (lf 119858445107246)) (node (lf 101715631349911) (lf 15638143177) (lf 1666395641519685682) (lf 101715631349911)) (node (lf 18144022470681) (lf 120410953392339) (lf 3350935) (lf 18144022470681)) (node (lf 1053944579064430763) (lf 121510733439131) (lf 3391859) (lf 1053944579064430763))))) (node (node (node (node (lf 1138823) (lf 7315234859) (lf 120960977617050) (lf 3252619)) (node (lf 97316511015053) (lf 136901614280857) (lf 15638257863) (lf 102266795671606)) (node (lf 7969822190145161576596) (lf 1486246156249423882) (lf 16309313747) (lf 7969822190145161576596)) (node (lf 53328528793617) (lf 120410953375891) (lf 3522823) (lf 53328528793617))) (node (node (lf 13356032135) (lf 97318524477583) (lf 139103322218715) (lf 86871082516496)) (node (lf 10403111059) (lf 33539064438813) (lf 1925227) (lf 136351925076026)) (node (lf 102815008792731) (lf 14027432139) (lf 1135043461982617780) (lf 102815008792731)) (node (lf 1008894837821505680) (lf 9003002018649834406036) (lf 3244331) (lf 1008894837821505680))) (node (node (lf 11476787339) (lf 63225878470707) (lf 9298167940976811344028) (lf 86871887822876)) (node (lf 17044108140563) (lf 1745101) (lf 139104396091597) (lf 136353804124246)) (node (lf 8043618171440365453450) (lf 1712209) (lf 1693419988130136120) (lf 8043618171440365453450)) (node (lf 819750800968704134) (lf 66526963769431) (lf 3293509) (lf 819750800968704134))) (node (node (lf 87420906365067) (lf 16443220149) (lf 123709823778976) (lf 1294366)) (node (lf 118208171532423) (lf 5973286983) (lf 132507057660081) (lf 138553901154406)) (node (lf 1288047087694594062) (lf 132506252353737) (lf 139104597410012) (lf 1288047087694594062)) (node (lf 10994736874783114616842) (lf 136904298930329) (lf 3375457) (lf 10994736874783114616842)))) (node (node (node (lf 2617368583) (lf 15906218155) (lf 53332555817045) (lf 3449251)) (node (lf 6493974569610265067656) (lf 1414163272303001626) (lf 127008828350631) (lf 123157516910646)) (node (lf 1269787) (lf 129207314784459) (lf 68727597867123) (lf 1269787)) (node (lf 53328528744465) (lf 1089990970819895442) (lf 3244315) (lf 53328528744465))) (node (node (lf 92919001391241) (lf 96768768655502) (lf 139103053766861) (lf 128652524994576)) (node (lf 14161240211) (lf 139100906021045) (lf 129758144512202) (lf 1835104)) (node (lf 102814874558603) (lf 14832771277) (lf 2039991) (lf 102814874558603)) (node (lf 1482921) (lf 1540279456911474710) (lf 3424567) (lf 1482921))) (node (node (lf 13624500363) (lf 102816619585683) (lf 1843297) (lf 117658213859356)) (node (lf 30238650327047) (lf 1468229558448218118) (lf 1135037413930401964) (lf 131956025983066)) (node (lf 103914654638235) (lf 15101206733) (lf 16712016089) (lf 103914654638235)) (node (lf 3825541129) (lf 66526963769369) (lf 3342667) (lf 3825541129))) (node (node (lf 9731956871) (lf 1396146674501828630) (lf 133606435250403) (lf 126454441230366)) (node (lf 7896026202252887867526) (lf 14027399367) (lf 1085497268139327664) (lf 138554169589866)) (node (lf 88521357582479) (lf 8855446076609772716176) (lf 1139544861982818492) (lf 88521357582479)) (node (lf 102815948431499) (lf 1794139) (lf 3514795) (lf 102815948431499)))) (node (node (node (lf 10134560903) (lf 12684992653) (lf 68725718605853) (lf 3375485)) (node (lf 7674638256168252833928) (lf 102816351084699) (lf 136905372803303) (lf 138550679928886)) (node (lf 32437673615379) (lf 15772246155) (lf 134706483601589) (lf 32437673615379)) (node (lf 88521357598865) (lf 14832804051) (lf 3408159) (lf 88521357598865))) (node (node (lf 2885787659) (lf 97318524493969) (lf 123709890928797) (lf 102264782405656)) (node (lf 99516071190675) (lf 139100905971869) (lf 129207784521898) (lf 1982578)) (node (lf 120407194820755) (lf 14027415695) (lf 1892567) (lf 120407194820755)) (node (lf 30239724199943) (lf 14564384967) (lf 3359035) (lf 30239724199943))) (node (node (lf 95118293082253) (lf 7852171315) (lf 1585320401323032608) (lf 128653330300956)) (node (lf 87421443301511) (lf 127008023060679) (lf 925743) (lf 128657893703776)) (node (lf 6936696433977169445004) (lf 16174948553) (lf 2072701) (lf 6936696433977169445004)) (node (lf 15637749927) (lf 136904298930391) (lf 3490135) (lf 15637749927))) (node (node (lf 96217938911371) (lf 828762948696850582) (lf 1892455) (lf 136350046027806)) (node (lf 48932092846103) (lf 14564335817) (lf 64329148424243) (lf 48932092846103)) (node (lf 87971601760398) (lf 63228026216531) (lf 3227907) (lf 87971601760398)) (node (lf 129204361715851) (lf 1558296054712582170) (lf 3309933) (lf 129204361715851)))) (node (node (node (lf 11208351879) (lf 1433647) (lf 53332555702301) (lf 3539325)) (node (lf 10134659219) (lf 846779546229620890) (lf 136905372803241) (lf 123157785346106)) (node (lf 50031738740763) (lf 6241755211) (lf 1135043461982863572) (lf 50031738740763)) (node (lf 123705863938201) (lf 16443449557) (lf 3178789) (lf 123705863938201))) (node (node (lf 5033517067) (lf 132503030800529) (lf 139103053717661) (lf 126454038577176)) (node (lf 117110136316053) (lf 630857) (lf 132507057873101) (lf 123159664394326)) (node (lf 120409073868947) (lf 114362766901390) (lf 2039929) (lf 120409073868947)) (node (lf 100616656707719) (lf 972895731106496662) (lf 3522875) (lf 100616656707719))) (node (node (lf 17043571204103) (lf 12685090997) (lf 123709622460577) (lf 138548935098396)) (node (lf 118207768879239) (lf 15503777927) (lf 1974385) (lf 128658296356966)) (node (lf 8117414155484147122316) (lf 16174948497) (lf 1711436585126035516) (lf 8117414155484147122316)) (node (lf 12416524425) (lf 123709622493337) (lf 3440987) (lf 12416524425))) (node (node (lf 10671480967) (lf 11511308765289616048152) (lf 6913024071) (lf 123156980039726)) (node (lf 119307817394327) (lf 14564270217) (lf 1666395090623021106) (lf 119307817394327)) (node (lf 18144022470673) (lf 118211795902611) (lf 3449251) (lf 18144022470673)) (node (lf 1053937981860438154) (lf 121510733373595) (lf 3424627) (lf 1053937981860438154))))) (node (node (node (node (lf 1204359) (lf 7315365933) (lf 120960977551514) (lf 3375481)) (node (lf 97317584773263) (lf 1116994424628740264) (lf 15638257831) (lf 1490998)) (node (lf 7969822186296669536392) (lf 14698520779) (lf 16309313715) (lf 7969822186296669536392)) (node (lf 18143888220177) (lf 133605361344659) (lf 3293449) (lf 18143888220177))) (node (node (lf 9740205152083657228297) (lf 96218744414351) (lf 123709890977949) (lf 102264245534736)) (node (lf 12013723795) (lf 68723570860077) (lf 7315742763) (lf 138550948364346)) (node (lf 120407194837147) (lf 14832738507) (lf 2040051) (lf 120407194837147)) (node (lf 1008894837687255184) (lf 1761367) (lf 3326251) (lf 1008894837687255184))) (node (node (lf 13624270987) (lf 102816619602099) (lf 9298167940976811278492) (lf 100066027552796)) (node (lf 30238650343447) (lf 14228750536) (lf 139104396091565) (lf 123159932829786)) (node (lf 51129237069845) (lf 53331750395921) (lf 1693419987324829752) (lf 51129237069845)) (node (lf 1035923583082487942) (lf 53332287348761) (lf 3342661) (lf 1035923583082487942))) (node (node (lf 9731956875) (lf 9002857885867424759956) (lf 123709555343520) (lf 117658348077086)) (node (lf 118209782210711) (lf 5973352521) (lf 132506789224625) (lf 131957099724906)) (node (lf 1288047087694561294) (lf 123709085524113) (lf 139104597409980) (lf 1288047087694561294)) (node (lf 102816082665643) (lf 136903761928345) (lf 3408225) (lf 102816082665643)))) (node (node (node (lf 4764852231) (lf 12685025453) (lf 53332555817037) (lf 3539321)) (node (lf 7674566190327676371080) (lf 1414163272302936090) (lf 15503777959) (lf 128655075131446)) (node (lf 32437673631771) (lf 120410282221707) (lf 13724936101522781667380) (lf 32437673631771)) (node (lf 88521357631641) (lf 1089990970954113170) (lf 3391773) (lf 88521357631641))) (node (node (lf 110511187435657) (lf 96218677297294) (lf 121510733389981) (lf 85772107743256)) (node (lf 14161436819) (lf 103916399599773) (lf 129758144512170) (lf 1884262)) (node (lf 120407060603019) (lf 15906513101) (lf 1990887) (lf 120407060603019)) (node (lf 1482925) (lf 1540279456911376406) (lf 3506487) (lf 1482925))) (node (node (lf 42333143965709) (lf 133603213598867) (lf 53332555800657) (lf 119857237147676)) (node (lf 47832447049751) (lf 14430052551) (lf 1135039063399170220) (lf 136354072559706)) (node (lf 121506840682651) (lf 16174948557) (lf 16712016057) (lf 121506840682651)) (node (lf 11879653543) (lf 123709622509781) (lf 3359063) (lf 11879653543))) (node (node (lf 96217938927759) (lf 1396146674501730326) (lf 15705358563) (lf 128653464518686)) (node (lf 7896026205551489900678) (lf 14564270279) (lf 132506990543024) (lf 136355548954736)) (node (lf 87421577519247) (lf 1728595) (lf 1139544861982818492) (lf 87421577519247)) (node (lf 129205167038635) (lf 1558296054712647754) (lf 3539297) (lf 129205167038635)))) (node (node (node (lf 11208302727) (lf 15906349229) (lf 68725987057749) (lf 3391869)) (node (lf 1204243) (lf 103366643826858) (lf 132506789404873) (lf 1523770)) (node (lf 50029859659795) (lf 129207314768011) (lf 139104933028053) (lf 50029859659795)) (node (lf 123705863954585) (lf 16443416787) (lf 3440927) (lf 123705863954585))) (node (node (lf 1812062219) (lf 132503030849705) (lf 139103322218701) (lf 1245208)) (node (lf 117108257235091) (lf 139100905906333) (lf 1941613) (lf 2031736)) (node (lf 102815008776331) (lf 14027382927) (lf 1892535) (lf 102815008776331)) (node (lf 100617059377319) (lf 14430134471) (lf 3391803) (lf 100617059377319))) (node (node (lf 112710479126669) (lf 12416622771) (lf 1585320401054597152) (lf 131951865233436)) (node (lf 100615985504407) (lf 118210990497927) (lf 876647) (lf 131956428636256)) (node (lf 8117288054694580748428) (lf 14027399313) (lf 1711436585663037532) (lf 8117288054694580748428)) (node (lf 12416589993) (lf 123709622509721) (lf 3539287) (lf 12416589993))) (node (node (lf 10671480971) (lf 66524279136309) (lf 7047274595) (lf 138549069316126)) (node (lf 84628054252200188107210772) (lf 15638077641) (lf 1666395641519816786) (lf 84628054252200188107210772)) (node (lf 87421510402190) (lf 63227757748243) (lf 3293443) (lf 87421510402190)) (node (lf 129205167022219) (lf 1558295504352788506) (lf 3342701) (lf 129205167022219)))) (node (node (node (lf 13355835527) (lf 3154436111) (lf 68725987057693) (lf 3383707)) (node (lf 10403094675) (lf 102816283967642) (lf 132506789159081) (lf 126456320278586)) (node (lf 85232590957988797898440714) (lf 7315497035) (lf 1135043461982863540) (lf 85232590957988797898440714)) (node (lf 123705863938193) (lf 16443482325) (lf 3195173) (lf 123705863938193))) (node (node (lf 9597722763) (lf 797232803100295312) (lf 139103053652125) (lf 128653061865496)) (node (lf 954862087250813074) (lf 178126521466952) (lf 132507057873069) (lf 126458199326806)) (node (lf 120409073868939) (lf 13960298638) (lf 66528305946681) (lf 120409073868939)) (node (lf 100617059360903) (lf 1777753) (lf 3350935) (lf 100617059360903))) (node (node (lf 25840603766799) (lf 12416622741) (lf 123709823844560) (lf 95668115193886)) (node (lf 100615985488019) (lf 1035945575462789254) (lf 7584161873) (lf 131956831289446)) (node (lf 8117414157133615890572) (lf 132506252353741) (lf 139104664527069) (lf 8117414157133615890572)) (node (lf 15637881001) (lf 136903762026649) (lf 3490139) (lf 15637881001))) (node (node (lf 11745222791) (lf 101717107974297) (lf 6913024039) (lf 126455514972206)) (node (lf 119309428072601) (lf 15638012041) (lf 16443662563) (lf 119309428072601)) (node (lf 53328528793629) (lf 133605361361107) (lf 3514795) (lf 53328528793629)) (node (lf 1053944578930204810) (lf 120410684874907) (lf 3506547) (lf 1053944578930204810))))) (node (node (node (node (lf 1204363) (lf 11879686315) (lf 120410617757850) (lf 3408249)) (node (lf 114910844559501) (lf 1531963) (lf 128108608413863) (lf 117659958689846)) (node (lf 7969822190145161576584) (lf 15772262603) (lf 1099011914909499570) (lf 7969822190145161576584)) (node (lf 53328528777241) (lf 981902380739747986) (lf 3490073) (lf 53328528777241))) (node (node (lf 84122371432583) (lf 96768768688294) (lf 139103053766869) (lf 1179664)) (node (lf 14161207443) (lf 68723570860061) (lf 130307900137643) (lf 1753174)) (node (lf 102814874558611) (lf 15906480331) (lf 2040039) (lf 102814874558611)) (node (lf 160532187676712) (lf 1540279456911474758) (lf 3359031) (lf 160532187676712))) (node (node (lf 11476885643) (lf 102816485367955) (lf 9298154428528259072156) (lf 102265050841116)) (node (lf 47830836387863) (lf 1630279) (lf 132507057627309) (lf 126458467762266)) (node (lf 51131384569877) (lf 53331750363153) (lf 16712114409) (lf 51131384569877)) (node (lf 1035927981128999046) (lf 66526426882073) (lf 3342663) (lf 1035927981128999046))) (node (node (lf 87420906365063) (lf 1499191) (lf 1859683) (lf 119857371365406)) (node (lf 7895918115861830975622) (lf 7047094345) (lf 132506990739664) (lf 133056611369066)) (node (lf 1288046537603203086) (lf 132505178546321) (lf 139104597278908) (lf 1288046537603203086)) (node (lf 96218878664843) (lf 9150593986187843240136) (lf 3440993) (lf 96218878664843)))) (node (node (node (lf 4764917767) (lf 11879686285) (lf 68725987057755) (lf 3187075)) (node (lf 7674638256168252850316) (lf 1414162721943142426) (lf 1044962122311188646) (lf 131953610063926)) (node (lf 50029859676187) (lf 15772377291) (lf 139104933028083) (lf 50029859676187)) (node (lf 88521357631633) (lf 6241820693) (lf 3522845) (lf 88521357631633))) (node (node (lf 900812294115631238) (lf 97318524526737) (lf 139103053766813) (lf 86871619387416)) (node (lf 7748434236364146507923) (lf 139100906021037) (lf 1062978719843958954) (lf 1917034)) (node (lf 120409073885339) (lf 15906611405) (lf 1990871) (lf 120409073885339)) (node (lf 12081004712) (lf 1540278906820018198) (lf 3522871) (lf 12081004712))) (node (node (lf 86321394720907) (lf 1089971177462849682) (lf 1585320401323098192) (lf 123155772080156)) (node (lf 87421443301523) (lf 15503794375) (lf 925803) (lf 138553095848026)) (node (lf 121508719763613) (lf 14027432081) (lf 136905641238745) (lf 121508719763613)) (node (lf 12416524455) (lf 119311441764505) (lf 3408215) (lf 12416524455))) (node (node (lf 10671497359) (lf 1396146124410372118) (lf 16242229475) (lf 131951999451166)) (node (lf 7896026205551422750854) (lf 15638012103) (lf 132506722107568) (lf 138555109113976)) (node (lf 87971601793174) (lf 63227757764691) (lf 3162371) (lf 87971601793174)) (node (lf 102816082649227) (lf 12765561280206010400794) (lf 3309923) (lf 102816082649227)))) (node (node (node (lf 13355786375) (lf 15906218125) (lf 53332555767837) (lf 3416479)) (node (lf 1812111379) (lf 103366643826842) (lf 132506789404841) (lf 117660227125306)) (node (lf 32437673615371) (lf 1053962173263995018) (lf 139104933028021) (lf 32437673615371)) (node (lf 123705863954577) (lf 14295916693) (lf 3490079) (lf 123705863954577))) (node (node (lf 2885804043) (lf 132503030849681) (lf 123709890863261) (lf 117657945423896)) (node (lf 99516339658901) (lf 1135011022429913260) (lf 13429734148749316948012) (lf 2064508)) (node (lf 120407194820747) (lf 13624729743) (lf 1761463) (lf 120407194820747)) (node (lf 96218610196615) (lf 118211661586583) (lf 3440955) (lf 96218610196615))) (node (node (lf 918828891648401546) (lf 12685058227) (lf 123709890961569) (lf 133051376877596)) (node (lf 118208171548823) (lf 15503909063) (lf 876591) (lf 136354475212896)) (node (lf 8117414157133615939732) (lf 16175079633) (lf 1711436585663037500) (lf 8117414157133615939732)) (node (lf 11879653513) (lf 119311441666201) (lf 3359067) (lf 11879653513))) (node (node (lf 11745222795) (lf 66524279136297) (lf 7047274567) (lf 1425454)) (node (lf 84628054252200188107210760) (lf 14027399305) (lf 1666395641519816754) (lf 84628054252200188107210760)) (node (lf 1318945) (lf 63228026183699) (lf 3326211) (lf 1318945)) (node (lf 837765199746654346) (lf 121510733439179) (lf 3359091) (lf 837765199746654346)))) (node (node (node (lf 11208417415) (lf 97318524510375) (lf 123709890978005) (lf 83572547584016)) (node (lf 12013707411) (lf 1548349) (lf 1117020816129196200) (lf 128655343566906)) (node (lf 87421711769747) (lf 6241787981) (lf 1117027414004367540) (lf 87421711769747)) (node (lf 123705863905425) (lf 14832803989) (lf 3227941) (lf 123705863905425))) (node (node (lf 13624254603) (lf 1080961228892078224) (lf 9298167940976811344076) (lf 131951596797976)) (node (lf 954862087519248530) (lf 1679561) (lf 139104127639757) (lf 128657222615126)) (node (lf 6862900449933387776138) (lf 13960265870) (lf 1693419988130267224) (lf 6862900449933387776138)) (node (lf 127005875364007) (lf 53332287348821) (lf 3547567) (lf 127005875364007))) (node (node (lf 25840603750411) (lf 16443187381) (lf 1013430876934635680) (lf 100066161770526)) (node (lf 118208171532435) (lf 1646665) (lf 132507057856721) (lf 133056342933606)) (node (lf 1302559) (lf 123709085556881) (lf 139104664395965) (lf 1302559)) (node (lf 15637749897) (lf 136904298930377) (lf 3539291) (lf 15637749897))) (node (node (lf 11745353871) (lf 136901614297269) (lf 6912794663) (lf 128654538260526)) (node (lf 6789122479188201341064) (lf 8560262142083443769480) (lf 16443662547) (lf 6789122479188201341064)) (node (lf 18144022437905) (lf 120410819158163) (lf 3547567) (lf 18144022437905)) (node (lf 4094009387) (lf 120960977617098) (lf 3539315) (lf 4094009387))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcf2378c2f30589 0x19f2379c34105d6 0x1a0237ac6dd09a6 0x1bd637a84d109b2) (w 0x18ea2c8c61d0b21 0x46c0b046f78796 0x1c41a7833c8df3 0x1b8437b86d08df7)) (q (w 0x1bde30586088dc3 0xb1237ec4d10da1 0x182c2f346ff87ae 0x178a304c6090e03) (w 0x187430247038b22 0x16ce30e85b28e0b 0x1b52383c28d0bc6 0x1c142d346d58dfa))) (q (q (w 0x1c1618783fe8dfb 0xb12384c3230de1 0x16621a7c34f06aa 0x7c411645998afe) (w 0x1c3608f81708e17 0xcfa387c0cd0df1 0x34c0b94711858e 0x1c5626886ac8e27)) (q (w 0x62c22a47178d62 0x135436e47198692 0x46c0b146dd899e 0x10440c6864a8e37) (w 0xf0c1e586b90c6e 0x192e0bb845508a6 0x5d235cc24d0011 0xd34162471d81ca)))) (q (q (q (w 0x3140b2471f85d6 0x66c35547218302 0x1aac21186b68e47 0x12e427347258d52) (w 0x118c1c887088e4f 0x1ca6202840308c2 0x1192395c4b90955 0xac434a472d87c2)) (q (w 0x185c2f2472f8d6e 0xd5c23247318c2a 0x1cd606b81728e67 0x17a239bc07f02e1) (w 0xd8c23247398bd6 0x15ee2bd85aa8e77 0x222d5c70308a5 0x175a39ec129025a))) (q (q (w 0x1d062f1873f8c3a 0x16d23a1c57d0b71 0x1d162c985b58c2e 0x1a623a1c7430bb9) (w 0x4ac00447478e7a 0x1d1e3a38749824e 0xb123a5c73f0c25 0x10d4218874d86a2)) (q (w 0xce23a7c46108ca 0x10843a6475185ae 0x10d41a584628e9b 0x1d3c1f083db058a) (w 0x10d421882c48ea7 0x10ac18284048eab 0x1bfe1e786fe8eaf 0xb123acc0750011))))) (q (q (q (q (w 0x4dc004475b8696 0x18742d3475d8266 0x1d7e2be85ac8b4f 0x16543b0c60b0ba1) (w 0x17323b2c3ad0ec7 0x181630285cd8c3a 0x9ba3b3c57b0b29 0x3ba3b4c5970ebe)) (q (w 0x10ac162476b8146 0x1a1c1e186908edb 0x17342f1476f8d16 0x185630b86148ee3) (w 0x16722bec57d0b2d 0x165e0d385b10c22 0x4d42cec07502e1 0x184603f82288b63))) (q (q (w 0x16823b9c5c10579 0x5c22bcc1a70af2 0x33c0b745a180e6 0x89a3bbc1310eeb) (w 0x1cc0ba477983e2 0x7c4258477b826a 0x1dfe03f81748efb 0x5ba3c0c46b0959)) (q (w 0xd8c3aa47838266 0x1e1e30b85d88f0b 0x1e2e1f887898b9e 0x8b23c6c37307e1) (w 0xb74025878f837e 0x1e4603b833f067a 0x1e4e03b81ef0451 0x127a38fc71f09dd)))) (q (q (q (w 0x1e5627684e905ea 0x1e5e26a84d10dc9 0x1e6617982f909dd 0x1a0637284d70d01) (w 0x1a0426984cf0cfd 0x19ec26b86d28d03 0x1b6420986c48cf7 0x85425846e58c9e)) (q (w 0xb6c19f479b8412 0x1e7e19884e68f3b 0x16dc2fdc60b0bf5 0x182e19183168b6f) (w 0xbfa2fbc61d0bed 0xd0c19f42ff83ba 0x95412d82968c3b 0x1e8e307856e8f43))) (q (q (w 0x19ca3d2c3cb0a85 0x185c2fc47a78a16 0x1ea609980088bf3 0x19d217dc2fb005d) (w 0x15bc00047a78f4e 0xbac16e456f8ae2 0x1eae010833e8ae3 0x15123d6c50b09f1)) (q (w 0xcf23d7c26d0dfa 0x7f22b8c3410ae2 0x1ec6116822b040e 0xb123d9c1390805) (w 0xce426687b586a6 0x10141da8379065e 0x15fc2dd43b5880e 0x16ee28585588aff)))))) (q (q (q (q (q (w 0x184a3d2c2790f49 0x1ec0b947b78b66 0x11c02484b28f73 0x1ef618783408f77) (w 0x12cc255820b0769 0x14cc297846f061e 0x10c02284b2876b 0x1f0625c84ac8f7f)) (q (w 0x8a23e1c0230455 0x12e42b147c583e2 0x149c292846e8f8f 0x1f2e29a846e8f93) (w 0x109c3b647cd8a62 0x147a3e7c3ff0edb 0x4ec20147d18736 0x82c10882288fa7))) (q (q (w 0x82410682288fab 0x1f660e682288faf 0x8b40e6801f038d 0x11c11647db8452) (w 0x1f7e121828a8fbb 0xe223f0c37d07fd 0xd4c19f47e3872a 0x1f9e27184c88fcb)) (q (w 0x15a23f4c49509cd 0x183c2e447eb873a 0x183e20f874c8b93 0x1c4a3a6c35708b9) (w 0x9e435a471380f6 0x1ec00f81748fdb 0x1fc61fe81748fdf 0xd023f9c381080d)))) (q (q (q (w 0xd443ad47f585ae 0x1fde21082c48eb7 0xb123fcc2a70c91 0x1fc19e47fb8732) (w 0x1ffe16683388ffb 0x8fa400c07b0eb1 0x76424f4803835a 0xb12402c4e709da)) (q (w 0xb12403c3cd07a2 0xbb4162480987be 0x203603d83409017 0x1fda407c3930589) (w 0xf1c2a14811883e 0x8b240ac50b1027 0x1fc1a0481783e6 0x206e1ab83389033))) (q (q (w 0x16062c086130ab5 0xaf400087a30b81 0x157c13185228b83 0xd8e1b182c48a47) (w 0x1182031c06302e1 0x158a3d1c46305e6 0xb0c222481d8736 0xd2422a44438886)) (q (w 0x111602483408693 0xce240fc1950eed 0x1d8c1d54821861e 0x101c19284029047) (w 0x209e0638160904b 0x164a414c48b08dd 0x14cc237482b8c2e 0x1d14146482d8a5e))))) (q (q (q (q (w 0x20c610a8562905f 0x20ce135876702c9 0x175a41ac32f0995 0x13ba2c0c3ed0b02) (w 0x1dc422a45d78926 0x176241cc3ad106f 0xfcc37c85d99056 0xf6c162482b8236)) (q (w 0xf64404483b87c2 0xd761ae83629013 0x13bc27382111069 0x964131829486c7) (w 0x20fe3818454907b 0x18b2420c10d02c1 0xfca316c61f02f6 0x1f641164843881e))) (q (q (w 0x124020833c8fb3 0xfc43a08450908b 0x13d42f585fc908f 0x76c01748498bba) (w 0x15dc2de85ca83b7 0x12aa425c0010606 0xcfa426c307097e 0x64c0b9484f80de)) (q (w 0x1d7e3af85d290a3 0x5843b3c76704d5 0x1744380845090a7 0x1c063b181648ba3) (w 0x20fc0b048558756 0x3343b28160907f 0x215e10581f68ecb 0x5d22e2c5c50579)))) (q (q (q (w 0x1d41a0485980ea 0x2176398855490b7 0x16ba2e9c5eb0ba5 0xd0c19c45af8b7e) (w 0xce2430c2c710bf 0x156a00ec33d003a 0x17a62f485eb0c32 0x7230cc2a70515)) (q (w 0x7416e486386ae 0x3340b048658672 0x170c2f0860090cf 0xeaa286c2bd0a1a) (w 0x158a300c5e70ec2 0xc1c43248698a1e 0x21b6162875b10d7 0x21be185842107fd))) (q (q (w 0xaf2438c11b07e5 0x17ac2ee42bd8b86 0x177609e84068b87 0x158a439c0cd04d5) (w 0x10c42b14427884e 0xe6423244318a22 0x107c382487588c6 0x21e618382c490ef)) (q (w 0x156243dc34308a9 0x124c273487d8f6e 0x148e1ce852290ff 0x240bc073102d) (w 0x15dc00045758aea 0x62b980008aef 0x69a008c5830021 0x167c0d345738b36))))))) (q (q (q (q (q (q (w 0x160e30b858c834f 0x16222c3c5eb0b0d 0x16fc2c745898b7e 0x462df80108b1b) (w 0x69a000c6030001 0x17842c241a78c06 0x15d62f085748b0b 0x169215ec5e10579)) (q (w 0x16f42bb458f8b7a 0x166e19687e68aef 0x222cfc0030f21 0x127c27745a58046) (w 0x16f626582110352 0x44430c45bf900a 0x17ae19784ec8bc3 0x7ea301c2090571))) (q (q (w 0x185e14e82970412 0xeaa30cc5d902c5 0x21923c8c5430c0a 0x43c43347e7860a) (w 0x220e26188049103 0xce4442c045062d 0x8442654887867e 0xfd2444c4e709de)) (q (w 0x854264488b8bb2 0x156c3a583f28993 0x223615384130222 0x56404d82610179) (w 0x118a04dc16f02aa 0x2f621b835f033a 0x50a447c04303f5 0x43c4134891800a)))) (q (q (q (w 0x1d2e3a583f09127 0xfc23c8c0c90f21 0x1d2c2ac48958bb2 0xcfa3a5c2a70222) (w 0x225e022800305ba 0x226e4328899862e 0x15642f084f307e1 0x2276158856689e7)) (q (w 0x2244fc0c90755 0x9e43c848a18036 0x12dc15e85f28f23 0x17ce23d84f4857b) (w 0x5ca451c30f0809 0x164388406780ce 0x211400e80088e23 0xbc08248a587fa))) (q (q (w 0x209e0bf8826914f 0x212a39ac1950e69 0x104c3a548a9863a 0x22ae28a85628e97) (w 0x13ce209811109e5 0x22b6087841307e1 0x147a457c2630ad1 0x17ec2ed48b184c6)) (q (w 0x158c45885689167 0x10ec21e82c49163 0x207245bc569116b 0x22e6458881d8732) (w 0x1866087861907e5 0x22ee17782eb09cd 0x22f627682f509d1 0x114245fc0a70011))))) (q (q (q (q (w 0x180422848c18e62 0xa6412b824e8c03 0x582462c29d1187 0xbe439348c78b56) (w 0x4ac14c48c985e6 0xe22466c1f51197 0x21bc467c4050156 0x234616184210616)) (q (w 0x1182469c35d08c5 0x222246ac8d3079a 0xb1246bc2bf092a 0x78a46cc42d0852) (w 0x114a0d3c1a70b46 0x168e20e82a70bd2 0xb122f4c4bb0955 0xf7416248db8932))) (q (q (w 0xcac37843dd87ca 0x12ec27343e58732 0x23760ea81ae8de3 0x100a467c8cf07fd) (w 0xabc2b448df8252 0x2a412748e18982 0x1482471c2950532 0xad42b4452184c6)) (q (w 0x124439348e58982 0x23a6103823c91cf 0x1bc2475c35d0e4d 0xcac16246f186ba) (w 0x23be262856491db 0x5c2279c2a709e5 0x19f2478c06f031e 0x19fc26a86810926)))) (q (q (q (w 0xce417688648cfb 0x23ce1c887048cff 0x233a47ac3e50ac5 0xaec16548f7860a) (w 0x2642bb884b0b8e 0xfb41f8800f0072 0x13b2007c3ab074e 0x1940044039894e)) (q (w 0xc0a15dc06b0133 0x13b2165c7730b92 0xe5438245778472 0xf1444f45c7873a) (w 0x1db445582c48b93 0x8400b81049097 0xaac0d7401785ba 0x22ae46c8404913f))) (q (q (w 0xcf2007c373001d 0xe6447948f98086 0x23ee167833891e7 0x22922f4c3070bd1) (w 0xc3c38284050156 0x15663988558914b 0x114205ac0b5015d 0xb0422046098c12)) (q (w 0x23f619888048e63 0x1f1a47fc0cd02c9 0x1fea2e3c76d0b8e 0xc4c19e47fb864a) (w 0xe1409d84069203 0x241619384e69207 0x1ed2483c3070671 0xd4c3ff47b5869a)))))) (q (q (q (q (q (w 0x21ae15f886a8fff 0x12e4464881d0589 0x1d44442833e9213 0xb0c1f342d785ae) (w 0x1240b843e7857e 0xc9c2de48858682 0x241648288888b7b 0xa722dec5bd1009)) (q (w 0xc94407490b849a 0x173439f800e901f 0x1152007c4510bc6 0xb1c30e490d8786) (w 0x243e16d83408c3b 0x12ac256831303ed 0xb0c26188b09223 0x70e0e681c29227))) (q (q (w 0x132248ac32d0589 0x13262b38563065a 0xeaa48bc2d1067d 0xdcc1d3491986e6) (w 0x247635c82969237 0xeba48fc0dd02dd 0x23da490c3ed0f12 0x149c43644218842)) (q (w 0xbb4464888690db 0xf7c3aa48f7857e 0x2022491c46508c6 0x108c3a649258696) (w 0x24a62a784e6924f 0xfc2460c8c10aa9 0x7cc258492b8222 0x24be0f78298925b)))) (q (q (q (w 0xa72498c11f0011 0x11c004493383e2 0x24de23584b2926b 0x156a347c4d30d1d) (w 0x7d414e4939854e 0x24f626b868c9277 0xfbe229874107dd 0x24fe21b84330589)) (q (w 0xc1c37d494188ba 0xa6412b829c8df7 0x6c11181c29287 0x88e193833a8387) (w 0x139a4a2c411108d 0x70c19f49478a96 0x252624282268387 0x3a4a5c2b10ad1))) (q (q (w 0x1a4115494d881e 0x253e11b822880d3 0x8a24a8c1f10531 0x208c37c495389c6) (w 0x1394115482386e6 0x255e118822892ab 0x256607180df0011 0x256e09980cf02e9)) (q (w 0xd024aac48512a9 0xe441c3495d80ee 0x2586246822c92bf 0x258e3ec81c70459) (w 0x95c2b3496583e6 0x113e207844e92cf 0x1e2e48d83730f15 0x20a24b4c0230459))))) (q (q (q (q (w 0x12942ab496b89e2 0x1fde1cc87f692db 0xffa2acc50b0ab1 0x8aa4b7c4050156) (w 0xe442014971846e 0x1fc19f49738732 0x11b4283853892eb 0x11443a083ec92ef)) (q (w 0xfd43c483a68e83 0x25e60988008874f 0xd64231497b826a 0x25fe126829692fb) (w 0x202a4c0c0210011 0x202e19e833f064a 0x260e29385330edd 0xbbc4328529093d))) (q (q (w 0x12340e349858906 0x56404e815c930f 0x262e0e981c69313 0xa524c6c1b9044d) (w 0x13b24c7c2990152 0x84c02b4991841a 0x58a4c9c15502ae 0xb3c1624995821e)) (q (w 0x190a4ccc757132f 0x1ac19f499b8312 0x1db4201499d85b2 0x26861a98338933f) (w 0x224d1c259049d 0x1e524d2c0a50032 0x5d24d3c1a90462 0xae24d4c0df0266)))) (q (q (q (w 0x29400449ab84ae 0x10141c988ec935b 0x182c19f48ed880e 0x1ec24d7c8190c17) (w 0x37c3c149b1808e 0x26ce0f788c48f07 0x12aa442c0751109 0x5ba42bc4b310ae)) (q (w 0xbc408049b581be 0xcf417588ec936f 0xc3c25949b98682 0x26f62db84f89377) (w 0xdaa27cc24309f1 0x90c13449bf8656 0x14862af852084d3 0x5d24e0c2150999))) (q (q (w 0x224e1c133014e 0x10124e2c0e101ba 0x17762ee83890726 0x271e001800701d5) (w 0x1f924e4c3930711 0xbbc19f42d185a2 0xb72444c3531112 0x10cc3ad49cb86a6)) (q (w 0x273e03d879c939b 0xb724e8c2cf0ea9 0xbb416e49d385de 0x275e24c84e693ab) (w 0x276625683270965 0x189a4edc0cd0755 0x277635586630306 0x12b24efc41d08a1)))))))) (q (q (q (q (q (q (q (w 0x134c35849e1897a 0x20ce066883293c7 0x1174232814d088d 0x12b44e0829893cb) (w 0x1e40b949c193b2 0xf0c42349e781a6 0x89c02088a093d3 0xdcc42348a18452)) (q (w 0xa644c788a093d7 0xfe41c9838a93db 0x15941ce851e8717 0x7940d749ef8ad2) (w 0x27ce03c800893e3 0x13a4277832d0995 0x33c098817493eb 0x27ce03989f293ef))) (q (q (w 0x712304c6090a85 0x27e60b987b900fe 0x101a4fdc3c30d4d 0x96c14a49fd815a) (w 0x7540e7822693ff 0x280e0c980669403 0x27a24d8c9b10459 0xabc47149e986e6)) (q (w 0x281e1c98386940b 0x4023f5c7eb0a3d 0x13144d340298052 0x7a426084ac9413) (w 0x7943eb82989417 0x95612a89fe941b 0x196a28ec7eb0a39 0x1a6a3f5c40f0822)))) (q (q (q (w 0xd7427749ff92f6 0x1a6c2088646941f 0x284e25c84e89423 0x26d250ac11f1369) (w 0x1e40ba49b58262 0x211a50cc0e3142f 0x10743674a1b881e 0xa623f5c7eb0c9a)) (q (w 0x10e09a81710086 0x26960b889a5052d 0x246250ec50f0ac9 0x10c4d245d18ba2) (w 0x26960e7822a8087 0x25da50fc1f10965 0xb0422349778a5a 0x1fac3724a21857e))) (q (q (w 0x1e8e51087a28dcb 0x141c0f8852d08d9 0x25fe4bf80ab131e 0x141c29783f9140d) (w 0x28960e0822a9447 0xd7e1af83650589 0x289e00c801f0455 0x28a611a8231035d)) (q (w 0xcac3aa876d0881 0x2782515c39d116a 0x4b42024a2d83d2 0x28c60ea84e8945f) (w 0x235a519c02d0201 0x1f1a51ac2c106ba 0x15a2457c4b9115e 0x13a2515c5651456))))) (q (q (q (q (w 0xaac2b244938926 0xd7422e4a378a2e 0x28ee25c85649473 0xb1251ec4df0ac5) (w 0x4bc2014a3f86ce 0x290e20786669483 0xcf23c8c3c70f21 0x1c419e4a45861e)) (q (w 0xad42b64a4786b2 0xdcc490456d916a 0x292617a84a09243 0x292e1e183c70c71) (w 0x292c32083c50dad 0x1aec1e586368c83 0x1ad2320c6410d86 0x1b0e295853713f6))) (q (q (w 0x292e15f883b0e75 0x8aa526c52d0ce1 0x22220e9c1d903a6 0xc5c3794889857e) (w 0x7bc4d64a4f857e 0x172a4d6c2970532 0x109439445cb8b1e 0xc8c19684b08e53)) (q (w 0x294e403846494a3 0x2252ac5190589 0x166a52bc0cf01a6 0xe74290459b8422) (w 0xe2e055838a8a43 0x260a4c3c023130d 0x144421349838a6a 0x275e1a989d6884f)))) (q (q (q (w 0x224a501c0d31405 0xbcc47b489382f2 0x202e1cc880a91ef 0x3b23f3c2bf0fcd) (w 0x25fa074c0e9000a 0x1c4d940ed849a 0x25fe03f89ae849b 0x1416244850508dd)) (q (w 0x26be02483fb062d 0x4fe0018005027d 0x27aa4d9c01f02e5 0x22424f5c4110222) (w 0xc3c4dc48918006 0x8c243898a94b3 0x12c10581fc890f 0xafc265420b894e))) (q (q (w 0x1ff44e5881894b7 0x14c405482509397 0x6ac29a81c494bb 0x296e52d849e838b) (w 0xb7252fc11f123d 0x12c2b84a61949e 0x29960c3864894c7 0x5ba533c12102e1)) (q (w 0x1ec1684a6981aa 0x29b603b800894d7 0x1f43d54a6f80fa 0x29ce15385ba94e3) (w 0x133625689d90999 0x29d60de80e104e5 0x29de00183130ae1 0x12aa53cc8af0d6d)))))) (q (q (q (q (q (w 0x7c44f64a7b89c6 0x29fe051814094fb 0x12aa540c1e9044d 0xa5a541c4ed0666) (w 0x14744774a858146 0x10dc4034a87898a 0x2a2e12281ae9513 0x1f0e03e87c30681)) (q (w 0x263c14c80490281 0x116e22d867e951b 0x27f609d89fd052d 0x2462487c07d121d) (w 0xfec5464a8f878e 0x91612282b89523 0x114252dca5b13e9 0x4ec45045598ab2))) (q (q (w 0x2a4e18788649143 0x115e29084570aa1 0x9e41e380c90f5d 0x9ae121826a8a43) (w 0x1ebe12a8a01035d 0x159a54ac2ab052d 0x26f414748319062 0x10141ff810b06da)) (q (w 0x2a5e0f2898e937b 0x2a6626c84d70db5 0x165254dc10d0c99 0x46c54d4a9d8bf6) (w 0x33406286369537 0x44408d86428c6f 0x2a860878646953f 0x18dc31880c70d0d)))) (q (q (q (w 0x5fc0c08628818f 0x18de1ad84ee8c63 0x146a343c0cd04d9 0xdcc27c451b8736) (w 0x2a8e036894e89f3 0x19da396c1950e59 0x6dc1154aa58fb2 0x10e021816e954f)) (q (w 0x105620c84150b89 0x2aa60938247052d 0x15e613b82750af1 0x22478c12311e1) (w 0x4bc4514aab824e 0x1dd608f87749147 0x1e72556c1e1051d 0x1b40b84aaf80d6))) (q (q (w 0x2ace03b82289563 0x1af255ac30f12dd 0x1ec235fc6bf09aa 0x2ae60e08ab780fa) (w 0x2aee03e81bd0455 0x7255ec12100c5 0xc4419e401d861e 0x15ba560c065157f)) (q (w 0xc3c4314ac3822e 0x2b1e18384b0958b 0xc2c2584ac98976 0xd64232430b8976) (w 0x2b3601183409597 0x1f9a567c1f30965 0xb0c2104ad18696 0xd2e1a5883a8843))))) (q (q (q (q (w 0xbea569c4971425 0x98408180ff002a 0x6c4c54ad584b6 0x2b66196883a95af) (w 0x118256dc499141d 0x2ab256ec8d307b2 0xf6c1af4aad8216 0x159a1afc46108c6)) (q (w 0x26fc19e450f8a1e 0x15fc3ef49bf8de6 0xcbc1624adf8bda 0x2b0a3ccc4ed0f32) (w 0x202423241138226 0x10cc21b875b1587 0x119421b880895c3 0x14543da4ae388c6))) (q (q (w 0x18402f857495cb 0x2b9e288856680c3 0x118a574c4b909d9 0x2bb60cb8aeb86d2) (w 0x1e62332c0c70cc9 0x2ac51147998732 0x2b6445c4a238a0e 0x2b66211846308c2)) (q (w 0x1182577c35709dd 0x11c4dc4af18eaa 0x215c579c4b30f7e 0x8442584857861e) (w 0x131c46d4af5840e 0x28fa263c4ed09de 0x131e26388db86c2 0x159251fc053011d)))) (q (q (q (w 0x1fa257bc25f04b6 0x22de45b8af986ce 0xd7a57dc49d0589 0xbdc080435f833e) (w 0x195c285865a95fb 0x1b743cb86da8caf 0x1b6e0f788ca8cb7 0x18da36ec07d0459)) (q (w 0x180c14e4797892e 0x162c08e4603852e 0x27844e040018002 0x162e03e822a823b) (w 0x2892465c22b0ced 0x24f433b49c180fa 0x28961138676927b 0x19da57fc4d90ced))) (q (q (w 0x1d9c4334b0189ae 0x1e4c33b4767819a 0x2c0e50686768f27 0x1ac2582c1b10e15) (w 0x2c043574b07899e 0x22b61b988ac9613 0x1742585c4d70d5d 0x1fb431a4b0d881e)) (q (w 0x31c064862e8fdb 0x12fc56343a5874a 0x21e643c84aa897f 0xd6c11c84c509d9) (w 0x19bc25c866c958f 0x19d2587c4d309ae 0x1040a04a439486 0x195408786ca9623))))))) (q (q (q (q (q (q (w 0x106c20b85c49627 0x1f7c2db84f8882f 0x16de526866a8837 0x1fa22e2c8e70d61) (w 0x8e451f48e78f6a 0x7ae0f58298947f 0x293600180050281 0x2c5637a846b0d01)) (q (w 0x2c5e21480b902a9 0x2323cbc23b0f2d 0x12f410c4b19809e 0x4020f6c05303da) (w 0x6ba10cc399073e 0x13ea58dc2ad0552 0x27d258ec24306e6 0x5524fac4e9042a))) (q (q (w 0x1ab2109c2b70426 0x136435642b795fe 0x9ee2cb827a963f 0x19221b7c36f0b81) (w 0x1044324459782fa 0x2c8e10381ae9643 0x2c960be81830c41 0x2c9e352871b0ce9)) (q (w 0x266e592899b0c45 0x193a592c17d1081 0x60431a4b2982f6 0x60c0c5862e9657) (w 0x188c0c0861e8307 0x12e448841818306 0x1efe3df8a768307 0x1b1c371894d0dbd)))) (q (q (q (w 0x253659386ce9223 0x2c9e352811b0d9d 0x942596c1f50965 0x1be43264b2f84b2) (w 0x1364488464d9082 0x1676090859c9663 0x2cce31983c50d2d 0x26ba59ac13702e1)) (q (w 0xaa455449af864a 0xe9613383a49553 0x2a120c7c18f1579 0x6ac56a4a85814a) (w 0x7b611c81ec957b 0x2b6a543c1ad150d 0x2a4414c4ad58582 0x7b615681ec9523))) (q (q (w 0x2012263c239098d 0xe7422082bf0656 0x1bd256dc5690aca 0x63c0044b378a6a) (w 0x119443a83e8831f 0x2cee07087b89673 0x71612b81c504e5 0x18ba310c17f0c41)) (q (w 0x1c24467462d8c5a 0x5e4310470988c6 0xf6c46946218c5a 0x1332469c46107b7) (w 0x108c2314b3d842a 0x2d061258008967f 0x1a5e34b83c30d35 0x2d0e37584d50dc5))))) (q (q (q (q (w 0x1b9e37384d50dbd 0x195a52dca5b0f29 0x155e2ad8557083a 0x195e11484a70ae1) (w 0x266c3148b290cd1 0x2ca603b8a769337 0x2d1634f84d50d39 0x2d1e32884d50ca5)) (q (w 0x1b2636384d50d91 0xcf2315c05d0c55 0xffa5a4c4b10442 0x43414543818702) (w 0x104c53943ff854e 0x190c0c2862294e7 0x1a8a310c6210c5a 0x6c43d846238d2e))) (q (q (w 0x1a5e3ae81708c5b 0x189a5a5cb2b0cc5 0x1b44284b4d8316 0x2d3e29b86a690a3) (w 0x4b44554b518786 0x2d5620885d096a7 0x198c0be87490c91 0x2d0414b417d92f6)) (q (w 0xdb4204860096af 0x2402300c407080a 0x2d3431a490180ca 0x5dc534806316b3) (w 0x2c40cc80fe80c7 0x3540c3863494d3 0x5dc09081730c92 0x165c33141878082)))) (q (q (q (w 0x7c4125829c8b2f 0xcfc2f1887a8497 0xe9c1fa82c70e7e 0x1aa21d3c5710602) (w 0x10bc2014b219642 0x2d761588b5696b7 0xbee08182fb01fd 0x8fa5afc0dd0efd)) (q (w 0x2325b0c7d915ea 0x1cc38e4b63805a 0x2d5406088588e3b 0x16025aac6a90d66) (w 0xa7c3978301081e 0x12b446684b3096a 0x1aba397c28703ea 0x192439788cd89aa))) (q (q (w 0x1a9c1b983c316aa 0x11bc35686b30d52 0x2d5654c86768e5f 0x1cba33cc4d90cf1) (w 0x29bc53b472f8a62 0x136426a865d0cda 0x14dc397866b000e 0xa644f082448cbb)) (q (w 0x9160fa87c1053a 0x1afa397c8cd0d59 0x2d1c208810f13d2 0x14c423782450dce) (w 0xb1c180895c848b 0x173439f891b07da 0x23361b984510bc6 0x103c5a182b10db5)))))) (q (q (q (q (q (w 0x1b9c35f83c3119a 0x9143df853116aa 0x14c4237865d0e2e 0x9143df86c8848b) (w 0x91629b853108de 0x71232ec04b11f1 0x104432841c58f42 0xf0c488800f16ba)) (q (w 0x136426b86bd0dbe 0x23e612286770a6e 0x1cbc125c24b0011 0x23e629888f9048a) (w 0x19e647c86790d8d 0x91433c824b0d91 0x11bc3df424591f2 0x12ba33ccb550a6e))) (q (q (w 0xc4c03b833d12a6 0x11bc33c872f03e6 0x220c16244af8e2e 0x12be29884ae8cf3) (w 0x2a1a3dfc3c31661 0x23e60c187c10412 0x11bc47c87bf169d 0x2d5425182450cee)) (q (w 0x20123dfc5310e2e 0x221c19c82bf064e 0xd0c48d82c71223 0x16443b085e308aa) (w 0xe9c02c871b0b2a 0x2d7c33689538236 0xf0c38b87bf09aa 0xdcc2578009168a)))) (q (q (q (w 0x19aa4f0c2450d4e 0xdcc4f08b5f12a6 0x12bc5a286e70012 0x1a9c1e187170f7e) (w 0x11dc29f4953848a 0x179c2e686f71236 0x142c20784510bc6 0xf0c34e86a10d4a)) (q (w 0x17dc3d384f493c3 0x114442385e30236 0x1154180885e8f4f 0x16443c385e307ea) (w 0xe9c02c871b0b26 0x11ec3d38a430236 0xe9a38dc373058e 0x290c4a6811b00b2))) (q (q (w 0x16642f18451081e 0x1c6c48d85d50b9a 0x27841e1800916be 0x1a9c1b984af0f7e) (w 0xe9e35986ad048a 0x8d40da8a830455 0x1e9e45781af0e37 0x1a841b987410812)) (q (w 0x11bc25c84ab0602 0x1e9e25c87a690bf 0x2d7c39f88710ce1 0x11443a085e306e6) (w 0x2442f87a70812 0x282425c84ab0602 0x1a9c1e18953074e 0x1c5c3df84af048a))))) (q (q (q (q (w 0x916298853708de 0xe9e11a81b5044d 0x1aa2257c4bd134d 0x8240c14245848a) (w 0x24bc5ab46718f82 0xf0c29b86be8f4f 0x12e418784aa8f7f 0x12d420488c090bf)) (q (w 0x1cbc18784ab080a 0x1acc36186b70a16 0x259a361c24508de 0x12d445d425984b2) (w 0x1b0c42f872e9183 0x14c4122871708de 0x1b0e3da8338848b 0x217e09d813d0011))) (q (q (w 0x24be35b841d0c91 0x1af24a6c3731435 0x136436386df001e 0xfcc2ab86ce8dbf) (w 0x263c18084b5053e 0x19dc0f884b3095a 0x179439f86150dbe 0x49c3f584510bc6)) (q (w 0x1eec251810b0012 0x1cbc29b89fb08de 0xf0c2ac4557848a 0x155c09d80088dbf) (w 0x1cbc23782450f76 0x1cbc0208a768aaf 0x1acc4a686b68fd7 0x91435486a70216)))) (q (q (q (w 0x15624a6cb510a6e 0x19244978953854e 0x4a434a86b30d6e 0x2d4423787bb0012) (w 0x9143978557129a 0x14dc46686be8aaf 0x1b9c5a386770822 0x2409586c91532)) (q (w 0x1eec00448cd848a 0x11bc12288cd129b 0x211c1b986be919b 0x1b9c5a384110a6e) (w 0xa4456d46bf8d92 0x1b2623784b90f82 0x112c46681270d7e 0x155c122810b0e2e))) (q (q (w 0x49c36446bf8f7e 0x112c35f846f129a 0x217c2ab82450e2e 0x2bdc13946bf848a) (w 0x1c6c3ca821f035e 0x269c00480a90146 0x12e43e088f90f76 0x155c23782450e5e)) (q (w 0x15c2122c6bf0e2e 0x9122abc0490082 0x18c00442458a62 0x2402031c177123e) (w 0x2d6c35b46bf86b6 0x195c4e984ea8d93 0x1c41ad833f0a6e 0x112c4ee82370e5e))))))))) (q (q (q (q (q (q (q (q (w 0x91415b80630caf 0x62431340638e2e 0x5cc03686e78c92 0x61c00480a3023e) (w 0x1c44a7418782ee 0x18c0c386568e37 0x18e38b82b7048a 0x2b020c3c37506dd)) (q (w 0x18c35a424586b6 0xdd6182880886df 0x27c232bc1bd156d 0x1eee115822d03aa) (w 0x17723dfc1ef0539 0x16fa2eec007027a 0x24441668805065e 0x23361c187d290bf))) (q (q (w 0xf4c403832d1171 0x22e61bc875a865b 0x201a2eec3110bb9 0x12ec403491f860e) (w 0xf4448f8751100a 0xe94332494d8e9a 0x1d4419282d6874b 0x1bf413542d790be)) (q (w 0x19e07180668ccb 0x1ec40fe81a9130d 0x253e0ca846090bf 0x238a4b3c1ef12c5) (w 0x1fb434248e38a4a 0x27a658386ae93c3 0x17644fdc11b07e1 0x18c43344a1b8df2)))) (q (q (q (w 0x198a0c0c1810c72 0x5e6324863502f2 0x10fe15f82c1087d 0x20122f5c32b0bd5) (w 0x1192318c32b065e 0x1aaa31cc365033e 0x3440804a6f8b2e 0x12e445e4ab78162)) (q (w 0x1cc615f87309583 0x1d5256dcb590d55 0x1b6c48e4b3187a2 0x1a60e08068923b) (w 0x1b6e36d8aab1239 0x119248ec1ef0011 0x17821b2c365032e 0x16ea539ca730f6e))) (q (q (w 0x22622ddc28b0f6e 0xd5c2768865064e 0x2aae2ec83f28f6f 0x31e06383a50cbd) (w 0xf4c1ab83750cfd 0x12f457a84ec86eb 0x12f63b183ae874b 0x117200dc01b038d)) (q (w 0x1d0c49547639022 0x89c56b822895eb 0x58437c8aa095af 0x7c454684b29543) (w 0x2d1618880089687 0x39a5a3c10d02c5 0x17025a8c003000e 0x26421c7c38f012e))))) (q (q (q (q (w 0x25c0b045c1898a 0x5ba04bc0c301ea 0x33c00440c39262 0x4041f280929263) (w 0x21e043815c9323 0x24ea0aec07312ad 0x19458c493b826a 0xbcc176882092af)) (q (w 0x2c660de870a85e7 0x29b25acc9190d51 0x5fc31a4a6d8dba 0x182e305834096bb) (w 0x2a3c28586051025 0x2d96011860a9027 0xcfa5b3c08906d5 0x12f40b3445988b2))) (q (q (w 0x90c086876696d3 0x2db61b983f496d7 0x19da5b7c25b0acd 0x8844744b71846a) (w 0xc3c52284b3010a 0x75457b81ae96e7 0x138c3da85150aa2 0x298a5bac20709ca)) (q (w 0x7e40fe800300ee 0x223c0018a6283f3 0x274444341fd83f6 0xb1443f886a911f) (w 0x28aa43fc9d70f6a 0x226a4e8c55109be 0x175c27784c30932 0x22022ebcae909da)))) (q (q (q (w 0x8fa445c10f1116 0xa0c2a8489b8356 0x22ec042833e94c7 0xbbc443408589da) (w 0x1a642cc8aa096ef 0x141c3e6897696f3 0x18d4064868492ef 0x814101828c96f7)) (q (w 0x81621a89128407 0x11825bec70b0ced 0x2bc25bfc4390322 0x26940d74af18e76) (w 0x2e0624c84ee934b 0x13142b68515098d 0x145c5b78550898f 0x15425c1c4df035e))) (q (q (w 0x2b5c5aa4a3d947a 0x2e1e3b68566970b 0x1a8635089210d31 0x1a8454d882f0c99) (w 0x1dfc33180c702f2 0x274c01080171122 0x19c4110833f058e 0x7840d78a370d4e)) (q (w 0xc5c16287c1073e 0x102445a829f0b82 0x15941808897064a 0x153427088650ac6) (w 0x149424c849b0a8e 0x14a42eb87c90a56 0x1536393872e8a8f 0x2afa2a3c5270a8e)))))) (q (q (q (q (q (w 0x275c42545d780ea 0x1a8425c872e8d43 0x149c29485470fce 0x1b4426a86d28a8f) (w 0x13142b08b828d43 0x2b5c54c867c905f 0x8343e084e90a56 0x11bc41781af0412)) (q (w 0x19f629385470a4a 0x6bc1a984c51455 0x22d428a8566905f 0x20ba44bc3530f6a) (w 0x1cba33ec5470cfa 0x14542a881d51426 0x151c33e849b0f6a 0x7e45c2467d8a4e))) (q (q (w 0x20ac362482f89ca 0x2a8434c4a138d36 0x17b454d8b78946f 0x31c5098453118e) (w 0x8ac4c5801f157a 0x12ac54186710602 0x139426f884b105e 0x68c237852b0a52)) (q (w 0xacc15585250aa2 0xd341a9834304b6 0x145c1ad835713ba 0x28da26fc1ad0cc6) (w 0x231c08587a10c9a 0xd0c22985ed0b32 0x212e29480c68c9b 0x9fc425864d0d55)))) (q (q (q (w 0x225c5c389d10506 0x19f428b866309be 0xd6c1ab89dd06a6 0x1cba13fc5470a4e) (w 0x9fc57284090f8e 0x154213fc5470a4e 0x1fba26fc49b1462 0x2a0c115898b1122)) (q (w 0x1394237882f0ce2 0x14a42b083530eda 0xacc15585250aa2 0x137c29581af04b6) (w 0x2d5226fc5610abe 0x149423787c10c22 0x137e26f8209041a 0x21640b880f9138d))) (q (q (w 0x28aa07cc0030aae 0x2d541a9861109c6 0x137c292846f0f82 0x157e25c8a2a8a2f) (w 0x3e40e789870c15 0x1db45ba89d10456 0x14ac03f852915ca 0x7f207cc3530abe)) (q (w 0x3e457288ef0a52 0xd4c26f85170abe 0x73e572856681f3 0x158c26284e31349) (w 0x2b9451e825b0a92 0x2b943e341fd80fe 0x73c0fe86771532 0xc30540f981f2))))) (q (q (q (q (w 0x151c07c827e839f 0xacc13240f98a4e 0xc0c2e581e283fb 0x7fc01d831b0607) (w 0xa3c14589fb07ea 0x17fc2fe857f0b86 0x13b20ffc11b09f6 0xc3c203428b86b6)) (q (w 0x292c49f88d28637 0x11944e6846089bf 0x151e20784508a2f 0x24a2a4c07d0ced) (w 0xa2a2e5c05506c2 0x874136464d846e 0x2fe1cf80be843b 0x29f233ec85d0a8d))) (q (q (w 0x89a108c2150422 0x1d4a00dc2290036 0xc144cb4227832a 0x20be1a7833d067e) (w 0x18e2425c0ad049d 0xd7c3aa863987c2 0x104620883f290bb 0x123a44bc1c10db9)) (q (w 0x262e11584ef066a 0x265e155883d0ac9 0x2bba4d2c1f10f81 0xd024e6c755092a) (w 0x66c26f49d1891a 0x228e46c88a289bf 0x123a1d1c4430745 0x1f455341c38386)))) (q (q (q (w 0x1dbc20e85588887 0x14f427c476f8d16 0x16bc06689db04d6 0x176c2fd87610bbe) (w 0xafc5bb45fb86e6 0x221c24185be9427 0xecc4884a319426 0xc9444c43b38a66)) (q (w 0x14a416b489990ca 0xc96192833885af 0x226429384831462 0xb5e1b18a1305ae) (w 0xa3425a81e10961 0x19da518c2a71272 0x201c3a64a378dba 0x93429687da947b))) (q (q (w 0x11c42474a7d83de 0x1dc448c4a838a5a 0x2922550c3c508aa 0x149c24784e503a6) (w 0x1fc4b08962954f 0x2584025885e92c3 0x217e03f833f067a 0x118a208c1110821)) (q (w 0x142c3a547998f32 0x1c7e160871e8e97 0x1dca3bec4b90ef9 0x1fea1a2c345068e) (w 0xcfc231846505da 0x2c4c1f94347867a 0x1fee20484230d96 0x196a55ec5930f0e))))))) (q (q (q (q (q (q (w 0x202c5654abf8a6a 0xd64231835900e2 0xd7c31c87f695cb 0x1bc44f147f79596) (w 0x21ac48388790902 0xf541ac88750c72 0xd7c565883b065e 0x1a02197cae50cee)) (q (w 0x1d4c1ac832f05ae 0xb5e572835f0fee 0x230a197cb2b0d55 0x100a0fac93b03ea) (w 0x140427f82970a46 0x158441a44818a4a 0x25b414444ff842a 0x1e52144c5b50c2a))) (q (q (w 0xffa291c1a9098a 0x8d44c647958e8a 0x21ae3af826a8fef 0xf1c0648879875a) (w 0x241e48480f89187 0x58243fc4bb10fd 0x134c33b493b897a 0x2b3e1898ace92db)) (q (w 0x171e1a985c70f69 0x28ca572c30f15e5 0x7643934a338332 0x8b433b4af395d2) (w 0x8a40e6870a9627 0x1f2425641cd83e2 0x2c460548b108453 0x21a595c12702a5)))) (q (q (q (w 0x7c433b40878112 0x33425e88fe96eb 0x2d2c197866896ef 0x187e1e2861e96f3) (w 0x27725c1cb590d4d 0x12b2045c1770116 0x3241d64b8583e2 0x5ca5c4c3c5170f)) (q (w 0x2e2e03f87370146 0x271459481f30f1d 0x8fa5c6c07f01ca 0x1e3c2ab4b8f89c6) (w 0xc8c19f4557808e 0x1e5442043238682 0x118c47b87548f2b 0x1d3e1ab874f167e))) (q (q (w 0x1ee2420c071067d 0x5dc00189dd138a 0x28160d68a049723 0x2dda507cafb141d) (w 0xf0c2284afb86da 0x2e5603d81749727 0x9ca24dc49b09dd 0x6ee06c81bb0502)) (q (w 0x2cfc1cd832d0e11 0x2a140ba428188c2 0xcb65ad8a6e82eb 0x1924331817b0c4d) (w 0xe6e16186f082f7 0x244a197c0f1065d 0x79c0ae442b8856 0x1bc617a8a1282bb))))) (q (q (q (q (w 0x2e120cfc19f05ad 0x14ac47142118422 0x1c261ab894c85af 0x230a318c2bf0c61) (w 0x14a41d948c384f2 0x155e02085568767 0x7d2042c35b0109 0x1bc19e41f5800e)) (q (w 0x14ec03148e386b2 0x14ee001855680c7 0x132a08ec1f10239 0x12042834557842a) (w 0x244e0698a168903 0xcf23dfc13d0f7d 0x286a48ac6f3122a 0x1d1c323494d86e6))) (q (q (w 0xfac204841d080a 0x10402288ec8e8f 0x285e12c81ae9427 0x1822109c21302ad) (w 0xac436d46098796 0x143c10a88688db7 0x21a60688a688a1f 0x2ba534c6ff156d)) (q (w 0x7043d840af81a2 0x29b6536822c950b 0x272620289c9080d 0x241c55bc2ef1009) (w 0x23a411085e9067e 0x1c9c57484b915e6 0xc641654b978f82 0x1d6c30787e08597)))) (q (q (q (w 0x2218cc821061e 0x1f8652f880114ce 0x1972533c31116a5 0x3ec1d14b5386ae) (w 0x271c28980bb031a 0x1f643c786b3035e 0x574025836d06e6 0x1fc180831707da)) (q (w 0x2ee1f586a70cee 0xf0c07dc5270d69 0xd0416383ad02bb 0x178c2e6873f0176) (w 0x19dc03f840f08a6 0x3042a9844b02ee 0x18b413640bb8d4e 0x6944f084291482))) (q (q (w 0x244c4ad80088747 0x18b429383a28c5b 0xc441b689c50d0a 0x16bc2e688190756) (w 0x20e42f685e3058e 0x2ec354815d08aa 0xd6c1a685330d4e 0x1cbc26786b10f6a)) (q (w 0x1fc1a1877f0182 0x112c0bb84a30cee 0x49421484028177 0x2e243b889de82bb) (w 0x244d486a7078a 0x2ec4ba8a71058e 0x5dc3bf899f0d6e 0x1cba1d1c07f0436)))))) (q (q (q (q (q (w 0x1d74214c7b10382 0x19223c7c07f0272 0x1abc3c783a302ba 0x57616086ab0c6a) (w 0x11543978343139d 0xf142e485cd0bc6 0xdfc1bc80090d4e 0x18d40bb815d06da)) (q (w 0x29c43f8415d8d56 0x6921bcc07f067a 0x2242cd83f71296 0x289c3d886b71032) (w 0x1dfc3f780bb0042 0xde435586af0436 0xe8e03f89c30012 0x4e41fe8acd0f61))) (q (q (w 0x1fc4e180090746 0x69405d86c88747 0x2243d9860f0d56 0x29c451386af0f62) (w 0x1cdc316831b0fde 0x2ee03f821b0efe 0x2ec09c807f0851 0x78438384528853)) (q (w 0x1adc11686ab054e 0xd0c01184090c1e 0x1ef438286f30f9e 0x5dc214830f148a) (w 0x4e434a810b00fe 0x10a605d81250c92 0x7c01087bd0f61 0x4e421487b90d93)))) (q (q (q (w 0x69205dc07f0176 0x1cba214c0890c1e 0x18b40d2815d105e 0x53c18d8b5f0d0a) (w 0x243e9807f02ea 0x1c1e05d875d0e6e 0x204430188bb1135 0x25d43838423032e)) (q (w 0x7940a784ff0852 0x1ec411581750fa6 0x1fc3168737045a 0x1dfc00480a50636) (w 0x261a214c0bb0eba 0x183c30189750356 0x1f4c383814f0846 0x2d7c39b807f02ea))) (q (q (w 0x1d743bf8009014a 0x217a214c4290176 0x1d7418d84030c1e 0xb3c3f286b089ff) (w 0x2094162872f099e 0x1a1421484ff02ba 0x18b418d8b5f0d5e 0x2ec3ae80090e6e)) (q (w 0xd5c58340bb80fe 0x843de86af0746 0x241bc877f0c5a 0x57605d807f1386) (w 0x1ed4255837d08dd 0x8ac3d8871709c6 0xde41a082db0046 0x1d7409b80bb07fa))))) (q (q (q (q (w 0x26e205dc07f0272 0x2ec0ae83798622 0x4dc36440bb80fe 0x5c40b981390eba) (w 0xa3a05dc07f0176 0xdcc12183f50e86 0x11dc23f852082bb 0x189c355818b1072)) (q (w 0x1344358835b06ae 0x1ab429286b5078e 0x1a540ae86b30a5a 0x8b438586a703c2) (w 0x34c00f80e30c6a 0x221418083430012 0x2ec3548819067e 0x3040b8810b1716))) (q (q (w 0x1fc0b98b8d0d0a 0x258c24584b28317 0x240248047102e 0x2e2c5c6818b0042) (w 0x62e03f817302e2 0x102420787c70d6d 0x5dc5c887e08747 0x189c0c4864913ba)) (q (w 0x13c43e541898d56 0x1c2c09885a48853 0x13fe03f8b608917 0x6ac0ea8a5d04e5) (w 0x13fc0f4821f047e 0x1fc0b9877f0112 0x184410584e889ff 0x2a9a105c07f0f8a)))) (q (q (q (w 0x12b2290c4a9043e 0x138c290822d0912 0x25d44aa88190416 0xcc453d420b80fe) (w 0x148637386aa8663 0x15a224dc2350935 0x169645a82c50986 0x8be1178233035d)) (q (w 0x29ba316c12f0e51 0x2c459546c9833e 0x2f41ac8a528dcf 0x1d761ba87628e0f) (w 0x1e423b1c24314e5 0x43c555478f86e6 0x194435e863b1126 0x224a35ec66b0d8e))) (q (q (w 0x1b2c31f87fb0bb2 0x134433786550d82 0xc0416683650d7a 0x291c31c833f1016) (w 0x108c21c840900e2 0xd963aa83510dea 0xd5c3aa82ef0a99 0x13f43e0454d8e2e)) (q (w 0x23a41068a8711de 0x2bcc5748975047a 0x186433545d986ae 0x1c9230cc6c70ca2) (w 0x198c20486951056 0x265c05981050182 0x6bc0d0800915ee 0x19dc03e82210462)))))))) (q (q (q (q (q (q (q (w 0x2142ec861909b2 0x241c3a782fd02ee 0xc4c02c87551212 0x2ba457984b90602) (w 0x221c40d833f0e4e 0x1024225855306ae 0x153421184350872 0x19bc55e8994810b)) (q (w 0x186426886550d96 0x25d421184390812 0x16419c83010dea 0x15343aa8351067e) (w 0x1d4c31040b3810a 0xd444ba80b302ee 0x21437a875506ca 0x402042c4390a9a))) (q (q (w 0xa52059c10704ba 0x191a12ec2991622 0x2a6c34c810f153e 0x153644a816086cb) (w 0x2b4a2ecc4c50fd1 0x73433b4619846a 0x15a42628abe8c43 0x212323c2af11c2)) (q (w 0x201a323c6470a6a 0x97c5b7439b8736 0x24643c4892a84bf 0xf7c436465186e6) (w 0xb0c43f43d987b2 0xb143da8b8087bf 0x19ae21d8ae68cab 0x8b44b18023039d)))) (q (q (q (w 0xbcc16241cf80fe 0x2c1434a466f91e6 0x1be413686bd80b2 0x1b062cc85af0e42) (w 0x183422a84dd0a89 0x1a144f086c10bda 0x134c33b86350d6a 0xd0c2e286b68f13)) (q (w 0x11542a385450f12 0xf2c36085ed0c1a 0x112c19789e10d6a 0x171631a8685018a) (w 0x9ac00580350001 0x1c840b0809704da 0x18342cc85890b5e 0x1adc28589df0a86))) (q (q (w 0xf2c22a83430e4e 0x6062844b065e 0x1c84136826b0d79 0xd606285990b5e) (w 0x2914313896f0575 0x43588719061e 0x15141a184090922 0x17b4306845508a2)) (q (w 0xf2c2e286a9006a 0xcbc4f086850d6a 0x1ac2000c6350896 0x124435b872709ba) (w 0x18343d285450a16 0xe3a01ac3430796 0x9b4005805f05d2 0x1c840b080f701ea))))) (q (q (q (q (w 0xd42cc85890b5e 0xf2c22a8451063e 0xd6062844b065e 0x16642d7821d0e41) (w 0x433b80350bda 0x1a1435a8635018a 0x20b4259400193c2 0x17e1108676806b)) (q (w 0x216204bc87d0519 0x33c49a40f7908a 0x21445588aa313ce 0x2ba4579823c843b) (w 0xe14099831a8577 0x13642a4431f9002 0xf2e296838f8d5a 0x137602081290011))) (q (q (w 0xc6a2c4c6b91265 0x2bfa26ec3cb09ba 0xe1400485c580ee 0x204226ec3cb09ba) (w 0xe1418d460d8c72 0x17161e585c50012 0x21bc41d89b71021 0x5dc53781790632)) (q (w 0x28c435b46398e0a 0x2e4c1de86b501f2 0x230449c46bd88a2 0x1aac39283191022) (w 0x18542f187170d7a 0x2d1c2c985910b6a 0xc3c38284090c72 0x4ec04e80a30d2a)))) (q (q (q (w 0x42c0208009070a 0x16426e86490b8a 0xc7c33183eb0796 0x14b4356431988e6) (w 0x14bc35343198632 0x137c5ae43198632 0x17ec4fd431f8c4e 0x296435443cb86e6)) (q (w 0x1be402c810b09bb 0x171606688ff02c2 0x1a5231cc50b09f1 0x14d438b45c58b8a) (w 0x1ac19f835b0d7b 0x25c433b46c18012 0x8c356871709b2 0x2403586c105b6))) (q (q (w 0x4fc46c87048d83 0x4fe1608a5906fa 0x2458586570ced 0x1c660708b948df3) (w 0x1c86085811b0cc6 0x1e2642185690d6d 0x1ac41a18535172d 0x151c1a484550d6e)) (q (w 0xf143c4873f0bc6 0x6440a686350d56 0x5dc0a1818d0296 0x189c0708b3b0efe) (w 0x1b7425384a90602 0xc3c3548721037a 0x2c8a1a4c0090d2a 0x3640dd827304fa)))))) (q (q (q (q (q (w 0x209c14786350482 0x6ee0f085990afe 0xdcc13ec5310d65 0x198c0dd85df07ea) (w 0xc3c35487210692 0x8ac34a86270602 0x240de86dd00fa 0x103c53c43498df2)) (q (w 0x149435947898812 0x2e4c1b986b50a4b 0x1aac0c4878913f6 0x626591823f10c6) (w 0x17b40c482350d79 0x8ac34a86270376 0x6f436e81e900fa 0x6261a486f90012))) (q (q (w 0xf143c4878b0d65 0x18d43558b230a62 0x13fc0c68191046a 0x1ff43bf82c70286) (w 0x1b740708b3b1032 0x2403e81bd0456 0x177c0c441e98d52 0x1aa40f486630376)) (q (w 0x8ac36e86950c4e 0x1be4004807d037a 0x1f3419841898692 0x29143de82db0e2e) (w 0x1f40de822b0312 0x13720c4c6f90012 0x1f40c4810b0e42 0x62637c86950012)))) (q (q (q (w 0x6240ddc535056d 0x6ec03e8b188313 0x1a9c36081890012 0x62429a872e8313) (w 0x18f426a863a8313 0x7a61c881008377 0x622198c35b0cb5 0x6221a4c0050006)) (q (w 0x86c37a44dd800a 0x177e00c87aa89ff 0x2442128c53104a1 0xe5c0f445318f6a) (w 0x946128827283d3 0x24b231ec0030cad 0x197425846578626 0x28c18d465d8626))) (q (q (w 0x1dc4b340a3814e 0x22b432446c18006 0x5ec36481788dbb 0x1be603f86768d93) (w 0x1c8649989ab12a1 0x200a3c4c77f0ced 0x1645bb478b8356 0x77c25047a5858e)) (q (w 0x18c0e341df85fa 0x177a00ac01503a2 0x1bc29042fd86b6 0x12b23d5c17702e6) (w 0x84426647cb967a 0xd2c230421183e2 0x2d240fb434b88c6 0xc1c25d83a509da))))) (q (q (q (q (w 0x297a0fbc34d1592 0x16c08943a58322 0x1c1a02dc16502c2 0xf0c4ef44cd833a) (w 0x292c40888d28e0f 0x1e663cc87328f9b 0x2ba415d820d0ad1 0x170454347d98972)) (q (w 0x295c06142bb8576 0xd042548aa68187 0xb6c0e088970f3a 0x16823f0c07d1382) (w 0x279c06187e58242 0x1fc64b881a48187 0x125c0dc82351315 0x7c00c870a892f))) (q (q (w 0x200613c826c8ff7 0x2d1a401c4891459 0x17d21ffc3ff0e8a 0x12940f184b70b1e) (w 0x156c1008033009a 0x13418141e38292 0xa341f982010066 0x160c2da87870292)) (q (w 0x1361e38b868067 0xd1a0a4c1f11079 0x2b042af420186ae 0x7943238a048607) (w 0xd04025860a868f 0x6f40df8062894b 0x8ac243833e896f 0xc0e1818ae88b07)))) (q (q (q (w 0xc3c16c807d0681 0x206441484b28b1f 0x160e2c184ee8beb 0x1152323c2cf1341) (w 0x1d842f183ad0c3a 0x2bc230ec5950b22 0x1cec49f47459212 0x13862708ad68e77)) (q (w 0x202e4578af3035d 0x192240cc2bf1105 0x136c35e48258222 0x6ee29981ba904f) (w 0x18fa414c6310e11 0x1d4431d882909a2 0xf4c3ad81bb060e 0x1aca0ddc3cd100e))) (q (q (w 0x10e423043d38a5e 0x232440e83e88a5f 0x14b435943e98972 0x102c20687728a5b) (w 0x48c15880428ea3 0xb14166884e8087 0x27f44e44773869e 0x108c447481d8272)) (q (w 0x2a428089a29053 0x2bc459888d48153 0x2bc43aa83da8a03 0x31431a43db9496) (w 0x20be21184029057 0x14c241cc3570679 0x14c624f82c105de 0x216627688bd1455))))))) (q (q (q (q (q (q (w 0x26ec18782210de5 0x13f627e86b28443 0x1aca42fc3271035 0x10d441448639216) (w 0x12840ee81089053 0x24cc33b41dd83be 0x21b61188a8083bf 0x1aca437cacf10ad)) (q (w 0xa9c33a47818f02 0x92612486b2854f 0x1aca289c5130d65 0x11ac35945078a0e) (w 0x147e278851e88d7 0x11c235cc6b90d65 0x140c359447189e2 0x93e278824e8a07))) (q (q (w 0x1aca288c5110d65 0x13c41c4437d86fa 0xe36278838c8713 0x14e21c2c3850d65) (w 0x1fcc359453989e2 0x1f8e27887e28fe7 0x1f42237c4f108dd 0x10c435947d189e2)) (q (w 0x21f627888b08863 0x233a213c4270d65 0x240c359487f89e2 0x223e27888d09107) (w 0x1472126c4f10499 0x13c41c5451d89e2 0x224e51186b28717 0x2a1a076c0ed0d65)))) (q (q (q (w 0x2874359489589e2 0x22b627889ee9137 0x2b6222bc4f108ad 0x13c421048b189e2) (w 0x230649b86b28843 0x23e2464cb150d65 0x13c421548cf89e2 0x177627885dc8857)) (q (w 0x8121c0c3810d65 0x25dc359420589e2 0x7d627881f491a3 0x231228dc4f10a35) (w 0x13c414048c589e2 0x120624086b28503 0x2722469c4f11409 0x143c35948e989e2))) (q (q (w 0x1b6e36d86b28a1f 0x1aca335c66b0d65 0x13c415d43198632 0x16262c486b28577) (w 0x212a477c4f1165d 0x4fc359484b89e2 0xd1e2788346827f 0x20722fac4f10be9)) (q (w 0x18341af44f189e2 0x1bc08f852086bf 0x18360bb817302de 0x1ace00182d912fd) (w 0x286409c80790e16 0x1f540448b8e903b 0x1acc3e28b8512ea 0x20b440e8023036e))))) (q (q (q (q (w 0x38c0b98a190272 0x4d44bc802380f2 0x8e0118008836f 0x6dc01180df0efd) (w 0x1dec0398a7c8047 0x8e0db80230e3a 0x37e00489f31509 0x25920dbcaf50bc1)) (q (w 0x29522f0c00300e6 0x1ace2b485670986 0x1c7636283c30d99 0x63a3b4c76902cd) (w 0x10d41f3406780ce 0x1dee0ca89e0831f 0x2e023bfc9290ad5 0x88c265481d846e))) (q (q (w 0xd6c31b828b090e 0x11b2111c0710456 0x1ed445d87e91042 0x121e3b684c5084e) (w 0x8c459187c11611 0x131445e81a9035a 0x148a243c4870eda 0x83429144cb8a5a)) (q (w 0x15a43da85c08c6f 0x109e2628427090e 0xd9e1b3823909d5 0x139c243c3e501f1) (w 0x139e262876d0932 0x153e274854f01f1 0x139c2b48831041a 0x18dc44a44e7898a)))) (q (q (q (w 0x19da31bc42709ce 0x1abc26b882d9292 0x131431b84e90412 0x109c2738895041a) (w 0x139c44a85c10b8e 0x8e41454427884e 0x40c0848013005e 0x6a413381ad050a)) (q (w 0x16b42e98b588027 0x1a543208b7b04d6 0x99c35381770026 0x54c4d786c28027) (w 0x83410785210ad6 0x131445e88bb0472 0x1cc2273c2c102ee 0x147c27344e9856a))) (q (q (w 0x13140d680130582 0x4e0bb8af1084e 0x131444a84e910f9 0x15da273c4270582) (w 0xb142b6852106c2 0xd8626281ad0a3e 0x834145c28b0a41 0xe7c1d0856b0ada)) (q (w 0x131400984e706c2 0x2252009c17715e2 0x83444a4361856a 0x63c16282f909d6) (w 0x63e26283e50732 0xd5c1cccac70a41 0xd840c7856b0b82 0x13140d680130fa2)))))) (q (q (q (q (q (w 0x6b415788ac8027 0x2424578828a831f 0x83410485c114a2 0x5dc0098895056a) (w 0x2c7a009c4c5031e 0x144416287b50fd2 0x19dc00984c50aca 0x13142b4843d0462)) (q (w 0x2b1c29084c510b2 0x23dc21a82c48413 0x1444104835d08ca 0x109c26285690aca) (w 0x13b2104c01302ee 0x83426543a186ba 0xa2a009c0130412 0x82610682b5098a))) (q (q (w 0xf9600981770a01 0xf4c11c83610a41 0x8e429985228473 0x2d52009c01307ca) (w 0x13f41188b23095a 0x22542b288590a5a 0x8e626281a9035a 0x5dc26283db0515)) (q (w 0x4c3f6820d056a 0x1e1449140138472 0x82411cc17715ba 0x12641b342098026) (w 0x19da145c4c5098e 0x48426b800913ce 0x22d20acc98902b2 0x13141cc836793ae)))) (q (q (q (w 0x83c24943db8026 0x2394357872f02b2 0x13145a6863507b6 0x8241cc828b13ba) (w 0x8e435581770026 0x1ed43bf40138026 0x3e4262856b0a2a 0x5662628367056a)) (q (w 0xd82104ca0916a9 0x564104420f82b2 0x826118867682b3 0x19ac0ac88e70b49) (w 0x56626282b5041e 0x2c8c33b8781163d 0x6b40ac83030462 0x131415a820f0352))) (q (q (w 0x79e0f38ab282b3 0x6e0d481e50035 0x153c27688f501f1 0x136433b8231134e) (w 0x1aa2107c6ad098a 0x44456f4239904a 0x1aac354864908a6 0xd0c34a8409139a)) (q (w 0x225414f820d0b82 0x109c0ac8527031e 0x4e2628013041e 0x1a9c11c841b0d51) (w 0x4c41885090a66 0x22540c7829f0d2a 0x109c262820f0a4e 0x446265801382b2))))) (q (q (q (q (w 0x121c26285c11135 0x44600981110a1e 0x226c195852d1009 0xe7422080130e62) (w 0x8342b484270aca 0x4460ac84c50222 0x17643aa4159810a 0x10c41ae811102b2)) (q (w 0x5660098111098a 0x5642b4820d0741 0x4c08884c50862 0x40c0ed82188027) (w 0x149c3564103873e 0x19e50a80668223 0x56631a8a650d55 0x1e420c7c82f0659))) (q (q (w 0x4d412641db8a16 0x1e40e0822c841f 0x93630f86288433 0x5d2145c07f0e15) (w 0x227c098898f044a 0x6ba112c20f0012 0x70411242b59286 0xa2c112c5350372)) (q (w 0x13940ec8a488517 0x7664e782db091e 0x133c4f884970d61 0x4c40ba82ab0d5e) (w 0x8b411581d9123a 0x894145847100fe 0x76a0bac6770a4e 0x1aa431a86b706e6)))) (q (q (q (w 0x1a1403f89f70176 0x27040e081d883b7 0x149c23881db0012 0x8420ecc535041e) (w 0x8644b084890416 0x14d403f81f10e16 0x76c0ec80fa83b7 0x19dc07dc1750d4e)) (q (w 0x7663fc86b682eb 0x27720edcb850ced 0x17741c640998132 0x18142a2420b84fa) (w 0xd3c19d420f8756 0x5540bd422580ca 0xc4c004422d82ee 0xcae33b8a990517))) (q (q (w 0xee4053834901cd 0x39c06c800881cf 0xe3413e40d9814e 0xcb6212834a81cf) (w 0x1b2419680990681 0xcb60bb80030622 0x2774027844502a9 0x1b240bb80030132)) (q (w 0x10401e822c8677 0xfc0248154807b 0xd6401e8340845b 0x1b24116833b08be) (w 0x281c1c3839702ee 0x39a01ec32d12be 0x1a02196c0a70772 0xc444ae837d0d86)))))))))) (q (q (q (q (q (q (w 0x215219dc0d9065a 0x1d3402c867b0786 0x2c0434083410dd2 0xe241c883930a56) (w 0xf41b680c10676 0xc444ae866316a2 0x29c06c832d0d4e 0x23a4464403d8772)) (q (w 0x21bc509804106a6 0x257401e87bd1042 0x36419683110416 0x1c0201ec0a70772) (w 0xdb44dc83af00b2 0xfe43538311058e 0xbc44ab89dc81b3 0x1b24533842505d6))) (q (q (w 0x24ea06cc0d902ee 0x1014085812d0d92 0xc44163836d01b2 0x2c0431540d98d4e) (w 0x30406c42eb8cee 0x39c01e83b70cc6 0x2401e83b7014e 0xf6053803d0042)) (q (w 0x1ef432d83570bbd 0x3bc06cc0190042 0x1a02178c03d014e 0xd5c250832d83a6) (w 0xbc43ce8a8306a2 0x6401087bd003e 0xbc601e80a701de 0x3bc178852701b1)))) (q (q (q (w 0x1ec206cc03d014e 0xbc62a88a630f76 0x19dc17884e50b15 0x7c001836b1532) (w 0xf742ef80d90f7a 0x8400c832301d2 0xb043f1803d01de 0x1ef419880a70712)) (q (w 0x3bc01080190bbe 0x196a178c03d014e 0xbc4198c37d0f6a 0x6401085df0f7a) (w 0xbc601e80a701de 0x843de83310bbd 0xf405380ef0032 0x7660ec86948663))) (q (q (w 0xbc401e85390661 0xcc641b83aa85e3 0x1ba4369833b8786 0xd6c1968a4886a3) (w 0xdac4aa8b00865b 0xd0c3538351065a 0x266a196c2f50a4e 0x5dc0ee835b1326)) (q (w 0xe241c88397065a 0x2a0c293852d05ea 0xc8c1fe83f705e2 0xdb406085df0682) (w 0x1ef400f800301d2 0x29c07780190042 0x1c5a06cc0d9007a 0x3641c680e98a5a))))) (q (q (q (q (w 0xcec35a41dd814e 0x177c1a185250d56 0x1a9c1b680c113ba 0x281c0ee895f0e9a) (w 0x29c07780d9071a 0xc5c1a041dd807a 0x77417e80e885e3 0x3641c6803d01de)) (q (w 0x4331403d814e 0xf61dc803c8003 0xc2401f8b630589 0xfe1a78065044a) (w 0x180a032c8b9067d 0x166c3c58563049e 0x296400f858b0f62 0x6440b480eb138e))) (q (q (w 0xd5c1ac8461129e 0x1d6c1c98391072a 0xee41c6803d00fe 0x3661ab80e9014e) (w 0x3641ab852d0de9 0xe441c9846081d3 0xee41c640ef8eb6 0x5ac0b4868114b2)) (q (w 0xf41ab80a701de 0x257a06cc0e901b2 0x1cb423284631022 0x3a605380eb032a) (w 0xedc232816b067d 0x3be06c803d0762 0xf407785df01d1 0xe2413e40d981b2)))) (q (q (q (w 0x29c22e839301d3 0x3be01e80d901ca 0x29c077839101d1 0x3a601e80d901ca) (w 0x3be01e80e50d4d 0x77613e8a590719 0x8ac0f381bf03f1 0x14d40ee865a837f)) (q (w 0xe4c230816b02d2 0x3a43ad83570722 0xf405380d901ca 0x1fc0df861081b3) (w 0x5a61bc838681d3 0xb041618b670b3d 0x14ec0b880e902d2 0x1fc0048b8d0416))) (q (q (w 0x39407080d9014e 0x774074c681007a 0x5a601e80a701ca 0x11c1c688c101d1) (w 0x5a409b87eb0092 0x3a6053803d01ca 0x38601e80e1117d 0xf4070807501d1)) (q (w 0x11543b883a881d3 0x5ae2eb80e682d3 0xd6c56d824d0661 0x3040b5836d0686) (w 0x39406a80d9014e 0xf407080e901de 0x39e18880e681d3 0xd041a182c702d1)))))) (q (q (q (q (w 0x18d41e280e7067a 0x1d4074808115b6 0x29c1b680c101c2 0xf407280d501b2) (w 0x35606c86ab01de 0x20da070c0d90d55 0xf142e485df0686 0x1a141dc86a701d6)) (q (w 0x354053836d0c6a 0xc141c340e181c2 0x29c14540e58586 0x39e01e80e101a6) (w 0x34c29687db0655 0x12c03a838d01aa 0x29c06b80e5062e 0x2d1401e80e101ce))) (q (q (w 0xf405380e101a6 0x1d62070c9b90097 0xf405380e10032 0x5b4025834081c3) (w 0x4dc4c080e1007a 0x38601e80a701c2 0xb0416e838d0a59 0xedc05380e1070e)) (q (w 0x12c42d80e18042 0x203445f40e5807a 0x384025803d01ca 0x5c41fe838c8097) (w 0x12c0bb80a70a5a 0x1ec010834101c6 0x1c5a070c03d117e 0x34c06c8adb06b6)))) (w 0x177c070803d0096 0xe1917e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,74962071605563656122556513),(7,2332739578539458082276755523690528),(8,130868802688602808906743815),(9,139104395567159),(10,1035919732711039073),(11,569517707961641409315949715604),(13,8486344547104082747565),(14,129207314808967),(17,118210050777247),(20,65289410570967669760229511),(25,567608602161276513951392656056229189337105),(26,129207046324394),(28,8892389103803269775531),(30,14161264791),(31,7822311287950268309643),(33,1139513520800653469),(37,14161207328),(38,12618117929805699014681),(45,117578587760862821385158673),(47,97318255845422),(48,1823983689688825871),(49,1035928528602734689),(50,8302021239699353944206),(51,968361891486474385),(52,1040428282691068039),(66,139103657795805),(67,66498631664601462463430801),(69,67706339863979995392180257),(75,37783211921946417352228890),(76,8264852994036950155297),(77,544757696257681158551681302668),(81,129207314342035),(84,134702389682331),(87,64987511238522682488291475),(89,7969808679346279465096),(90,64383048328715367900954771),(93,14698274975),(94,123708816728209),(95,995394484165582994),(97,788217906391654553),(99,963870386419859479),(106,14161469591),(108,15101223063),(111,70730683680983609163006090),(112,14161207434),(118,9002857887516289294450),(123,114359880827019),(124,139104932995288),(125,571992982581065577735075553326),(129,4482947376886669760739649415938182),(136,2039910),(137,1751932692720738310),(142,76170997623352613364146330),(159,581898015011903361951812608114),(164,1103511113872875695),(172,123155772538913),(174,284753715308100463677694885914),(186,69823362131476081516896302),(188,86871888822305),(189,86871888756769),(190,842258351462817825),(192,1008893188151312417),(193,76473450479738993033724076),(195,34759827421229969580310534),(196,117660026290314),(197,129204361625759),(199,9335038905074752634913),(207,15100747921),(211,32038452888361113923944458),(219,37782326473739374294351901),(221,1013429227599626264),(225,70126220951338424229871793),(226,467997858884264306003884032134),(230,1058448728514699406),(231,70730646931614499184394399),(233,128104850071694),(236,138550948626493),(237,1062978719843835950),(239,1058448728715903022),(241,4237528169261099874800303179665015762296455185),(244,7859263322892843270280),(245,846779545893945483),(246,8892389092256384262289),(250,71031291804385585078034547),(251,1085496716571394186),(254,76473560930495114746503316),(255,2332739577330310856679650824142879),(256,132506251952270),(257,1414190210337841178),(258,9335169526510873321587),(260,132503030833198),(263,36573843362474465589395478),(264,9298240006267967332527),(265,623988277582909994478114914452),(268,1040427732599824519),(270,8892118861434395500689),(272,8670987648569288564911),(273,623994626214359418353954947217),(275,139103321710745),(276,136905037275306),(278,8117481711128026448011),(279,98967926202513),(284,119857236893723),(290,132505849176203),(292,102816485367922),(293,71031291808897980798419078),(295,819754100241612915),(296,56221839838157080735432850),(298,102816753819818),(300,139102986346675),(302,65893393987035604224016527),(303,139102986379445),(308,11437499272096421175334),(309,11437499272096421175318),(317,4427475311459307946008),(318,1499250),(319,1139547611097399454),(320,76473598008652290116026483),(324,126035128903319903525101618),(339,9297870615429802868765),(346,842267699728154778),(347,1884334),(349,626472622171607629909111996531),(350,33853944816845430664527916),(357,3911088090530378743818),(360,132504641192071),(363,1121499673859096746),(373,1053937979980242959),(376,8634058123378311676042),(377,129207314882761),(381,455612715245090992391564951686),(383,65289669010057027776749704),(385,1139543212648005808),(389,1085496717511073962),(396,129207314276466),(397,129207314825370),(399,8892344039765488967711),(401,13758939278),(402,121509995192518),(407,123147517157401),(418,1747449987371507729),(419,9335065914029274144883),(420,14362796167),(421,123709823385753),(423,14228791441),(430,132506252378321),(431,123709756219537),(433,9298244509318241820880),(434,8043618172539943247899),(439,1117019163707097185),(442,9187564042676491477209),(446,120410819158130),(448,990912328974811250),(450,120410684416114),(452,963886882650996851),(453,121510196109427),(454,981902380672106611),(455,15436210311),(461,8892389116998886039767),(465,9003096604679584063579),(466,1013410532143898771),(467,1085468127255675049),(473,8892384605702140387536),(474,1135036313412231322),(485,299616249518986732075724759071),(489,1761394),(492,1121525514932789462),(494,136903761952921),(495,1121528814138736845),(499,1117015867454570701),(500,76473708761182572614697112),(503,240188176272891670371462545434),(511,37781108803955435071840270),(520,12765583798203610259485),(522,1837537373954220104),(523,1837521980522823709),(525,287236849089221411937397956634),(528,1013430327044579443),(532,15235211379),(533,9335169526510470668403),(536,1139540463198052466),(543,1135030266232520905),(545,96768768680071),(551,12987070831177367224400),(555,616564265563687257995042103411),(556,1013431425482104974),(557,8486515703133926670497),(565,129208120270962),(567,15436898419),(568,15705333875),(576,68312389427989571186147442),(581,581891969423525057927769604234),(587,1085494518957334697),(589,1121528812326477993),(594,1053962172861079694),(599,9150670557278186627245),(603,824254950284402785),(606,1292580927314640918),(607,139103993176234),(612,9335151511563212128465),(614,123709487816849),(622,117660026224775),(623,132506251927705),(624,72846525437937515333279914),(632,66196584740194986375766131),(633,940939013525403965817992208413),(636,111829918476942290041921591),(639,16108011567),(641,15235440754),(642,15235178663),(643,1099002567986659442),(646,37481017459623294560436276),(648,139104664330354),(649,134704470073458),(651,123709554950301),(653,1135043461982658675),(654,9150688572223633391731),(656,123155772473377),(658,2039922),(662,1892466),(663,1139534415279685789),(664,74962293200720958181818536),(668,1117019165787865203),(675,12987070831177367224352),(676,9597673518),(678,27808651527870649867649046),(683,1135037413930401981),(684,309521584070576447957808676896),(687,9335137998013873062076),(695,213856219643910),(696,1035945575596540038),(697,213308745809960),(698,222652312666118),(700,1842038771873669164),(701,3449143),(702,3514655),(703,3547451),(704,37782916774058281973399612),(705,8892267492317867663502),(706,3318025),(707,3514649),(708,71031291772857637833588850),(709,96768768655495),(710,3547421),(711,1058466323385147527),(712,3383583),(715,86871888371745),(716,3547423),(717,130307833077937),(718,87971601817739),(720,788217906391629963),(721,37782916796570231252451357),(722,9335137985368885264541),(723,3383607),(725,1292586425543950368),(727,3547447),(728,102815075917963),(729,3383611),(730,3416379),(731,86869069840414),(733,309521584070553912365539541018),(734,623996742093032377856596467912),(735,623996742093032377856596476104),(737,3514715),(738,86446866909877992618721311),(739,1139543212648259793),(741,72845344589573134576918664),(742,3383639),(744,284755528881373903497283764246),(751,13959880839),(752,8671005642625087955083),(756,132506923581645),(757,132505983885488),(761,13651113095330674655303),(762,71031845175188647159521395),(763,3383667),(764,3416435),(765,859166961513258265664530341919),(768,542278793642921171429886263318),(769,9298001285247925452954),(772,36574286124867378299011097),(773,1053962172860842122),(774,1008893737772933153),(775,123709890978001),(778,3416445),(779,8633918497494601515146),(780,9335137998015349252265),(782,86745666869564125003120662),(784,1058448728111824942),(785,9150593984536695742522),(790,1013430325232271517),(792,1117025214175879373),(796,916113412467674390415538610231),(798,1053944579668435079),(800,1117015867252736089),(803,132506654949577),(805,871575682010008341325995057232),(806,132506990272657),(808,284754017687192385712879280150),(810,1121528812595151024),(811,129758144094347),(813,16108044518),(814,129758144364683),(818,13909362977973501091862),(821,1139527816330846322),(823,129207314882764),(824,76473450479738993235148974),(828,76473708761179823500034248),(830,309520072655047512639608127520),(831,1035947225669828810),(832,16108044462),(835,11437373169657520111647),(839,131953609588783),(843,986376289995833478),(848,128658297323616),(857,9335137989766931775669),(860,842271545871089778),(862,1966263),(863,132506922918027),(864,1035930730847658123),(865,132505379881158),(868,10604478497),(874,131956832206944),(877,9334894770645156020338),(878,104577839343829602439716895),(879,309521584070576447957741568032),(880,9150621011629736509529),(882,1135030266030686301),(883,56826413324833400894414988),(888,128658498601161),(889,13557637262),(891,3449209),(892,10671480878),(893,129206375014545),(894,3088695),(895,119311441690777),(897,2892063),(898,129207382008018),(899,106390084357094681826557981),(900,9150670557277851451607),(901,1058448728514674830),(902,720663362090983566),(903,86441553801713007995387935),(904,13959225359),(905,87971601784967),(906,1884273),(907,1966310),(908,100615985512583),(909,132502896590993),(910,9150593986729276547159),(911,1085495067035623600),(912,76170997447705630625464474),(913,88521223381088),(914,121504357154906),(915,1139543212648366288),(916,1013430323420307610),(917,1139543212648317130),(919,1917158),(921,132506252411040),(922,1013428124329910414),(923,96218006151322),(924,3514721),(925,8892344074954693935261),(926,120407060603014),(927,3383643),(928,29319845736440270149992480),(929,2842939),(930,9335137998014946836640),(931,542278794823679445675146977338),(932,102814874558598),(933,37783396492986989851140125),(934,132506252443864),(935,139104395993248),(936,1747449987975569480),(937,139103321718937),(938,139103322218696),(939,139102919434394),(940,87420973473926),(941,15101231313),(942,75264524637605818181222600),(943,2810167),(944,3449175),(945,37783396492986988307603485),(946,26599578080272879938953242),(947,26296202859679909463449626),(948,16624574865262352122691598),(949,7896026205551691227270),(950,139103053766856),(951,337597330710339236539262759284722513477661),(953,968390481808711825),(954,720663362091032723),(955,842261101920067731),(956,1058448728581857446),(957,9150598470542459920441),(958,9335137998013403193519),(961,986406526632845459),(963,3416411),(964,87421510402094),(965,131953543487632),(966,12765664863547799822362),(967,36574286205931623916429337),(969,102816149495854),(970,37781108803955435071840278),(971,132506654679185),(972,1085491219214500000),(973,129206173802669),(974,127007552815239),(975,1085497268139286727),(976,102816753819802),(977,9298172442926029996188),(978,60149335686491133622616095),(979,6936818045462168944774),(980,986375739971551366),(981,1008893738175610913),(982,13651153631026661179442),(983,842274846889312426),(985,990912328639144095),(986,16174973137),(987,596757829582516451991780655280),(988,87971601760391),(990,129207314727054),(991,986391134678147211),(992,1139543212648317098),(993,111062486999175),(994,1058448728581857422),(995,1139544862318485724),(996,2040035),(997,9298240006267967348906),(998,1085491219952566425),(999,1139531116342493384),(1001,990912328639144083),(1002,130303873360014),(1003,103915594293390),(1004,76473450479735695975235728),(1006,788221204657979531),(1007,11585073225236054728730),(1008,129208119844999),(1010,788217906391654539),(1011,1035948325181456589),(1012,1085497268072218825),(1013,126458199761035),(1015,91819892490375),(1016,596754805238559823592804253838),(1017,986406529451376754),(1018,127008023068814),(1019,1085494515534741673),(1021,1058448728514551943),(1022,114362766712991),(1023,132505581207753),(1024,11437526291493953937430),(1025,8892389116445774422183),(1026,9150670557827942711496),(1027,123709622509772),(1028,136904298930380),(1029,9335137998014611325100),(1031,121510196502728),(1032,123709890977992),(1033,309521584070549423609117614102),(1034,113643639274792352479641625),(1035,1058442130840871051),(1036,9335169526511208890573),(1037,132506252296390),(1038,9187564030580252598417),(1039,1013412731167121555),(1040,129207314809030),(1041,284753715345052498618726211606),(1043,1499249),(1044,9335106470618532126928),(1045,83566574952471),(1046,1049465718582886446),(1047,1139534415481421978),(1049,26296202859679909463449614),(1050,1135037413930541228),(1052,132506252296334),(1053,123709622419609),(1054,134702725243050),(1055,29319698112917294823981078),(1056,114362498277521),(1057,12765709902292852490266),(1058,13959913611),(1059,29319845736440270149648410),(1060,1562812850090295378),(1061,950359589014364275),(1062,139103993348301),(1063,114362498146449),(1064,788217356233130129),(1065,16926990841650492131721238),(1066,26599578134303431016497166),(1067,1058470171944370350),(1070,139103321661585),(1071,1085497817425354950),(1072,13556654151),(1073,842266599142613106),(1074,1035945575999684808),(1075,10551929453568162258970),(1076,64986551913254707258335368),(1077,12654984380961251581974),(1078,1085496714558021798),(1080,12765561280205473407007),(1081,11437373169657520209951),(1082,123709354016928),(1083,1058469622188777682),(1084,284752808613717738307371589654),(1085,1585381974309797920),(1086,9335169523761758765171),(1087,8117553798412569755763),(1088,86441553801710807428620317),(1089,986399381619105906),(1090,108862389870731),(1091,1053962173532438726),(1092,1135039612953632910),(1093,225331384312115152915699851293),(1094,4612172457219889520669),(1095,8670983144970533838963),(1096,981886983818403975),(1097,9003029042994028437618),(1098,9335169526508390031475),(1099,127005338452103),(1100,70730646945145091893362888),(1102,1139544860908806301),(1104,8080516174183870578843),(1105,1058466322378612893),(1106,129207382008016),(1107,4381495706021261461097490666356870),(1108,4021867630862077607942),(1109,986399382491603098),(1111,1139543212648267957),(1112,76473708689116178658041971),(1113,3039579),(1114,139103053611165),(1115,76473450484245341574242449),(1117,132506990485703),(1121,36574249186331140179812377),(1122,6899902032168378056819),(1123,29319845686869884500394006),(1125,96768164479022),(1126,990912328974688403),(1127,626472622171607639805522198643),(1128,74962403881174953736159346),(1129,9334894774494520754291),(1130,1085491220020125856),(1131,9298244509318174605513),(1132,121510733349021),(1133,132505379938449),(1134,101716906614956),(1135,990912328638898323),(1136,1139539913106481325),(1137,123708615418001),(1138,1139539913106366621),(1140,8080637785666051260531),(1141,9335137998015416770772),(1142,986403230916870298),(1143,1103484175300837491),(1144,102815008792721),(1149,127007553306825),(1150,74962293209726506357031111),(1151,10551929453568162258958),(1152,129206576095371),(1154,9298244509318241714379),(1155,1139547611097555148),(1156,1139543212648243404),(1158,12987052816778589241376),(1159,127007150432391),(1160,74962293200719308108988614),(1161,788217356300263559),(1162,130306356625550),(1163,114362699333767),(1164,12618090910408166268950),(1165,12618090910408166268998),(1166,842269349062525062),(1167,1058469622054576331),(1168,34760011924705551143452694),(1170,136904298930385),(1171,1139543211977171160),(1175,138548934877277),(1176,716156463526002822),(1182,128655075688502),(1183,123709890822301),(1184,1013428677374443677),(1185,102816485294234),(1186,29319808829438021958082586),(1187,1121528814205870288),(1190,284754017687187866718277197846),(1192,1058449279075868826),(1193,2535600816706162261670368614023197),(1194,8892380109248801398926),(1195,7674566196924947456136),(1196,118208171532426),(1197,986375739837407374),(1198,111063963394187),(1199,981904030141407378),(1201,8486322025257252274310),(1204,896312544523829383),(1205,124807925784691),(1206,1425521),(1207,120960977551507),(1208,1085463728604979342),(1209,120411087610010),(1210,114362498277535),(1213,102815008776326),(1214,123709823385745),(1215,8634058120078233428106),(1217,127008626122806),(1218,1049453075944235176),(1222,1040428282691272873),(1223,103366643761299),(1224,4482848325663525781442146834940040),(1227,1139540460647653546),(1228,9335092953221707653274),(1229,1008893188419747873),(1230,118211459817607),(1232,132504708784326),(1234,9335137998015013806255),(1237,1135011021960085660),(1238,6936818041062713122950),(1240,8633913992245169840270),(1241,752189109372567687),(1242,968376734960574611),(1244,120410080493710),(1245,129207784661162),(1246,544759813427198308464242081834),(1247,8855446083206707806350),(1250,100615985488010),(1251,963870386017198219),(1253,72846267097936696846835846),(1255,127007552954503),(1256,127007150366862),(1257,1049465171377447046),(1258,1035947225669755014),(1259,136905372827849),(1260,129207784546474),(1261,12617969311018801094687),(1262,123155906691105),(1264,136351656902713),(1265,1966127),(1266,623989789920938291659305222299),(1268,1966314),(1269,284755528844466903999347687453),(1270,846779546095444138),(1273,96217938935951),(1274,9298244509318241558704),(1276,8486258970463751626902),(1278,986399381686542483),(1279,8264857502583775559738),(1280,101716571013289),(1281,87421443252359),(1284,9335169526511208620205),(1285,1139539913509036205),(1286,842269349196808334),(1287,8892344070006086434985),(1288,8264979100320718872634),(1290,968361891486474387),(1291,1139531664017686696),(1293,27808651527885493341773846),(1295,1058470170803527855),(1296,1135028616763613340),(1298,96768433111086),(1299,96768768532615),(1300,132503232192687),(1301,1139540462124204220),(1302,1085496717980590253),(1303,990912328102027403),(1305,65289410557456870878118033),(1306,9298244509318174744777),(1307,93469629538350),(1308,1085491220020134100),(1309,1139544862318485692),(1310,1085491220020125900),(1311,72845455256526777952116878),(1312,990912328639144093),(1313,9298140884736309698590),(1314,129207314808974),(1315,123708615549073),(1318,981871590655615111),(1319,1053962173062168714),(1321,1013428127618662560),(1324,129207314366606),(1325,623996742093032377854448730280),(1328,579425459663930105698895085702),(1329,9187577554574280925337),(1330,85768416796697),(1332,64987289796530653948436616),(1333,132504641331335),(1334,96218677297298),(1335,123155906789409),(1336,114360954577031),(1337,37783396492986988307562525),(1338,6789226075725204021383),(1339,1058472370631721099),(1343,8043492070650799120522),(1348,1013431426757615773),(1349,842273747646120104),(1350,65893947393870761792094364),(1351,103367622207080622914215958),(1352,66800641758581733673123996),(1353,8671005662968670716104),(1354,1139513522210095258),(1355,846779546028318867),(1356,15705358383),(1358,3039519),(1360,284755528844462396549617623062),(1362,93469830922286),(1364,102816485187731),(1366,1414224301640867890),(1367,127007552839815),(1370,129207382007955),(1371,74962293209728157436477639),(1372,8634116660276319305863),(1373,100617126535303),(1377,1121520016233693344),(1378,1085496717913841799),(1380,132506923409578),(1381,123709554950289),(1383,129207784300683),(1384,1035951624051933389),(1386,1121528813467541680),(1387,8597218666330316988586),(1389,123155504037921),(1390,1121528813467697312),(1392,1121520017105748125),(1393,1121520016233332893),(1394,129207784661131),(1397,1085491220019675281),(1398,1085491220019667089),(1399,132506722246832),(1400,1139543211977146528),(1401,1139543212648169641),(1404,1085497268072161425),(1405,63774047033422727061168142),(1406,65289705903524282327285908),(1408,1425515),(1409,842268248410013742),(1411,1966187),(1413,1916975),(1414,309519770017737215563647942678),(1415,1139541008456212510),(1417,93469629595694),(1419,66196547657538609962229900),(1421,103916399558813),(1422,111829881506892948957519927),(1423,1884207),(1424,119857237205085),(1426,10551974491763392094230),(1427,9298140900131283918875),(1428,1058472370631991435),(1430,1058470170803527819),(1433,7896044216647773003834),(1434,986376289995833483),(1435,16107626670),(1436,74961702814824861019668632),(1439,1139534415481405600),(1440,842273747645841542),(1441,581900130816564151434351984796),(1444,8707921663066107158703),(1445,86871619936289),(1446,79171347030041),(1447,1499222),(1449,132506252042379),(1450,15705358510),(1451,6936818045460759527558),(1453,1139531116342124698),(1458,8634058103033588433031),(1460,26297162157915291007500302),(1461,284752505349182113926925770781),(1462,12765664862997775466522),(1464,132503030800430),(1465,71032730817083460214390945),(1466,129205167022126),(1467,26297162157928485549760526),(1468,123155906756641),(1469,100065759387671),(1470,1058448727910498350),(1471,1139534415279677597),(1473,12618554848791562485782),(1477,96218006151315),(1478,1058446529491361943),(1479,8744698040578771058832),(1481,12987052816778924843040),(1482,87421510402183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2535698,get4 s2535698 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2535698 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dcc40783970459 0xc8c56d815906aa 0x271c1db8341067e 0x12c0bb80d501b2) (w 0x35601e80e100ea 0xb7206cc1771109 0xe1c16080d90a5a 0x38400180a7071a)) (q (w 0x12c01e80d501ae 0x12c0bb8b34814f 0x384053803d00ea 0x12e0648800807b) (w 0x1d633b84d90b6d 0xc3c4768aad0965 0x356414845c814f 0x1d3206cc6471155))) (q (q (w 0x157422e40e19022 0x1c2c0e681c681cb 0x3a612c824e81cf 0x7c40e68a0d0569) (w 0x2d61bd80b481d7 0x198a077c0e31729 0x5a631a862702fe 0x14320b5c40f0cf9)) (q (w 0x254a0b6c40d0816 0x8d4277417f883a 0x16408580ea837f 0x24020e3c8ff10ce) (w 0x1c0c5c941cd869e 0x21cc37e854283bb 0x29643d2882083cf 0xd2c1f0893e83e3)))) (q (q (q (w 0x13e20cdc19b0a2e 0x3ac33b41f98bf2 0x71e0e386768417 0x89604282d30ea9) (w 0x151c12982e702d9 0x178c2a1854508a2 0x214c2ca85910dee 0xd92116c161107e)) (q (w 0x14a41ec423582be 0x476505811c849b 0x21b2075c48b01d5 0x8c07d42539006) (w 0x277418f817a81f7 0x1c29b88e88517 0x1faa15ac27d0622 0xad615a85370a6a))) (q (q (w 0x1fd4001804712c5 0x26e415a80770622 0x26e2169c0770622 0x15c44ae848d0fba) (w 0xc44001807705a6 0x33425e886680ef 0x90c17583fe85a7 0x1a3434f866d0ca6)) (q (w 0x2b92175cb010dd6 0x2b9454c42f58a06 0xc443f9853308de 0x2d5217ec0770cee) (w 0x1c474852d00ee 0x101c17a831105fa 0xc4417e800711d2 0x23fc1a185aa85eb))))) (q (q (q (q (w 0xd453b41f183e2 0xbd402080470622 0xd603b86771532 0xc4412288391335) (w 0xbd409b8041025a 0xbf603b867713c6 0x15fc3ef8b0f054d 0x168c33442a78bfe)) (q (w 0xdb43e788770cea 0x12d448a82a709f6 0x19b457284b108ce 0x1dc33b84d70486) (w 0xd0c37980470216 0xad432f82fd067a 0x4b432180410622 0xbd409e81370cc2))) (q (q (w 0xbd409b807700ea 0xa9e296803480eb 0x1f3c1b682d31279 0xb1c379810b00ee) (w 0x1a9c03a82fd0682 0x10418880350fea 0xbaa184c2f5056a 0x1dc1848681048a)) (q (w 0xbf409b813d025a 0x4de15a82f5054e 0x1a6c36c82430f29 0x21dc20488c70c9e) (w 0xb4c1b687cf0e0a 0x4f4096810b019a 0xd0c1a082c70de6 0xa9c03a82fd067a)))) (q (q (q (w 0x12c448a87f50d4e 0x1041888137008e 0x1a3a01ac03505ea 0x1a3a03ac6771072) (w 0x1a2c2d186930b8e 0xd4322868300ea 0xbf409b84b1096a 0x10409e833d0686)) (q (w 0x19dc17a8047025a 0xd618882b500ee 0x11e01a8ab50011 0xd3425d865d03ed) (w 0x1de4d0886480eb 0x942096c1950f99 0x62209bc22b11ba 0x1400181f78a6e))) (q (q (w 0x94629986a6848b 0x80e15282030ab5 0x1cba153c9b30011 0x2e2c2ce88f101be) (w 0x5dc5a68a650316 0x37e078844b16f2 0x2215ac0f116f1 0xd6c35f89cf0e1a)) (q (w 0x1ac435786ad00de 0x2c04078817702b2 0xad433b84d909a6 0x3c456d844b01be) (w 0x62c35740df8896 0x1ac426984cf0cee 0x30e0618676856b 0x1c4c00480cf0c19)))))) (q (q (q (q (q (w 0x14844ee81770b3a 0xbae22580df0c6a 0x5ca17ac1770569 0x5dc35f8009019e) (w 0x1bc4e780df0c6a 0x33e17582f506b6 0x285c12f851903f9 0x220fec1b9035e)) (q (w 0x21a17acb8b0fc2 0x21e2cb822f0566 0x2d2c05c81fd0e29 0x1c4115859711ca) (w 0x1e320fec35b0d62 0x214a115c28d0e86 0x3161218279018a 0x8be15988b50d65))) (q (q (w 0xace354811b0d29 0xbf606d80270165 0x26e1e68a890135 0xa61eb80db0051) (w 0xc261f888b30f59 0x38e07181770f71 0x61631381850c91 0x232188c99d02d1)) (q (w 0x5dc37f805500d6 0x1ae4ee802714de 0xb140d782d505fd 0xa1216ac05500a6) (w 0x24c29481d50a6e 0x5dc01382fd020e 0x11944ee409381b6 0x24e07181770126)))) (q (q (q (w 0x24c142c46516f1 0xa12049c0e302ee 0xa2142c0e302ee 0xa622f893f02a2) (w 0x41c08080b905a9 0xa44ee802705fa 0x5dc049828501b6 0x1194537402981c6)) (q (w 0xa607181770052 0x38c01483d500d5 0x1182014c0e30622 0x27740bd83d5127e) (w 0xbdc071817702d2 0x13340bc406b8052 0x1ac013809396f2 0xd640b4406b81c6))) (q (q (w 0x1d6a083c02901c6 0xf5406d81010172 0x41c014806b02ee 0x54405f846082a3) (w 0x36c1ea80b30202 0x1ac0028177020e 0x40405c834e8167 0x29bc035802902ee)) (q (w 0x2cc5bc80db13ba 0xf3c1a7406b81c6 0x2cc5bc89dd00d6 0x1002014c0e30052) (w 0x22035c3830252 0x29bc014806b145e 0x2ce01a800880d7 0x1bfc51940bf8052))))) (q (q (q (q (w 0x2fc06880b111b2 0x29bc5bc806b085a 0x63c35b406b93ba 0x2cc53783830252) (w 0x236c58340b38052 0x1abc162802d011a 0xc54022830d162e 0x29bc5bc8177009e)) (q (w 0xb4534404593ba 0x84a06dc42d11b2 0x2bc06d815704ae 0x11400480b10706) (w 0x29bc5bc802902ee 0x2cc39e855313ba 0x1160148a6f00d6 0x5ea035c0290011))) (q (q (w 0x237a057c17906be 0x2fc1c180af084a 0xf545654045808a 0x5dc3c1806a815f) (w 0x1eaa022c035008a 0xcf2059c15901ae 0x19c05940bf869e 0x75c018406782ee)) (q (w 0x1d62018c08d011e 0x35c0bb81730c1a 0x19e014806715b6 0x294a046c1850c69) (w 0x14404d40b382ee 0x117c00483d50242 0xa40bb8437142a 0xf540c281ba80a3)))) (q (q (q (w 0x36e0bb84650137 0x14606d80510165 0x16740bb8a1500d5 0xcd41dd406b82ee) (w 0x5bc02081430156 0x26c04680d70e6a 0x1140bb805100d6 0x5dc057404580ce)) (q (w 0x201c194803080a3 0x1194014817707a2 0x1440bb806f11c6 0xc6022806706b2) (w 0x9ea022c3d508c9 0x14cc38b40518392 0xc44ee835b00cf 0x1ac1ab806680d7))) (q (q (w 0x5a402289dc80cf 0x5dc232404582ee 0x19da046c06700d7 0x1c433b409b8e36) (w 0x13bc0e9849e815f 0x1ac433b823700e2 0x19c02284d109b2 0x22059c0310d5a)) (q (w 0xafc016895714d2 0x5dc0468a6f0166 0xc403380450052 0x1abc11b8b06805b) (w 0xadc03886fb011e 0xf3c162805502ee 0x29bc033804507ae 0x24c018802d07aa))))))) (q (q (q (q (q (q (w 0x14a40338031008a 0x8dc33b402d8a66 0x2dc15481528063 0xfc16682c4808b) (w 0x4ac0f5403f8172 0x14c15686e70012 0x2de4016802902ee 0x172a029c9dd14de)) (q (w 0x73435740678476 0x19c358808d899e 0xac0bb83cf0dfe 0x27745bc8053035e) (w 0x2344ee408f94de 0xac03386b10586 0x277402981af16f2 0x22a033c17714de))) (q (q (w 0x5dc08481d50132 0x27745bc802b000e 0xa40478067007e 0x4ac02281af13ba) (w 0x5dc0168b7914de 0x7544c8400780a6 0x5540d7802b10d2 0x49c06880b1008a)) (q (w 0xa40bb80070012 0x27745378b79005a 0x91c05a400780a6 0x28cc01582c5035e) (w 0x29a409380d10162 0x13c02a80090dfe 0x29bc4ee8053000e 0xb4014817716f2)))) (q (q (q (w 0x5e42668168800f 0x1aa015c00701e2 0x1c015863507aa 0x5ea01fc00706b2) (w 0x18d41ea803f0a2e 0x1e00381770056 0x26d401485b10011 0x1e0bb802d000e)) (q (w 0x142014c1e30519 0x80c1378b930542 0x18542bd85e30fbe 0x164c2ca85910b6a) (w 0x90c06688670ece 0xcfc16388788057 0x9ba016c343089a 0x16442d388ff0016))) (q (q (w 0x51c3ef400b819a 0x161c2da80f5028a 0xfe13585ad0b52 0x19da027c0850e99) (w 0x2a7431c405183ca 0x11ec0ff40538e1e 0x4355405585a6 0x19e43589188003)) (q (w 0x246a035c11b0459 0xdcc285800f0be6 0x178c2fb85cd081e 0x2c34352408b8a8e) (w 0x103c50d408d8d32 0x23434d408f86e6 0x24e24d8676811b 0x2e0a04cca1f0ced))))) (q (q (q (q (w 0x208c35440b38ec2 0x22a05ac6a7019a 0x33441140d18786 0x6e118801a81af) (w 0x36e11a8a110a99 0x1c3a071c3730e95 0x68c17d40f183ba 0x14740d5823c81eb)) (q (w 0x22541818a3b116e 0xf0c05a41018972 0x14cc34286ab0d6a 0x24243aa874c816b) (w 0x2d41ab82050fd2 0x12e429986a70d2a 0xf0c06b40b58a6a 0x41e35a86850d56))) (q (q (w 0x3541de80d70d09 0x14cc353810706ae 0x2d629a80b50d2a 0x1a9c34280530d6d) (w 0x14d434a86b50a66 0xc944434053816a 0x1aa4029852c816b 0x1641638b6880a7)) (q (w 0x2db4180833d0672 0xacc34a86b50bf6 0xa2c1ad86a906e6 0x14d434280cd02be) (w 0x14e02980070d4e 0x1c411b8a3f0445 0x14e029852c81ab 0x356580835b01a9)))) (q (q (q (w 0x7e2083c3c304a1 0x1c3c3b385930a7a 0x90c29986a701ae 0xacc35488270d0a) (w 0x14c35e40d78d2a 0x21c0fe86ae8213 0x2fc35b80b9099e 0x1aac038840f067a)) (q (w 0x21e2048b7913ba 0x11a443985790be1 0x17fc15281ff0b5e 0x142c31c841b099e) (w 0x291c0b487530d6e 0x2db433b8301010e 0x90c2fd83cb09a6 0x1b241b981090d0a))) (q (q (w 0x35c0bb80070d4e 0xacc34a86b50d62 0x14c239815f0d52 0x10e44be40538a5a) (w 0x171c3b688a4810f 0x35e25c887c817f 0x42c41f88610ec9 0x1a9c1e180cd0c02)) (q (w 0x1ad429a86850a66 0x426029830f0d56 0x23ea070c64701c1 0x1922090c8110c1e) (w 0xfac21287250f2a 0x25b435841438896 0x25bc0048ac5121e 0x42418780350242)))))) (q (q (q (q (q (w 0xd5419c410980a6 0x9c0f44145859e 0x11c43f803d004f 0xc3c0a288d90e0a) (w 0x2de4003817700a6 0x57c08489dd14de 0x243c46c8046828f 0x11ac1878857028a)) (q (w 0x57c53789dd028e 0xa2a0a3c10900a6 0x5460bb815f15d6 0xc3c023890f12d9) (w 0x1b2421281510d62 0x14c084814702be 0x12540e184ee8213 0xdfc3da82c51332))) (q (q (w 0x105a0a3c12916b6 0x1f7c5c982a30af2 0x164417085b50bc6 0x2c943b2883f0b26) (w 0x3341e1810d16d6 0x51e215814682a7 0xac2f1800b0225 0x13b2005c24308a2)) (q (w 0x85c200861d0666 0x15c1bf805b0462 0xb7c0cc82c50c4e 0x102420a815b02ae) (w 0xa942bc85730016 0x3341e18035053e 0x9e413a82770252 0x2e0a986490162)))) (q (q (q (w 0x45c00682e7030d 0x23fc48689db075a 0x173c20c853f10ce 0x156430385930bca) (w 0x3341e182430512 0x16457d400d8a16 0x1b0c19e8401058e 0xb0c182834d085a)) (q (w 0xac00589e08057 0x1ad40a986490252 0x142c00681e70d0a 0x54c32481470d6e) (w 0x2429986a70786 0x1a141218b011572 0x14c01a84710a6a 0x42435786b50d2a))) (q (q (w 0x51c06a400b8d56 0xd6c55780090a6a 0x2c0bb8a6f13ba 0x14c01a847102be) (w 0x1abc58381090d5e 0x2cfa005c52d0212 0x108c3a782810992 0x54451a8810801b)) (q (w 0x21e4388883280b7 0x20ec35389e11056 0x10ac4938a3d077a 0x1a1434a824306ae) (w 0x14c00584230a6a 0x35608486af160e 0x1d3401589730589 0x19240948b07146a))))) (q (q (q (q (w 0x1a9c06681430f2a 0x19dc55c80090a66 0x90c06a86b709ae 0x1a5402980350016) (w 0x14d434281090d5e 0x16c4f4402b8a5a 0x2c0848053001a 0x5a2005c02b02ee)) (q (w 0x360bb819b12fa 0x9ca005c00b0a59 0xb0447e402b84be 0x10241b680d70776) (w 0x58443883f50182 0x1a9c2dc857d0b86 0x78408d815d051e 0x12e448483010f82))) (q (q (w 0x90c237872b0bd2 0x4dc12c802a80a7 0x208c42380c10812 0x1f435383c306e6) (w 0x18c25b8537000a 0x188c045402b8236 0x138c55d405b8d4e 0x41200ec063003a)) (q (w 0x1094023407d9076 0x3561b98b4e8117 0x1a14015804f0d55 0xc3c48486a900a6) (w 0x1cac42688cf095e 0x1a54005846f0e5e 0x2c38b86b70d6a 0xb1c5bb86a68057)))) (q (q (q (w 0xdbc4d087ff0d0a 0xdb402c838f1156 0xc6c52c830f0c92 0x1a5408582b3021a) (w 0x13e005872f0e2e 0x155406580371151 0x5840b1828f1086 0x16642bf85c30c26)) (q (w 0x103c2ff85fd0bee 0xec13b81a6806f 0xa3c42185410077 0x16542da87870dee) (w 0x7844b140538b26 0xeec2bf82d9051e 0x5ac2aa83bd0c36 0xec42140cb881e))) (q (q (w 0x15fc39f8269051e 0xa842f685e30b5e 0x103c12185bb054a 0xc8417282bc8077) (w 0x32c01d845308a2 0x5840b180c100b2 0x13dc23e847500a6 0xdb41bb8371006e)) (q (w 0x16ec18482a1054a 0x1a9c29b86850486 0x142c34a840f01a2 0x136433b84d109aa) (w 0x184c2aa40378d5a 0x26f414784090b66 0x12d400e86850486 0xc3c25984ab03c2)))))))) (q (q (q (q (q (q (q (w 0x11bc02780370d52 0x1ad4015850b0d2a 0x136433b872f0e2e 0x192200ec00b0d5a) (w 0xacc0868ac50116 0x35427a40378d2a 0xee35a850b0bf2 0xc0406a884907e9)) (q (w 0x164c0b180591072 0x1ad4015850b0076 0x1cbc00e86ab006e 0xaf201dc00b0e2e) (w 0x15544388203063a 0x18d420482df0792 0xef426f874d1282 0x1bdc279853f0c92))) (q (q (w 0x16542da87870c2a 0x13e1ab850b0b26 0x18d42a080f30a7d 0x19242ed84df0dee) (w 0xc0406a874b07ea 0x5840b180591072 0x1a5401d8475009e 0x135435a802b0a16)) (q (w 0x1aac01b86ad09a2 0x2c38b872f003a 0x18d426f86488077 0x1a140628763009f) (w 0xac35a86950076 0x1cbc00e86ab006e 0x25a01dc00b0e2e 0x12cc20481d903c2)))) (q (q (q (w 0x2b1418788a50116 0xd5c01b803b0d52 0x1c5c397801d0d56 0x1ad401585530a16) (w 0x76005846f0d2a 0xae25c8ab70e4d 0x20e201bc63d0ced 0xee1ab88890b7a)) (q (w 0x14e04284311471 0x19e204bc01d07a5 0x14c1ae88eb05f2 0x1da029c4b90862) (w 0x12e405f85c71176 0x14fa062c30f07a6 0xb8423b8b9302da 0x20fc37b85e304ea))) (q (q (w 0x16542c8806b0eca 0x1a9c38783c3019a 0x7413e8685012e 0x2c35686b50d2a) (w 0x1aaa035c2b30d52 0x7435b806b00a6 0x3c435340538016 0x103c13e868507a6)) (q (w 0x18d2035c6a90d2a 0x1d34026844709be 0x219433f82c70582 0x12a026c35700ee) (w 0x20ec3b2863508fe 0xfcc204874d077a 0x15ec3b0804d0602 0x1c3c2c985950f0e))))) (q (q (q (q (w 0xf4c13e86a70d0a 0x154c03586ab00ea 0x1ab435a869500a6 0x7415986a90016) (w 0x2c397800b0e2e 0x4fc1e98570809b 0x1a12029c319061e 0x1a9c0c4836d05a6)) (q (w 0x26fc1c08ab50e0a 0xb1c02987b5069e 0x29643de8a450216 0xc640af8035061e) (w 0x1ae026800b003a 0xc6452280530eb5 0x74005815f00d6 0x76005872f009a))) (q (q (w 0x1360af819f0515 0x1aaa013c0270011 0x25c43cc8091002a 0xd6c33b8071046e) (w 0x1ab438b84d90516 0x2c00e81770d6a 0x81c181400b82be 0x5633887c10306)) (q (w 0x2bf200ec413036d 0xc6c41081810142 0x4a416782f3028a 0x28c187817711b2) (w 0xd044b4896280a7 0xd6c038858280d7 0xdb420481f080e3 0x2e2c15389b080eb)))) (q (q (q (w 0x2203bc73700fe 0x2082048cb8b0bc2 0x171c05f84b91176 0x2fe29986e0812f) (w 0x1ea2065c7fd0ced 0xd41da88570b1e 0x19dc03f87f081ab 0x2fe05f864080ff)) (q (w 0x35e46a8a890e75 0x1d7422e849906c5 0x5ca078c35706ea 0x6d433b40f38042) (w 0x44e0f98676821b 0x19da08bc1bd0ced 0x1e433b411b8382 0x4a610d81fa80f3))) (q (q (w 0x19da09fc1ef0ced 0x1b433b407380e6 0x50e0dc867680db 0x19da0a3c2330ced) (w 0x1f5433b4151843e 0x5563eb867682a7 0x19da0aec8170ced 0x258c33b415f92aa)) (q (w 0x6063bc867682db 0x19da0c1c97f0ced 0x282433b4185931a 0x6264f68676830f) (w 0x19da0c7ca290ced 0x28b433b41999402 0x3b60768676834f 0x19da0dac9ad0ced)))))) (q (q (q (q (q (w 0x289c33b41b794ea 0x6ee3e186768373 0x19da0dec9750ced 0x272c33b41c194e2) (w 0x72654b86768387 0x19da0e6c7af0ced 0x2d2433b41d39142 0x77610d88ce83ab)) (q (w 0x19da0f1c3a70ced 0x1e9c33b41e58b42 0x5610d801483cf 0x19da0e2c21b0389) (w 0x92c33b41e99652 0x7be10d861683d7 0x19da034c0690ced 0x2d0c33b41f195ae))) (q (q (w 0x7e64a8867683e7 0x19da08ec11d0ced 0x269433b41fb8e6e 0x7fe567867683fb) (w 0x19da101c77d0ced 0x225c33b42078fee 0x85e3df86768427 0x19da10fc7c50ced)) (q (w 0x244c33b422390a2 0x8c65c68676845b 0x19da119c4430ced 0x29b433b40bb8176) (w 0x62e0c58676846b 0x1f62075c0eb0ced 0x52433b42378436 0x8ee24b86768293)))) (q (q (q (w 0x19da11ec2530ced 0x86c15d424b8cae 0x94e3f0867684a3 0x19da0e7c1cf0ced) (w 0x162433b421d843a 0x966360867684af 0x19da134c7e50ced 0x1c8433b42118422)) (q (w 0x9d62c5867684d7 0x19da13bc7fb0ced 0x138433b4279868e 0xa062fa867684f7) (w 0x19da142c6db0ced 0x247433b42218442 0x6e00d86768513 0x19da146c81d0ced))) (q (q (w 0x86433b42a18bc2 0x8e01186768433 0x19da07dc0fb0ced 0x26c433b42a393e6) (w 0x39e0738676854b 0x2cda0dfc1bf0ced 0x4dc33b42a78436 0xace17a8676826f)) (q (w 0x19da15bc6190ced 0x86c080407180e2 0x86e42086768203 0x19da03bc0770ced) (w 0x243c33b40918122 0x1ae03586768577 0x1a9a15ec64d0ced 0x2c33142c3800e))))) (q (q (q (q (w 0x30e0c680c2859f 0x1924204814b0ad1 0x16e42e1841107e6 0x90c3c4810b051e) (w 0x1aac4ac818b0d52 0xa8404b84b90d2a 0x1f040f0872b0602 0x1c5c23781dd0a72)) (q (w 0x6f20eec267059e 0x8e4019402b8056 0x24342f283a30c92 0x1a5435586a90c4e) (w 0xa7c3e3843b0946 0x1ed41a98a2b0a22 0x31415e802b0686 0x1c5c1e986a70972))) (q (q (w 0x62a062c1dd059e 0xb3c06281dd82ee 0x1822062cb1f0d6a 0x19240c6863513c2) (w 0x103c133850b0ec6 0x8e40ec8032851f 0x88c06186270c92 0x12c13686350182)) (q (w 0x1aa434a854508f2 0x189a019c4d90176 0x192411c81d90052 0xcc4f080c30326) (w 0x16bc2bf86150dee 0x17b42f285e70b1a 0xf4c35383c31726 0x2ec354840f051e)))) (q (q (q (w 0x128c13384d90316 0x1ab438b84db059e 0x1a5406286b70d56 0x1ab426c81dc8053) (w 0x1482014c029059e 0xa435a40338eea 0x5dc29786c88053 0xae1ab802a8097)) (q (w 0x64406b84df07d1 0xac38b40c596fe 0x8da0eec2cf0052 0x21427f8aed06ae) (w 0x216167802903ba 0x35c26f8b7b0d4d 0x22ec40241dd8322 0xc04324888d096a))) (q (q (w 0x20e40de81910d52 0xd5c0c580bb0df2 0x21438b86950d6e 0x111a014c029059e) (w 0x118c43a86310cde 0xa2042c3570e66 0x17143314029963e 0x5a405e81788447)) (q (w 0x12e02583e31012 0x360bb8ae10019 0x64428b892515c5 0x101402c8074817b) (w 0x42c1878a590636 0x2134483407590ce 0x8e608c82ca846f 0xd3418381d509d9))))))) (q (q (q (q (q (q (w 0x14a401441d58976 0x114c0dd874684db 0x1c7a147c34309c6 0x2914549898500be) (w 0x178c14780931042 0x1d44dd84ab0b22 0x1c5c11b86a5061e 0xd0203ac6a70052)) (q (w 0xfb402c82c70602 0x173439f8165075e 0xa3e2f685e30b32 0x86c2b783450c49) (w 0xc0449080170592 0x1a7416280b910ca 0x98c0ad40178686 0xa3421f8a6300ae))) (q (q (w 0xa0c00b80b70932 0x114c1a18093035e 0x42c08c8115051e 0x2ccc1df80db0a9a) (w 0x2342078373077a 0x1a6c0d380750d32 0x75423782370d4a 0x13640f480290e2e)) (q (w 0x9b435380cd0d3a 0x15f411140178cc2 0xb0454980a70b72 0x88432a40578d4e) (w 0x90c2378057058a 0x9b401481d5002e 0xdcc02a40578e2e 0x19d437186cf164e)))) (q (q (q (w 0x23c35440558486 0x160203ac0cd0d56 0x12cc2568301096a 0x15403a8662811f) (w 0x11bc11b84a300ae 0x1a9c0148717002e 0x31c2e8401784da 0x15635383bd07ba)) (q (w 0x5a02bc1e1011d 0x138c0dd4017963e 0x35452281c30956 0xfba03ac6f9061e) (w 0x70c0de83010686 0x29e085889105ba 0x29c3c4822d1261 0x32404640a78186))) (q (q (w 0x1a6c35386331666 0x1bcc253808e811b 0x30c05381d913ae 0x1a641b9840f011a) (w 0xa8437c869b0d4a 0x11bc11b801700ea 0xa429486a70e2e 0x1d4354408d84ce)) (q (w 0x1c5c2378237002e 0xf142e840a78052 0x1924061863516f6 0xdcc00e80b7881e) (w 0x90c35b80a70d56 0x99c29486a7011a 0xa42378237002e 0xa42928b1f0e2e))))) (q (q (q (q (w 0x5dc0c589dc802f 0x1c60188070803b 0x99c38b8b1f003a 0x2dcc56a4017802e) (w 0x75456180930eba 0x3344a6401d86ae 0x1a9c34a86630d52 0xd5c56181770a52)) (q (w 0x754404874d0812 0x1c5c00b846f003a 0x22445ca408d8052 0x14a416e40a78bbe) (w 0x2f40de8a21014e 0xd5c237801d011a 0x754404874d120e 0x149438b80170052))) (q (q (w 0x87200bcb1f0052 0x2ec331401d8326 0x240998a588053 0xc3c15d86630df2) (w 0xb4550408d806a 0x30c4f0863516f6 0x1aa41e1800f1642 0x1be413386b50d56)) (q (w 0x11cc25186a70cc6 0x5c0848695011a 0x5a016c0170a66 0x424331408d8a66) (w 0x48402340a7802e 0x194205cc30f04a6 0x2e41e386a9007e 0x1dec31a8b7b0c92)))) (q (q (q (w 0x1ad415a81950322 0x1ca201fc2670d4e 0x1a5205cc191024a 0xb400b80a7007e) (w 0x14c55a403f811a 0x44c140815c80a7 0x7ec15980498092 0xfc0bb8017014e)) (q (w 0x23606786aa807f 0xb60538017005a 0x1adc31a88130d51 0x1a9c4f086b503ba) (w 0x31426f80d70172 0x1c9205dc2670322 0x6bc1e388af00ce 0x154c133863516f6))) (q (q (w 0x6543bd80c58026 0x14cc48486a715e2 0x112c1338205056e 0x2dec33288148193) (w 0x1aa409689e10c6a 0x1adc29987630d4e 0x324067c2670c92 0xb434a80bb002e)) (q (w 0xb635a803f014e 0xc3c474403f93c6 0x202a05dc125014f 0x102439c887b0026) (w 0x1aa458e800f0bfa 0x128c00a8467012e 0x5c083869508e6 0xc3c09280d8802b)))))) (q (q (q (q (q (w 0x3440bf86a90c92 0x14cc35380150d6e 0xb425186ab020e 0x198c35a8695007e) (w 0x31200ac0170212 0x99c1138af313c2 0xb61ab844b0d6a 0x223c187866f01c1)) (q (w 0x1e3c02740c58a66 0x3143548a73009f 0x1a9c01686b70a16 0x198c12180150a66) (w 0x5c08486950d6a 0xd6c4274015807e 0x1d3c0cb8250805b 0x23433140c986ae))) (q (q (w 0x23600b8109002a 0x13a06ac2050e89 0x31428586a90ec6 0x5dc06a82c30d6e) (w 0x5404686950d6a 0x5c2968017007e 0x542938016802b 0x5e0998788802b)) (q (w 0x21a006c00d0d91 0x544f4403f833a 0xa8c0198ada809f 0xe22019c06d02ee) (w 0x2d6c0ab83970162 0x9a403b406d885e 0x27ac35340878322 0x23606185330c92)))) (q (q (q (w 0x14cc3538b7b00cd 0xa4354808d13c2 0x1a54133872f020e 0x5400586630d6a) (w 0x9bc3af8b8280cf 0xa940d8801f0d2e 0x5cc0b883c30182 0x5dc00382c30066)) (q (w 0x1a5400a824300ce 0x1aac00586630d6a 0xce296872e803f 0x230a00fc015003e) (w 0xd5c0de86a7058e 0x89c31a872f0a66 0x1ad434a804f002a 0xcc00f800b0cc6))) (q (q (w 0x8bc0d7401f802a 0x1abc26b801e8067 0xd344a3401f802a 0x5439740678986) (w 0x234293801e811b 0xda40188798803f 0x30e26f817a8163 0x5fc35480b70d4d)) (q (w 0x135c08380290a66 0x1adc35a86630d56 0x5413386950d5e 0x2de005808d003e) (w 0x37c175801d0c69 0x2dc58586630d56 0x14b4005804f002a 0x21c067401d811a))))) (q (q (q (q (w 0x7c34a86630d6a 0x13c046800b003a 0x14b4046401d802a 0x54357401d803a) (w 0x234293801d09ae 0x6dc12f8136802b 0x159c00488ef022e 0x5cc0a5814d023e)) (q (w 0xdba00ec7890df2 0x2c35580291122 0xa600a8684803f 0x21e38b804f8a6a) (w 0xd44e280170011 0x2361188172802f 0x5dc03b87eb03c9 0x1be40464077800e))) (q (q (w 0x2de530860a811b 0x33e167852b0051 0x1e24125801d003d 0xa411884b90056) (w 0x760438187019e 0xdc00fc36f0d41 0x3dc1388b128057 0x20e440c831716a6)) (q (w 0xdc00b802b06ae 0x1be40148087003a 0x1d40434017819e 0x1a6402d86a4803b) (w 0x193a01bc6a30d36 0x1b5c36c86c501c6 0xdcc02b822a80b7 0x16c03186ef0d9a)))) (q (q (q (w 0x2408f81d90dca 0x8c43c480490216 0x33c00e80370d4e 0xa400b84a308de) (w 0x8c43c4804909ba 0xa429b8029019e 0xb7416089e4806f 0x6f4183853713aa)) (q (w 0xdc1ab82451072 0x21c1188789003a 0x33c37c846f0052 0xec015401d802e) (w 0xa40438017003a 0xa429580cf0df2 0xa429a802904fa 0x5dc0468662802f))) (q (q (w 0x7403b8662803b 0x2c00a80170d0a 0x14ac00a86850a6a 0x13c58f80150d0a) (w 0x561ef89068017 0x18d200bc9050679 0x1ada00ec6a9151e 0xa635a86ab0e0e)) (q (w 0x3a2015c2870015 0x1524004403787f6 0xc3c03588830093 0x9f40058b7504b2) (w 0x2c187809908de 0x2c01b88c4809f 0x2b42b087d2806f 0xde0058037131e))))))))) (q (q (q (q (q (q (q (q (w 0x2a02bc2470015 0xaac005405b8492 0x1d6154800a80c7 0x2a03bcb750015) (w 0x4f400540878d72 0x26609d800a811b 0x2a067c12f0015 0x4d400540d58272)) (q (w 0x366149800a81af 0x2a06dc12b0015 0x4c400540df8246 0x38e093800a81c3) (w 0x2a074c2950015 0xa6c00540f78532 0x42614b800a820f 0x2a089c2b10015))) (q (q (w 0x1440054117853a 0x47e09f800a80a3 0x2a091c2af0015 0xa440054125855a) (w 0x4ae3bb800a824f 0x2a096c7930015 0x20f4005412f903e 0x4ce470800a8263)) (q (w 0x2a09ac8630015 0x263c00541378302 0xae01589fe8273 0x2a09dc1890015) (w 0x2df400540ed81da 0x4fe581800a827b 0x2a0a5ca410015 0x1e840054157936a)))) (q (q (q (w 0x57612a800a82b7 0x2a0bfc1b50015 0x2a3400541819516 0x6264fe800a830f) (w 0x2a0c5ca950015 0x73400541938392 0x6d6554800a834f 0x2a0dbc1d30015)) (q (w 0x1d2400541bb83da 0x72658d800a8387 0x2a0e6ca910015 0x71400541d383ce) (w 0x7560f5800a838b 0x2a0bec17d0015 0x180c00541d996ae 0x7864bd800a83bb))) (q (q (w 0x2a0f2c1ef0015 0x7cc00541e7965a 0x7ae0fc800a83d3 0x2a0efc1df0015) (w 0x47400541ed8f66 0x7be4cb800a823b 0x2a0f9c8a30015 0x7f400541db83b6)) (q (w 0x7f6101800a83f3 0x2a101c6210015 0xb5c00541f583ea 0x876466800a8437) (w 0x2a10bc2170015 0x2314005421f843e 0x88e240800a8443 0x2a113c8d30015))))) (q (q (q (q (w 0x974005422b8c5a 0x3ae075800a845f 0x2a118c89d0015 0x95c00541498292) (w 0x90e12c800a846f 0x2a108c2110015 0x9dc005424784d6 0x92e13c800a8493)) (q (w 0x2a129c9430015 0x10c005425589e2 0x95e142800a8087 0x2a12cc2890015) (w 0x8c005401b8036 0x3ee07d800a8047 0x2a12ec5b10015 0x2d04005417582ea))) (q (q (w 0x39e073800a84c7 0x2a105c20b0015 0x11400541c7838e 0x11655281ae8017) (w 0x9a61298267827e 0x219c47f810b00b2 0x9b6180806a84d7 0x96404383850445)) (q (w 0x9c6027865a84df 0xb12119cb710465 0x15243da82d10fce 0xdf4289850684ef) (w 0xf4c1198277035e 0xa0604c800904f3 0x166434288670cc5 0x7c419981be8507)))) (q (q (q (w 0x63c0d78045080e 0x8841298117015a 0x13c39741bf8036 0x45c10b8280850b) (w 0xcfa10bc46d0036 0x9dc3da805f13aa 0x1d5c13f89730caa 0x91400f42778a52)) (q (w 0x15245b28274803f 0x9fe03b865a84eb 0x94c004854904cd 0x1641054267826a) (w 0x5860b081650216 0x6bc022833315e5 0x1dc25c81fd03de 0xeec19b820a82cb))) (q (q (w 0xfb41f9836d0216 0x1cfc0b080c10602 0x186c30986a70b32 0x5ac2aa83bd0786) (w 0x1aa435b850b081e 0x11bc25684b3096a 0x1dc35a801b02ca 0x178c2a386b682c3)) (q (w 0x1a9c1e181c70b22 0x1aa400d816507a6 0xa1438b86b502c2 0x210c02c826c82d7) (w 0x178c2cc873f02c6 0xf4c3538b930bda 0x1aa40b58693081e 0x90c0b082670216)))))) (q (q (q (q (q (w 0xa1438b801b02ca 0x58633180770d6a 0x1d4437182c90add 0x45408c83c1081e) (w 0x2db448c83af07da 0x1e1c3b086a906e6 0x3340e385930b2a 0x1dc3e484b30602)) (q (w 0x18bc0a48a62822b 0x1d0414f83c50436 0x19d41b98055011e 0x1a1408a86671486) (w 0x12cc353827b0602 0x14943e485290452 0x59403b8ac902c2 0x1aac14287170036))) (q (q (w 0x15404d89dc80ab 0x15639780770e2e 0x19ac2a482d10b49 0xdba08ac11304ae) (w 0xdcc35d4149848a 0x1b643728537011e 0x3a414f86d503f2 0x7fc0ea82630386)) (q (w 0x11bc03b8055048a 0x1540a482850d8a 0x15400f805504fa 0x64a00fc0550a56) (w 0x2da02ac1af0246 0x1be4121818301e6 0x8c29c408f8046 0x82a091c01f01e7)))) (q (q (q (w 0x586150823700f2 0x21c0d782330cb5 0x4fc01e822300b6 0x11b437c80350f12) (w 0x7c09180d502c2 0x1c5c00d8164810f 0x1b941f986a882c7 0x1dc035830102c6)) (q (w 0x192c2f1873f0df2 0x37c08580870046 0x27e435a812302c2 0x5b41248aa5146e) (w 0x3ac0de834300ee 0x1aac00f82a10df2 0xc5c193856880d7 0x293c01180cb1132))) (q (q (w 0x166c51540878df2 0x2dc13a8a4f010e 0x1cba043c0230df2 0x5f4015406b80d6) (w 0x23c12480908197 0x1a82047c6f902e6 0x9140a4802b0416 0x1cc131402b8df2)) (q (w 0x1ce10581df00f2 0xae035802b003d 0x256c32d80710349 0xd40bf8009029e) (w 0x100c37c804f03f6 0x7c06a8789007a 0x275c46c807e80d7 0x7040dc859b0cb6))))) (q (q (q (q (w 0x100c03587ef045a 0x13c0fd8789007a 0x1ae00f80d50056 0x82c0c18021016d) (w 0x8c37c82430f12 0x1fe035801f00f3 0x11bc2568153171d 0x149410f820300ee)) (q (w 0x3ac10f81bd0112 0xac397808f0df2 0x7c03f80d700d6 0x196a00fc02b0a56) (w 0xb3419f805f09da 0x20bc3078811106a 0x13c00f8383043a 0xae12c853900a2))) (q (q (w 0x13c01581bf0cb5 0x14e416c80648057 0x196a032c549105e 0x1524032806b8076) (w 0xae00f804f0056 0x1963ad89170589 0x1fe20f837d0805 0x9bc568854900c9)) (q (w 0x13c133846d07a6 0x19600f807f006a 0x247c29c402b8056 0x2bba03fc56108ba) (w 0x8440c7808983e2 0x76c129833300fe 0x1dc10581eb0966 0x894443409188de)))) (q (q (q (w 0x48e1ab8205147a 0x24600f80910e5d 0x1eda0a4c05b0315 0x2dc40a9caef093a) (w 0x1dc0158149035e 0x7c13f83d300a2 0x54c52d41498122 0x17c01d4153803e)) (q (w 0xf4c0a4815382a6 0x7c03b805104fe 0x99a015c0910056 0xae048802b0486) (w 0x2462a482d9067d 0x1d3402f85eb0b7d 0x24441d9803b059a 0x24412c80990246))) (q (q (w 0x7c13f83570a72 0x14e2091c02b00ee 0x108c32d8205147a 0xea0a4c04f003e) (w 0x23400f865b0092 0x524015804f0132 0x293401f823e8093 0xfe0738aa5043e)) (q (w 0x1fc22e843903d1 0x14e448f803f0666 0x76c25982110496 0x29fc1dd407f88de) (w 0x5b41c5814d066e 0x294c048839b0e12 0x1fc1ab827b0a72 0x7c25989d903b6))))))) (q (q (q (q (q (q (w 0xac397824308de 0x2892024c0490246 0x8c203fc1d703a2 0x3a40a080a90872) (w 0x1e2c15c40918272 0x1d34510802e8153 0x29fc0d0883b00fa 0x1d41308a4d010a)) (q (w 0x2dc402d815d01d2 0x2b240388089031e 0x13c38b801b02ca 0x124015801f00ee) (w 0x39e32d802f8486 0x14404c827904b1 0x39445d412381b2 0x50441d82dd01da))) (q (q (w 0x45440c81a1149a 0x7c1e983570e9e 0xf4c091891102a6 0x49c073807106ae) (w 0x124015801f00a2 0x396017846d0486 0x224c055895f0e99 0x16c098821711a2)) (q (w 0x39c04483d3031e 0x7c017846d01ca 0x682015c0490056 0x138c22e84631076) (w 0x33c25981db07f6 0x1dc0db80310616 0x2c40618168805f 0xdc108404982ee)))) (q (q (q (w 0x1dc0ef84b303b6 0x6fa055c46f0cb6 0xac02780f104ee 0x249a055c0ab003e) (w 0x9c401780f106ea 0x11bc00f802b0156 0xccc2b0845c805f 0x2c610581eb0157)) (q (w 0x2c401f80ab0121 0x84418988090982 0x1dc25989d903b6 0x196c237801f0056) (w 0x19c404403f805e 0xfc00f802b01f2 0x246294802a80cf 0x1dc0448253031d))) (q (q (w 0x226437883628113 0x116c2a589048157 0xd5c0558add0e9a 0xac033802f0157) (w 0x246048803f003e 0x15440e6825b035d 0x9ec3a68433073a 0x76c126808913ca)) (q (w 0x24403b84b313b2 0x7c01583570126 0xfc00d802f08de 0x6e015852500ce) (w 0x354032402b81e6 0x3a2015c02b0036 0x4cc0aa82110a0a 0x6f422c8357047e))))) (q (q (q (q (w 0x3ac09e8203043e 0xbe0cb86f900ee 0x73c093808700d5 0x90c0478079005e) (w 0xac00d801f0df2 0x2e401b89aa8057 0x1e408e81df03d6 0x1f2425982290a4a)) (q (w 0x1dc015801b003e 0x354017808e806f 0x7c00d82a1006e 0xae40ad8456805f) (w 0x6f40e082ef02fe 0x7b4417860f1022 0x1e24292803d027e 0x2f437c81fb00f2))) (q (q (w 0xde015801b003e 0x49c04380ab0cb5 0x35c00f8023039e 0xac017801b01aa) (w 0x664139401b806e 0x18c53f81af021a 0xae03b80e90226 0x2740ae8a21114d)) (q (w 0x29fc0a081af08ba 0xd5c0cd883b033e 0x7240d08084805f 0x8440f1802f0136) (w 0x75407482150056 0x76c4ec81ff04c6 0x13c13e846f0a56 0x1dc00d801f048a)))) (q (q (q (w 0xdfc5b88a0e8057 0xde417806300aa 0xec2ab805f09d9 0x45c5688259006e) (w 0xd40e982630a6e 0x7c1ab801b048a 0xee29b801a806f 0x2dc4e9805f09dd)) (q (w 0x6c122811f0076 0xee00f83571222 0x13bc1048181022d 0xdc01d81e30a62) (w 0x7e00f83570036 0x6ba01bc52b0035 0xac397403b80c6 0x6c039865a8057))) (q (q (w 0x35c0fb403f8056 0x6c01f804f81c2 0x6c039801f0056 0xac00d804f0056) (w 0x77c4f4401b806e 0x1a1444086a8803f 0xde03b89e88057 0x201fc0ff02d1)) (q (w 0x198a027c1a301fe 0x1f44f086851066 0x14cc25f86a7009e 0x6140cc807f028e) (w 0x90400d811300aa 0x94c0f5820b00b2 0xdc11080a5013e 0x2cc2ca4055803e)))))) (q (q (q (q (q (w 0x1a1413580cd00cb 0x1fc0008105077a 0x4dc106823f034e 0x1a9c10886630912) (w 0x1da408786a880cf 0x6c43428663019a 0x7241068649144a 0x1c8c07f406b835e)) (q (w 0x1a14331883313c2 0x6a40cc807f048e 0x1a9c033844b00d6 0x904057831b0a66) (w 0x212c0f5820b00b2 0x884052809f04a6 0xdc00f801b00aa 0x94c0d7405593d2))) (q (q (w 0x4940bd4067844e 0x94c13481af015e 0x1ae01b805501ee 0x51c04f80a5007d) (w 0x6140cc807f049e 0x1540bb806b0356 0xfe01b801f0036 0x289408d812d0011)) (q (w 0x3dc10681350036 0x8d202ac03f006e 0x4d402a81af0286 0xdc01f801f00b6) (w 0x57c19f401f8036 0x46c16d8549091e 0x1aac2f18706807f 0x23fc2c886b70c92)))) (q (q (q (w 0x232c02c86b50cc6 0x1b7a02ac9f5090a 0x16e35b86ab125e 0x8ec0d781b500a9) (w 0x156028807708e2 0x1a44349876f0c89 0x1ce3cf848e80d7 0x1cc2728483067d)) (q (w 0x5444dc83050aae 0x1ce03b801b00be 0x6bc0da805500d5 0x14403b84710476) (w 0x13b202ac6a7053e 0x1541ab84210aae 0xfc12c853300e6 0x6c00f807708e2))) (q (q (w 0xdcc08782d280e7 0xb1c02d86cd0cb2 0x154331805f094a 0x8ec0d781b500d6) (w 0x14cc353829f00a2 0x155a02ac07708e2 0x2bbc276848310be 0x120c00b406b86ae)) (q (w 0xd5c035805f094a 0x964084807300aa 0x8ec0d7818b007e 0x7c03b84710036) (w 0xfc12c805700a2 0x7c00d823b035e 0x5e03b847100a2 0x5c024807113b9))))) (q (q (q (q (w 0x8f40d74017803e 0x6c00f820704a6 0x16c3534055802e 0x63c41689f480b7) (w 0x81c03380f704a6 0x15400b801b003e 0x219a00bc01b0a5a 0xef434280cd00ca)) (q (w 0x26401f8258803f 0x1dc23880170036 0x102412f4055806e 0x1c7407a837307e2) (w 0x16540598787017e 0x17e43380cd0b26 0x260c34583731289 0x11cc02f86890c8a))) (q (q (w 0x191c359405f8d4e 0x8141ab83171052 0xdcc1e1894480cb 0x19cc33386430cd2) (w 0x47c085806500be 0x8ec0d78071024e 0x14cc353876b00a2 0x96404e80e300aa)) (q (w 0xdc03b8471007e 0x1c7202fc0170036 0x165405987870f1a 0x1a1443380cd0b26) (w 0xd8a032c6a70dca 0x992033c0b50906 0x118c28d81a101fa 0x1ae1ab80670e9a)))) (q (q (q (w 0x17c03580650cc5 0x6bc12c80e3013a 0x1c411d803f0a66 0x49c028810b0036) (w 0x1dc238801701b2 0x96201fc055006e 0x2774071803100d2 0xdc01f804914de)) (q (w 0x6c29680170036 0x26404680088063 0x2404e804e806f 0x104057819900fe) (w 0x70c0318045035e 0x84c00b876b044e 0xd0201fc0310036 0x8bc0c3823512d6))) (q (q (w 0x72024c1e90272 0xa0c03e85d5018e 0x14cc04e86a7007e 0x66403f800914fe) (w 0x18c02281af0082 0x1ad40858227097e 0x84c01b81c30092 0xfe01880170036)) (q (w 0x2a2020c5330035 0x2c4c51280af041a 0x12401f87cb0912 0x6c10980370386) (w 0x2201fc031002e 0x26404680458426 0x36c022404f8036 0xfc4f4404581c6)))))))) (q (q (q (q (q (q (w 0x1561138164807f 0x2ce2022c0450035 0x211401781a10f46 0x26c1038357047a) (w 0x84c02080371592 0x16c00b80310036 0x1040228049053e 0x84c35a803700aa)) (q (w 0x6c018803f002e 0xde01d813a805f 0x4e427188450011 0xdc0c7806303de) (w 0x6c1098207044e 0x19c00f845c806f 0xa7c331805b06ae 0x2c4a00fc6a70216))) (q (q (w 0x7c117818713a2 0x13c01b85330386 0xfc00b82130d6a 0x7e017801b0062) (w 0x6c10981c30d91 0x14b400f8031002e 0x149c00d85350036 0x3ec29640178036)) (q (w 0x5c00d8051003f 0x1be40aa80f6805f 0x5c017802302ea 0x8e00d852d0036) (w 0x6c02882190011 0x7c00b80e101ae 0x5e00b801b0046 0x2de400dc11300d9)))) (q (q (q (w 0x1c0bb804b14de 0x8e58f8016803f 0x5a017cb0b002d 0x149c011403193c6) (w 0xee2998022806f 0x1aac1ab885d04a1 0x5c1e383c30c6a 0xcc324403f8d6a)) (q (w 0x189c015879715f2 0x2154059805d0b2a 0x25c3548373007e 0x5c01880130972) (w 0x33401b8023005e 0x1a14331803b0d4e 0xfb411c84528027 0xae20783bf0a9a))) (q (q (w 0x11c0d1866f0205 0xd6c1a687b50ed6 0x1ef45228a5905b6 0xce187864703e6) (w 0x191c0f980290c91 0x16442f1830f018a 0xa6353852711fe 0x2ddc171802b0d55)) (q (w 0x1e1c35b871d06e6 0x2cc2c985910bc6 0x1a9c47f8595019a 0x7439186dc8057) (w 0x1ccc35b86a90d6a 0x2cc1de802b0896 0x1e1c3b085270052 0x33447f85930b2a))))) (q (q (q (q (w 0xc4251803b0d4e 0x200ec0230026 0x16401180c50066 0x34435a40018076) (w 0xa635b86a90d56 0xdcc445819d0c91 0x80418086a90c4e 0x149c00080291072)) (q (w 0x16402e803b0d4e 0xc42518017003a 0x5c58580230026 0x79a000c6850cc6) (w 0x14d400040138626 0x600b84d90d5a 0x12c00f80cf14dd 0x6e067801a803b))) (q (q (w 0x5dc458822b02f1 0x6c5bc401f8002 0x1c0bb801f14de 0x6e000801d0002) (w 0x7606781451155 0x52c1bf803d004d 0xd40bb88d9058a 0x7e5bc8a6f13ba)) (q (w 0x40038053014d 0x235c00f4023819e 0x6c00e8023060a 0x29bc018828b06b6) (w 0x44c080401b8002 0xf0c174844e803b 0x1a1c0e586ab004a 0x16142ba81b30022)))) (q (q (q (w 0x178c27a84690bde 0x173c2e685af0bf2 0x3341b983af0baa 0xe2008c50b09ae) (w 0x2c02b81070106 0x6ec3cb81af00ea 0xd6c19c833f01c6 0x464008400b82ee)) (q (w 0x11a42f7806102ce 0x173c2cc85f909ea 0x2c16383af0baa 0x25400e86b70a16) (w 0x135c58586bf0012 0x20400b8685019a 0xd6c5578473065e 0x29bc5bc85270d6a))) (q (q (w 0x6c35483730516 0x14d400082c30062 0x1ab2005c017163e 0x276c26c86850a6a) (w 0xc041f685db0ec2 0xbb4354881b06e6 0x2ce41de8409084a 0x1ccc006846302f2)) (q (w 0xa2c1ad800b009a 0xb0c0038177002e 0x633180310002 0x88412781ad0251) (w 0x7d4004400783ca 0x56c453400b8002 0xafc1ef83e70356 0x69404b84490572)))))) (q (q (q (q (w 0x2840b7879b029e 0x624037838306fe 0xc6c051830f156a 0x44c2af400d94b2) (w 0xb6c1a682f08023 0xfc007401b8f3a 0xc435586a91642 0x3e00b84d709b2)) (q (w 0x149c3538017003a 0x634095401d8062 0x149c00e8028803f 0x1ab4353801709ae) (w 0xc4000800b001a 0x1abc01d801709b2 0x1b42006c01709ae 0x1364295853506de))) (q (q (w 0xa2006c00d002e 0x7607786a70a4e 0x1b1c3688aa10c75 0x1c05d8011003a) (w 0x1a9c0168343034a 0x30406980210bbe 0x2e54077834902e2 0xc0028a6b00f6)) (q (w 0x13640188001001a 0x2006c01709ae 0x354007401183c2 0x14cc353852701be) (w 0x1a9c0148001001a 0x3406a85270a66 0x1ab4000801709ae 0x2a62007c01709b2)))) (q (q (q (w 0x4403d800f0036 0x5c00680d701aa 0x22006c0310002 0x1bc2908adb003e) (w 0x9740b781710032 0x280c065400f82ee 0x3c06f852102b2 0x5c2006c001001a)) (q (w 0x115a007c19700de 0x14e4410815b13a6 0x484307816f03ba 0x2ad405180ad04aa) (w 0x34000831b061e 0x5412840118016 0x560068357002e 0x2dec35488130d69))) (q (q (w 0x664f086350d6e 0x1ac400a80110222 0xec35384d909a6 0x4006800f002e) (w 0x55c00c86a6801f 0x64402180bd0116 0x4006800b001e 0x3e21480128017)) (q (w 0x7140ee80c9054d 0x76400483a501ba 0x2c295800f04c6 0xbc0068001002e) (w 0x2c07780008017 0x177c1ab84fe801f 0x2c00b8527172a 0x8c00d0002))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1294451),(3,70728875755933253222948911),(5,84672596983923),(6,1835123),(7,118207835996275),(8,136899533668467),(11,46),(24,240),(27,249),(83,8670956120619963531379),(151,123705729687699),(240,10671579270),(263,36573843362474465589395478),(272,819748601005752435),(302,10738720907),(420,14362796167),(662,1892466),(668,1117019165787865203),(751,13959880839),(908,100615985512583),(1015,91819892490375),(1255,127007552954503),(1264,136351656902713),(1423,1884207),(1482,87421510402183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2535698 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (w 0x18fc1b983c7041d 0x124426986cb0dda 0xd5c2548539091e 0x30401085df0682) (w 0x1ec3f78b95014e 0x3400080170442 0x3c353800b000a 0x5c003801113c2)) (q (w 0x1c6400580050006 0x22001c0010016 0x6540b780d304ba 0x340008003025e) (w 0x14e2001c00103c2 0x273c19f82d90692 0xdc000800300f6 0x14b4006803106ae))) (w 0x17163e 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h95 h96 h97 h103 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2535698 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1082 18),(R Z2324 u111 111),Z3848⟩,⟨Z353,Z1428,Z2623,Z4030⟩,⟨Z613,Z1852,(R u123 Z2942 123),Z613⟩,⟨Z784,Z2102,Z3341,Z784⟩⟩,⟨⟨(R u65 Z129 65),Z1158,Z2357,Z3896⟩,⟨(R u65 Z441 65),Z1507,(R Z2699 u114 114),Z4062⟩,⟨Z646,(R u34 Z1917 34),(R Z3016 u114 114),Z646⟩,⟨(R Z824 u96 96),(R u98 Z2163 98),Z3496,(R Z824 u96 96)⟩⟩,⟨⟨(R u65 Z231 65),Z1235,Z2377,Z3938⟩,⟨Z512,(R u98 Z1736 98),Z2788,Z4120⟩,⟨Z666,(R (R (R u103 Z2010 103) u111 111) u119 119),(R (R Z3093 u59 59) u64 64),Z666⟩,⟨Z962,Z2228,Z3632,Z962⟩⟩,⟨⟨Z317,(R u82 Z1331 82),(R (R Z2484 u111 111) u128 128),Z3965⟩,⟨Z555,(R u34 Z1800 34),Z2898,Z4156⟩,⟨(R (R Z747 u31 31) u47 47),Z2053,Z3223,(R (R Z747 u31 31) u47 47)⟩,⟨Z1023,Z2267,Z3756,Z1023⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1107 82),Z2329,Z3860⟩,⟨Z399,(R (R Z1469 u31 31) u61 61),(R u123 Z2635 123),Z4040⟩,⟨Z617,(R u103 Z1882 103),Z2965,Z617⟩,⟨Z792,(R Z2114 u97 97),Z3439,Z792⟩⟩,⟨⟨Z176,(R (R Z1179 u95 95) u119 119),Z2362,Z3909⟩,⟨(R u65 Z449 65),Z1532,Z2745,(R (R Z4069 u32 32) u96 96)⟩,⟨Z651,(R u98 Z1938 98),(R u127 (R u123 Z3050 123) 127),Z651⟩,⟨(R u82 Z906 82),(R Z2192 u47 47),Z3574,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1268,Z2381,(R (R Z3946 u32 32) u96 96)⟩,⟨Z522,Z1766,(R Z2802 u114 114),Z4128⟩,⟨Z695,Z2031,(R u123 Z3101 123),Z695⟩,⟨(R u18 Z972 18),Z2239,Z3661,(R u18 Z972 18)⟩⟩,⟨⟨Z332,(R (R Z1363 u31 31) u59 59),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3972⟩,⟨Z561,(R u34 Z1812 34),(R (R Z2907 u119 119) u128 128),Z4160⟩,⟨Z751,Z2057,(R (R Z3227 u125 125) u128 128),Z751⟩,⟨Z1053,Z2273,Z3762,Z1053⟩⟩⟩,⟨⟨⟨Z113,(R u82 Z1115 82),Z2333,Z3868⟩,⟨Z404,Z1481,Z2647,Z4048⟩,⟨Z628,(R u103 Z1893 103),Z2997,Z628⟩,⟨Z807,(R u98 Z2145 98),Z3460,Z807⟩⟩,⟨⟨(R Z191 u66 66),Z1212,Z2367,Z3923⟩,⟨Z486,Z1536,(R (R Z2750 u119 119) u125 125),(R (R Z4075 u32 32) u96 96)⟩,⟨Z656,(R u103 Z1985 103),(R u127 (R u123 Z3057 123) 127),Z656⟩,⟨Z917,Z2200,Z3582,Z917⟩⟩,⟨⟨Z282,(R Z1286 u81 81),(R (R Z2458 u47 47) u64 64),Z3955⟩,⟨Z542,(R u103 Z1779 103),(R u63 (R u55 Z2811 55) 63),Z4135⟩,⟨Z715,(R u103 Z2042 103),(R Z3123 u128 128),Z715⟩,⟨(R u82 Z999 82),Z2254,Z3719,(R u82 Z999 82)⟩⟩,⟨⟨(R u103 Z336 103),(R u123 Z1387 123),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3978⟩,⟨Z565,(R u98 Z1829 98),Z2912,Z565⟩,⟨(R (R Z774 u95 95) u111 111),Z2070,Z3318,(R (R Z774 u95 95) u111 111)⟩,⟨Z1064,(R (R Z2299 u47 47) u61 61),Z3774,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1126,Z2343,Z3878⟩,⟨(R u1 Z417 1),(R (R Z1497 u95 95) u125 125),Z2690,Z4055⟩,⟨Z633,(R u34 Z1906 34),Z3010,Z633⟩,⟨Z814,(R u98 Z2154 98),Z3467,Z814⟩⟩,⟨⟨(R u1 Z212 1),Z1224,Z2371,Z3931⟩,⟨Z498,(R Z1552 u96 96),Z2781,Z4114⟩,⟨Z660,(R (R (R u103 Z2005 103) u111 111) u119 119),(R u123 Z3068 123),Z660⟩,⟨Z950,(R u123 Z2212 123),Z3595,Z950⟩⟩,⟨⟨Z300,(R u82 Z1323 82),Z2476,Z3959⟩,⟨Z546,(R u103 Z1790 103),(R u63 (R u55 Z2824 55) 63),Z4140⟩,⟨Z721,(R u103 Z2046 103),(R (R Z3200 u61 61) u64 64),Z721⟩,⟨(R u82 Z1009 82),Z2261,Z3735,(R u82 Z1009 82)⟩⟩,⟨⟨Z343,Z1404,(R u55 Z2601 55),Z4024⟩,⟨Z597,(R u98 Z1839 98),(R (R Z2935 u59 59) u61 61),Z597⟩,⟨Z778,Z2091,Z3328,Z778⟩,⟨(R Z1071 u81 81),Z2309,Z3835,(R Z1071 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1083 18),(R (R Z2325 u111 111) u125 125),Z3854⟩,⟨Z382,Z1436,(R u123 Z2628 123),Z4034⟩,⟨Z614,(R (R Z1875 u33 33) u39 39),(R u123 Z2952 123),Z614⟩,⟨Z786,Z2103,Z3349,Z786⟩⟩,⟨⟨(R u65 Z130 65),Z1161,Z2358,Z3897⟩,⟨(R u65 Z443 65),Z1508,Z2700,Z4063⟩,⟨Z647,(R u98 Z1932 98),(R Z3017 u114 114),Z647⟩,⟨(R Z827 u96 96),Z2166,Z3521,(R Z827 u96 96)⟩⟩,⟨⟨(R u65 Z232 65),Z1248,Z2378,Z3940⟩,⟨Z513,(R u98 Z1739 98),Z2793,Z4122⟩,⟨Z669,Z2011,(R (R Z3094 u59 59) u64 64),Z669⟩,⟨(R Z964 u81 81),Z2229,Z3639,(R Z964 u81 81)⟩⟩,⟨⟨Z328,(R u82 Z1332 82),(R (R Z2485 u111 111) u128 128),(R (R Z3966 u32 32) u96 96)⟩,⟨Z556,(R u34 Z1801 34),Z2901,Z4157⟩,⟨(R (R Z748 u31 31) u47 47),Z2054,(R (R Z3224 u125 125) u128 128),(R (R Z748 u31 31) u47 47)⟩,⟨(R Z1046 u17 17),Z2268,Z3758,(R Z1046 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1109 82),Z2330,Z3861⟩,⟨Z400,(R (R Z1470 u31 31) u61 61),Z2636,Z4041⟩,⟨Z618,Z1886,Z2966,Z618⟩,⟨Z795,(R Z2115 u97 97),Z3445,Z795⟩⟩,⟨⟨Z184,(R (R Z1180 u95 95) u119 119),Z2363,Z3913⟩,⟨(R u65 Z450 65),Z1533,(R (R Z2747 u119 119) u125 125),(R (R Z4070 u32 32) u96 96)⟩,⟨Z652,(R u98 Z1942 98),(R u127 (R u123 Z3051 123) 127),Z652⟩,⟨(R u82 Z907 82),(R (R Z2193 u47 47) u59 59),Z3575,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1273,Z2435,Z3950⟩,⟨Z529,(R (R Z1769 u33 33) u39 39),(R Z2804 u114 114),Z4129⟩,⟨Z700,(R u103 Z2039 103),(R u123 Z3105 123),Z700⟩,⟨(R u18 Z984 18),Z2242,Z3670,(R u18 Z984 18)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z1364 u31 31) u59 59),Z2525,Z3975⟩,⟨Z562,(R u98 Z1826 98),(R Z2908 u119 119),Z4161⟩,⟨Z755,Z2063,(R Z3228 u125 125),Z755⟩,⟨Z1057,Z2276,Z3763,Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1119 82),Z2339,Z3873⟩,⟨Z405,Z1490,Z2678,Z4049⟩,⟨Z630,(R u103 Z1894 103),Z3001,Z630⟩,⟨Z808,(R u98 Z2148 98),Z3462,Z808⟩⟩,⟨⟨(R u1 Z200 1),Z1214,Z2368,Z3924⟩,⟨Z488,Z1545,(R (R Z2752 u119 119) u125 125),(R (R Z4076 u32 32) u96 96)⟩,⟨Z657,(R u103 Z1988 103),(R u127 (R u123 Z3061 123) 127),Z657⟩,⟨Z934,(R u123 Z2204 123),Z3589,Z934⟩⟩,⟨⟨Z287,(R u18 Z1297 18),(R (R Z2459 u47 47) u64 64),Z3956⟩,⟨Z543,Z1780,(R u63 (R u55 Z2815 55) 63),Z4136⟩,⟨Z718,(R u103 Z2043 103),Z3177,Z718⟩,⟨(R u82 Z1000 82),Z2255,Z3722,(R u82 Z1000 82)⟩⟩,⟨⟨Z340,(R Z1388 u95 95),Z2594,Z3979⟩,⟨Z575,(R u98 Z1836 98),Z2922,Z575⟩,⟨(R (R Z775 u95 95) u111 111),Z2076,Z3321,(R (R Z775 u95 95) u111 111)⟩,⟨Z1065,(R (R Z2300 u47 47) u61 61),Z3816,Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1129,Z2344,Z3879⟩,⟨(R u65 Z434 65),(R Z1498 u125 125),Z2691,Z4056⟩,⟨Z634,(R u34 Z1910 34),(R Z3012 u114 114),Z634⟩,⟨Z816,(R u98 Z2157 98),Z3488,Z816⟩⟩,⟨⟨(R u1 Z213 1),Z1227,Z2374,Z3934⟩,⟨Z501,(R u34 Z1719 34),Z2782,Z4115⟩,⟨Z663,(R (R u103 Z2007 103) u119 119),Z3071,Z663⟩,⟨Z951,(R Z2218 u111 111),Z3596,Z951⟩⟩,⟨⟨Z305,(R u82 Z1325 82),Z2479,Z3960⟩,⟨Z547,(R u103 Z1791 103),Z2859,Z4153⟩,⟨Z722,(R u103 Z2047 103),(R (R Z3201 u61 61) u64 64),Z722⟩,⟨(R u82 Z1010 82),Z2262,Z3737,(R u82 Z1010 82)⟩⟩,⟨⟨(R u103 Z344 103),(R Z1420 u32 32),(R u55 Z2606 55),Z4025⟩,⟨Z598,(R u98 Z1840 98),(R (R Z2938 u59 59) u61 61),Z598⟩,⟨Z779,Z2094,Z3333,Z779⟩,⟨(R Z1072 u81 81),Z2311,Z3837,(R Z1072 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1094 18),(R (R Z2326 u111 111) u125 125),Z3858⟩,⟨Z387,(R Z1442 u96 96),(R u123 Z2629 123),(R (R Z4035 u32 32) u96 96)⟩,⟨Z615,(R u103 Z1880 103),(R u123 Z2953 123),Z615⟩,⟨Z788,Z2109,Z3357,Z788⟩⟩,⟨⟨(R Z167 u2 2),Z1167,Z2359,Z3902⟩,⟨(R u65 Z446 65),Z1509,(R u55 Z2704 55),Z4064⟩,⟨Z648,(R u98 Z1936 98),(R u127 (R u123 Z3045 123) 127),Z648⟩,⟨(R Z829 u96 96),Z2170,Z3525,(R Z829 u96 96)⟩⟩,⟨⟨(R u65 Z233 65),Z1262,Z2379,Z3944⟩,⟨Z518,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2794,Z4124⟩,⟨Z678,Z2026,(R (R Z3096 u59 59) u64 64),Z678⟩,⟨(R Z966 u81 81),Z2230,Z3641,(R Z966 u81 81)⟩⟩,⟨⟨(R u103 Z330 103),Z1337,(R (R Z2486 u111 111) u128 128),Z3970⟩,⟨Z557,(R u34 Z1810 34),Z2904,Z4158⟩,⟨(R (R Z749 u31 31) u47 47),Z2055,(R (R Z3225 u125 125) u128 128),(R (R Z749 u31 31) u47 47)⟩,⟨Z1051,Z2269,Z3759,Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1113 82),Z2331,Z3864⟩,⟨Z401,(R (R Z1471 u31 31) u61 61),(R u123 Z2640 123),Z4045⟩,⟨Z621,Z1887,(R Z2990 u50 50),Z621⟩,⟨Z804,(R Z2116 u97 97),Z3452,Z804⟩⟩,⟨⟨Z185,(R (R Z1181 u95 95) u119 119),Z2364,Z3918⟩,⟨(R u65 Z452 65),Z1534,(R (R Z2748 u119 119) u125 125),(R (R Z4073 u32 32) u96 96)⟩,⟨Z653,(R u98 Z1943 98),(R u127 (R u123 Z3055 123) 127),Z653⟩,⟨(R u82 Z910 82),(R (R Z2195 u47 47) u59 59),Z3578,(R u82 Z910 82)⟩⟩,⟨⟨Z262,Z1280,Z2446,Z3951⟩,⟨Z531,(R u103 Z1777 103),(R Z2805 u114 114),Z4131⟩,⟨Z701,(R u103 Z2040 103),(R u123 Z3106 123),Z701⟩,⟨(R u82 Z997 82),Z2250,Z3716,(R u82 Z997 82)⟩⟩,⟨⟨Z334,(R (R Z1366 u31 31) u59 59),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3976⟩,⟨Z563,(R u98 Z1827 98),(R (R Z2909 u119 119) u128 128),Z4163⟩,⟨Z761,Z2064,(R Z3229 u128 128),Z761⟩,⟨Z1058,(R (R Z2297 u47 47) u61 61),Z3764,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1120 82),Z2341,Z3874⟩,⟨Z406,(R (R Z1495 u95 95) u125 125),Z2679,(R (R Z4050 u32 32) u96 96)⟩,⟨Z631,Z1898,Z3003,Z631⟩,⟨Z810,(R u98 Z2151 98),Z3463,Z810⟩⟩,⟨⟨(R u1 Z205 1),Z1215,Z2369,(R (R Z3925 u32 32) u96 96)⟩,⟨Z489,Z1546,Z2753,(R (R Z4077 u32 32) u96 96)⟩,⟨Z658,(R u103 Z1991 103),(R u127 (R u123 Z3062 123) 127),Z658⟩,⟨Z948,(R u123 Z2210 123),Z3591,Z948⟩⟩,⟨⟨Z288,(R u82 Z1316 82),(R (R Z2460 u47 47) u64 64),Z3957⟩,⟨Z544,Z1781,(R u63 (R u55 Z2817 55) 63),Z4137⟩,⟨Z719,(R u103 Z2044 103),(R (R Z3198 u61 61) u64 64),Z719⟩,⟨(R u82 Z1007 82),Z2256,Z3724,(R u82 Z1007 82)⟩⟩,⟨⟨(R u103 Z341 103),Z1398,(R u55 Z2595 55),Z3980⟩,⟨Z588,(R u98 Z1837 98),(R (R Z2933 u59 59) u61 61),Z588⟩,⟨(R (R Z776 u95 95) u111 111),Z2080,Z3325,(R (R Z776 u95 95) u111 111)⟩,⟨Z1069,(R (R Z2302 u47 47) u61 61),Z3817,Z1069⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u55 Z1148 55),Z2345,Z3881⟩,⟨(R u65 Z437 65),(R (R Z1499 u95 95) u125 125),Z2692,Z4059⟩,⟨Z643,(R u34 Z1911 34),(R Z3013 u114 114),Z643⟩,⟨Z818,(R u98 Z2160 98),Z3489,Z818⟩⟩,⟨⟨(R u65 Z221 65),(R Z1229 u96 96),Z2375,Z3935⟩,⟨(R Z509 u66 66),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2783,Z4118⟩,⟨Z664,(R (R (R u103 Z2008 103) u111 111) u119 119),Z3087,Z664⟩,⟨Z960,Z2223,Z3613,Z960⟩⟩,⟨⟨Z308,(R u82 Z1328 82),(R (R Z2482 u111 111) u128 128),Z3963⟩,⟨Z550,(R Z1796 u97 97),(R u55 Z2865 55),Z4154⟩,⟨Z723,Z2051,Z3220,Z723⟩,⟨(R u82 Z1011 82),Z2265,Z3739,(R u82 Z1011 82)⟩⟩,⟨⟨(R u103 Z345 103),Z1423,(R u55 Z2607 55),Z4028⟩,⟨Z610,(R u98 Z1841 98),(R u123 Z2940 123),Z610⟩,⟨Z781,Z2096,Z3337,Z781⟩,⟨(R Z1074 u81 81),Z2320,Z3840,(R Z1074 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1103 82),(R (R Z2328 u111 111) u125 125),Z3859⟩,⟨Z395,Z1447,Z2630,Z4039⟩,⟨Z616,(R u103 Z1881 103),(R Z2963 u125 125),Z616⟩,⟨Z790,(R Z2112 u97 97),Z3437,Z790⟩⟩,⟨⟨Z172,(R (R Z1177 u95 95) u119 119),Z2361,(R (R Z3903 u32 32) u96 96)⟩,⟨(R u65 Z447 65),Z1510,Z2736,(R (R Z4068 u32 32) u96 96)⟩,⟨Z650,(R u98 Z1937 98),(R u127 (R u123 Z3049 123) 127),Z650⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2191 u47 47) u59 59),Z3572,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R u65 Z237 65),Z1267,Z2380,Z3945⟩,⟨Z519,Z1746,Z2795,Z4127⟩,⟨Z690,Z2029,(R u123 Z3099 123),Z690⟩,⟨(R Z967 u81 81),Z2233,Z3651,(R Z967 u81 81)⟩⟩,⟨⟨Z331,Z1341,Z2488,Z3971⟩,⟨Z560,(R u34 Z1811 34),(R (R Z2906 u119 119) u128 128),Z4159⟩,⟨(R (R Z750 u31 31) u47 47),Z2056,(R (R Z3226 u125 125) u128 128),(R (R Z750 u31 31) u47 47)⟩,⟨Z1052,Z2270,Z3760,Z1052⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1114 82),Z2332,Z3866⟩,⟨Z403,(R (R Z1473 u31 31) u61 61),(R Z2643 u119 119),Z4046⟩,⟨Z622,(R u103 Z1892 103),Z2992,Z622⟩,⟨Z805,(R u34 Z2135 34),Z3458,Z805⟩⟩,⟨⟨(R Z190 u66 66),Z1211,Z2365,Z3919⟩,⟨Z455,Z1535,(R Z2749 u119 119),(R (R Z4074 u32 32) u96 96)⟩,⟨Z654,(R u98 Z1948 98),(R u127 (R u123 Z3056 123) 127),Z654⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2196 u47 47) u59 59),Z3579,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z275,(R Z1285 u81 81),(R (R Z2456 u47 47) u64 64),Z3952⟩,⟨Z539,(R u103 Z1778 103),(R u63 (R u55 Z2808 55) 63),Z4132⟩,⟨Z713,(R u103 Z2041 103),Z3111,Z713⟩,⟨(R u82 Z998 82),Z2253,Z3718,(R u82 Z998 82)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z1367 u31 31) u59 59),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3977⟩,⟨Z564,(R u98 Z1828 98),(R (R Z2910 u119 119) u128 128),Z4167⟩,⟨(R (R Z773 u95 95) u111 111),Z2067,Z3317,(R (R Z773 u95 95) u111 111)⟩,⟨Z1063,(R Z2298 u47 47),Z3773,Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1121 82),Z2342,Z3875⟩,⟨(R u1 Z411 1),(R (R Z1496 u95 95) u125 125),Z2680,Z4054⟩,⟨Z632,(R Z1903 u97 97),Z3004,Z632⟩,⟨Z812,(R u98 Z2152 98),Z3465,Z812⟩⟩,⟨⟨(R u1 Z206 1),Z1218,Z2370,Z3929⟩,⟨Z497,(R Z1548 u96 96),(R Z2776 u50 50),(R (R Z4078 u32 32) u96 96)⟩,⟨Z659,(R u103 Z1997 103),(R u127 (R u123 Z3063 123) 127),Z659⟩,⟨Z949,Z2211,Z3593,Z949⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1319 82),Z2474,Z3958⟩,⟨Z545,(R u103 Z1789 103),(R u63 (R u55 Z2821 55) 63),Z4139⟩,⟨Z720,(R u103 Z2045 103),(R (R Z3199 u61 61) u64 64),Z720⟩,⟨(R u82 Z1008 82),Z2258,Z3733,(R u82 Z1008 82)⟩⟩,⟨⟨(R u103 Z342 103),Z1403,(R u55 Z2600 55),(R (R Z4019 u32 32) u96 96)⟩,⟨Z590,(R u98 Z1838 98),(R (R Z2934 u59 59) u61 61),Z590⟩,⟨Z777,Z2083,Z3327,Z777⟩,⟨(R Z1070 u81 81),Z2307,Z3833,(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1156,Z2356,Z3895⟩,⟨(R u65 Z440 65),Z1500,(R Z2697 u114 114),Z4060⟩,⟨Z645,(R u34 Z1916 34),(R Z3015 u114 114),Z645⟩,⟨Z821,(R u98 Z2161 98),Z3491,Z821⟩⟩,⟨⟨(R u65 Z227 65),(R Z1234 u96 96),Z2376,Z3936⟩,⟨(R Z510 u66 66),(R u98 Z1735 98),Z2787,Z4119⟩,⟨Z665,(R (R (R u103 Z2009 103) u111 111) u119 119),(R (R Z3092 u59 59) u64 64),Z665⟩,⟨Z961,Z2224,Z3620,Z961⟩⟩,⟨⟨Z314,(R u82 Z1329 82),(R Z2483 u111 111),Z3964⟩,⟨Z551,Z1799,Z2897,Z4155⟩,⟨Z724,Z2052,Z3222,Z724⟩,⟨(R u82 Z1012 82),Z2266,Z3741,(R u82 Z1012 82)⟩⟩,⟨⟨(R u103 Z346 103),Z1424,(R u55 Z2613 55),Z4029⟩,⟨Z612,Z1850,(R u123 Z2941 123),Z612⟩,⟨Z782,Z2097,Z3339,Z782⟩,⟨(R u18 Z1081 18),(R (R Z2323 u111 111) u125 125),Z3841,(R u18 Z1081 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
