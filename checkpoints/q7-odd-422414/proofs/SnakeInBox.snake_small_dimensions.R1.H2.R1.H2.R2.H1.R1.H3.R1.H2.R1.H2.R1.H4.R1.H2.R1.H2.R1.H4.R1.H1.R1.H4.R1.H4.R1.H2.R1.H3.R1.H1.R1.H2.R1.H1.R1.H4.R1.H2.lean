import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 548875) (lf 128655344107691) (lf 16309199059) (lf 3227973)) (node (lf 97317584773261) (lf 1482805) (lf 121510733389981) (lf 85771570872336)) (node (lf 50031738740763) (lf 103366643826858) (lf 1941613) (lf 12482723875)) (node (lf 88521357631641) (lf 14564270217) (lf 3482023) (lf 15435874371))) (node (node (lf 11342585993) (lf 11879686285) (lf 14832836821) (lf 3375457)) (node (lf 15944596496403) (lf 12416622741) (lf 133056343867619) (lf 86871619387416)) (node (lf 85835946946058649289785356) (lf 12684992669) (lf 134706483585203) (lf 11677728814)) (node (lf 1482925) (lf 6241755211) (lf 3490073) (lf 15369715802))) (node (node (lf 9887797121271134789642) (lf 96218677297294) (lf 1777753) (lf 3211625)) (node (lf 100615985504407) (lf 1515577) (lf 127008828350631) (lf 100066027552796)) (node (lf 1302559) (lf 1876173) (lf 1693419988130267224) (lf 126456051843126)) (node (lf 15503532199) (lf 8707854109071898132620) (lf 3162407) (lf 15705350250))) (node (node (lf 96217938927759) (lf 97318457409680) (lf 121510733373595) (lf 3342709)) (node (lf 119309428072601) (lf 101717040857256) (lf 128108608430249) (lf 100066161770526)) (node (lf 18144022437905) (lf 1892551) (lf 1941693) (lf 12483231802)) (node (lf 15637749927) (lf 62127843434569) (lf 3424567) (lf 16241328242)))) (node (node (node (lf 1368201) (lf 3020251149) (lf 1744981) (lf 3211591)) (node (lf 7674566190327676371080) (lf 4094107701) (lf 995415378645057692) (lf 102264245534736)) (node (lf 120409073885339) (lf 1548349) (lf 15906480301) (lf 14630469667)) (node (lf 88521290514584) (lf 50033081294923) (lf 3293449) (lf 983107))) (node (node (lf 92919001391241) (lf 26941189316623) (lf 16443416725) (lf 3490145)) (node (lf 10182981059645553156114) (lf 1499191) (lf 893029) (lf 10201071640)) (node (lf 103914654638235) (lf 1441187618913452064) (lf 134156727763122) (lf 128654538260526)) (node (lf 1368103) (lf 7315529805) (lf 3359007) (lf 133055537627226))) (node (node (lf 112161730035853) (lf 35737416622121) (lf 53332287234073) (lf 3309933)) (node (lf 12282175639) (lf 35737953558569) (lf 127558852591782) (lf 113260167282716)) (node (lf 1288046537603203086) (lf 56630151028807) (lf 13872496542763149099064) (lf 12214796342)) (node (lf 15503646887) (lf 1504246261309030414) (lf 3309867) (lf 16242221170))) (node (node (lf 13892837519) (lf 63225610018867) (lf 120960977551514) (lf 3449251)) (node (lf 7969822186296669536392) (lf 1531963) (lf 1925227) (lf 113260301500446)) (node (lf 53328528793617) (lf 4899528713) (lf 134156258083004) (lf 786496)) (node (lf 12416524425) (lf 62128917192781) (lf 3359035) (lf 12416524425)))) (node (node (node (lf 1630351) (lf 7315267629) (lf 7852499029) (lf 3440975)) (node (lf 7674638256168252833928) (lf 7852236853) (lf 1585320401323098144) (lf 119856431841296)) (node (lf 119859250954395) (lf 35738221977629) (lf 1657386792527921200) (lf 16241279011)) (node (lf 352291) (lf 120410416455883) (lf 3490065) (lf 15369617486))) (node (node (lf 1812062219) (lf 1360112928808026126) (lf 14564253847) (lf 3228003)) (node (lf 116560313385109) (lf 1396146124410372118) (lf 1941733) (lf 10201333784)) (node (lf 103914386186381) (lf 614467) (lf 66528306159669) (lf 102266795671606)) (node (lf 10846928735012546469922) (lf 14832738507) (lf 3490079) (lf 15435874400))) (node (node (lf 43433863553039) (lf 62125695688721) (lf 14564270233) (lf 3441009)) (node (lf 1499287) (lf 66524279136297) (lf 62129454243913) (lf 15369207836)) (node (lf 87971601793166) (lf 127007486189767) (lf 876635) (lf 119859250413626)) (node (lf 3825541159) (lf 936862535504150670) (lf 3457327) (lf 15435956326))) (node (node (lf 1187857) (lf 92487031319405306755432466) (lf 53332555817037) (lf 3162491)) (node (lf 17044376608779) (lf 3959840811) (lf 130307900334283) (lf 15369224222)) (node (lf 53328528777241) (lf 7047159881) (lf 3219847) (lf 15704342592)) (node (lf 1400875) (lf 114912858316945) (lf 3408193) (lf 1400875)))) (node (node (node (lf 891803995751956616) (lf 12684992683) (lf 14564368595) (lf 3391829)) (node (lf 1812127763) (lf 12685058227) (lf 63229100089443) (lf 9664593936)) (node (lf 51129237069837) (lf 103916399599773) (lf 7852679267) (lf 11677466670)) (node (lf 10773348927599370633250) (lf 119860593524939) (lf 3326229) (lf 133054732320846))) (node (node (lf 15944059559947) (lf 792729753094504590) (lf 14497235094) (lf 3424615)) (node (lf 30238650343447) (lf 101167352135830) (lf 1612345848116297766) (lf 133051108442136)) (node (lf 8117414157133615939732) (lf 1679561) (lf 16443662517) (lf 119858981978166)) (node (lf 11745435815) (lf 15906513101) (lf 3227941) (lf 983136))) (node (node (lf 43433863667727) (lf 62126769446929) (lf 51133398212635) (lf 3539313)) (node (lf 84628054252200188107210772) (lf 66524816023593) (lf 66528037642281) (lf 133051376877596)) (node (lf 18144022470681) (lf 15503794375) (lf 2007277) (lf 126456320278586)) (node (lf 7046832169) (lf 1712209) (lf 3277107) (lf 133056611369066))) (node (node (lf 82209907429036952849055752) (lf 133603213631667) (lf 12839352759550854397980) (lf 3342715)) (node (lf 32437673615379) (lf 103916399648939) (lf 129758144512202) (lf 133051511095326)) (node (lf 35736342700049) (lf 15638012103) (lf 3293443) (lf 13825065027)) (node (lf 129205167038635) (lf 114912791167120) (lf 3522881) (lf 129205167038635))))) (node (node (node (node (lf 1161964990027153418) (lf 128655344124075) (lf 133605361361107) (lf 3293509)) (node (lf 114909770817677) (lf 3825639475) (lf 14832853149) (lf 86871082516496)) (node (lf 85232590957988797898440714) (lf 103366643826842) (lf 13429720636300764741676) (lf 524323)) (node (lf 88521357631633) (lf 15638012041) (lf 3514795) (lf 15704342595))) (node (node (lf 13490069641) (lf 15906250925) (lf 16443449557) (lf 3408225)) (node (lf 29139004497941) (lf 16443187381) (lf 133056612303075) (lf 95667712540696)) (node (lf 85837127663781805736280084) (lf 851282596235411612) (lf 133605898215603) (lf 11677769774)) (node (lf 1876141) (lf 7315497035) (lf 3522841) (lf 126458467762266))) (node (node (lf 95118293082253) (lf 1450033) (lf 66526963769429) (lf 3342697)) (node (lf 10671562903) (lf 35737953558581) (lf 127558852821190) (lf 102265050841116)) (node (lf 1288047087694594070) (lf 1876181) (lf 1693419988130267192) (lf 128655075131446)) (node (lf 12282355879) (lf 1695823) (lf 3211559) (lf 917605))) (node (node (lf 113810124972175) (lf 97318457376912) (lf 120410684874907) (lf 3252619)) (node (lf 6789122479188201341064) (lf 101717040857240) (lf 128108541542600) (lf 102265185058846)) (node (lf 35736342749209) (lf 1646665) (lf 1810621) (lf 548928)) (node (lf 12416589993) (lf 62128917192783) (lf 3473719) (lf 12416589993)))) (node (node (node (lf 1630345) (lf 7315234859) (lf 6241853525) (lf 3162443)) (node (lf 7674638247921714299016) (lf 3825639445) (lf 53332555800657) (lf 9664200720)) (node (lf 120409073901723) (lf 35738222026805) (lf 1067481769849749676) (lf 786467)) (node (lf 88521290514576) (lf 58829174317131) (lf 3326217) (lf 119860592590926))) (node (node (lf 110511187435657) (lf 1360113478899417126) (lf 9003002018649834406036) (lf 3514795)) (node (lf 99516339658901) (lf 1396146674501828646) (lf 958565) (lf 10201096216)) (node (lf 121506840682651) (lf 1441187618913386528) (lf 133605831098546) (lf 11677859886)) (node (lf 30239724216359) (lf 5436448781) (lf 3408159) (lf 14630715482))) (node (node (lf 1171471) (lf 62125695688745) (lf 66526963769369) (lf 3342701)) (node (lf 12282224791) (lf 35737953558553) (lf 127008761233574) (lf 119857237147676)) (node (lf 88521357615255) (lf 1468216364308684866) (lf 942187) (lf 12482773050)) (node (lf 1035927981531660455) (lf 1504245711217672206) (lf 3326251) (lf 983141))) (node (node (lf 13892968591) (lf 63225475784723) (lf 120410617757850) (lf 3473785)) (node (lf 7969822190145161576584) (lf 4094124083) (lf 7315742795) (lf 119857371365406)) (node (lf 53330676293663) (lf 5973352521) (lf 3162371) (lf 827456)) (node (lf 15637881001) (lf 53331750395921) (lf 3277117) (lf 15637881001)))) (node (node (node (lf 1368215) (lf 7315365933) (lf 6241820693) (lf 3457359)) (node (lf 1543675923) (lf 7852171285) (lf 1585320401323032608) (lf 9664462864)) (node (lf 119859250970779) (lf 35738221912093) (lf 1657386792527724592) (lf 983075)) (node (lf 417827) (lf 129206509478091) (lf 3522833) (lf 126457662455886))) (node (node (lf 5033287691) (lf 97318524510375) (lf 14161600663) (lf 3309923)) (node (lf 116560313417877) (lf 101717107957927) (lf 2007269) (lf 126454038577176)) (node (lf 121506572230797) (lf 811075) (lf 13724918087124272316468) (lf 12214337590)) (node (lf 10847144907794660253730) (lf 15906480331) (lf 3522847) (lf 15704342624))) (node (node (lf 25840603750411) (lf 62126769446957) (lf 119311240331416) (lf 3457393)) (node (lf 1253401) (lf 66524279136281) (lf 62129454243881) (lf 126454307012636)) (node (lf 87971601760398) (lf 13893181639) (lf 876603) (lf 12483035194)) (node (lf 2751782921) (lf 114363102478478) (lf 3506479) (lf 133056342933606))) (node (node (lf 44532435656719) (lf 102816619602099) (lf 53332555816989) (lf 3187075)) (node (lf 32437673631771) (lf 3959840795) (lf 130307900334251) (lf 126454441230366)) (node (lf 35736342732817) (lf 5973286921) (lf 3227907) (lf 917568)) (node (lf 90068884532266470469812234) (lf 114912858284177) (lf 3440961) (lf 90068884532266470469812234)))) (node (node (node (lf 40133852274697) (lf 11611234445) (lf 14832804051) (lf 3211609)) (node (lf 3422740499) (lf 12148170901) (lf 106994141370980030466244642) (lf 133050571571216)) (node (lf 51131384569883) (lf 12685107373) (lf 7852679219) (lf 11677491246)) (node (lf 1417385) (lf 128656686547147) (lf 3211543) (lf 13825409102))) (node (node (lf 24740957888523) (lf 96768768688294) (lf 118761350283414) (lf 3457383)) (node (lf 30238650327059) (lf 828762948696850582) (lf 1612345848116068390) (lf 10201530392)) (node (lf 8117414157133615939724) (lf 1745097) (lf 16443416757) (lf 12214599734)) (node (lf 127005338443943) (lf 14027432077) (lf 3260709) (lf 15435874405))) (node (node (lf 10671497359) (lf 97318524526737) (lf 6241869851) (lf 3178869)) (node (lf 84628054252200188107210760) (lf 66524816023577) (lf 108807456308923179341512744) (lf 10469965852)) (node (lf 18144022470673) (lf 15503843527) (lf 2007261) (lf 128655343566906)) (node (lf 7046897705) (lf 53331750412365) (lf 3309875) (lf 15704457322))) (node (node (lf 88520417992845) (lf 102266796671155) (lf 14832853205) (lf 3416479)) (node (lf 50029859659795) (lf 103916399648923) (lf 129758144512170) (lf 10604183582)) (node (lf 53328528744465) (lf 14564335817) (lf 3326211) (lf 14630469699)) (node (lf 129205167055019) (lf 114912656949392) (lf 3547567) (lf 129205167055019))))) (node (node (node (node (lf 1171593) (lf 3288703019) (lf 16309248211) (lf 3342661)) (node (lf 114910844690577) (lf 4094074931) (lf 14832803997) (lf 95667175669776)) (node (lf 102815008792731) (lf 103366643761306) (lf 15906726093) (lf 548899)) (node (lf 88521357598865) (lf 8560262142083443769480) (lf 3547567) (lf 917571))) (node (node (lf 11342651529) (lf 8707709976289488486540) (lf 14564368533) (lf 3440993)) (node (lf 46731190542357) (lf 16443220149) (lf 827491) (lf 100065759117336)) (node (lf 85837127663781805736280076) (lf 35738222010417) (lf 134156727894226) (lf 15369355310)) (node (lf 1876149) (lf 5167996941) (lf 3244315) (lf 128657491050586))) (node (node (lf 112710479126669) (lf 35737416622125) (lf 66526426865689) (lf 3178861)) (node (lf 12282175639) (lf 31339772813337) (lf 127558852821158) (lf 10469507100)) (node (lf 1288047087694594062) (lf 125358554317000) (lf 1693419988130136120) (lf 12214730806)) (node (lf 127005875364007) (lf 1504246261309063238) (lf 3162411) (lf 1876080))) (node (node (lf 113811198713999) (lf 97318323159184) (lf 120960977617098) (lf 3375481)) (node (lf 7969714099905612644488) (lf 101717040758936) (lf 128108541542568) (lf 10603724830)) (node (lf 53328528793625) (lf 5973286983) (lf 16443613373) (lf 13825065024)) (node (lf 11879653513) (lf 53331750412305) (lf 3506487) (lf 11879653513)))) (node (node (node (lf 1237135) (lf 4094042157) (lf 7852466261) (lf 3342667)) (node (lf 7674638256168252850316) (lf 7852204085) (lf 53332287299617) (lf 9664225296)) (node (lf 102265185861787) (lf 35738222026797) (lf 62129454063665) (lf 15704342563)) (node (lf 88521156264080) (lf 43435877294091) (lf 3293453) (lf 13825212494))) (node (node (lf 110512261177481) (lf 1360113478899417102) (lf 14564352199) (lf 3539297)) (node (lf 117108525703317) (lf 1396146674501828630) (lf 1876195) (lf 113259898847256)) (node (lf 86322065875085) (lf 1441187618644951072) (lf 2007157) (lf 133052584837166)) (node (lf 56628003282983) (lf 7315628109) (lf 3440927) (lf 827488))) (node (node (lf 25840603766799) (lf 35737416622097) (lf 12691900403601361141784) (lf 3285391)) (node (lf 1302679) (lf 66524816023607) (lf 1908841) (lf 10469769244)) (node (lf 88521357582479) (lf 1468229558448218178) (lf 942171) (lf 12482797626)) (node (lf 1384489) (lf 114912858300615) (lf 3359023) (lf 1876088))) (node (node (lf 113811198828687) (lf 63225878470707) (lf 1810525) (lf 3506553)) (node (lf 1269787) (lf 4094124075) (lf 7315742763) (lf 10603986974)) (node (lf 18143888220177) (lf 7047094345) (lf 3187075) (lf 1876032)) (node (lf 15637749897) (lf 62128917192777) (lf 3350935) (lf 15637749897)))) (node (node (node (lf 1630359) (lf 7315234829) (lf 7852433429) (lf 3490127)) (node (lf 1812111379) (lf 93091568025198314593337364) (lf 1585320401054597152) (lf 126453501706256)) (node (lf 1286173) (lf 11658617006051033448476) (lf 1657386792259289136) (lf 100067235512366)) (node (lf 811043) (lf 129207314784459) (lf 3391763) (lf 128656685744206))) (node (node (lf 2885902347) (lf 97318524510351) (lf 14497235142) (lf 3342691)) (node (lf 1237015) (lf 100617327796375) (lf 1892455) (lf 128653061865496)) (node (lf 121506572181645) (lf 696397) (lf 13724904574675183108148) (lf 12214362166)) (node (lf 10847144912192706764834) (lf 13758980237) (lf 3178789) (lf 917600))) (node (node (lf 43432789794827) (lf 35737416572945) (lf 1794139) (lf 3482023)) (node (lf 48930482233367) (lf 35737953542169) (lf 66527500755017) (lf 128653330300956)) (node (lf 87421510402190) (lf 15503794375) (lf 745531) (lf 12483076154)) (node (lf 3825606697) (lf 114363102445710) (lf 3522863) (lf 15436021862))) (node (node (lf 82209907429036952849072140) (lf 133602945179827) (lf 53332555767837) (lf 3219847)) (node (lf 50029859676187) (lf 3959775259) (lf 130307900137643) (lf 128653464518686)) (node (lf 53328528777233) (lf 14027399367) (lf 3260675) (lf 16241279040)) (node (lf 102816082665643) (lf 114912791199944) (lf 3473729) (lf 102816082665643)))) (node (node (node (lf 1188989886728962057) (lf 15906218155) (lf 16443416787) (lf 3244381)) (node (lf 3422773267) (lf 16443154611) (lf 133606435250403) (lf 9664659472)) (node (lf 51129237020685) (lf 12685107357) (lf 134706483716307) (lf 113261375242286)) (node (lf 1482921) (lf 128657491853515) (lf 3375385) (lf 14630518874))) (node (node (lf 24740957921293) (lf 96768768688270) (lf 14497136790) (lf 3506535)) (node (lf 1252030384833749010) (lf 101167352037526) (lf 1612345298024710182) (lf 86871887822876)) (node (lf 8117414155484147122316) (lf 1876169) (lf 1103514964915290292) (lf 12214640694)) (node (lf 12282306727) (lf 15906611405) (lf 3309861) (lf 15436914790))) (node (node (lf 11745239183) (lf 97318524493969) (lf 6107521051) (lf 3277173)) (node (lf 119309428007061) (lf 101717107974297) (lf 108807751456828358694338600) (lf 10603487262)) (node (lf 35736342749213) (lf 1695943) (lf 2007229) (lf 12483166266)) (node (lf 11879653543) (lf 62127843434573) (lf 3424565) (lf 16241279088))) (node (node (lf 114909770817679) (lf 133053122248883) (lf 121510733455517) (lf 3383707)) (node (lf 32437673615371) (lf 103916399583387) (lf 129758144315562) (lf 11677319203)) (node (lf 53330676293657) (lf 15638077641) (lf 3350935) (lf 786499)) (node (lf 102266259734699) (lf 1728595) (lf 3178821) (lf 102266259734699))))) (node (node (node (node (lf 1237129) (lf 4094009387) (lf 133055538430163) (lf 3162439)) (node (lf 6493974569610265067656) (lf 7852171315) (lf 14832738461) (lf 100065222246416)) (node (lf 120407194837147) (lf 102816283967642) (lf 15906726061) (lf 13825064995)) (node (lf 88521223381137) (lf 1663051) (lf 3383707) (lf 16241279043))) (node (node (lf 13490266249) (lf 1433647) (lf 16443482325) (lf 3473761)) (node (lf 10182981059645284720658) (lf 16443154581) (lf 860261) (lf 102264782405656)) (node (lf 88521223397525) (lf 1441187618913452080) (lf 134156727894194) (lf 126455514972206)) (node (lf 125356406571176) (lf 6241787981) (lf 3391773) (lf 14630649946))) (node (node (lf 112161729937549) (lf 62125695688749) (lf 66526963769417) (lf 3244397)) (node (lf 1253527) (lf 66524279136309) (lf 1044962122311188646) (lf 10469531676)) (node (lf 1288047087694561294) (lf 1630279) (lf 1693419987324829752) (lf 133053121708086)) (node (lf 15503581351) (lf 1504246261309063182) (lf 3244331) (lf 16241279077))) (node (node (lf 11745353871) (lf 1466419) (lf 120960977617050) (lf 3424633)) (node (lf 7969822190145161576596) (lf 101716906541208) (lf 128108407095464) (lf 10603749406)) (node (lf 35736342749201) (lf 7047028807) (lf 16443482301) (lf 14630469696)) (node (lf 15637815465) (lf 62127843434513) (lf 3522871) (lf 15637815465)))) (node (node (node (lf 1368207) (lf 3288702989) (lf 5973385237) (lf 3359055)) (node (lf 7674638256168252850312) (lf 4094074901) (lf 1585320401323098192) (lf 113259361976336)) (node (lf 119857371906203) (lf 35738222026781) (lf 1657386792527921232) (lf 917539)) (node (lf 319523) (lf 99740291233316286277107722) (lf 3457297) (lf 13825253454))) (node (node (lf 2885787659) (lf 1360113478899384334) (lf 14564352151) (lf 3162467)) (node (lf 117110136348821) (lf 1396146674501730326) (lf 1908965) (lf 119856968712216)) (node (lf 103914386186389) (lf 581699) (lf 66528306159701) (lf 11677925422)) (node (lf 56628540203047) (lf 14027432139) (lf 3473695) (lf 1876064))) (node (node (lf 43432789811215) (lf 62126769446959) (lf 14564368537) (lf 3375473)) (node (lf 12282224791) (lf 31339772715033) (lf 66528037642343) (lf 10469810204)) (node (lf 87971601793174) (lf 13893181639) (lf 942139) (lf 113262180548666)) (node (lf 3288670247) (lf 114363102478534) (lf 3440943) (lf 128658296356966))) (node (node (lf 927837191354318991) (lf 63225610002451) (lf 53332555817045) (lf 3539321)) (node (lf 17044376608787) (lf 4094124059) (lf 7181262891) (lf 10604027934)) (node (lf 35736342732825) (lf 5436416009) (lf 3195139) (lf 15435874368)) (node (lf 8560118009301034123400) (lf 62128917192721) (lf 3375425) (lf 8560118009301034123400)))) (node (node (node (lf 1630375) (lf 11879686315) (lf 102762974726248130400632852) (lf 3539279)) (node (lf 3422724115) (lf 12416622771) (lf 1859683) (lf 128652524994576)) (node (lf 33537051025429) (lf 12685107381) (lf 1990771) (lf 102266258800686)) (node (lf 434221) (lf 129207314800843) (lf 3293461) (lf 13825343566))) (node (node (lf 5033517067) (lf 97318524477583) (lf 118761350283414) (lf 3359079)) (node (lf 17044108140563) (lf 101167352135846) (lf 1612345848116297798) (lf 10201464856)) (node (lf 8117288054694580748428) (lf 11953940565911115726914) (lf 16443662549) (lf 113261912113206)) (node (lf 100617059377319) (lf 14832771277) (lf 3195173) (lf 16241279072))) (node (node (lf 43433863536651) (lf 62126769446953) (lf 6241869899) (lf 3506545)) (node (lf 31337759301641) (lf 66524816023605) (lf 66528037642313) (lf 10469900316)) (node (lf 1318945) (lf 1646791) (lf 1702423338423107642) (lf 15369453626)) (node (lf 3288670217) (lf 113813011087502) (lf 3162419) (lf 15704391786))) (node (node (lf 82209907429036952849072136) (lf 133603213615283) (lf 53332555702301) (lf 3244411)) (node (lf 50031738724379) (lf 11584825526706189451290) (lf 129207851638955) (lf 10604118046)) (node (lf 53330676293661) (lf 14564270279) (lf 3285391) (lf 983104)) (node (lf 129204361732267) (lf 114912791199888) (lf 3506497) (lf 129204361732267)))) (node (node (node (lf 10268844169) (lf 12685025453) (lf 14295916693) (lf 3318163)) (node (lf 82814444134824463330082835) (lf 12685090997) (lf 128658297356515) (lf 85772107743256)) (node (lf 51131384569877) (lf 12685058205) (lf 134706483716275) (lf 119858445107246)) (node (lf 1876137) (lf 1679437) (lf 3424537) (lf 14630559834))) (node (node (lf 42333143965709) (lf 96768768655502) (lf 14094483606) (lf 3539303)) (node (lf 10671562903) (lf 100617260679318) (lf 128108608643271) (lf 95667980976156)) (node (lf 8117414157133615890572) (lf 1745101) (lf 66527500640313) (lf 15369420854)) (node (lf 127005875314855) (lf 14832738445) (lf 3326245) (lf 15704342629))) (node (node (lf 13892722831) (lf 97318457409704) (lf 121510733439179) (lf 3309941)) (node (lf 119307817394313) (lf 101717107875993) (lf 108807751488355205353373736) (lf 95668115193886)) (node (lf 53328528793629) (lf 15503843527) (lf 1941725) (lf 133053390143546)) (node (lf 12416524455) (lf 53331750412361) (lf 3359031) (lf 983152))) (node (node (lf 114910844559503) (lf 133053390684339) (lf 14832853197) (lf 83572547584016)) (node (lf 50029859659787) (lf 102816351084699) (lf 129207784521898) (lf 12214255651)) (node (lf 53330676293649) (lf 15638143177) (lf 3449251) (lf 827459)) (node (lf 128654538801323) (lf 14698586323) (lf 3195205) (lf 128654538801323))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x140a3f1c4050869 0x96438c47e58952 0x93c34547e784a2 0x140a3f4c7e70d0a) (w 0x1fae28785150422 0x1faa3f6c3e30789 0xd123f5c50f0952 0xf541c987ef86f6)) (q (w 0xdd41e947f187ae 0x31c21e47f387ae 0xe4c1a2834f0feb 0x1fe63f485148fef) (w 0x18da3fdc04d0459 0x1ffe2f787fd8cfa 0x17bc400c67d0b51 0x173a402c1431007))) (q (q (w 0x202631c88078cd2 0x133c3dc480b8456 0x112c359480d8f62 0x17ba408c4cf101f) (w 0x112c35b48138cfa 0x50a40ac7df0f6a 0x1bec3b0816b0202 0xfc41e948178f56)) (q (w 0x17e240dc0651033 0x207619685f98b0a 0x203e3ea880f0f61 0x16c419685830bed) (w 0x20860768302903f 0x161c2d48143102e 0xb2c12c832d0bde 0x1bec35d869d02d6)))) (q (q (q (w 0x19a433348178e92 0x150c412c5f31047 0xb3412c832d104f 0x1a84352867f02d6) (w 0x20a640b84cf0896 0x20ae33386690ca1 0x9642a1882d8a2a 0x1cec349880d059a)) (q (w 0xf641f988290f72 0x33426583d5101e 0x205400980d1001a 0x13e41c987f7068a) (w 0x10f4290851d016a 0x11041ae87e3086a 0x15742ac852d0966 0x96419648298a6e))) (q (q (w 0x1bb41f981630d26 0x20be00680cd07aa 0xd12418c1010ea5 0x114a419c393105e) (w 0x147421a883586f6 0x14dc2ac84f9079e 0xd1416d882e906f 0x130a417c4b30726)) (q (w 0x13344068839893a 0x3421e483b8f6a 0xdfc41fc3d5107b 0x1fa4116484186fa) (w 0x12c035805f0e42 0x7c4417843d0fe2 0x17343da855909f6 0x15fc2f986650b0e))))) (q (q (q (q (w 0x14b441d85490cce 0x1ee441486b105b6 0x20be41b84b30a6e 0x20bc28e8833087d) (w 0x1524333857f0be6 0x12cc35882db106e 0x1ed441485370a5a 0x10fa417c83b0f72)) (q (w 0x11441a24833818e 0x13e41c987f71077 0x156425988330a3a 0x19f42e647f78a6e) (w 0x150411686651087 0x211635986a3099e 0x8b42a484cf0e4d 0x161c2bf85cd0cce))) (q (q (w 0xb6c19685ef0be6 0x205a422c84502fa 0x1d2437d86bb0172 0x1992422c7e9108a) (w 0x15140a388479002 0x1adc16680b902d6 0x21143ef87450dee 0x17c034800f057e)) (q (w 0x1fc4217804b00d6 0x1892422c52d0966 0x1254424c6670cd2 0x5ac426c5451097) (w 0x1f7c3a286f7059a 0x21460b58494909f 0x1a0c26782590a29 0x189432888510de6)))) (q (q (q (w 0x133c16d854890a7 0x15022a4c6f30d42 0x4043ac4855899e 0x3b418188550f46) (w 0x18842c385a90286 0x199c2a4816b10a2 0x213c40b88530afe 0x3341c283d907e6)) (q (w 0x10f405a800701a2 0x15742968521108a 0x130c1cb882f1052 0x14dc1c983451082) (w 0x7c43fb88370966 0x1fc22a4c55909f6 0x1fc621a843f001a 0x152629b84b30a92))) (q (q (w 0x51c40bc8010c41 0x1b7a417c8511053 0x214428a8065049e 0x15fc312865110a6) (w 0x20de26788550cce 0x21163d585550ec1 0x213e37585550dc5 0x1fc242bc67d0cc9)) (q (w 0x14dc25985490a3a 0x15fc33385448a93 0x214c41188548fe3 0x21663fe866490a7) (w 0x216e2678855096e 0x1d722f4c67d0bd1 0x1d6242ec7a70aaa 0x16f242fc7a30aaa)))))) (q (q (q (q (q (w 0x21860cc86030c3e 0x160431d4863866e 0x15261ae85488c77 0x177a409c8130b99) (w 0xe5c232485790ae 0xf64225885090cb 0x33c1e786b50dea 0xf5a433c4330192)) (q (w 0x6a425d8347001e 0x51a434c4cf057e 0x1ad437a804b02fa 0x10cc06480cf07ae) (w 0x16a431b8869016a 0x150c16082b88b53 0x161c310866510ce 0x139a2d4c4cf0b52))) (q (q (w 0x130c1e781bf06fa 0x16a43e7835b0996 0x1f6c3eb852d0966 0x78427345a98f66) (w 0x130c1e7837d10cf 0x1fe2434c35b0996 0xf3c02f806b07b2 0x15fc328835d07ae)) (q (w 0x1d0c16685430cce 0x133c296852b0b52 0x12cc43487cf0fb6 0x20da2d4c5490fae) (w 0xdec22980c307b2 0x10fc1eb83cf0882 0x3243a14837886a 0x112c16684390d6a)))) (q (q (q (w 0x133c42a85430882 0x1bd40b5849090d7 0xcdc031844308de 0xfbc1f683d30d2e) (w 0x17f432287eb07b2 0x12dc24d862f0ada 0x15fc31b86250ca2 0x21ac33286670b0e)) (q (w 0xd1c1a78345073e 0x14b42d48521106e 0x1e0c38685370a2e 0x1f6c26787b30f7e) (w 0x1f5c25988690f9e 0x101423245a98a92 0x156c2d487a50fd7 0xebc3f745a98a92))) (q (q (w 0x34434c3d5106f 0xd74435c435087e 0x21b62d485370966 0x11041f788530f9d) (w 0x3c21e86970996 0xf54006805f00d2 0x19f43274853875e 0xd74429839c90df)) (q (w 0x14b42d4886d080a 0x15243d987db0fae 0x1bd40bf882e8b53 0x114c1f880c30d2e) (w 0x12c1ec837b068a 0x2d443583d7079e 0xd6c21a843f0882 0x1ecc2d4849f0a3a))))) (q (q (q (q (w 0x152629b84b30a92 0xfc42d4c3f30689 0x16ce2c285b2905f 0xf5c1ea83930b51) (w 0x198c32345a980be 0x21ae28185b910a7 0xcdc28188530c01 0x1646315859090a7)) (q (w 0x7ec120486d8cae 0x21ce0d7822a90e3 0x13e243ac2790571 0xe5c43bc4650a3a) (w 0xc0243cc55b0ab2 0x93c196487b84f2 0x1e9c23986d690fb 0x174432a85ae90ff))) (q (q (w 0x220e2aa874a9103 0x22161f7817b0929 0x189444285a90d15 0x112c42a86670afe) (w 0x1fdc26186a90ede 0xe4c1a2834f1082 0x156429684b309f2 0x1dc43bb87730a6e)) (q (w 0x220a2d4c5490ed2 0xf3a3fbc4f70602 0x8fa3fbc7f7105e 0x90c3f386e500da) (w 0xfbc24a851502d2 0x12e40d487f70d16 0x15fc31b86250ca2 0x199433383470b0e)))) (q (q (q (w 0x14b4259885510b6 0x10d23f3c4cf092e 0x1dbc3f3844106ba 0x16a424e851d0a3e) (w 0x1dcc3bb88790ece 0x15742a487690ee2 0x154c3a845498a6e 0x4040a245a98aa2)) (q (w 0x1fde43483d68fcf 0x1a4a3fcc4cf0ff1 0x1452420c16b02ce 0xcb424a853f8a7e) (w 0x21a62f786210c9e 0x1e8a43cc1c70991 0x19cc2eb488386b6 0x221e06781548baf))) (q (q (w 0x1442444c2cd0555 0x10f2445c24b09b2 0x18da446c37506f6 0x1442447c50f10de) (w 0x512448c5471056 0xc2441048939102 0x17bc2d78329028a 0x17342e885870b02)) (q (w 0x59405c81468b9b 0x225e2e7822e912b 0x1b2c36483970da9 0x16042e8822e9133) (w 0x22760a385af1137 0x51a44fc1c50989 0x1d2a450c32b1006 0x186c22648a3863a))))))) (q (q (q (q (q (q (w 0x30c0a7444d8ae2 0x186e31586288ae3 0x229e24988a58bee 0x1852309c6550c25) (w 0x22a62e986158c56 0x124a2bfc57f0bc1 0x6042b848ab902e 0x229e453832a915b)) (q (w 0x11a2457c35b079d 0x20ea458c47f0722 0x16042e8483b889e 0x226e44d85f48ba3) (w 0x1512459c67d0bbd 0x22cc2f748b5904a 0x179245cc2af116f 0x22ee2d882af0b06))) (q (q (w 0x196245ec57f0b59 0x175245fc5150b0a 0x71415f45858b0a 0x230e23f83449183) (w 0x1ee22c1c5830b61 0x16c639d8769059a 0x1762462c06d02a9 0x15de2dd82710aee)) (q (w 0x16fa463c5fd066d 0x21822bec1990afa 0x149a145c3370516 0x218625685bf8966) (w 0x232611788430c41 0x552465c8a50655 0x7ec11d48cd8216 0x161c30783c8919f)))) (q (q (q (w 0x234e0fd84fc91a3 0x662468c8d10c41 0x127427d486b90d6 0x235e44d832a91ab) (w 0x188446cc67d0c1d 0x23761a783d491b7 0xf2446fc6130b5d 0x178640385e091c3)) (q (w 0x113619b844d0bfd 0x16a43ad85550f49 0x238e3348610900f 0x902472c1c50991) (w 0xc3c3af48e7838a 0x133c25d48e98db2 0x23b640f814691d7 0x194a477c29b0165))) (q (q (w 0x23ce28a88f18b02 0x23d6287882b0a8d 0xb8a47bc35f07a9 0xcb2171c2e5033a) (w 0xd741ea42e5849a 0x23ee0c0814e91f3 0x23f60cd81a105c1 0x1e8a47fc35d0031)) (q (w 0xd12480c739035e 0x99c180490387fe 0xf5a483c1f1120b 0x7ac1c2490986ba) (w 0x24361ec83d49217 0x243e14b829f0605 0x8c2488c10b02a1 0x19cc2b549138bc2))))) (q (q (q (q (w 0x66400185b5122b 0x24662978544922f 0xcaa48dc44b0a89 0x204c195491d8bde) (w 0x15ac001491f845a 0x177c156456b8ada 0x541ea456d8b0e 0x177e10b82008b0f)) (q (w 0x248616582cd0d75 0x248e38a82cd0e31 0x7f2492c10b08cd 0x13e2493c10900d6) (w 0xb4c48d4929872e 0x24ae0d784bc9237 0x54a250c4ad0941 0x140427d492d80d2))) (q (q (w 0xf5a498c1f1125f 0xb341964933872e 0xfbc1288514926b 0x24e62678546926f) (w 0x1454307c86f0c1d 0x16062c085f490df 0x8f249dc017047d 0x79447f493d83f6)) (q (w 0x160432948ff83ba 0x1b92329c32d0b03 0x11ec461493f859a 0x14f24a0c4651187) (w 0x22dc15649438846 0x8f24a3c329128b 0x8f24a4c219043e 0x14b42a2494b83ba)))) (q (q (q (w 0x182e339860a929b 0x1a624a7c4cd0a8d 0x93c4a8c72b049a 0x1fa44a84953844e) (w 0x2556169877692a3 0x11aa4abc34f0879 0x19a431c4959880a 0x25761ad83d692b7)) (q (w 0x4c4afc017087d 0x258e210834492c3 0xf424b2c06d07a5 0x1d924b3c00f002e) (w 0x5c21e496980d2 0x25b61bb843892d7 0x9924b7c3b108cd 0x118c21f49718342))) (q (q (w 0xb4c15e873292e7 0xd7421f49758582 0x25e60cd82e692ef 0x986131819b04c1) (w 0x150a131c39107a1 0x1b41eb497b8a5a 0x175645f85d492fb 0x17f245fc6510a29)) (q (w 0x245619b8003122a 0xafa4bfc4970a4d 0xb0415b498184f2 0xc1a4c2c1a91307) (w 0x12b424f498784f2 0x67c0168344893f 0x232e4658490805b 0x195a4c4c3ef0929)))))) (q (q (q (q (q (w 0x101421c498b8c56 0x11fc1ca8468931b 0x264641d87f4931f 0x100c23384270a49) (w 0x26561cb83ce9327 0xcb24b6c96d087d 0x265e15688b7916e 0x1c544ccc04d0d0d)) (q (w 0x15de2bb81989337 0x1e9a4cec2870a36 0x153c2aa87dd080a 0xedc1df808a933f) (w 0x25be4b7846a877f 0x13224d0c2790a55 0x11924d1c37d06ea 0x22f40a349a58736))) (q (q (w 0x148429e49a7855a 0x22d419449a9853a 0x26ae0858302916b 0x42c23584f7060d) (w 0xa741528300935b 0x205e40b8494854b 0x13c1f289af828a 0x112c42585469363)) (q (w 0xffc1cc484b899e 0xd6c21f49b3868a 0x26de2a48528936b 0xf524a5c94b0481) (w 0x141427c49b9801e 0x54a4dec3931377 0x262c31449bf830a 0x262e13c85268c53)))) (q (q (q (w 0x14a24e0c10702a1 0x236c1e249c384ce 0x270a4e3c495138b 0x270e2a282ad0a5a) (w 0x50a4e4c3090609 0xf8c28749cb902e 0x12dc267872a939b 0x27461ef8494939f)) (q (w 0xaf24e9c1650d45 0x275e0de89d585be 0xcda4ecc6290a1d 0x14dc29246058c0a) (w 0x1a8a4eec49d13b7 0x21642a349df8192 0x12da42cc4cf096e 0xf8c47a488f911e))) (q (q (w 0xf8c44748f5899e 0x20ac287488f899e 0x1c9c39584cf10aa 0x179e2fd85e693c3) (w 0x278e21a80150871 0xf3a4f2c3d9079d 0xf5a4f3c3d30022 0x27a64bb835d001a)) (q (w 0xd1c38a80d1087d 0x1cbc47a888f05a6 0x113c38e87210d46 0x125c4f189e90882) (w 0x140429b872b0a4a 0x108c4f148f58e4e 0x23d427889da93d7 0x1cac1f189e091eb))))) (q (q (q (q (w 0x143c314848e93b7 0x23d64ee88f493c3 0x277600b80150579 0x1c9447a85050689) (w 0x27b61f1851291eb 0xae24f7c4410871 0x27ce15b89f18026 0x1c9428284010689)) (q (w 0x19cc2fe48f591ea 0x197a2fec3370c5e 0xcdc29a86030c3e 0x27de26784b693eb) (w 0x13124fcc1e30579 0x180419b49fb837e 0x27f61af84ca8c03 0x219e26188670995))) (q (q (w 0x2224e9c9d30dbd 0x180c19b49ff803e 0x28061ca84648c07 0x1c941a2839313d1) (w 0x123c22b87ec93d3 0x19f433486210c22 0x18de1f186370c72 0x19a433ec211117d)) (q (w 0x276c32286670a06 0x18bc29686730a82 0x1c6c24b849b0a4a 0x13a428b87230dfa) (w 0x1cac1f18727099e 0x133c31b84b68a07 0x20ca31bc72b0e4e 0x114c2818637068e)))) (q (q (q (w 0x27a438e89e30882 0x1c941a2839f0e42 0xe544a045038e5e 0x18dc281871e8c6f) (w 0x214a281c725068a 0x21242a046378422 0x199e02d81528c8b 0x1b7c34288bf819a)) (q (w 0x276e0ab816b02fe 0x27a61e388db0925 0x115c1e34a03809e 0x23464688494940b) (w 0x13e2503c0ad0855 0x273c3934a098732 0x248c16d89de939f 0x209419449df8e32))) (q (q (w 0xb6c0be8a0b8a8e 0x20ec2b486a30612 0x133c4f184410842 0x14dc39587210e32) (w 0x140c19f88f50e4a 0x18e2281c7270e5e 0xd6c21a463991c6 0x1c941b0886691c7)) (q (w 0x140e28188f5893a 0xf22506c04f0289 0xb2c1964a0f868e 0x13c47081449423) (w 0x14f6259853c91c3 0x1392285c4b10a15 0x12bc27144e5895e 0x139e25784e689c7)))))))) (q (q (q (q (q (q (q (w 0x26a24a1c4b31285 0x12ac29949a98966 0x136e25384da8a67 0xd3229ac4ab0a69) (w 0xcc41c7434d865e 0x7ce0c881f2871f 0x137a26ec4a709b9 0x64c13844df894e)) (q (w 0x6c60c781b084e3 0x6ca0dac18f0369 0xcbc1a541b3831e 0x6560ca849a8697) (w 0x25d224dc0c513ad 0x12ac4ce497585b6 0x15e62bc8002933b 0xa2bdc57b0005))) (q (q (w 0x15cc001456f8ade 0xe2ba80028ae7 0x66204fc595013d 0x16dc0cc45758b6a) (w 0x16d62dc81988b2b 0x6622dbc5bb0331 0x177414a41998b7a 0xcde2ff8336852b)) (q (w 0x155a20bc619082d 0x19e42ab45b98cee 0x155e33885568b77 0x27a2d3c67b0b4d) (w 0x19ec20b409f8cf6 0x167e334859e882f 0x163a14ac6690529 0x18ac2d0458f8caa)))) (q (q (q (w 0x164e2fd85928b43 0x18ba2d1c5fb0b45 0x19cc30345bd8ce6 0x170633985c08bbb) (w 0x155a2e2c6730b89 0x19d42b745578ce6 0x165633a85948adf 0x18c219bc675066d)) (q (w 0x198c2b945fb8cc6 0x16d633185b48ae7 0xa2ffc6630c01 0x19342db40038c9a) (w 0x162630f85888b6f 0x165a2c6c61f0b19 0x187c2bc45978c3e 0x180630f86028af3))) (q (q (w 0x16622c5c5ed0b15 0x17b42e545998bda 0x15ee2f6857a8b97 0x65625283330329) (w 0x26a2251c4ad0945 0x64c4ce44a5883a 0x180e0b489b08bdb 0x1c7a058c29b0161)) (q (w 0x3c15f46078aa2 0x187e18783288c33 0x7fa315c10f0605 0x18be18383030432) (w 0xcac318c5810a25 0x176e2bc85da8c9b 0xf2c32ac8df0289 0x19a60a286de8cc7))))) (q (q (q (q (w 0xc0a338c39d079d 0x23c42894673820a 0x19de2a887288ceb 0x151a33cc1eb09cd) (w 0x132233dc32d104a 0x19541e348258352 0x267602783e70cab 0x144a4bfc26712fd)) (q (w 0x13c1f383c709d6 0x17d447885ef11b2 0x26c61b0843e9353 0x153438f49d7819a) (w 0x285606786de9427 0x285e287860f0789 0x10f250cc1430dbd 0x190426d4a1b816a))) (q (q (w 0xffc4f144db8b2a 0x287623189e68c83 0x11a250fc0cb02a5 0x160428a4a2181da) (w 0xd1c21f4a23865a 0x289e008843e944b 0x232a514c725034d 0x30c21c4a2b82ee)) (q (w 0x12142438344945b 0x28c62fc8616945f 0x281e29b8401140d 0x10d2519c17d0651) (w 0x30c21e4a35880e 0x28e61a683c4946f 0x1c623fac3610fe9 0x127427c4a3b93b6)))) (q (q (q (w 0x28fe1aa843c947b 0x29062a3828d0a69 0x108c521c4010a49 0x290e29b8a42948b) (w 0x10f2520ca410a81 0x14e42934a478192 0xe6a525c2751493 0x187423c4a4d8766)) (q (w 0x20ec4f14a4f8bfe 0x1c94528c465072a 0x20ce1b0883294a7 0xf241e28033071d) (w 0x29561da80888067 0x274e06680c713a5 0x286252bc0d11361 0x18da50cc0b50186))) (q (q (w 0x133c2878515075a 0x1c8c274872b0c6f 0x278a52cc72f0e36 0x15f43214a5b880a) (w 0xca445284908c87 0x20e41bf843494bb 0x10da52fc50306aa 0xd544614a61818e)) (q (w 0x294e392843514a6 0x146c26688251111 0x1c5449185450a8e 0x298e085814e904b) (w 0x14f2412c8250e31 0xde42624a65853a 0x156c2924a678996 0x253c2644a69893a)))))) (q (q (q (q (q (w 0xc0a536c2c114d7 0xc3c5154a6f8212 0x28f41d88a089457 0x2d421f4a3d893a) (w 0x272c539c34714e3 0x1b7c0af8a75938e 0x42408583870d7e 0x29de233846501da)) (q (w 0x3440e48a6d0579 0x18942f38823104a 0x1c644ed84950c5a 0x17040d849db86c2) (w 0x14c416685750972 0x151c12b82110a32 0x208c28a850f10aa 0x189c31287fd11e2))) (q (q (w 0x28ec38c84950c42 0x1c8c4ed8727099e 0x1cac1f1872f0dfa 0x296424941b18e5a) (w 0x184c46c86270c9e 0x31c21b8347078a 0x1c9c35f86df02be 0x294c084810b070e)) (q (w 0x1cac1f1846708ca 0x29b61b0843c94a7 0xc1453cc29904f9 0xd5c21e4a7b860e) (w 0x1c94282834514fb 0x1cb42a587290882 0x26441ab834494ff 0x128453f84f9072a)))) (q (q (q (w 0x294c1ff80c714da 0x111c221844b0d46 0x1c5c39481b10882 0x1c94396854f0a96) (w 0x272c36f41b18e5e 0x274c39583e3019a 0x140c1bb843f016a 0x3b422085530e52)) (q (w 0x29dc1f1872a94a7 0x1c5c2028a5b0882 0x101452d846714a6 0xcd452041b18362) (w 0x15f432586610fca 0x151c10881d5051a 0x23c4411851510aa 0x123c4f086270c4a))) (q (q (w 0x22ac0a14211899e 0x1b7c079815f051b 0x10e435180b50186 0xf8c10884410896) (w 0x120c39386bf0e56 0x1cb4394840514d2 0x1bf4391854f0aa6 0x146c156433588da)) (q (w 0x272c50a88248c97 0x36442581170e4e 0x2d44ef86a30652 0x10d421f871908a2) (w 0x209639583e31476 0x273c393851910a9 0x208c412834706aa 0x17e42d185e70ffa))))) (q (q (q (q (w 0x123c31686210c4a 0x2982412c72b07c6 0x110422586a306ae 0x276c2504825904a) (w 0x152c394855f09f2 0x276e39583e30e5a 0x1a8c1ab87251321 0x117c4ed89e18896)) (q (w 0x11fc24186bf104a 0x11b4392872d1186 0xab2412c72f0362 0x99c13c871505a6) (w 0x276c2ad852893b7 0x123c351862d0bce 0x10fc2208451016a 0xd5c1f1846d086a))) (q (q (w 0x2094202872b1186 0x1c940d883350e2e 0x208c52041b18e5e 0x18dc30086510cbe) (w 0x133c108847108de 0x6541c485fc866b 0xf8c267888f142e 0x17f622089e28713)) (q (w 0x1c9c39583e3066a 0x1c8c2818a5f06c6 0x1ca438f86fd0e36 0x28ec4e348258e5a) (w 0x84419a84570692 0x153437e871b0e46 0x19f21a4c3e30aa2 0xe244e787e512b6)))) (q (q (q (w 0x654063843d068e 0x180435186330c92 0x110422384430896 0x1c9c1cf84cf0692) (w 0x1c8c39288f5068a 0x1cac1f184010e36 0x1544394872f104a 0x6c438f854d0e5a)) (q (w 0x14e413b85268693 0x13842838a290713 0x12741aa88391412 0x278419a46498672) (w 0xce41b186490e4e 0x1c8c39583e30692 0x1cbc1e186fd0e36 0x153439685550e2e))) (q (q (w 0x6c438f85510e52 0xcec1ba8a348363 0xd2613c82b6866b 0xd120d8c1b10e41) (w 0x29b223ec48108fa 0x33421e4649819a 0x1b7c4e9814e8cfb 0x182c463482582ae)) (q (w 0x41c41240338066 0x5c261460b8d7e 0xa5c13f4825898a 0x125247ac2bf057a) (w 0x12c50749db8882 0x20da4f0c155087a 0x3445364a158832 0x10841db87ee942f))))))) (q (q (q (q (q (q (w 0x26ee1ca89ba8fdf 0xc02514c5c30365 0x9cc15c4a3584fa 0x9e40fc830094a7) (w 0x2986314849294bf 0xd12534c0b90285 0x11b45104a77876e 0x29fe13c83029443)) (q (w 0x1b7a540c27913e5 0x182e0b281710c16 0x54a541c35b0985 0x1b7c342806313a6) (w 0x2a160ab816502f6 0x19a2543c41910c9 0xd12334c04b00d2 0x8740fe4a898726))) (q (q (w 0x20fe1ae883e9517 0x144a334c0ed0cd1 0x11f42344a8d8c52 0x274e4e9843c951f) (w 0x15a2543c421150d 0x284c3964a91894a 0xe5c33484689427 0x2a56006888c9527)) (q (w 0x18b42d98a931186 0x25743928a3b0926 0x1c741cb88af07b2 0x2a5e50987210362) (w 0x298254cc39713cd 0x1cac267850f1476 0x2a641ec85010e4e 0xe5c54b84a109f2)))) (q (q (q (w 0x1c7439787211426 0x28742344a978362 0x26e250ec39710ca 0x21242484a9b86b6) (w 0xe4441d89d29093 0x182c3518725079e 0x182e19b8608879f 0x2a5c4e9c54b0e51)) (q (w 0xcec2444a978e5a 0x94c12b857c953b 0x2a860768144953f 0x12da281c34f0a05) (w 0xec44b14aa3868e 0xf3c1ec848e954b 0xdf41bf883e879f 0x1c9424e883910ce))) (q (q (w 0x28ec2484aa786b6 0x208c49189c29553 0x1c5431686250bce 0x270c1e784909387) (w 0x10144da80b501a2 0x2a9c39485510e3e 0x2a5c397872106b6 0x21d21e7c1b10e3a)) (q (w 0x1c5c160892313be 0x189441185550a8e 0x1c9c2678aa90e2f 0x279410848758e56) (w 0x273c2748397068e 0x14b42928497093e 0x18943fe882310aa 0x145c37e87230c42))))) (q (q (q (q (w 0x20ea108c7270e56 0x17c1e98a5b0722 0xf641f786a30d0a 0x844248848f150a) (w 0x1c7c202872b0e4a 0xf3c0d8871d10ea 0x84654b87210e5e 0x10d21e7c3d9107d)) (q (w 0xfcc46e45038a06 0x2a9c33b46fd80be 0xd6c3f1871f0cef 0x21d60d8871d0882) (w 0xd1440cc3931031 0x1bf639286fd00be 0x1a143fc817f14c1 0x10041e787190dfa))) (q (q (w 0xf3e0d8871d0a06 0xf3c3948a5b0c0d 0x110439788750e4e 0x2a5c390872b0422) (w 0xf3e40e862c8423 0x197a281c29904f5 0x18a424a46078c02 0x272a394c50f0dfb)) (q (w 0x7244fe4875921a 0x248e1af84c8921b 0x106420349c38392 0x122c2238636939f) (w 0x130c1bf886693bf 0x1916322849493cb 0x3431089db14d9 0xf641eb8a931002)))) (q (q (q (w 0x11b43908a1d072e 0x6c438e835b0422 0x22c433483d693b7 0x25841ff83450722) (w 0x10f2334c35b0e4a 0x12542208a618026 0xdf433488010c42 0x2a0c2658a9b07b2)) (q (w 0x1c841ad89db0946 0x19a60d8871d1426 0x13e424a850113b1 0x274c50e839707b2) (w 0x1c74397872b099e 0x84423687210362 0x19a439384a11426 0xee41a249d98e5a))) (q (q (w 0x22342d98a1893b7 0x11a41a2865901da 0x28741cb89bb14b2 0x6c438e846d0e4a) (w 0x112c32086a313a6 0x284c396872f088e 0x110433484a10e4e 0x276420587210916)) (q (w 0xd2c25b448b8422 0x277c0ca864f0ffa 0x1c72320c4cf088e 0x1c7c24581b10cee) (w 0xf540ca8aa28cd3 0x19943fe805f0aa2 0x18042de865f1482 0xf641f68685118e)))))) (q (q (q (q (q (w 0x1c8c38b84951312 0x145c0d8871d0e36 0x1c7c23784710916 0x1c9c26787210422) (w 0x19de397872b0cd2 0x16f42ee85510c81 0x11bc2388447118e 0x1cac33487270cee)) (q (w 0x1c6c391871f0e5e 0x145c10887210362 0xf644e545bd8916 0x3443a86de8c83) (w 0xd6c4da80b5019a 0x211c48d466981da 0x34436f87150286 0xd3c21f80cd016a))) (q (q (w 0x290c29284530a5a 0x20ec3518669093e 0x2194397839101da 0x1014220846508ce) (w 0x11b4390872514b6 0x1c742de848b0422 0x18a428a41b18362 0x122e1f789890423)) (q (w 0x14522dec83b146d 0x28ec3904669899e 0xd3c3f141b18362 0x1a1605c89a68cef) (w 0x1a8e1f78a8d1311 0x139a38bc0c102a5 0x2ca38ec37f03ce 0x12744334723883e)))) (q (q (q (w 0x8fc0e3849e8e4b 0x3340aa472783f6 0x211e33487408e5f 0x1ce2433c35d0879) (w 0x1d1243ac7310aaa 0x15443a149d387c6 0xb6c1e7849493b3 0xeac207828a93bf)) (q (w 0x49409181d5041e 0x16c05f815283ab 0x5f434386e10d4a 0x83e0ab817f02d6) (w 0x1d22145c2510e89 0x1fe41a64a1385b6 0x15d43a487450bba 0x8bc103828903a2))) (q (q (w 0x1ccc195832d045a 0x23c403b83c906d2 0x17e42c2859311b2 0x125431686210c4e) (w 0x1cf437f814f02ae 0x10f422082270096 0x1cdc1f28011001a 0x1a1c145873b00d2)) (q (w 0x146c29947f980b6 0xb6c06b8417013e 0x740208475014a 0x16242c686010cba) (w 0x15d40cc85b70ad6 0x74401783a506d2 0xf241e382070512 0x8b4117807500ee))))) (q (q (q (q (w 0x164c46c832b065a 0x188431185f90b0a 0x1cd410784950c5a 0xa2c1f2873d0dfe) (w 0x110407687330083 0x3421f83fd087a 0x1cdc02d86870022 0x1fe4025873b00d2)) (q (w 0x11041a388d0813f 0xc1a052c439087e 0x19c38a40d783f6 0x133c479409f813e) (w 0xd8424a87410c4e 0x83e4f1843f0882 0x189c0e388f1108d 0x10b406f84950032))) (q (q (w 0x3a206fc1570882 0x9940ce81e30e46 0x2c120823f042e 0x83c06f843d002e) (w 0x27c0a981570e8a 0x2364507843c81bf 0x14402088690882 0x83c1fe80df0e2a)) (q (w 0x1cec399818d04b2 0x55c07687490e8a 0x106038809f02a6 0x277a038c2590e89) (w 0x1a9403887490896 0x1040c0873b0e66 0x10604f815302ae 0xca2038c4730e75)))) (q (q (q (w 0x1a940ab85f91426 0x1b04398830f030a 0x3340a987330306 0x1d2206fc687013e) (w 0xa2e24a820f8896 0xf644e988f90e6d 0x614352828b8516 0x3340a981570e76)) (q (w 0x37c3168687013e 0x10643fb40df8216 0xe964bb835d087a 0x1c5411e81fb13b1) (w 0x1ccc0888745049e 0x37c39c81830486 0x1a1c04f80cd02a6 0x61410786a481bf))) (q (q (w 0x27c06681530e76 0x284c196420f8d0e 0x83c248862d0bf2 0x1b040c286a500e2) (w 0x1cec39980df0306 0x3340a981570d0e 0x274c39b4071813e 0x17dc30d828a841f)) (q (w 0x42c398830f0656 0x61435280710e72 0x1ccc06f81830d82 0x54c0ab86870e76) (w 0x1cda038c09f019a 0x37e39f83e5074a 0x1cfc1d280410e6d 0x27c06f8071013e))))))))) (q (q (q (q (q (q (q (q (w 0x54a020c14b00e2 0x27c0208071819a 0x10604f872f0e76 0x27e3a185510e71) (w 0x37e22582db14b9 0x2692145c8130459 0x3f42bd43fd9206 0x13dc120441781f2)) (q (w 0x16260e384cb0a67 0x163607d80ff0af1 0xc1a311c3931035 0xc12391c3050532) (w 0x17411f47f98212 0x211e0fd83049037 0x902468c49d1489 0x13122efc23f0bbe))) (q (q (w 0x10437048f38376 0x27661d7839c9207 0x13fc27d83b30731 0x1ffe3ff84b893bf) (w 0x290246dc8db078d 0x1cfc0d346078c0e 0x93c267867a941f 0x54c008843c8cf7)) (q (w 0x28760dd823a9433 0x14d251bc0f50289 0x1af232fc2870cbe 0x17c1e84a3b82ea) (w 0x17c1ea4a4186ba 0x230c2334a5986ba 0xd142108466950b 0x2a4e14e827c951b)))) (q (q (q (w 0x2a322eac5d5045d 0x22e41964a8d92de 0x2a5e4e7843c9173 0x11ac234841b14ed) (w 0xf5254dc37514ef 0x285421e49d993b2 0x25dc4be8a1587aa 0x208c2a14aa386ba)) (q (w 0x2aa6202852a954f 0xa742954aab8f6e 0x245a14ec4050a4a 0x9ec2954aad840e) (w 0xaf2557c405053a 0x3345514ab1838a 0x3840c64aa380da 0x22e616588b89567))) (q (q (w 0xcaa55ac17d0d5d 0x10f255bc30f02e6 0x2ae61ae89770832 0x287a55dc24f0f69) (w 0x1a447b4a1f80d2 0x2afe1b084ca957b 0x2a2e27f8a8b09f1 0xf4a42bc8570559)) (q (w 0xd1254dc3d71536 0xe5c27f4ac186aa 0x6b60d689169587 0x13f2562c2510d11) (w 0x182c1a54ac78a02 0xedc1fd460b865e 0x2b261eb83d3069e 0x1ef2565c5850455))))) (q (q (q (q (w 0x2b3625684af1506 0x26d2508c24f1421 0x28561ad895d142a 0x2b3e20c842d0fed) (w 0x10f2568c8130455 0xaaa569c37f06f2 0x13f256ac5ef1166 0x44265497392e6)) (q (w 0x2b4c2714ad7801e 0x2b6e220843c95b3 0x2b76083848308d1 0x2b1a56fc0150995) (w 0x32c15e4ac783e2 0x2b8e0d787b095c3 0x245a572c1a90455 0x238201cc039007a))) (q (q (w 0x1d3c34486e307ce 0x14402c8682807b 0x1ba4026868e95cf 0xf9c28a4ae795ce) (w 0x1ca61f1872895d3 0x1252571cae30e75 0x2bae1f188db91b6 0x1da437281690d15)) (q (w 0x2bbe202852495db 0x2bb2578c0b911d9 0x2bce0ab80911082 0x1d9257ac3e3078d) (w 0x1643724af7849e 0x1f240d34af98eca 0x2bf63ab81a695f7 0x54a57fc10b060d)))) (q (q (q (w 0x8ea580c0bf00ce 0x7d4581c23d001e 0x2c1e37881a6960b 0x2522584c76d034d) (w 0x3840a94b0b80ce 0x1512516ca2d161b 0xacc1704b0f9092 0x62588c1df052e)) (q (w 0x12742654b1386be 0x2c5e24e84c4962b 0x8ea58cc29f0601 0x199a58dc1e303be) (w 0x1ff425c4b1d830a 0x2c8618d8a34963f 0x7dc591c50709f5 0x7d44a48304964b))) (q (q (w 0x2c6614b8b18964f 0x2ca61f283ef0f2d 0x28b2595c1c30481 0x2c345304a2d8182) (w 0xbfc15f8017001e 0x112c34f4b0d8182 0x112c3574b2d8db6 0xfbc4254b2f8f56)) (q (w 0x2cce1ab84529663 0x1b0a598c17b1661 0xf1a59ac75308e6 0x5c54b4b3791b2) (w 0xbfc1204b3992c2 0x25bc1cd4b3b857e 0x19c0aa4b3d88d6 0x2d060858b3f819a)))))) (q (q (q (q (q (w 0xc125a1c1c3057d 0x9f41814b458216 0x1225a4c90f168f 0x2d2e043808f0776) (w 0x277a5a6c3170601 0x7ec27f49df83f6 0x2d460098870969f 0x14044694b5382a6)) (q (w 0x112c0bd86a296ab 0x2d660e3823e96af 0x6e440d4b5b95ae 0x6e402e823896bb) (w 0x2b54193423984ba 0x34009823e96bf 0x2d8e1b9801c96c3 0xfde1fb833907f1))) (q (q (w 0x14421fcc3e30925 0x2d9e1278b65899e 0x1baa3fcc31d0ff1 0x119a5b4c6f90a9a) (w 0xdfc2734b6b8212 0xddc41c4b6d83d6 0x71c0fe4b6f86fe 0x68429c852704ee)) (q (w 0x2dc61b0849d0996 0x193c28a83ef0dd9 0x1a0c128822b1086 0xdf41c18ad70116) (w 0x7dc36f86f709ce 0x2dc458382170436 0x7840d484cd03e2 0xd8441c849d0996)))) (q (q (q (w 0x111433085348437 0x151c2a182470afa 0x23c433285111116 0xb4c15585e31166) (w 0x1b7400980e90d42 0x1b8426581a90dde 0x11140e386de888b 0x99c13a82970536)) (q (w 0xe0c14085390a4e 0x1bdc27389e5160e 0x145c37885070df6 0x20e426581e1099a) (w 0x86c27d850106c2 0xe5c1e9421b893a 0x11161be84e6852f 0xada36fc44b0d41))) (q (q (w 0x31c075483984fe 0x86c37c488b804a 0x79c0f0823e8437 0xce41ce87f2960f) (w 0x29a60ac8a6896e3 0xe3c0f985cb0c19 0x1a0c0bf86ec8b97 0xfc439b48419082)) (q (w 0xfc638a80591336 0x114a4cdc0590e6d 0x229a5b9c4250156 0x2bb2453c30f02ee) (w 0x74c5b148419082 0x197e28d865e83a7 0x2d0a576c0bf1639 0x113c5034b1d81a2))))) (q (q (q (q (w 0xcd61bd8334940f 0x6b2579c14115e5 0x121450341ad831e 0x37e0be80de940f) (w 0x289a5a1c21d0a15 0x70c47a4b63801a 0x2a6e1cb8a9a96eb 0x2dde34083e50d91)) (q (w 0x28225bcc3af0731 0x3415e4b7b8962 0x131453384e696fb 0x2e06060814e96ff) (w 0x1e3226ec64309b9 0x1f825c1c69307ce 0x1f6a5c2c7d3099e 0x69a5c3c7cf099e))) (q (q (w 0x21242a34b898f9a 0x2e3620e84389717 0x2a9a5c7c0c90571 0x21b403b4aa78a5a) (w 0x2e4625681a690db 0x17aa5c9c273034d 0x43c18245eb8b6e 0x2e5e2678542972b)) (q (w 0xe25ccc1fb1605 0x49409180a10146 0x3c4077857a8073 0x28e08484688143) (w 0x12825cdc4a109f5 0xc645c94b9d91ce 0x9025cfc307060a 0x34415e4ba180ba)))) (q (q (q (w 0xd225d2c1bd1747 0x2e4c15c49f193e2 0x2ea600981bd174f 0x258a5d5ca9f0c09) (w 0x258e21c843f06ee 0x127c5d6c3610991 0x2df60078b7c975f 0xada5d8c5010a21)) (q (w 0x6fc5c94bb3838a 0xab25dac2b9057a 0x2c6c5c8426d84da 0x226c1934bb79632) (w 0x2eee3e081a69773 0x1cda5dec791034d 0x12e25dfc793035e 0x202c25c48099012))) (q (q (w 0x2f0607986ca9017 0x2f023f3c1450fce 0x106c4f14bc18202 0x1443cc4bc3868a) (w 0x153c2a5875a978b 0x3dc08086bc8eb7 0x1ace05c86b2978f 0x5943494bc9835e)) (q (w 0x1ebc0d34bcb82c2 0x1ef63de81a6979b 0x2e402681af1139 0x1a9c34487590dc6) (w 0x8b445483c6979f 0x2f4606782b89153 0x2f4e3a481af0fa9 0x10144b7896308cd))))))) (q (q (q (q (q (q (w 0xde41bf87e297ab 0xdd41bd87e286f3 0xde45528a5a86eb 0x2f5e202846712b2) (w 0x20a61fc80591051 0x2914599cb33087d 0x2abc52d80d11076 0x2f6655487af05fe)) (q (w 0x2f6e5b189610481 0x90439d81af0361 0x12e40d48b6301a2 0x19941a387fd087e) (w 0x20343dc854110b6 0x101429684b50f6a 0x156c43b84f7092e 0x1e742a987b30ab2))) (q (q (w 0x2f762a787b70aaa 0x11045ee8bd909f5 0xe54202846713c6 0x1edc2ac855b10ee) (w 0x1ecc2aa879d0a9e 0x289442c48778aa6 0x1ac413d82db01a2 0xe542b4883b0532)) (q (w 0x1da43d7846109e2 0x432230c4970f6a 0x11fc2418963019a 0x1ebc4f1846108ca) (w 0x16c442b854688c3 0x2f5405a80d10e76 0x1ee417487af08c2 0x1ed440685530f66)))) (q (q (q (w 0x14a41338aef096a 0x1edc2aa879d080a 0x10142fe88770a9e 0x15543ce854f0f6e) (w 0xaf406286b088c3 0x194c5b3485785b6 0x7745e64859849e 0xa6411e8241164e)) (q (w 0x2d7a14cc307060a 0x1da439d85b1035e 0x2ba243bc769049e 0x9643c683290b02) (w 0xa64349806b02e6 0xbe443b87210472 0x133c3b4826705f6 0xc242d887b90f6a))) (q (q (w 0x1b3418b831b179a 0xa662308753063a 0x77408780670481 0x35c4698b0308c6) (w 0x1ffc193458183f6 0x1604390824f035e 0x149c2948497093e 0x133c3b484b50532)) (q (w 0x16c439d87b90f6a 0x158418e855d0612 0x1d4c18b831b179a 0x2b44193429988c2) (w 0x7ec390824f035e 0x152c3d984fb03e2 0x158414c87b70942 0x11843a984b50612))))) (q (q (q (q (w 0x16c439d87b50ed2 0x150c28c84b88533 0x1ffe411895b0b03 0x194411589310a21) (w 0x152c3d987ff0b9e 0x133c25a87b70942 0x1ed43b4824f0f72 0x125c27d87b290ef)) (q (w 0x144425c850109da 0xaac2f188f10c76 0x1d4c0f8830104ce 0x16c43dc84cf08c2) (w 0x1ed43b4824f0532 0x25fa276c73b035e 0x222425c89318a5a 0x208c2bf895b0a86))) (q (q (w 0x13b411585cf12ff 0x1da412781af10ee 0x1cec3dc87b5099e 0x24c43db44ed8b62) (w 0x1ffc2a188890972 0x1da4411857f12b6 0x1cec3dc87b5099e 0x2aac3ce47ff8b62)) (q (w 0x7ec3d985510a96 0x1f8c3ce49318602 0x2ec2512c3470aa2 0x7ec58184fb0486) (w 0x146451287b69557 0x18ec3d984bb0972 0x151c2a184411556 0xaac2f188b30cca)))) (q (q (q (w 0x11843a9893104ce 0x1cec3dc87b5099e 0x13b439082990b62 0x222225dc7ff0ca2) (w 0x18fc18085e704ce 0x125c24f84b903f6 0x11843a984b50976 0x1ee43da84cf0ed2)) (q (w 0x13b439082990e76 0x21043298ae88533 0x174033878d0d26 0x21c4581824300d6) (w 0x2f6a25dc76903f6 0x1edc2a8879d080a 0x6a425d87b30a96 0x16c427687210532))) (q (q (w 0x1d4c3da87b9099e 0x26a4196463b88c2 0x1a4c42086ed04b2 0x1ac02e80670f1a) (w 0x110452d46538ed2 0x17cc41185470fff 0x152c3db85510f3a 0x1ee426784bb0f66)) (q (w 0x1ed42d884610ea6 0xa640d484ed0e42 0x97448888409263 0x90c498832d02ae) (w 0x1e743b48653047e 0x1edc1c48bcd0aa2 0x12ec24f87b30a96 0x133c2d882990352)))))) (q (q (q (q (q (w 0x7d425a87b50f72 0x1d4c27687210c76 0x12ec3da429988c2 0x78c5e644bb8386) (w 0x8fc1c48a8103ea 0x152c32987b70482 0x1ed425d87b3093e 0xb0442b44bb8386)) (q (w 0x1da43dc81c30976 0x13b65d182988977 0x10f41cb83571365 0x140422084f913c6) (w 0x1bb231dc8590cf6 0x18ec0ab816314c6 0x1e744dd87af0d62 0x152c3d984a10a9a))) (q (q (w 0xb0406889810f6e 0x133c25d872109da 0x1ee43b487b5096a 0x13b623087530532) (w 0x2f3431dc1f91645 0x152c3d984ed0936 0x260413987b70942 0x1d4c14c80d1057e)) (q (w 0x262a276c4b508c2 0x8ac24f85cf154e 0xc6c43d81f103f2 0x7c424b880a8ca7) (w 0x194c5e68b191492 0x93c43b82791502 0x1ee426784bb0e42 0x1da425a84610ea6)))) (q (q (q (w 0x13b40de81a90f6a 0x18ec3d944bb8532 0x2ea43db84a10a96 0x13b425d82c11502) (w 0x11843a984b50f5e 0x101429442998532 0x2d8c4b0887088c3 0x340a744bb880a)) (q (w 0x93c19544ed82a2 0x1c861ca84fc8ca7 0x202e16581630651 0x1e3242bcba90579) (w 0x16444e485980b2 0x93402688ec90ef 0x254c3f487729223 0x24c60f1825e8fd3))) (q (q (w 0x23404481e504bd 0x26a613c852883cb 0x251616589451421 0x8fa4bcc1a112f1) (w 0xb6c5194a258372 0x298e0fd87f89467 0x2a9e29a8a9f0cc1 0xaf24e8c44713a1)) (q (w 0x27f2555c1c9018a 0x6d41154b23838e 0x13145838b7e836b 0xb44163857c96bf) (w 0x2dfc0088b06858f 0xb4644f81c50996 0x6d62ba85c10369 0x182a44fc44110a1))))) (q (q (q (q (w 0x17c47b460b87c6 0x15d42e081b296cf 0x214e1d688528b83 0x177a5d8c38715e9) (w 0x70c11f45df80d6 0x179c1554bcd80d6 0x3f607e856a97b3 0x2ba25eec39309f9)) (q (w 0x18841fc4ae984b2 0xfa45d54bdf9002 0x200417981429757 0x12f41b384de97c3) (w 0x3e407e44df8972 0x3f605d856a81f3 0x15e25f1c447091d 0x2204116457980a6))) (q (q (w 0x85c11184fc97cb 0x2fa65b08ab097cf 0x14d24fdc1eb13f5 0x2fae2a18547081a) (w 0x1b0241cc1b71071 0x176c1384bed859a 0x24d612689348bb7 0x40a5f7c3470991)) (q (w 0x8c2081c5730b4a 0x22a2d2c1471102 0x1ac11f488187b2 0x7600e807897e3) (w 0x8a403cc23f0361 0x2fce121804b0352 0x2760c9809d0bb5 0xcb22edc06b16b1)))) (q (q (q (w 0x17ac18a425584aa 0x17ae0fd8ba0862b 0x9025acc1a910e1 0xf8c34c4ba180d6) (w 0x8f2347cb290d1e 0x2fd60fa8b2984b6 0x1a924cdc99b0dc1 0x1aa2509c9211426)) (q (w 0x2fba4aac92112aa 0x1640a34bf78352 0x2f762828bdc97f3 0x2fee2a685510fb1) (w 0x1882544ca8909f1 0xc4c0cc4b1f963e 0x21f419582d905ae 0x15443d94199849e))) (q (q (w 0x2ffe2e6823097fb 0x30063ca854b0f31 0x300e3c585510f29 0x30161268051123d) (w 0x301e34e82cd0d0d 0x30261958329049a 0x293233ac6750b5d 0x93c4f64a4d89ea)) (q (w 0x302e2a587c093db 0x18a61fc86291399 0xfe2606c24f15f1 0x1e9a108c3e30422) (w 0x21f2607c6d701ea 0xc52608c3f9114a 0x304e144820703a2 0x281260ac79f149d)))))))) (q (q (q (q (q (q (q (w 0x11d43024c178c2e 0x15443c14c1988ee 0x17844444c1b8ef6 0xc442be45e18462) (w 0x306260ec3290c0a 0xf644284c1f8af6 0x12ac25385409843 0x6a416082bc8a83)) (q (w 0x1ea2611c22f065a 0x2fee5fd87a50a96 0x31402f81c91625 0x10c09d4b13803e) (w 0x2b2e1278aca984b 0x3092613c1010e61 0xc7c09c4c258642 0xc6c52f4c298156))) (q (q (w 0x2f62cd80bc94bf 0x166e16e8275171d 0x13f2615c4410855 0x244c1584c2d8a0a) (w 0x30be2a586f89227 0x30c60bb817f0d01 0x2f8a619c1c9093d 0x241c4444be387be)) (q (w 0x1f5c2a887a6920f 0x2fb65f686da986b 0x30de39b82cd0f35 0x30e650782cd1711) (w 0x30ee190831f15f9 0x218a61ec1770d91 0x30fe3cf87090ef6 0x1c3c3e1878510c5)))) (q (q (q (w 0xd142828a8890c7 0x31060af86c49513 0x1d2a621c4730d89 0x85c0d34c458a9e) (w 0x2bf42a98bba988f 0x1d7c2a987d89893 0x154c3ca4c4b8eb6 0x2e5c3ed4c4d8e9e)) (q (w 0x1d82627c7cf0fae 0x31463ac875d172e 0x314e23988ab146d 0x31563b085530fb5) (w 0x315e37a85530dc5 0x31660af81690d01 0x316e3ed85510f55 0x1f3c62ec5510f45))) (q (q (w 0x1cc42a9874298bf 0x316451d868298c3 0x1d3c02c86e29477 0x2b16562875c98b3) (w 0x314a631c54f0df1 0x56c3664c6587c6 0x1adc0be877282b7 0x15342aa875e98cf)) (q (w 0x5ac0b286a898d3 0x1d442a787a898d7 0x5f43504c6d98d2 0x15543534c6f82d6) (w 0x153435c4c718d5e 0x57c34f4c738d5e 0x5c435e4c7582ca 0x69a63acc750d42))))) (q (q (q (q (w 0x112c3cd4c778f8a 0x1646324c798d5a 0x30be61786f498cb 0x1d8263dc7a1034d) (w 0x112c33f4c7d8896 0x124c63c83e50d3a 0x133c3b74c7f8922 0x31f663e86a69903)) (q (w 0x124c63c83e31029 0x5ec3504c838922 0x59433f4c8582d2 0x1a42642cc850d06) (w 0x8ba643c78b00a2 0x1e9c3488c8704a2 0x1adc0b886d69913 0x1f5c2a9875c82e3))) (q (q (w 0x323600689809917 0x1f3a647c3d91329 0xaf2648c7590aa6 0x155457e495f92be) (w 0x130421f4c9398f6 0x32564f2843c8983 0x26d41ad8acd0a46 0x17c1d24c97896a)) (q (w 0x326e19f84529933 0x2baa64ec3d9115d 0x2b3464a4c9f80b2 0x11141ea4acd86b6) (w 0x32860098b7e992b 0x2b32651c1c911e9 0x12bc2614acd896a 0x18841f28b36994b)))) (q (q (q (w 0x329e1ad843c966f 0x32a63a785550f15 0x1f7c3d58c650db5 0x267c3ae4c658f36) (w 0x2cce59984389957 0x1d42656c35b0fed 0x2e3429e4b35966a 0x3d43a849439286)) (q (w 0x24de2678936971b 0x1e9a657c3971515 0x1312658c7dd0a9a 0x8b2659c1bf03ce) (w 0xfbc36b48939126 0xf543474cb58d02 0x7245704cb787b2 0x32ee06586669973))) (q (q (w 0x1e6a65ec40516c5 0x1a6a65fc69d00a2 0x89c3f44bc5978a 0x2f5e2578bd68fd3) (w 0x137261dc31d1875 0x12a442944dd894e 0x30563bd8c1490a7 0x181a488c1671221)) (q (w 0x5b401c46078a82 0x5b624e85248073 0xf1a629c15f18a5 0x42c59c4cc187ca) (w 0x4454b4b39819e 0x11cc3404a9796c6 0x8740d34cc38d22 0x331e267848a998b)))))) (q (q (q (q (q (w 0x332634d854d0d21 0x1a6c665c54f0d11 0x333e2a786a6999b 0x154c3534cd18d72) (w 0x15543484cd38d6a 0x5843574cd58d12 0x1b5a0b0c6eb0d22 0x233a66bc6f702b2)) (q (w 0x7145bf48cf836e 0x1a4c0ad86ec99b3 0x2e2c3a9415b9476 0x335c35b4a3b8ec2) (w 0x286e1a38a1a9717 0x328241cc19d1071 0x2a0c4fe8acd03c2 0x2a0e63186e283c3))) (q (q (w 0x2b3657e854f15f5 0x1eda631c54f0eb1 0x24ca650c7530a9e 0x331c3414cd78096) (w 0x1d72663c6fb0dda 0x153c3b04cdb8a9e 0x1eca66fc7e119bb 0x1ec2670c7530aa6)) (q (w 0xd1c4fb4ce38532 0x339e2a9875299cb 0x19ea674c1f5034d 0x31bc3724ceb85b6) (w 0x5ec3454c6f98d6 0x8ac606823099db 0x1d2c0be86a6981b 0x33c603089be99df)))) (q (q (q (w 0x1dd4679c54d0ecd 0x33de280856899eb 0xd1248ec3091239 0x13b267cc34f1162) (w 0xc2448f4cfb820a 0xc1c1818cfd83e2 0x1e642a6878a99ff 0x302e60587c89a03)) (q (w 0xcaa681c54b0fad 0x15543b34ad195a2 0x17e443e4d058e96 0x1bf637e85149a0f) (w 0x1aa2684c54f0ee9 0x154c3b84ced99da 0x310662086e49a17 0x1dd2686c4010a51))) (q (q (w 0x1d3a687c7710a96 0x310c3b34d118a9e 0x5dc0b586bc9887 0x5ac3744c419882) (w 0x120c2334d138eca 0x1dbc0b586f29a2b 0x346614d813c9a2f 0x22212ac2d904a9)) (q (w 0x4541914d1b8096 0x1ad42a586b89a3b 0x1f4c2a587ce9a3f 0x5fc0be867e9a43) (w 0x1b140ba868a8cff 0x5ac3b64d239862 0x29dc4ca4d258de2 0xd7c2504d27872e))))) (q (q (q (q (w 0x2a2e1cb89331516 0x1a822efc1c30bbd 0x33a2694c6f719d6 0x34ae11f824103c6) (w 0x23d4696c10b110d 0x34be06881c300ce 0x66c15d8bb504fd 0x12bc2738b6d033a)) (q (w 0x2ae420389768577 0x343629b8d0c976b 0x226a698c41f01c9 0x2792699c87d049e) (w 0x93c28849e5994a 0x34d6121823a994b 0x13b269bc1af1111 0x3c2644d398216))) (q (q (w 0x34f60618cf09a77 0x34de3a28d370fa1 0x34fe34c81790d6d 0x127a6a0c0bf1259) (w 0x8840244d43957a 0x2ba2110c089011e 0x34dc3954d4591e2 0x2b0656087e28e57)) (q (w 0x1d726a3cae90d2d 0x2ba6344874f15d2 0x1a226a4c2431445 0x1a40aa4d4b84b2) (w 0x13e26a7c0cd1a9b 0x2ca6a8c4ad0962 0x354e07280eb0542 0x20f26aac9550e65)))) (q (q (q (w 0x154437a483d8022 0x20f44434d578dd6 0x1ac45e586ec9ab3 0x344c3c64bcb990a) (w 0x1ecc0b58770990b 0x356e0b587669a27 0x3576348817f0ecd 0x1bd26adcd5b0dd5)) (q (w 0x5643724d5f9a26 0x1a7a6b0c6c50d52 0x2ad43b34d6382c6 0x35965768688956b) (w 0x359e3a58cef02fe 0x202e40580b91009 0x124a5bdc4ad16f5 0x5e43494b37966e))) (q (q (w 0x1e7233fc67f0d62 0x22ac5064d699ab6 0x4ac50c48ab87ca 0x27fa50cc0cf1ab2) (w 0x5746b149ff907a 0x1c603080709ac7 0x35ae3c583e30f4d 0x35626b6c3571321)) (q (w 0x12bc41241118222 0x5dc3ce44af895a 0x1bb26acc7670d96 0x31043b486cd02ba) (w 0x35be17488069883 0x28f26b8c8bb0285 0x290c2444d738abe 0x35d651e849d077a))))))) (q (q (q (q (q (q (w 0x2a726bbc5550f39 0xfe43d34a9d8672 0xb3419485f70c36 0x1d9c3658739061e) (w 0x4442aa878b0f56 0x4466bb82e908da 0x1f9c025801f077d 0x84431682430b66)) (q (w 0x1abc3d383f9099e 0x2f0445580df19aa 0x1b2c3d186eb061e 0x15543c587ab0ece) (w 0x278c20d84890222 0x35bc174846d1aea 0x9ec29341119aee 0x28bc0d284ad0966))) (q (q (w 0x24c404847e79432 0x4d6075813511fa 0x23f63b283e30ee5 0x1abc66a818100e1) (w 0x304442582590362 0x1e9c1f184cf0422 0x32a443a87ab059a 0x286442f8d050aaa)) (q (w 0x35bc174846d1ae6 0x1bda6bcc1111aee 0x15d26bdc6e907c6 0xbbc07c832905ae) (w 0xd1c21e80b5051a 0x1404504849713ee 0x23c412b82530a1e 0x189c10885f90ffa)))) (q (q (q (w 0xfe4267862d0c42 0x1e8c37587a707c6 0x1c243c587ab0ece 0x11b42aa877b0f3e) (w 0x4446bc8d73090e 0x29f207ccd6f1aee 0x5dc365411181a2 0x3e42aa8a7d8ece)) (q (w 0x1f9c6924d6f9aee 0x93c19347e7945e 0x223409a80e49af3 0x30c01580711432) (w 0x155455a8d5d1ab6 0xba46bb8d6f0fce 0x1da2038c0f902ae 0x299a07cc67f19da))) (q (q (w 0x4d624e835514c2 0x1f0233fcc3d0ec9 0x70c15e47c18aa2 0x1ce450cc0c90fcf) (w 0x17e419482c1059a 0x1244127862d0362 0x1e9c0bb830f1456 0x1eac3b3879d0d96)) (q (w 0x11b454e84530aaa 0x28ae03884210882 0x212c3d18b6f100d 0xf8c55a86af05b6) (w 0x1e743d38a2f1076 0x1e843c587ab0ece 0xba451584870aaa 0x284c196407180e2))))) (q (q (q (q (w 0x1a840b786bc9457 0x260261ecd611ac6 0x7c44494ced92d6 0x1a540d786869abb) (w 0x33a613b8ce88d2b 0x29b2501c3e51405 0x33a41814d6196c2 0x71c40d4ce9860a)) (q (w 0x35be06889809ac7 0x359c3714d7d8392 0x359e3a5875302d6 0x21e26bfc1051159) (w 0x71c2654d8186c2 0x93c10844cb86c2 0x280e0b48a029b07 0x278a6c2c1050e5d))) (q (q (w 0x2c0a6c3c41b0842 0xec44694d898486 0xb344bf4d8b877a 0x36360b58bfe92ff) (w 0x26a2404c4971011 0x283220dc41b084e 0x6bc3a2442782ce 0xb2c60849a98fa2)) (q (w 0x17e460e4d8f82fa 0x94c12b8443088e 0xfe41088a3b0c5a 0x11b41cf875d099e) (w 0x1d343aa874f0e02 0x1d4c36181770ec2 0x30760388d750eb2 0x201c60e8d870911)))) (q (q (q (w 0x1d84398874b059a 0xa4418a4c1d80e2 0x208c1948c5198a2 0x189412982570bf2) (w 0x133c1fc82110c5a 0x35cc3ac8d670eba 0x1d543a7870108da 0x1d2c1668753100e)) (q (w 0x45403887610e62 0x2dbc09a4c1d983a 0x1f063e087a0826b 0x1dc245dc8bb17f1) (w 0x167c2f94d678aa2 0x1f5c60887b29b23 0x1a5a6c9c2cd0aa2 0xcb412182591ac6))) (q (q (w 0x1ecc1fc862d0bf2 0x364c0d885510fae 0x1eca6cac2cd08da 0x366636a8d9782ee) (w 0x1a426cacd950aa2 0xcb412182591ac6 0x3044316871f0bf2 0x1e741f181770926)) (q (w 0xb346ca86cb0f4e 0x1d9a38fc46d18b6 0x300c38f8d959ace 0x95c18885748e3f) (w 0x3f4196832904a6 0x314c31680550bf2 0x3d41f183f9051a 0x1efc36a86f50fae)))))) (q (q (q (q (q (w 0xb345fe85510e1a 0x306c6208d6718b6 0x1c7e38f809e9837 0x15c04d84431229) (w 0x222415784d50922 0x22cc4bf861b045e 0x17bc2f985f71086 0x135616681af065a)) (q (w 0x366e36a81770ee1 0x96435a8d3d0d2d 0xf8c10881b11096 0x1f5c26782cd1b26) (w 0x15443ed87710f9e 0x30fa60dcc1b17fa 0x151c18884470886 0x95c2fc88230652))) (q (q (w 0x844316862504a6 0x1e7426782cd07f2 0x1eac3b387a30f4e 0x2ff260dcc1b0d96) (w 0x306c6ac85511b36 0x127c5218489073e 0x27c236871f1806 0x21f44bf85f28e3f)) (q (w 0x1e4c2678737177e 0x30fe267897e9837 0x1fa41f380510ba9 0x1e5a6acc7730d16) (w 0x306e3cd8c371836 0x2f8c188844310c5 0x17cc31283290922 0x2c41e83be97c7)))) (q (q (q (w 0x17b42a243bf887a 0x2d404d83bf0882 0x208c2bf8d37055e 0x1fa4124824517c6) (w 0xb340d784d50486 0x1e1436b87d10f6a 0x11b43ef87c30e1e 0x25fa26acc1b073e)) (q (w 0x1ec440685f3035e 0x2f8e1668c1110fa 0x1bea4dfc0c3137d 0x12c65f89bf18ca) (w 0x25543168585045e 0x1ee45e98c1107f2 0x11b426a824f17c6 0x360a26acc1b00e2))) (q (q (w 0x1cec3a08745099e 0x306c26a8749137f 0x31966c4832c89ab 0x1ed233fc67f0f19) (w 0x1a4a65fc6d702ee 0x5bc0b986b115da 0x133c1084d378d9a 0x135623684d49b07)) (q (w 0x5dc6188aed0d3d 0x32fc0208d371b1e 0x11b426a8c410cfe 0x361c2448d8b0362) (w 0x135660e871f1aea 0x90c22080cd077d 0x186c1158c0d091e 0x12e431f863d0b0a))))) (q (q (q (q (w 0x6bc26783e31ab2 0x1ddc39987690ee6 0x125c26a87650ede 0x13f427c81b103e2) (w 0x361c24483b11b16 0x35d460e846d0abe 0x2ff43ce43bf8e3e 0xb346088c34891f)) (q (w 0x1f3c42586b489ab 0x1e8c42586ae8cff 0x30d41f1867f0aa2 0x1c7e4aa8c5b091e) (w 0x22ec05c8d6d0d6d 0x2f8c3e886f7035e 0x23225f1c46d059a 0x1bec12783f900b2))) (q (q (w 0x2ff63ef87b917a6 0x26fe5fe8be3137d 0x2f8e247816b1aad 0x2ff63dc816b0df5) (w 0x30c639d816b0dc1 0x93c02c8c3f112d 0x1ec43da86ed035e 0x4cc0448264912f)) (q (w 0x33a412082170256 0x13841c1883d1ac2 0x71c6c089a306fe 0x316c26a8c0289c3) (w 0x28bc27081b1091e 0x28f418e846d0f82 0x307451e809f0abe 0x1c7a26ac55f077e)))) (q (q (q (w 0x1f045178c031ada 0x27c1df848709aa 0x5342918a2689c3 0x41467d8d850606) (w 0x234c0d88c1b137e 0x2dec5048399145e 0x121c23684d509c2 0x157c1df8c1d063a)) (q (w 0x157c51e8be2829b 0x53460e815719f6 0x35b463744d5877e 0x234c0d8889709c3) (w 0x2f8c5bd8399145e 0x32145fe8c3109aa 0x157c0a6815719f6 0x5361df8c1d090e))) (q (q (w 0x13563b381351acd 0x121c2af839911a5 0x225e24b8b1e8e3f 0x1dcc50483f9099e) (w 0x1c7c0d881af0abe 0x11b426a876f1ace 0x1d943b38c1d090e 0x28bc3b487330eee)) (q (w 0x13561df814d0eda 0x13540ab8cfb09c1 0x5343b68769145e 0x5361df8c1d090e) (w 0x1aba1dfc3e30cfd 0x13e226ac6b50aa2 0x290c24483b1077a 0x1d9447686e8877b)))))))))) (q (q (q (w 0x262c6be849e89c3 0x534403855b137f 0x6c40d4881a947b 0x90c12784b915d2) (w 0x189c10887fd11e2 0x1d641fc84cf0c42 0x35d43ae849702ee 0x11b436183bd0ea6)) (q (w 0x1d843a5874f147a 0x133c51d43bd80e2 0x1a9c677875d05b6 0x1d640888d6d0882) (w 0x121c51787531ae6 0x28f40a6846d077a 0x1c43b0874b0eae 0xef6266872880e3))) (w 0x33b2243c8030ca5 0x40dc45301a2 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134346),(14,45199106610914672441202862087884382220),(22,954875282531164297),(25,454634856505781752285016908601761049657410),(28,386577386038278515699307387713842374189073),(30,4178636939804741314811721683304474),(32,12215115830),(56,1094496220117319866),(60,96768164479022),(78,34456821090472030252523530),(79,128657491673142),(80,15089733908563597959195),(81,990912328102273181),(82,63474139989883294159470606),(88,116560246276245),(94,1765440742353985554),(107,1058448728716075162),(111,4464548965583463874585),(124,10201727009),(126,117570471175457090184601610),(129,222849156487367541195838472202),(136,14497161399),(154,133606435250377),(166,1094496220117319862),(173,86871888756769),(176,8043492068451037167649),(182,1099011915513651410),(184,702645112270495777),(202,194621209395299),(204,67132504457827065467285634022837059613),(214,2089335797133173826439968242941962),(216,1425454),(217,1324114368627277863),(218,411078048925814595148352666896638757109794),(233,1188999232510689289),(234,212523165492200682788326650029407069528578917757329434),(240,15503999183),(242,62870562861605474578579596),(249,10994736881380184383498),(263,927841585306673206),(264,34155991763780352463994912),(269,1058472916629209118),(272,62871669612204502599975048),(284,96218677321873),(298,11806461178465904492561),(304,11879694480),(305,8080610766820489085070),(310,11437499272096421175318),(312,11289920815357093109778),(325,1445681871819456526),(326,29319845686869884500394006),(330,127243722429311588778786836),(331,1058466322915647630),(332,843872),(334,133605831172277),(338,134702725243050),(349,599233407466489758337000063126),(355,123617129618052973334986786),(360,127008761110703),(369,12416630936),(370,11806208971939372072977),(394,247606446115881701997610811420),(410,133055538405577),(411,14499591248083033849922),(420,1094477526137757862),(421,179225630408775),(422,179227241021511),(442,133605361328329),(444,133606300934345),(452,133605830910133),(455,12175328519691929477130),(466,125358218330254),(478,70424098443154899761487904),(479,38884584207287975284874406033340432416),(487,1589806406348177440),(504,63173938059685388611739663),(507,14027440272),(508,12987016787981905813536),(510,70730573153665746646696136),(523,15089733922307694649371),(525,1094496219781619895),(531,10551893430268634284049),(546,15638077608),(550,297135835857880420980431011864),(560,134156727836850),(574,1026942225773822109),(579,10588940040805330313248),(581,34155991763778151360233489),(583,15705260128),(589,12282306713),(591,15705358563),(592,16242229475),(593,16242262243),(594,16443400371),(599,1892581),(605,1094503916765667503),(608,1040456322586566806),(613,15503999151),(618,128657491427352),(621,2271889873848535090615370251567138),(622,297137347494716228791800496162),(623,891425031574052344718489354278),(624,510079051633395754579089604622),(625,15638249672),(626,15638249640),(627,15638003880),(630,10738720922),(641,103916332564659),(645,130307833036972),(665,8670992143371077992590),(666,1675403390463148084),(670,134706416484532),(671,111225640025567413313937456),(672,206716307021912),(676,134706483552362),(683,1751962934324183098),(693,1751936541212688394),(694,1860017436120989718),(695,1769950939722170378),(696,87971601793177),(697,1787965338231652362),(698,14315123789751604543522),(699,2312442300355490579888528234397714),(700,122406174417886809864421391),(701,1842008533760098314),(702,15089887040847405711394),(703,3449143),(704,931039112868091513011654033446),(705,3514655),(706,3547439),(707,114363102060686),(708,8671010157771131052174),(709,3350793),(710,14942272563556993196059),(711,3481873),(712,3514641),(713,3547409),(714,14499591230488700059682),(715,3318037),(716,3350805),(717,133602945179801),(719,3449113),(720,3514649),(721,3547417),(722,14206428078128464511811598),(723,3416349),(724,14631256171),(728,12214599737),(729,3547423),(730,14647165183078376472610),(731,14794739135668052885538),(732,1783488131715776570),(733,1837531327244222522),(734,1026932878515363993),(735,133606032556210),(736,252569993078376515249381892130),(738,3186987),(741,262470491963684848499740205066),(742,750248187656341085507639566350),(744,3481903),(746,34155991687194967395319822),(747,3186995),(749,127007485984943),(750,3187015),(751,1053956124741918895),(752,299601136580997818180438376462),(755,3547447),(756,3383611),(757,1058448728514674833),(758,4316799350066922192914),(764,3547457),(765,3252579),(766,1720409),(767,14647165200672710262850),(768,14942313105852063088706),(769,3579064710499651502097),(770,15052993570294320398402),(771,7626485626920758319577906935300162),(773,279804675603033005060243652679),(775,3023183),(777,3481935),(778,3514703),(780,100617260548239),(781,3514721),(783,11806208973589243494429),(785,1058459725644292241),(788,34156139369260889183739936),(789,8043627195683594027164),(791,1053945129088696474),(792,1445717610041311280),(795,500915750973232424705161973518060919259202),(796,2941263),(797,129207784399021),(800,63169953139549035506647062),(801,13318999609771288756258),(802,36574286156395326617550880),(804,15503917215),(805,11437508310082001494038),(806,34156139261156903793066016),(809,11806425149670160719904),(810,24181431311140196295327758),(815,222109201236019),(817,23879015370781403396653070),(819,87971601760401),(820,13577348635934461657136),(824,8634058125577939419334),(825,846779546229530781),(826,1292595222710714416),(827,1094495120471482569),(828,15638003897),(829,299615645461891771489036132384),(830,14497136799),(831,38884584207287975284874406033407541280),(834,16926990841650492131713038),(839,113259362132049),(842,8486322008206566809616),(849,34156139337730741036646417),(857,8486186877128538316823),(879,5829855740962542395422),(894,34155991763778153507848224),(907,824246703410585742),(910,15638143153),(911,71032546345138024651022493),(912,1062978719374221482),(913,102816485294234),(914,8966176092744169619654),(915,8375664079363223412878),(916,34156139369260888915304480),(917,767592344306962147308412084274),(919,10671571086),(941,15704998003),(990,1035926881885814886),(992,15705350362),(1009,133605361385670),(1010,1639370194860736556),(1011,101167352111254),(1012,9664077871),(1013,133605428519114),(1014,12322934001327489499206),(1015,125359158403281),(1016,1896081971361808440),(1017,113813011112078),(1018,15503917209),(1019,8412692695292820635790),(1020,120409073991837),(1021,11142049619144025038865),(1022,3383655),(1023,16309248089),(1024,3383583),(1025,2629919),(1026,1445673074652561430),(1027,15705260218),(1028,1364715488643178534),(1029,19647258425742143007178777),(1030,126451421356128),(1031,126454038577241),(1032,69518842983037269615321177),(1033,2629935),(1034,10201464921),(1035,1292586425275514912),(1036,1058459725644046478),(1037,8966072492907558264984),(1038,1950094376537817120),(1039,1292568830941724704),(1040,103366643826715),(1041,3449209),(1042,15571149026),(1043,1445722008624889912),(1044,279803768724178316658479456278),(1045,3088753),(1046,1697919188905623600),(1047,1026937277300465809),(1048,837722313356206107),(1049,15503868057),(1050,119311240405144),(1051,1026940026280878283),(1052,8929061902373466005673),(1053,125358889861273),(1054,1769615),(1055,14497218767),(1056,10604380193),(1057,3383599),(1058,14631256184),(1059,1058449279075868826),(1060,1697910392007360544),(1061,299615645461932312132019552281),(1062,36574286124865180886564896),(1063,119859250970654),(1064,12986944725439260139551),(1065,32947139713123221101887532),(1066,13872496542763753201752),(1067,8412557571909225906326),(1068,927794302950825999),(1069,36574286196931022469922886),(1070,14631256176),(1071,126458468450406),(1072,16309330098),(1073,33853022344527157685223464),(1074,1058466873409683663),(1075,14497210518),(1076,1020099166546597742856454406176),(1077,269902968788123804504984715298),(1078,111526358554691710335696904),(1079,1508768004556062768),(1080,1058448728514674830),(1081,11142297321521979711530),(1082,119859251167286),(1083,23878056036510077672480790),(1084,127558852591791),(1085,1094478076094898346),(1086,11806425149669892284448),(1087,981870488190722141),(1088,6493907013966452818001),(1089,981898531575742554),(1090,12987016787981636935697),(1091,100615985512590),(1092,11437526296992653131814),(1093,972878685924491417),(1094,14027399318),(1095,299615645646426784365235789894),(1096,36574175493949131160223792),(1097,14508844018487257410519054),(1098,10551974489564368805902),(1099,1589895470011703334),(1100,7490080713748104462364),(1101,1445681871819423758),(1102,14508844000472858901004302),(1103,12987485162342346924063),(1104,19647258394216945615552526),(1105,103914385440826),(1106,2892097),(1107,29319845686888028321480733),(1108,24181431311148993462222862),(1109,29319845682366284873023505),(1110,87421711761561),(1111,127007553347786),(1112,120410416455834),(1113,3383607),(1114,36574286084320138514333728),(1115,1400655221998616608),(1116,19647073926779507122053142),(1117,195611453197918226425913270294),(1118,2547999),(1119,10738720913),(1120,1040432131183337622),(1121,125359158419656),(1122,932341340804694166),(1123,14315123807345938333762),(1124,1589797059895279630),(1125,29319845722916825407553568),(1126,986391133402873998),(1127,8670811988390934077609),(1128,1094503917571219669),(1129,1062978718233223343),(1130,1094504467595583658),(1131,19647258394225192422604814),(1132,3383631),(1133,29319698112943136232964110),(1134,114363102470286),(1135,2744607),(1136,24181431293125797785845777),(1137,127008090243279),(1138,1044962120432017583),(1139,1040432130981970062),(1140,8929061886975671803965),(1141,13208413754460270542886),(1142,19647110820264355939139598),(1143,116560246309013),(1144,3481969),(1145,1044962122311000233),(1146,1089973376687325334),(1147,127007553347726),(1148,13960339598),(1149,716158662750707862),(1150,113256207884352),(1151,932342440987377806),(1152,8486484158686758821927),(1153,12214255646),(1154,103366643761203),(1155,767579650770084912868771586086),(1156,13893189774),(1157,65289669010057027776749704),(1158,127008761307319),(1159,102816753819802),(1160,2398328957001978265617),(1161,16624574905800796888285198),(1162,247613398103517356855681761290),(1163,247607957051759260403119570954),(1164,13872496542212319518776),(1165,13872496542762679066649),(1166,1855586954687938592),(1167,19647258394225192691040270),(1168,83567246254135),(1169,127558852665510),(1170,990912328639144095),(1171,66196326350660617758793871),(1172,1062978719844098255),(1173,13208332681418425950255),(1174,113810192195734),(1175,129207784259693),(1176,101716705263788),(1177,1058466322848465038),(1178,96718529974000387191210001),(1179,111225640025575111036100625),(1180,13872496541113814548536),(1181,109413219557518),(1182,1058448728581857422),(1183,711635265403674654),(1184,1026941125658230984),(1185,134706416222358),(1186,279794095952431733781381193750),(1187,19647258430258388293386262),(1188,103915594293390),(1189,96218677321870),(1190,1693488158186602552),(1191,1693481561116835896),(1192,95667175825457),(1193,79169199677487),(1194,10201014327),(1195,118761148981398),(1196,133605361270938),(1197,3449191),(1198,127007486197902),(1199,115461070446742),(1200,1720487),(1201,1026942225169875094),(1202,936862535503962271),(1203,114363102478503),(1204,87420771614784),(1205,14496882838),(1206,14094508182),(1207,120410617782426),(1208,99517681959056),(1209,71335294313374946251989142),(1210,747680009636225049),(1211,14094557334),(1212,12416557208),(1213,1693488158186733624),(1214,932356186829086879),(1215,1042418959786412277015595376678),(1216,1094477526070509718),(1217,100617260679225),(1218,100617259786279),(1219,1094477526070542490),(1220,12987016787981636993041),(1221,1099011914909311159),(1222,133605361385622),(1223,129207314784410),(1224,125358017396889),(1225,1094498968963555482),(1226,1058466322915647686),(1227,19647110851799450076315670),(1228,6715263390866586460175),(1229,7600878300365559554063),(1230,34155069322960886986653713),(1231,14160887867),(1232,1094498968359362743),(1233,127007620407462),(1234,8634067138824709456076),(1235,16926990841650492131688462),(1236,1035927977369919527),(1237,986391685037965471),(1238,71032767710572707816292511),(1239,29319698112917294823981070),(1240,15503868054),(1241,8412665670396320243912),(1242,127007687565462),(1243,1094490172064940138),(1244,114363102445735),(1245,129207784661197),(1246,129207784562893),(1247,1099011915446182071),(1248,986376289995956366),(1249,127558852665527),(1250,1589814654229102662),(1251,29319698112943136233275424),(1252,102815746965565),(1253,29319698112917294823981078),(1254,13577312604388730871887),(1255,133055538471123),(1256,12987052816778052313120),(1257,819708463931842614),(1258,824251651682672790),(1259,15503868063),(1260,8634058125027915120782),(1261,1067478470241165512),(1262,13356171447),(1263,8670987648019868377263),(1264,100953275647418391828496463),(1265,1769682),(1266,127008761389254),(1267,13960339658),(1268,29319845686895725909377038),(1269,16443416786),(1270,111225344855148633803726895),(1271,14094090329),(1272,1094477526137757874),(1273,12349530290),(1274,289712427268365160154757873716),(1275,13208413754460270772294),(1276,824256049930616982),(1277,1040455771153162409),(1278,127008761307302),(1279,7969930276536218427532),(1280,1058466873409683661),(1281,3579082724901046706193),(1282,12322843926036474355726),(1283,133604958249113),(1284,8707921672962785788108),(1285,36573843362462369485094944),(1286,10551893412126692425745),(1287,819754099772031030),(1288,96718234826095207838384153),(1289,100065759207481),(1290,1040456872140914830),(1291,15503917239),(1292,101167352111257),(1293,14496096279),(1294,1040428282691272873),(1295,113811735707807),(1296,120410079993883),(1297,34155991687204313848217632),(1298,96768768680078),(1299,14094090383),(1300,1765467132109586471),(1301,11806735945873540644896),(1302,7748465777505060724878),(1303,125359158263965),(1304,2744641),(1305,11806461196059701379097),(1306,8929070911221921120426),(1307,10551947455322220896270),(1308,100957333674368742474727496),(1310,1094503367144325326),(1311,127008090169494),(1312,114363102478481),(1313,16309305557),(1314,133605831155925),(1315,118760544854169),(1316,133605830860978),(1317,133605830877365),(1318,130305953980587),(1319,247616118703174372530829410332),(1320,8670996656319507349657),(1321,842274297670443158),(1322,62871706699349633019265160),(1323,15503868087),(1324,13960339601),(1325,16309248216),(1326,29319845722916825407619104),(1327,1094503914618151085),(1328,14497136807),(1329,1058466321506099357),(1330,134706416484531),(1331,127008761258150),(1332,10551785325185745502233),(1333,113647550331341190040584248),(1334,15503917206),(1335,986391685037965469),(1336,14094483479),(1337,14093443095),(1338,4259546203733792019200943212191770),(1339,8412701700842472407194),(1340,133053592027315),(1341,1089973926376063130),(1342,981870487184031777),(1343,1094478076094898330),(1344,133603213639863),(1345,133053390503966),(1346,1026941125658214554),(1347,1058466323519676623),(1348,8670996659617572446408),(1349,73148683042801838890270862),(1350,8412701705241055789210),(1351,8412701696994047139994),(1352,1062970472500002995),(1353,134706416238771),(1354,14027399311),(1355,133055537922191),(1356,129207314809039),(1357,8670996655768945770638),(1358,121510666248348),(1359,123616834470152191827386402),(1360,1288114707726852110),(1361,125358218535071),(1362,1026942225639629000),(1363,2373324208112046637570627813646370),(1364,133605831172274),(1365,127005942538393),(1366,2028404386888390116774549011972106),(1367,1094498968963334326),(1368,1040432681274695830),(1369,977382834770772112),(1370,981868288160776225),(1371,11806208973588706598929),(1372,14295883926),(1373,52780920610863),(1374,127007553347743),(1375,15503999142),(1376,73450766964291902237212876),(1377,1058470171944542378),(1378,837748699420827695),(1379,129206173147179),(1380,995409330659524750),(1381,15975389310327646928934),(1382,1089973376486047912),(1383,1026940026213752974),(1384,19647258394225192691089440),(1385,15638012054),(1386,1445686270402904102),(1387,15503999119),(1388,15638249622),(1389,13288783961),(1390,120410080534685),(1391,127008760971415),(1392,101167352037535),(1393,1035927976296177703),(1394,1360178899908419626),(1395,927828394320977935),(1397,34155733468823776722681870),(1398,10671562897),(1399,134156727894235),(1400,160949132097932079029763121166),(1401,7674638245172531699743),(1402,12322934001327489499150),(1403,927803650880184367),(1404,927828388952268815),(1405,1089970077414260850),(1406,837768498281513018),(1407,986391134678106271),(1408,96218006151321),(1409,11812593834),(1410,102816149790893),(1411,128104850071694),(1412,98967590600768),(1413,103915594293407),(1414,56524108186543937176166553),(1415,36574286124867380446691360),(1416,12416606375),(1417,1040445325658235025),(1418,1094503917571063974),(1419,1094503917638443174),(1420,102816753819818),(1421,101716571013289),(1422,12282380463),(1424,8929066404873380405418),(1425,127008761307311),(1426,129207784300717),(1427,842269349196808334),(1428,788225053955334286),(1429,100617059385486),(1430,702645111263797276),(1431,981868288160776281),(1432,36574175471427282584936465),(1433,116562326651030),(1434,981886983817895994),(1435,240188175867049786649616719886),(1436,8929066405422263689371),(1437,56524034363536096271450254),(1438,1053962723422486682),(1439,11745353882),(1440,120409074032799),(1441,130307833036971),(1442,986391685037899935),(1443,8929070911221921120410),(1444,8929070911222122463386),(1445,53199082463666751791022216),(1446,102816485359786),(1447,1058470170803527855),(1448,1058448728514551950),(1449,8670811983991813693582),(1450,1058456975657263213),(1451,36574175493945280184918033),(1452,1058448728514478119),(1453,127008761053359),(1454,96768768680081),(1455,1040455770481934478),(1456,11812593815),(1457,1720463),(1458,13577348635934797389872),(1459,127007553347729),(1460,133055537987614),(1461,990912328639144093),(1462,15638143161),(1463,1094503917571219657),(1464,1053962173465305230),(1465,977391082450165909),(1466,1089973376687399062),(1467,7600761199081552486428),(1468,119860794867915),(1470,12349530255),(1471,127008760987814),(1472,824246703410593945),(1473,927820695659610193),(1474,1089997561312190569),(1475,1053968764226060393),(1476,98967590600824),(1477,711654513232969761),(1478,8043618117555973234715),(1479,101167352135833),(1480,124806650757288),(1481,8412557571359201657000),(1482,8043627195683057156252),(1483,13872496542763753201720),(1484,129205167063215),(1485,1090000867968204970),(1486,8929246549407895470222),(1487,68915671624569631903293594),(1488,113811198918822),(1489,12349530278),(1490,12349530281),(1491,68915671629080378624770198),(1492,8412557571909225906343),(1493,153824247165813226898073070772647151149090),(1494,15571148966),(1495,128658431565990),(1496,12323339334091253866510),(1497,1040432681274720431),(1498,133055538389142),(1499,8375664084311025746090),(1500,19647258430254539801411598),(1501,1053941280395296874),(1502,927840490828922958),(1503,8486430115490425069607),(1504,981870484633411611),(1505,1026942225572528328),(1506,8929151952371149299727),(1507,711654509138894875),(1508,69518842685763405895426071),(1509,86871620321313),(1510,113811735838895),(1511,38219077798237607464932362195090923552),(1512,101167352135839),(1513,1035927977906790439),(1514,1094500068474699926),(1515,133606300934298),(1516,1950089428668399654),(1517,14094295210),(1518,129206509478058),(1519,10588940058399664103456),(1520,15237276345301798739990),(1522,1292559484488859662),(1523,129206173704365),(1524,1040432681274704047),(1525,113652751966364216383176756),(1526,819740898450939932),(1527,127558852329543),(1528,113811266068646),(1529,3288653839),(1530,842269349196734606),(1531,127558851551271),(1532,10551893420373096783894),(1533,16242262234),(1534,86869472190497),(1535,31074314831330990329219108196030078990),(1536,133056612122702),(1537,128657491869774),(1538,23878683284360327426474001),(1539,819734301381173264),(1540,96720780832567248749453344),(1541,16242262245),(1542,91281500151093737711550502),(1543,981870488190181403),(1544,279803768724178326555694850080),(1545,247606446115904219445924741148),(1546,65889888668765151050661916),(1547,15938405764483546472462),(1548,123314123386407213708361757),(1551,2028481148842970340611067096481802),(1552,12987449133545864831007),(1553,6491118844266153468700924303376398),(1554,8117346603139205382289),(1555,6863008500583537827867),(1556,8117382631936224346265),(1557,9003002017000365129817),(1558,129206375235754),(1559,133056611729438),(1560,819741997962543137),(1561,128658095661223),(1562,15705260144),(1563,927841584031473721),(1564,6715425585332478287929),(1565,103915124400186),(1566,86871888822305),(1568,10604478497),(1569,981870487184056384),(1570,12483190848),(1571,1026919682966642856),(1572,1053944579467083944),(1573,16242262202),(1574,128656686399566),(1575,13873005512194010202168),(1576,511822898926746058105587992600947309428764),(1577,3579078221848289452046),(1578,15704998008),(1579,128655343992862),(1580,7600896314764337471503),(1581,15705260152),(1582,126458467803238),(1583,128658297274470),(1584,128655344189494),(1585,126456320385126),(1586,11806704430571753766944),(1587,83570400698401),(1588,16241868891),(1589,83569393541151),(1590,16242131130),(1591,86871619936289),(1592,119859250921496),(1593,133055537938456),(1594,711654513232846881),(1595,98967590600816),(1596,927825092632322126),(1597,981883686357368922),(1598,837753100084912186),(1599,106393072869272050417238048),(1600,1035894442332856384),(1601,12987435652984156684320),(1603,8043708236831480209423),(1604,91281943089141334170525734),(1605,15704998000),(1606,1094477526070509711),(1607,1058466322848464977),(1608,128658297012326),(1609,981886985429156008),(1610,1049452525919731854),(1611,1094501716937040022),(1612,125358218330257),(1613,119310770569368),(1614,127007486197841),(1615,279803768576604378913216659487),(1616,16241868896),(1617,1089998115900416150),(1618,13577312604388730609711),(1619,127008090218646),(1620,119860593377358),(1621,14161494128),(1622,8523422702080093708430),(1623,8670987648569691291822),(1624,16242131056),(1625,1040455771018895529),(1626,702640713217220636),(1627,891791900586811473),(1628,127005942538399),(1629,100616052662417),(1630,16309248143),(1631,85769423691809),(1632,12322861933837510909966),(1633,8043483056850581823504),(1634,1067478468093370536),(1635,391232577913114373320123613214),(1636,133055537872912),(1637,102264246001680),(1638,133053390389264),(1639,102264782872600),(1640,133053390454808),(1641,128655343943704),(1642,119859250855952),(1643,1058466322848464911),(1644,1040455771018879144),(1645,12483190896),(1646,12483231859),(1647,16241868920),(1648,15704997984),(1649,1884256),(1650,13208765039629923311714),(1651,12483125344),(1652,73450656103665879947215002),(1653,299615645461891771488432029721),(1654,1094493469257687190),(1655,837753100084658209),(1656,788217356233130129),(1657,14630674496),(1658,16242131008),(1659,134155184078957),(1660,8412701702492075384986),(1661,102815075917981),(1662,57128054056024804384047118),(1663,463043377573595008880301309966),(1664,133055538380878),(1665,15704416368),(1666,14631256128),(1667,15975389310328250949664),(1668,16240869435),(1669,15703998523),(1670,16309199026),(1671,16242262080),(1672,113262180851790),(1673,128649974259743),(1674,120410617389210),(1675,1035914782559707169),(1676,66497856869826268782346380),(1677,7674566190327542120463),(1678,851282596235411485),(1679,133056611680280),(1680,133056612319334),(1681,85771571437601),(1682,125904685375521),(1683,71032804604059206840533146),(1684,3204997087722713151561456230334494),(1685,68915671633582329186009230),(1686,986391135013560462),(1687,1089991518629257375),(1688,65289853522512868277403784),(1689,34154552733070276633559054),(1690,96218677297201),(1692,120409073909919),(1693,127558852591759),(1694,96217938993297),(1695,684626315714240545),(1696,113810192195737),(1697,1053967121334788255),(1698,15680241426590918516753),(1699,911194596387658596399815712833),(1700,53499136950526345413591072),(1701,6862837375893064073265),(1702,113810125045910),(1703,13892837530),(1704,15772459210),(1705,65289816399338940839149704),(1706,100065759199289),(1707,128657491476510),(1708,5313130711024602046502),(1709,981871586695659553),(1710,51683349887643250088689678),(1711,128653464518689),(1712,127008089964719),(1713,127005405601937),(1714,837756952133451792),(1716,119857371365409),(1717,981897974974726225),(1718,125358017421465),(1719,133603213631654),(1720,16926990787607296603275286),(1723,14630518843),(1724,11806425149670160793647),(1725,927828391167139870),(1726,133606166454455),(1727,102815008792729),(1728,15571148975),(1729,299615645461932318730632953888),(1730,102815008792718),(1733,1058467422225785007),(1734,31074314910561873258641492229551808526),(1736,2629913),(1738,15705260096),(1739,1053900591283314717),(1740,1053928081825734689),(1741,1053928081825996833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x166c5c782df034d 0x2a7424483411036 0x28f452f841b04f2 0x1bda1a0c14d00e2) (w 0x1fa444986f3198e 0x1104043884115ce 0x33b44988009001e 0x2a040f881b11302)) (q (w 0x414095813301a2 0x35f453f887b01da 0x297c1a0831d0e3e 0x1c60a68a3d00e2) (w 0x4ae15a800d0481 0x6c2099c00d1655 0x2f3c398414d847a 0xd060068a96856b))) (q (q (w 0x125220dc46f10a5 0x2fa40d84489914a 0xca416082430b37 0xf2238fc32b0ca6) (w 0x233c251481b97de 0x25e45c981e313f6 0x28ee0e28ab1057e 0x144a401c8030289)) (q (w 0x18843278493075a 0x3444334a3d87d2 0x2ba602c83c8952f 0x2e7a58fc8df15e9) (w 0x186c24a4b2b8212 0x2e7e5f2814696f7 0x205a5e7c3130369 0x8aa40bcbf907c6)))) (q (q (q (w 0x25448a4be383a2 0x364406c44138826 0x7445564be590fa 0x8bc1168099006a) (w 0x16cc2c28147028a 0x11a43d44aad8512 0x26401a857a97df 0x210c5fc8145045a)) (q (w 0x137260dc0591002 0x2f8c0da44dd83b6 0xcb4556832a836b 0x2540a14aad8bf2) (w 0x308a04ac0b701b2 0x125205bc5f90b0a 0x11441d4be38c5a 0x5fc576869a983b))) (q (q (w 0x5ac37c817d0d72 0x30fe3db8c238eea 0x29d2642c83b0d71 0x1f743cc87b707c6) (w 0x41c62586f9072e 0x34545b5838701da 0x110461f87c91282 0x2e1253ac4190676)) (q (w 0xfa43cc860716ce 0x1a6c1ec83e307da 0x208c3108989092a 0x30fc3c385ad1002) (w 0x2e1439446078fc2 0x10fc3cc8361198f 0x50c02580b5074a 0x1f240768607028a))))) (q (q (q (q (w 0x181e3db8441187e 0x205c02c80b50149 0x1cb41e9879907c6 0x20c03d81fb09ea) (w 0x4f409c8305008e 0xcfc2208c3f0c0e 0x14043ee84250812 0x1edc5fd85690a0e)) (q (w 0x108c53a8c6d063a 0x60c023407b8832 0x41467d813d0107 0x15a4283807b0df2) (w 0x29d46368bfb063a 0x1ee19f84250846 0x30fc28086a30fb9 0x181e5328568884b))) (q (q (w 0x1a6c396824d084a 0xc143db818303f6 0x1dd40828cfb0606 0x29960fd894a884b) (w 0xc742124a758362 0x2d040ff44258882 0x1ec2128bfb0ff2 0xc1410e8606884b)) (q (w 0x41421283190606 0x14f42b4442580f6 0x1ae2676c1a10a0e 0xb6c0aa8d37817e) (w 0x1dd43f0884d0096 0x1edc2968aeb07c6 0x4e26b3cc3f0ad2 0x331a041c13d0106)))) (q (q (q (w 0x140427887b70986 0xe1c2208c3f1ace 0x1f741a2837f06ee 0xf8c2444cc78f92) (w 0x1edc3f08a331acf 0x11043e4883b0d72 0x331c18487751ae7 0xe5c1ca87990fba)) (q (w 0x31b46258add020e 0x109603d8c3f084a 0xc0c18284f50c0d 0xe5c6b98798998f) (w 0xc746368c4b072a 0x13c44f24d738612 0x212c29687d30ad2 0xe5c3cc83e3109a))) (q (q (w 0x1f842208c6d1896 0x2d0c3034d758fba 0x4243fc8cc70606 0x101c0068976998f) (w 0x35d4663839907aa 0x20ec1bb86b905b6 0x1ec3e48837068a 0x1f746b987e10f6e)) (q (w 0x2132663cc3f0eea 0x1d1c34d82cd07de 0xa8c09f8b8f030e 0x181c296853d16e6) (w 0xecc1da84530ad2 0x1f746b98cc70672 0x30fc3db87750fc2 0x1e625b9c07b0882)))))) (q (q (q (q (q (w 0x186c457849507c6 0x21f467585f70fa6 0xdec35c87dd05b6 0x11043e483451076) (w 0x14143038302998f 0x1f8466387749ae7 0x35cc423872d0f6e 0x304c1954d73987e)) (q (w 0x17442f7822f065a 0x51444985af1002 0x1282609c24f00b2 0x304c0d889df10f2) (w 0xdfc3ee89e70f32 0x1f241a2837b06ee 0xba461f87110f8e 0x35ce5fd8d7301da))) (q (q (w 0x12846bac83308a5 0x35cc19c850509f2 0x1be418e8bfb080e 0x2dcc0518115084a) (w 0x1f82212c77500f6 0x33b2663c7b7198e 0x30b46634ced8642 0x30b6625872d03fa)) (q (w 0xf8c4258d810fa5 0x1f844ca82db0f32 0xdfc3ee86b90f6e 0x1f241a2883b06f6) (w 0x14f40ce84e6998f 0x35ce28283390ad2 0x7ac0f680e31069 0x4bc0988afb0782)))) (q (q (q (w 0x13246b9831f0252 0x14144dd84a1038e 0x1dd46768c2d198e 0x1194234842f085a) (w 0x2dcc2128c6d1896 0x1ae203dcc3f00f6 0x23da1e0c44b1a7a 0x186c24a842587b2)) (q (w 0x33ac43e87d30bee 0x54c0c286b905b6 0x27d2031c063187e 0x135c208829307d2) (w 0x151c2a284950922 0x17cc2fb88230c36 0xa4e16d887d17ca 0x1f1c03180b51a6e))) (q (q (w 0x18e3968c3f0f0e 0x1ae40c280c10ccd 0x21f416682db0e8e 0xf8c24a862d0bf2) (w 0x1f8461f80630f32 0x2bb435c40638e5a 0x18e3f080630896 0xffc333c9bb0689)) (q (w 0x27d63e488c308ca 0x4540828c130df1 0xba407687110f8e 0x2f961f187b696e7) (w 0x18142b48c1b1239 0x144c1b385010746 0x2f9457483c70a2a 0x196430b8409083a))))) (q (q (q (q (w 0x93c61f8059155a 0xd9e3e387870e22 0x224c076845d17dd 0x13ac3ec84fd03e2) (w 0xe8e2808387187e 0x13bc22e82f50b75 0x16cc60d822d028a 0x144c32c864f0b0a)) (q (w 0x30fc38887870746 0xc2467b43a3878e 0x17e4478832b13da 0x93c24a862d0c4e) (w 0x13be61184eb87c6 0x1f4c4da80b50525 0x1e1c3e387e119d6 0x1f2464287b70882))) (q (q (w 0x13bc3cc8419067e 0x308c22084230842 0x231a149c7dd0f6e 0x93c3ee44218aae) (w 0x1f66220883e89df 0xb0416d8aab0d71 0x2fbe3f788ae923b 0x308e1bd83771329)) (q (w 0x1dd23fdc2510ff5 0xf54025822d049e 0x1fec34d83f3069e 0x7ec396862d0b0a) (w 0x17c34d43f383e2 0x124c1ec83ef07aa 0xd4c61f87b707e6 0x1f24517846d0fba)))) (q (q (q (w 0xadc09582bc87e7 0x2d32616c1fb036e 0x32163e48afb1726 0x2ce2663c10b08d1) (w 0x27641eb4b399502 0x183e30783c693b3 0xaf259bc3e5166d 0xe6259cc0cd1672)) (q (w 0x16cc0a243b18762 0x34de58c8a3499ef 0x198a6aaca131aa9 0x1194542838701da) (w 0x11a42d98aa09ae7 0x13e41d78a089afb 0x361e23684929413 0x362605c81631171))) (q (q (w 0x57402980fd0285 0x202e0b1880a9b1f 0x31926c8c24f1445 0x30dc3b24d9383f6) (w 0x367e18e83009b3b 0x522594c1f71651 0xfc435414980b2 0x144c144831303a2)) (q (w 0x21f4195822f00ea 0x17e42c285930c9e 0x164e0b9861711b2 0x5126d0cd930361) (w 0x143424a481f903e 0x17bc3108547065a 0x368e2d688011046 0x36960ce81a104bd))))))) (q (q (q (q (q (q (w 0x93c43e80590515 0x79c025881a9b4f 0x36a60dd8a1d0482 0x12526d5c3ef0925) (w 0xe544694dad87c6 0x71c5d04daf8a0a 0x36ce30d8daa9b63 0x136a6dac5eb04c9)) (q (w 0x2840a244db83b2 0x36e62c58c189b6f 0x5126ddc1ff0601 0x27dc3b74dbd8096) (w 0x1d2449c87409b7f 0xf841ee86049b83 0x370e2a5874287c3 0x75c106828f122d))) (q (q (w 0x36c196809501b2 0xa3e086846683af 0x8ec58d821f18ed 0x3b41824917853e) (w 0xcb42f78801141a 0xb0411d89170486 0x1bdc0b3806b0f2e 0x34ac02e869900ce)) (q (w 0x1f143f382730386 0x7ec68149178ee6 0x70c4c087dd122e 0xb7416f8c76922f) (w 0x70c48b82be9a07 0x75e0eb8328922f 0x245a402c8050651 0xb343a5491781a2)))) (q (q (q (w 0x57436d4dc58ec2 0x4043ae4dc78eee 0xb3443e4dc98f4e 0x372e3a387750fc2) (w 0x8aa635cc6b0ed1 0x1f643cc4dcd849e 0x312a6e7c3d907c6 0x2a3a6e8cc6d052e)) (q (w 0xf643ec4a8f872a 0x1f6661f84930922 0xd14016837b0115 0xcac1768872805b) (w 0x28526e9c5f90b0a 0x247a6eac7c9016a 0xcaa6ebc89305de 0x375c17682f51006))) (q (q (w 0x121a17ac24f00b2 0x93c6eb814505da 0x375e05a81429007 0x2952307c60f0a25) (w 0x16243e94a55875e 0x376e24180a29bb3 0x1e6412082f50e59 0x20f41b0895d14c2)) (q (w 0x30fc27f87750942 0x1ec62587dd0ebe 0x31b42418add0df2 0x90c225889092bb) (w 0x2e1411f86b91aaa 0x4446b68a610fc2 0x1f4c3e48299107a 0x249c1eb4ddd86ae))))) (q (q (q (q (w 0x14046ee87dc924f 0x12844dd89f509f2 0xffc67681fd00f6 0x2574636848308ca) (w 0x2f945114ddd9896 0x133412187dd0f32 0x249c06387751aaa 0x29b450b8d811ac2)) (q (w 0x33b40fe8ddd06c2 0x11a4232895d07fe 0x120c03d8c3f1896 0x118c4f1495d98da) (w 0x1cb26b0c48300f6 0x1f8417a884b1bb2 0x1be43ba8d550f6e 0x1f7406686b917ca))) (q (q (w 0x20f4088843d1322 0x358468a89b306ae 0x1ec3af8c3f0f92 0xe5c3cc83950906) (w 0x25766368c4b12ba 0x334463e82db1099 0x376660981b09ac3 0x214429d80af1855)) (q (w 0x6c412e874b159a 0x13c02c861b199a 0xf8c289860f0cae 0x250443283870e9e) (w 0x90c3ab8c6d0906 0x312c3ae85070a02 0x31b40838a8307fe 0x4e40408046815f)))) (q (q (q (w 0x2bc68a841f027a 0x31b42418c4b0a0e 0x20619f895d0a9e 0x2be2b4841d13d5) (w 0x328463684830102 0x12842738d808103 0x14f40fe89bb033a 0x14141ca856909fa)) (q (w 0x1d5c2418ced068a 0x31b424180ae8a77 0x1d3c5818dd8815f 0x1c043aa839709ea) (w 0xffc232465781da 0x41c541816b0cae 0x32846368c4b022a 0x27ae1ff8d148caf))) (q (q (w 0x2bc3ae874b0cae 0x120c625853b0102 0x2064ae854f18da 0x2baa057c3ff18d9) (w 0x843ae83f51a36 0x1d3c19f8603199a 0x5ac6258c6d10ca 0x1d5c4a083870bfa)) (q (w 0x2a0c0578ca118da 0x3b408381290262 0x31b42418c3b1146 0x153c0408c6d13d6) (w 0x31c07140af92ba 0x132466881ed03d6 0x1cc4250880b06c2 0x7f458e81b91376)))))) (q (q (q (q (q (w 0x4a427e8a8304fe 0xe540768107025e 0x2bc1a28505131e 0xc7c19088a31876) (w 0x31b462580810612 0x2064ae854f0eae 0x10fc0fe846309f9 0x202c39880d1163a)) (q (w 0x31b46b6835719a2 0x3b419c87571896 0x33b4083827f1506 0x120c62580810676) (w 0x228c18f830918da 0x2142057c95d0a9e 0x334463e8a33114a 0x1d5c6b6412999be))) (q (q (w 0x122451941318672 0x337c63e83e319de 0x4c4668875d1942 0x2bc23483970e9e) (w 0x120c62583091146 0x2044ae854f18da 0x9fe0838082815f 0x1d3c0c383e31ac1)) (q (w 0x4f409c8397008e 0x5ac66f8c4b08d2 0x11e636827f1506 0x249c42683e30e9d) (w 0xd5c6688c7d05b6 0x312c231813109fa 0x337a09ccc6d19be 0xf8c6b6813d9ac2)))) (q (q (q (w 0x11c09c88650e9e 0xa9c13f8a8302d6 0x3284296874b0a7a 0x1d5c05785690eba) (w 0x33b419c895d0a9e 0x120c62580810676 0xe5c3f9404798da 0x4e62ac8046815f)) (q (w 0x20213fc3391ad9 0xa9e4ae854f0262 0x4a448c83a7149d 0x1d546348c7d01be) (w 0x17cc411854f0e9a 0x58c66f82db0652 0x94c196412999a2 0x14c431683150bf2))) (q (q (w 0x1ca409e849509b2 0xb6c380875507c6 0x153c63e8cd119be 0x1fcc54a89e6827b) (w 0x4a409e874f072e 0xa9c650874b02d6 0x2041b18c6d022a 0x312c023875d0a02)) (q (w 0x1d62023c95d0a9e 0xd5c02581b10b12 0xf8c57584eb1096 0x334416d8c7d02fa) (w 0x4c466f8ca10e96 0x4e43ae80810906 0x2b741cb874f070e 0x31b462580471506))))) (q (q (q (q (w 0x3322023c95d0a9e 0x12c02881510306 0x27b432c8585045a 0x13d40d88add049e) (w 0xc7418281f1108e 0x376a040c501020a 0x4a66878cf509ea 0x2b745fd80811961)) (q (w 0xc1409483c3149a 0x2060238105063a 0x11c0828d4f1a01 0x107c05840818102) (w 0xecc27680830302 0x20424180a316d6 0x4141818305043a 0x15a2040c047063a))) (q (q (w 0x120c5b58607083a 0x10a404140a3863a 0x20e3038569067e 0x124c0258353196d) (w 0x210c30d822d18fe 0x6942f785f7145e 0x2c6236827d1456 0x1a405b862d1905)) (q (w 0x2c406581550096 0x60c0c08cf512a2 0x20c23684ed02ae 0x2fec42381f90362) (w 0xc0c0f880810146 0x11c18e8105060a 0x2bec2a68c7a8103 0x2c650284928107)))) (q (q (q (w 0x18b2094c1f11151 0x16412783f9155a 0x51422e8af48263 0x18b431085b311b2) (w 0x1642a687dd07f2 0xb2c57841399a02 0x5461c38b54827b 0x185c1d142a78a26)) (q (w 0x1e1c3888059155a 0x13ea18fcc3f0f8e 0x2fea1b1c4a10ac2 0x28d21d1cc6d1732) (w 0x314c36c831d185a 0x9743ee869b07de 0x1edc3d48afb1636 0x107e6368bfb03f6))) (q (q (w 0x239c19f806b0731 0x2f9c18084a10c0e 0xc6c5928b210446 0x2fec0fd83a3083e) (w 0xb3440f43a398da 0x1f843a380ed0486 0xc5c64283051732 0x7ec1d1819d0342)) (q (w 0x1edc0b58c6d17f6 0xb3445b88888747 0x1f843a38267083f 0x68418b8c850602) (w 0x90c53287b702d6 0x21c40d481fb047a 0x31b45fd83a30096 0x2c945ce8b20847b)))))))) (q (q (q (q (q (q (q (w 0x12c532823d034e 0x2fec0fd87c90746 0x19c473423d98da 0x7ec5928b210942) (w 0x2fec0338a648747 0xe8c041442998da 0x22421d1cbfb18da 0xf042f581c7170a)) (q (w 0x90c1328501059a 0x1f742b487e10e8e 0xc5c1528c851732 0x1be421483a30342) (w 0x2fec63681fb047a 0x36cc2fb423d8f6e 0x18c43e84730d36 0x41416686d9187e))) (q (q (w 0x1ea464283050e8e 0x67411e81b10f6e 0x1f843ee83170342 0x24dc5e743a398da) (w 0x23c4195893504aa 0x36ac31686270bf2 0x210c04086d908e6 0x1a6c0bf83ef10d2)) (q (w 0x95637c87c70e22 0x1f841d181f100c6 0x1edc3d482810fba 0x1be411e81b109de) (w 0x8f403187b68747 0x144c20d84928783 0x17dc26b88f10c36 0xb5c43e8a230bea)))) (q (q (q (w 0x9540bf83ef032e 0x13a43f083c10d36 0x13bc3db87a90f0e 0x7c437c823d0362) (w 0x2e120cbc7dd17f6 0x1a6a12ac5151972 0x9541e0c3ef0782 0xcb418482c1146a)) (q (w 0x189c2fc88f10656 0x6c427787b70c5a 0x65c63686f9047a 0x1eda12ac3a30fba) (w 0xe8e3ee86f90782 0xf0618e81050609 0x5dc12a83a30925 0x65c1e086d908e6))) (q (q (w 0x1edc3d48c6d0df2 0x140428987dc832f 0xc245ca8c6c84ab 0x124c31685f90656) (w 0x11cc08a814109de 0x5ac3d4823d0362 0x24521d1c7b7032e 0x14c1d5840f0126)) (q (w 0x28dc0a181250246 0x17c41b588010b4e 0x5ac19588cb0bde 0x2e52049c0f508e6) (w 0x4541d180930612 0x1f1c3c3871118da 0x8f40d884ef0f52 0x24e3db81970282))))) (q (q (q (q (w 0x514091c04b11f1 0x74411741259002 0x81c2d783150ba2 0xa240918893028a) (w 0xba409285ef065a 0x13bc3e3871118da 0x1edc3d4816b0272 0x31b418e830501da)) (q (w 0x8f40d883d90db2 0x28d2091c093032e 0xa9425087e1123a 0xcb412a856909f6) (w 0x18b431385f911e2 0x13bc5fd81230926 0x65c0b5823d0362 0x24c36c831d0f6e))) (q (q (w 0x2d45da412398da 0x21a468088010286 0xc143ee87e116e6 0x5ac11e81b109de) (w 0x1b6418e87b7032e 0x3402092cc6d0126 0x1ec3ee8be5107e 0x1ea422d812507b2)) (q (w 0x1f7203dc0930db2 0x186c24980939b9e 0x48c19588cb0bee 0x8f40d884ef00f6) (w 0x1ee3db819702d6 0x14b45b3885b0fa5 0x65427a83470ad2 0x18cc18e83d307aa)))) (q (q (q (w 0x224c30086d90096 0x13a422d846f08e6 0x13bc3d487c70f0e 0x65c0b5823d0362) (w 0x2fec636807b03e2 0x1a6c1f683e907b2 0x1f741f18d0107de 0x1ae2091c7e10f6e)) (q (w 0xcb46e582db0936 0x1242092c7e10bf2 0x5ac31680930246 0x2612049c7b7032e) (w 0xcb46e5822b1726 0x24c2fc8585024a 0x8f40d884ef0f92 0x7c43db819702d6))) (q (q (w 0x2fec636807b03f2 0x2e4c4c140938fba 0x17e4092832d1b96 0x248c5c241238f92) (w 0x48c32c8515099a 0x21a4421822b0352 0x13bc18f87e11a02 0x65c0b5823d0362)) (q (w 0x1ec0fc81f10f6e 0x24c3ee8bfb18da 0x13bc67a407b99ea 0x31b41218b990362) (w 0x7c0c4409397f6 0x1240f281258116 0x3d4449804b1032 0x18c5b483f30db2)))))) (q (q (q (q (q (w 0xfbc1f1869b1a02 0x24c3db87a907b2 0x7c403d8b990362 0x1f745fd8c6d03f2) (w 0x210c5728122832f 0x65c24988690c5a 0x24c23687b70fba 0x7c403d8b990362)) (q (w 0x1f845fd8c6d03f2 0x373c248412399ea 0x372a0cbc5f70c36 0x18b42fc832d123a) (w 0x1f8425083b10fb2 0x157c3ee84fd09f6 0x6c4049846d0f6e 0x31b45fd807b1732))) (q (q (w 0x124a091ccf50246 0x65e2fb81970c36 0x234c2508db10761 0x12820e8c1fb09f6) (w 0x69a0f2c4fb1626 0x4e40f281f90936 0x3694130806316d2 0x1d1c35c81d10362)) (q (w 0x65c19682cd05b6 0x157c3ee8cf50fc2 0x2fec63680930246 0x11b43db87a90f92) (w 0x1b2a03dcc3f00f6 0x59c0b986eb0782 0x1a445768d688127 0x7ec03d854d0126)))) (q (q (q (w 0x24e67a8c6d17f6 0x19450e84a113bd 0x48e53281fb04ba 0x4e61f382a7078d) (w 0x2e646d482371b69 0x234c27f85070942 0x21a446c8af5070e 0x24c67a81fb07c6)) (q (w 0x1e743d38c6d17f6 0x12c03d854d0f56 0x7460358d00832f 0xc6c0414197832e) (w 0x1f9a041cc6d062e 0x2c4420f87390256 0x6a4041830104ce 0x7ec0cb8a6510e2))) (q (q (w 0x31b45fd809319ea 0x24e03d854d0f56 0x24c0cbc2431731 0x2fea049cbfb18da) (w 0x4e20cbcc6d032e 0x17d447885ef11b2 0x2fec0e88a648273 0x12c0cb813918da)) (q (w 0x2fec091869114ca 0x1ec2a687a718da 0x7ec58d8c2c8273 0x4e41958309146a) (w 0x674091869102f2 0x2fec0fd807b0a9a 0x65c0498c7318da 0x128451d87388247))))) (q (q (q (q (w 0x2da40b089df027a 0x19c2f5800d00d6 0x31cc3d0804b046e 0x15345cc81970126) (w 0x4e66368bfb00f6 0x2e4c0e284a11649 0x1b2c0b7832c82c3 0x1bac45983c10bde)) (q (w 0x1ce41658d890556 0x4e443881a902c2 0x48c041830104ce 0x7ec03d854d0f42) (w 0x24c6398c6d17f6 0x3572049ccf5032e 0x48e67f830101da 0x51209cc3dd071d))) (q (q (w 0x48c0768309090e 0x74a091c24f19fe 0x124c24a83691b72 0x186c11783c900ee) (w 0x17dc42188d90b1e 0x5861f285ef0bea 0x19ca0cbcab50f39 0x8242e541d1863a)) (q (w 0xf1c03a80370742 0x74c1f387a683a7 0x2af41b141d389d2 0xb54135829483cb) (w 0x17fc2b985b50822 0xfc08e81f30b8e 0x1d400d802f0412 0x34040f283d900ee)))) (q (q (q (w 0x169c2c7803903a6 0x17c42f985f511b2 0x934195891f0bde 0x1e7c5fd84e905d2) (w 0x24c0d887090ef6 0x73418e86cb0612 0x65c17e80ed0106 0x1ec2a68cf518e6)) (q (w 0x1124429401b98da 0x144c24a84930416 0x20bc20487a70f3a 0x13a468081e507b2) (w 0xbf43bd87a117f6 0x17dc30d85f511e2 0x31cc0cb83090656 0x31b467a807b0a9a))) (q (q (w 0x140428987a6805f 0x2fec1e3838709fa 0x1e7201cc07b0a9a 0xe43d3803f87c6) (w 0x17d446c88f1005e 0x6c4195891f0bde 0x65c17e83090126 0x153400d869119ea)) (q (w 0x1e9a00dcc6d00f6 0xf34264402f849e 0x52c00c407796f2 0xf140108a55068e) (w 0x2af46808c870732 0x133427e838700ee 0xd0428985150a02 0x23c42f788d90036))))))) (q (q (q (q (q (q (w 0xbc19587a70bea 0xc245fd80930362 0x70417e8cf5032e 0x31b403d854d0106) (w 0x2af401f8d008037 0x6c03d854d07b2 0x6e03d854d0f4e 0x12842b084fb17f5)) (q (w 0x6e63682fd0036 0x72010c3ef0f4d 0x214c60c82150b16 0x1e9c289851506e2) (w 0x8424a84930816 0x17dc478858f0c36 0x55c348832b0bea 0x2fc0a9879d15da))) (q (q (w 0x13a4017801b01a6 0x6c43bd879f17f6 0x1b2c18483410126 0x33d403d854d063a) (w 0x6e04181cd18da 0x1cba00ec0bf02a9 0xb9200dc3410036 0x340464382c102c2)) (q (w 0x1dec3cf8bb51672 0x7408286cb01a6 0x33d4126879d02ae 0x1a440d880bf02a6) (w 0x24c636834115da 0x10f2010c07b0a9a 0x2e22080e90016 0x17e4017c9350f55)))) (q (q (q (w 0x1e9c00589890c5a 0x1ce413e8d370536 0x1e740ab83010042 0x6c405f815319ea) (w 0xd0400d8aed0d22 0x1ec2a6809318da 0x321c21287a28017 0x186c1168873092a)) (q (w 0xbc2f785f71086 0x1e8a010c691049a 0xb3451184cf0c92 0x11043d387ab07de) (w 0x9343ce81570042 0x6c405f815319ea 0x2c0f88aed0d22 0x1ec2a680930682))) (q (q (w 0xbfc58682b88043 0xb7c16e8c7a805f 0x840178738807f 0x153400e80bf0016) (w 0x2e636834100f6 0x2fec0fc80cb174d 0x1ec2a687a118da 0xbe0de8ae08043)) (q (w 0x7245cd40218042 0xbc63d850715c2 0x1534010830104e6 0x31b45fd801b00f6) (w 0xb2c56a8a108043 0x273c538402f832e 0x6bc3d1864906c2 0x33d40cb8945005e))))) (q (q (q (q (w 0x6c418082670f4e 0x31cc00d8c6d0126 0x153401087390016 0x2af4680401b80f6) (w 0x12541ec83e3005f 0x1e742fb8b2f0c36 0x55c3d38cf51422 0x6c403d854d02a6)) (q (w 0x2c63983410126 0x1ec2a680210e72 0x28444098dcc80ef 0x6c4496815719ea) (w 0x1ce40058c730126 0x7c403d854d0042 0xf8c425401b8036 0x2ad46aa87ab0107))) (q (q (w 0x31cc00d8d010532 0x24c0d881af0016 0x1ec2a680210e72 0x6e03d854d0f4e) (w 0x1e8a010c15702a5 0x1ec2a680770036 0x15340cb401b819a 0x1e8a03bc00b00f6)) (q (w 0x19ec1ec83e3005e 0x186c3d58b2f092a 0x2c3d3887d0bee 0x6c67a80770582) (w 0x1ec2a680930362 0x2e03d854d0f3a 0x2ab430b86590071 0x1dec3cf805907c6)))) (q (q (q (w 0x6c403d854d0e12 0x33d40058b690126 0xbe02c83ca8037 0x227201cc8831a01) (w 0xb2c1574077809a 0x6c443e87a6823b 0x1ec2a68cf50126 0xabc45985ef1ad2)) (q (w 0x24c0d881af0016 0x153439c8cf5059a 0x226c172419780f6 0x1e9a0e9c24d009a) (w 0x110433d41e5899e 0x2d46b4843d0f4e 0x6c43d582cd032e 0x1ce467a800b0126))) (q (q (w 0x34020cbc07b0a9a 0xd041ec83e307aa 0x82603d854d0f3a 0x82c26481a91b99) (w 0x102c2238853099a 0x124c42885130a2a 0x210c478861b0412 0x21f42f785f50bee)) (q (w 0x1e743d58d5b059a 0x1ec2a6877b09d2 0x93c5fd800b16d2 0x1ce404981b119ea) (w 0x1ec2a681970f46 0x65e03d854d0f4e 0x23ac31f8d691039 0x93c0cb8347059a)))))) (q (q (q (q (q (w 0x2c04981b1035e 0x153439c8cf50f4e 0x15343d187ab00f6 0xf8c574423d80f6) (w 0x17bc46c88831a02 0x1eac6ad82cd065a 0x1ce40058b690f3a 0x1e9c1278197068e)) (q (w 0x6c467a807b0a9a 0x65e11e84b50126 0x65a11ec6590a29 0x153402686911626) (w 0x6c402c8d0100f6 0x9560058b690126 0x128431d803f10ad 0x1e845fd8c6d04aa))) (q (q (w 0x95603d854d032e 0x21441f180390411 0x33ac19685f70c36 0x1eac5b482db0896) (w 0x6c467a87a7049e 0x2c3ce8d5b0126 0x15a201cc07b0a9a 0x1404236820985f2)) (q (w 0x34044f681310036 0x9cc32c8943074a 0x32412a8123155a 0x93c6ad803918e6) (w 0x33d40cb87a70f3a 0x6c41a0800b16d2 0x1e7c3bd87090126 0x31b403d854d0f42)))) (q (q (q (w 0x5141c38a208017 0x18b44008af507f2 0xf8c05b88690c2e 0x15a200dc24f00b2) (w 0x126c5c9831b0a0e 0x11fc6b688c28073 0x9cc4a1803900f7 0x24e064800b0246)) (q (w 0x26ec00c81c90941 0x65e064883b085a 0x29b41a284a11375 0x3241ff81970222) (w 0x2b9c00f8a51032f 0x30042a7874f0126 0x1ec064801b0f32 0x331458140938016))) (q (q (w 0x69c4a485690446 0x1f9c16f82dd1286 0x129401c42558192 0x1d2c0cb8009057e) (w 0x2be41f1854f014a 0x2c68787650eea 0x65e12a81b10192 0x9ae0d082dd10ad)) (q (w 0xe40fc831b0601 0x126c1358943034e 0x65c0498c2f1506 0x2c03d82550362) (w 0x7ec0d840938192 0x13ec566801b032f 0x302c3b687910de2 0x12b40cf81a30962))))) (q (q (q (q (w 0x186212ac00b034a 0x2c1201cc0c90072 0x34840d384cf1a92 0x1f9c16882c105be) (w 0x30041f1801b0362 0x250c01c84a31a1e 0x9ae005807b0192 0x30ba14ac2dd14a5)) (q (w 0xa544a1826b0072 0x954049800b00f6 0x328c25040398192 0x141c2b4821909f6) (w 0x312c0648943159a 0xe45be82df05ba 0x32412a807b0126 0x14142b440398016))) (q (q (w 0x11c086407b88fe 0xe5403d84fd05fa 0x1ee0058505131e 0x250c03d883b1079) (w 0x12842168d3a80f7 0xe544dd84e708ca 0x20f441d845108fe 0x1ee005807b033a)) (q (w 0x11fc1c38d7d0c59 0x110441d8aeb092a 0x30bc41e809387c6 0x2c025807b1802) (w 0x93c49d81b080f7 0x12643a142558486 0x1ff416689f70e8e 0x9ae26788691446)))) (q (q (q (w 0xa56121824f00f1 0x29b400b8d2104d6 0x9ae1f1843d068e 0x151c1668dc30e8d) (w 0x208c2658d21099e 0x125402c86250362 0xf8c13584410126 0x128c6878c01185e)) (q (w 0x15a2049c07b0016 0x1602135c4b30962 0x31aa152c63f0cde 0x1ac437682a782c6) (w 0xed402442d598de 0x1bdc12786e486c7 0xe3e57b879686d3 0xe8e5fc88df005d))) (q (q (w 0x1eba1d5c0590de5 0x2e0c3da43b19a4a 0x3b44e443cd8d1e 0xfce0fd84fa87bb) (w 0x1bda207cd770ea5 0x17e42d9887d0286 0x10964008dd68837 0x69a214c36d09b9)) (q (w 0xf52224c1df121e 0x2602243c3d7075e 0x29fa24cc017002a 0x268429384630aba) (w 0xe7613c839d093e 0x13dc58c8a5f1721 0x9e415f81bd1502 0x13742a4852689bb))))))))) (q (q (q (q (q (q (q (q (w 0x121c1eb839d09d2 0x34415f800f0392 0x32321cec49904f2 0x20246e644dd801e) (w 0x2c6415181f11316 0x13ac52f8bbc89d7 0x1d943c9879b099e 0x6f40d487971502)) (q (w 0x35bc0e481c30362 0x2b2c33744eb873a 0x21ec267854303e2 0x149c296855d0f36) (w 0x6c43c984eb093e 0x35bc0d481c30392 0xb041ce87970eca 0x16fa1cec2791502))) (q (q (w 0x86422484eb9722 0xa7c0ef8279130e 0x11262ae85268433 0xae415f821914fd) (w 0x50c372421984f2 0x1ad220dc5b30836 0x5740b786f51702 0x209c43e44ef82ae)) (q (w 0x15660d08b208a77 0x1ae22c0c1890121 0x162e19c80b91ada 0x30fc2c7cdcb0fb9) (w 0x51c40085ef0552 0x162e605858b187e 0x1a6c1a9882f07a9 0x12c02c804d1802)))) (q (q (q (w 0xd4e19d8c0b0b16 0xf641f183d51801 0x1f844aa82991096 0x347c61f87dd0096) (w 0xa642258da28b17 0x1f7468787e112aa 0x2e42c581471a3e 0x30fc6058d6d1a3e)) (q (w 0xc022c5c3570672 0x156428545658aca 0x132c69045bf9686 0xd4c0d884a30b16) (w 0x174598869a86a7 0x70c26580191a42 0x162e06887dd0946 0x33ac69081c9098d))) (q (q (w 0x343c16d858b0362 0x11041c087e10f6e 0x35b40888ad31a3e 0xd4c3a3835701a2) (w 0x30fc3ee8c0b0946 0x16f40c643538672 0x441cd858b95ba 0x53c0aa806900b6)) (q (w 0x9f22e5c10b0196 0x186631781ff0342 0x42c2e58a7b1682 0x2fec19c83530df2) (w 0x29ea1a9cc4b1816 0x10da2e5c10b0c32 0xd7414985ef084a 0xffc4d28d0f1b96))))) (q (q (q (q (w 0x230c61f87dd068a 0x30bc0d88c0b06a6 0xa4e5fd8c4b0b96 0x1a6c417835d04c5) (w 0x12c02c804d1802 0x98e19f8c0b17f6 0x343c0918a790c0d 0x17bc2c744259896)) (q (w 0xa4c13181451002 0x172c61781b1187e 0xa4e0768bfb1896 0xd1413183b30849) (w 0xa4c542846907fe 0x312c0d885cb185e 0xd4c4618c3f0fba 0xc0a131cbfb1816))) (q (q (w 0x1ea149ca930aba 0x90c35c823f16c2 0xb341f18a231096 0x1edc0dc8d21170a) (w 0xc5c57d84cb0fc2 0x300468782930ad2 0x22c41d981f51682 0x1f74251846914f6)) (q (w 0x302c1a988c3187e 0x312c131874717f6 0x1ae4063809280f7 0x1edc69083e31096) (w 0x30043ee8c0b1b02 0xa4e6878747059a 0x1f8414984cb09c5 0x98c1a98c3f0946)))) (q (q (q (w 0x1ec5fd8c4b0216 0xd741c883d680f7 0x2fec03d829380d6 0x326434d407b84c6) (w 0x288c121825916c2 0xb341ea8b8507b2 0x343c035835d03c2 0xd141ff87e1134a)) (q (w 0x128c3a3826300f6 0xd4c4618c3f0fba 0x25da03dcbfb1816 0xd14131c0d107fe) (w 0xd4c1498bfb1816 0x20f2212c07b17f6 0xa64695803908a6 0x1f8458e82730386))) (q (q (w 0x1f9c697833f187e 0x128c2658d2101a2 0x2fec60583530fba 0xe62128c4b00f6) (w 0x302c1a988c307f9 0xe601c842517f6 0x1bf214cc0590245 0x279c2208b8507b2)) (q (w 0x1f741c88a9703c2 0x2acc5be43fd987e 0x13b40408063107a 0x1be408580cb02aa) (w 0xff460083e3063e 0x128c687824f0f6e 0x302c1a988c30fba 0x6c4625807b17f6)))))) (q (q (q (q (q (w 0xd9c61740638072 0x30041cd89a5198e 0xe40d887dd1896 0x230c0318d0f068a) (w 0x98c6058bfb06a6 0xd4c03d8063068a 0x21f201ccc0b17f6 0x2dfc690406395aa)) (q (w 0x107c0ce81a9035e 0x1ee251826704fa 0x2ab2040c8731a41 0x2e945dd426380b2) (w 0xe42a583170636 0x42c61743539896 0x343c5fd84ef02ba 0xe42a5831d0daa))) (q (q (w 0xffc54243679896 0x37c3d9439b8676 0x16c0c643fd88da 0x1f5a212c155029e) (w 0x300402c87b315ea 0x10de1c380390a96 0x1104690867b0fad 0x30bc21b8a9713fa)) (q (w 0xafc17d8469084a 0x17bc46c83fd01a2 0x77c68f816f0652 0x6c41a982c105be) (w 0x343c1848bfb0946 0x1b5418b831b1776 0x152c3ed8c4b063a 0x351c60043538072)))) (q (q (q (w 0x34845d08239099e 0x128c58e84cb05f2 0xd4c0db87db1a1e 0xe42a5831b1776) (w 0x17d44788c4b062e 0x343c18482db0652 0x152c3eb83670fb6 0x3244ea43678072)) (q (w 0xd4c0db83670d6a 0xe42a5831b1776 0x1eca064cc4b062e 0x2e44a3851b1236) (w 0x2fec3ed8b41185e 0xb2c19485f31046 0x1b540b780c90e86 0xc2401c854b063a))) (q (q (w 0x1eca1a9cc4b1a1e 0x1f6c01c854b0896 0x34821b3c0390a96 0x6a40d783fd898a) (w 0x151c28d84cd1112 0x6c41b387db116a 0x17cc459882306a6 0xb2c0b783290bde)) (q (w 0x1b5468783090946 0x3243a18c4b063a 0xff21a9c0390a96 0x151c0d481af099a) (w 0x17cc45988231112 0x22d4194851b0bde 0x1b5418484a302ba 0x3243a182cd063a))))) (q (q (q (q (w 0x312c68780390a96 0x1ecc0bb8a5c86cf 0x1b54687830908da 0xe42a58c4b063a) (w 0xd9c2e58c2e87fb 0x312c0648bfb0362 0x300466087b286cf 0x33c4462804b0d2e)) (q (w 0x251c46c80b502aa 0x22d4194851b0bde 0xd9c1a986b50612 0x2fec66383870216) (w 0x3243a182cd07fa 0x312c68780390a96 0x29c01d812086cf 0x16642be80a10af6))) (q (q (w 0x2144248836d1832 0x186c05d85470f66 0x30bc4a385a71046 0x14bc2f885f30bee) (w 0xca41b3851b0a62 0x1f6c1668d97116a 0xc243c1870d0f7e 0x73418e86d51a1e)) (q (w 0x312c18b831b1776 0x152c1a980c90e86 0xfac249403b8072 0x186c6db8c190c0a) (w 0xca42f785f71002 0x28616684470886 0x181424983e90fad 0x200430d8db71832)))) (q (q (q (w 0x110c19485ef0bee 0x1ecc3ed82cd088e 0xc243c1870d0f7e 0x1d0c18e86d51a1e) (w 0xe42a5803b0192 0x286c4a343679896 0x133c28c851b096e 0x208c4798d21189e)) (q (w 0xca42f785f30ffa 0x2c1c3eb87db059a 0x2eec68783090946 0x3243a183170636) (w 0xec22080390a96 0xd9e1b3804b1896 0x30bc08580670039 0xd4c35a8bfb06ce))) (q (q (w 0x7662580390a96 0x124a050c04d0141 0x11dc47f80491102 0x2d44638795073e) (w 0x50c6c7804b00b2 0x1c343df80ed028a 0x3243a186d50f06 0x343c6cc801d0362)) (q (w 0xc6c5dd8029063a 0xd4c35a8c4b062e 0x18ba1a9c0390a96 0x186c34b835304fa) (w 0x17bc2fb80a11002 0x194c2238443185e 0x1f5c3ed87b30b96 0xec6cc801d0362))))))) (q (q (q (q (q (q (w 0x343c36a80c90e86 0x2fec1848317063a 0x1e0c38687bf1896 0x20200ec0390a96) (w 0x17bc3ca884303c2 0x30bc689887d1b4e 0x28d42e582cd03e2 0x312c5fd84a30e86)) (q (w 0x6c412787db003a 0xe42a587d71a1e 0x34464c86968077 0x128c0f08d21126e) (w 0x1ecc3ed87d71816 0x2fe2040c0390a96 0x2ab200dc01b016a 0x196406883a50096))) (q (q (w 0x1c343df8c0b0102 0x1f5c687824f0f06 0x20601c854b1a26 0xf8c00d880110d1) (w 0x2043ca401b849e 0x1f6c5fd8d130036 0x152c3eb8d0f0f66 0x8742b4401b8072)) (q (w 0x249418184a503fe 0x6c617810b168a 0x312c5fd81b10076 0x19c443403b803a) (w 0x142a050c10b0103 0x7d425285690766 0xc14181846708d2 0x78617f8b1c8193)))) (q (q (q (w 0xf8c1a9c2c11445 0x9041218c0116fa 0x344c0f08b031742 0x133c0e180a1185e) (w 0x343c25182d11a42 0x152c3d987db0fae 0x7401d80c90072 0xefa050cbfb1896)) (q (w 0x16fc1498c010126 0x132c60589430ad2 0x4246208743059a 0x343c3ed87b30216) (w 0x32425180a10fae 0x2fec625801d0076 0x32da0f0c0390a96 0x345b0867f04ba))) (q (q (w 0x132c0f080c7002a 0x28d416681f51776 0x2840858c410e86 0x128c01d80c90212) (w 0x343c00e8c4b17f6 0x152c3d987db0fae 0x368c0a1403b8072 0x112c05c80ed0143)) (q (w 0x35b413e8d1f0606 0x230c23f801d1896 0x5dc3a182cd1816 0x2fec01d84830daa) (w 0x1f5c68787db0f66 0x2d1a0f0c0390a96 0x2fec0f08c2f0216 0x8420f0c01d1896))))) (q (q (q (q (w 0x174600869704b2 0x5dc23687d700d6 0x1ecc5fd84830daa 0xa4e68780390a96) (w 0xa4c69580d10fcd 0xb4469084cf0386 0x312c60584a303c2 0x152c01d87db0fae)) (q (w 0x16f417341e18072 0x5540cd8b7d0022 0x2d1408580cb03fe 0x312c605801b185e) (w 0x2fec01d847f003a 0x348200dc1e10362 0x8ac43981a914ce 0x7c443e85ef1086))) (q (q (w 0x6c3a18a35059a 0x5dc0f081b1049e 0xec46184830daa 0x312c6058bfb0946) (w 0x1f6c3eb8d0f003a 0x6e01c854b0f66 0x55c0b58d39185d 0x1ecc6878c4b17f6)) (q (w 0x36ea01dc0390a96 0x312c113824f00f6 0x6843ed87d7003a 0x1ee01c854b0e86) (w 0xea425b836b0c15 0x14642978a230a8e 0x348462784cf16ca 0x128c20f81a916fe)))) (q (q (q (w 0x17bc3fe87d70f7e 0x17d447885f31046 0x152c3ed82cd065a 0x71c5bf41e18072) (w 0x208c0f0851b189e 0x1ecc251832d0be6 0x1f6c3a182cd033a 0x1ec0d880390a96)) (q (w 0x2e468f41e19a1e 0x6a41d28d710126 0x30bc5b0805d047e 0x302c5fd80ed0216) (w 0x1f6c3a182cd0f66 0x90c3eb82590d2e 0x312c01c854b03c2 0x6c01d807b0362))) (q (q (w 0x3a40c440939a1e 0x55404580870fde 0x2d8402e80490046 0xa6c23f88c30906) (w 0x24c18180c9121e 0x78412182590d2e 0x302c5fd807b0362 0x1f5c687801d1896)) (q (w 0x6c0d080390a96 0x2c746dd40398076 0x6c0d0803904e6 0x62a00dc01d1896) (w 0x7607480e7003e 0x283201cc1250119 0x26fa01dc2590cea 0x6c4f8801b0546)))))) (q (q (q (q (q (w 0x22e24f844880f7 0x1bd2046c2fd0c5d 0x17bc40081430196 0x26040b780b50652) (w 0xb0416f81df0d6a 0x24e00d898701da 0x24c1a481bf0115 0xc743b88bbb0daa)) (q (w 0x1ec00d808d0636 0x1732045cb1d0612 0xe7402c82311a26 0x6a416081f10ee2) (w 0x6c443d80d11302 0x23600d808b163a 0x23437a8b0d05cd 0x36ec0cd8a7f00f6))) (q (q (w 0x6c045887b163a 0x6a03dc01b1502 0x13ac0d3408b9502 0x24e1c482e6811b) (w 0x2aa2064c05917fd 0x6c06889811866 0x2c6418d8c7a81cf 0x3241ce412590f6)) (q (w 0x1bac0d482c10362 0x26040ef812503e2 0x1d9c00d80d10116 0x326073807b0aa2) (w 0x714046849f1491 0x3444c081df03ea 0x1e720b7c08b0036 0x1bac3b380c902d6)))) (q (q (q (w 0x77c073812502de 0x154404580d11302 0x24a064c01b00f6 0x42c0928c33161a) (w 0x260410c81df0192 0x1ec2a8808b01a2 0x342c3a5407b8036 0xb9c6198a488117)) (q (w 0x2f4400d82bf03be 0x127a049c0d3019e 0x32655484050982 0x24c66980c1057e) (w 0x24e03d801b100e 0x77c073c0d1057d 0x101429482a305ce 0x49603d88070036))) (q (q (w 0x201c0b7ca5b0035 0x6fe220818b80f6 0x2fa40d8887d1915 0x19bc2fc832d0486) (w 0x14a4220852d0a8a 0x2aa4202818b093e 0x3154045816305b6 0x24c62b88070036)) (q (w 0x496092807b19a6 0x62e29b84030a51 0x339a0f0cb8f0249 0xa4e0458d1302d6) (w 0xd9e34485530d2d 0xf521dfc52d08c1 0x269407683511b7a 0x12b41a2840508ce))))) (q (q (q (q (w 0xf64587846d093e 0x19bc2d98ce1109a 0xb0414981bf0a8a 0x201c62a801b0316) (w 0x1ec0498c5703c2 0x2d446082028317 0x3b41da8143044a 0x15a428e8a851282)) (q (w 0x90c0c583390a12 0xc242fc85b3065a 0x151445a846d0cde 0xa4c24f84ad161e) (w 0xb7c16e8c4919c2 0x6c0f082c10116 0x24c62b812518aa 0xefc0df807b100e))) (q (q (w 0x24e03d88070036 0x24c03d8aa9100d 0x2bb41b3407b8036 0x5f40bf8c5719a6) (w 0x24e670808b0526 0x49636185530da9 0x31020c5c31d14dd 0x24c0ab818b1a72)) (q (w 0x29f42a88d9a837f 0x356c2a88d5e83c3 0x24c24781e103a2 0x34c1534093837e) (w 0x4f60b1813c837f 0xe6a0e9c16703a5 0x5a445542038686 0xa4e25384da844b)))) (q (q (q (w 0xb2095c2ff0255 0xf9c01d402d833e 0x4c60b581308077 0x582153c2f51825) (w 0xcf413f416180a2 0xee0b3803a84ff 0x58215dc37f0575 0xd8424f416182ea)) (q (w 0x2d42028aa9087e 0x5d6049801b0286 0x296c29484411299 0x11046d6433d880a) (w 0xc0c2b384668687 0xd661ac887886a3 0x1d521cdc10711f5 0x1d321f5c7bf0aa6))) (q (q (w 0x10963c183fd8aa6 0x10de18d83171721 0x176c0f3806b1929 0x1fda230c35f10f2) (w 0xddc19c89a5001e 0x6c295849f0992 0x1f342ad837706fe 0xdde00d853718b6)) (q (w 0x51a1bfc02503dd 0x24fc37044b7963e 0x136e12282928983 0xc52271cdad0dd9) (w 0xcb4142820d039e 0x1044248848e841b 0x14a433084050a6a 0x15140ec852d0afa)))))))) (q (q (q (q (w 0x145c31086650a8e 0xa16049832d0036 0x127c554862b100d 0xaac11481b3096a) (w 0x145c2ca85770b86 0x2aa462e42298036 0x104600d849f0f9e 0x6c461a80c9047d)) (q (w 0x12c11482570492 0x50c0a280b50176 0x90c14288011166 0xcb418483110626) (w 0x45400d80930652 0x1dec60f40c98282 0x123c24889d108e6 0x127c50a8c0300aa))) (q (q (w 0x14b42948527080a 0x151405a80bb0096 0x208c30d8143028a 0x17bc2f985f71002) (w 0x6c43080930192 0x1e7c2d981748193 0x1efc2a085510cde 0xefc45a40c98192)) (q (w 0x24c174830f100e 0x2d44d842298036 0x151433785b30286 0x2aa4294849f0a5a) (w 0x8a4064809f080a 0x32600d807b0126 0xa4c2e1887d0365 0x76418883130b2a)))) (q (q (w 0xca419684a706e2 0x200441185ef0a86 0x9260a18d710b5a 0x24c0a180b514d9) (w 0x21f451482aa850b 0x76414985770b2a 0x150c05d84a706e2 0xc4c188832d0492)) (w 0x2498652 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979736741134346),(5,1982682),(13,1982698),(14,65288783372663613849518228),(16,87421241901089),(22,537330057645358923178858102924),(23,12322780866295170981919),(25,454634856505781752285016908601761049657410),(28,62870636585529175610343564),(29,34156139256653302219358225),(30,4178636939804741314811721683304474),(31,8043613682685285965914),(32,12215115830),(35,16241868957),(49,279794095989347741577211330592),(56,133605495619790),(59,14508844000472858901004305),(60,96768164479022),(61,15704973490),(64,100617059295386),(65,299615645461932311582263738393),(69,15704997952),(70,1094473677444317352),(73,15704932385),(74,708186330525489717430808944659),(78,34456821090472030252523530),(79,128657491673142),(80,20106865588719031604152231754050256918),(81,8929287101596556484765),(82,63474139989883294159470606),(87,1058466322848489614),(88,871610736541923756916582121486),(91,1072111387911702669827462397966),(94,1765440742353985554),(100,38883529445226327553194317346513330202),(107,1058448728716075162),(111,4464548965583463874585),(115,12282380454),(124,10201727009),(126,117570471175457090184601610),(129,222849156487367541195838472202),(136,14497161399),(142,11437274089914821189654),(145,463043376060961994285355622414),(146,128655343976476),(148,51684530623402246461054990),(149,6899906540717217112215),(152,18777373921610477701906416211834716191),(153,100617059385495),(154,133606435250377),(156,817074581993870206836018864138),(158,2398324453952106733582),(164,10551893420373029634070),(166,96768432914478),(168,1058448728514207819),(173,86871888756769),(176,53337301812014360908795231627752177681),(182,1099011915513651410),(183,15705268440),(184,702645112270495777),(186,10552591572883137093658),(197,120409074057373),(202,194621209395299),(203,129205167022126),(204,67132504457827065467285634022837059613),(214,2089335797133173826439968242941962),(216,1425454),(217,1324114368627277863),(218,411078048925822023393198867443441444667426),(223,2214846489),(232,102816283877533),(233,2398328957002448101393),(234,212523165492200682788326650029407069528578917757329434),(235,239478555724302879372056982676053456799775627191435274),(240,1053962170041901089),(242,981851246267523162),(249,10994736881380184383498),(257,14698586266),(260,9003074078441150505131),(262,435578046327256215135172838504428099338268),(263,927841585306673206),(264,34155991763780352463994912),(268,1094477526070411414),(269,1058472916629209118),(272,62871669612204502599975048),(274,3579082724898160984081),(276,579409740049039237994072440861),(284,96218677321873),(286,1945617168411000880),(292,154693499669020982085618783218610313635567284436303367099818156058),(298,896294398756134961),(304,11879694480),(305,71946493708433412669367604883407241247),(309,15369732284),(310,11437499272096421175318),(312,11289920815357093109778),(319,1646745),(322,86446830219122755185664026),(325,1445681871819456526),(326,29319845686869884500394006),(327,8117553796211801309340),(330,747675611052908593),(331,1058466322915647630),(332,463043376061025054576750100511),(334,133605831172277),(338,130568453148416927244681254),(339,18777373877036474857614573520034168858),(346,38219077857660543034895253730585075744),(349,73148609309874236937257110),(355,123617129618052973334986786),(360,127008761110703),(362,10604445729),(369,12416630936),(370,11806208971939372072977),(378,34155069282443334821085215),(394,247606446115881701997610811420),(399,40213609284890992586139119821389160479),(410,133055538405577),(411,14499591248083033849922),(414,13873046038547503456312),(416,16242131087),(417,12987485171139580911648),(420,1094477526137757862),(421,179225630408775),(422,179227241021511),(424,9039890999897346162842),(425,55916988589755603762937888),(428,127558852616367),(433,111611974221965),(435,128655343878160),(436,86864707313694),(442,133605361328329),(443,74055340505019114371563640),(444,133606300934345),(447,8560118009301034123417),(452,133605830910133),(455,113254932553775),(461,986375740105891990),(462,133603213631566),(465,23879015370789649801011222),(466,125358218330254),(469,8486213898727913283599),(472,15369224225),(478,70424098443154899761487904),(480,102815747006621),(486,13825605713),(487,1589806406348177440),(494,102815746203675),(496,123314603015258981840576578),(501,15704997989),(504,63173938059685388611739663),(505,1062978719843836079),(507,14027440272),(508,12987016787981905813536),(510,12483125315),(519,14631256160),(520,128658296946790),(521,2028471240184721324206693776793610),(523,15089733922307694649371),(525,130872049396638320183951382),(527,36572404367797585294180384),(528,2312457168331085211591417321242682),(530,15704997955),(531,10551893430268634284049),(532,297137347494756763937762803746),(539,124807254859944),(546,15638077608),(548,133605830926514),(550,297135835857880420980431011864),(560,15503843503),(574,1026942225773822109),(579,113813212414094),(580,1445708812606111776),(581,34155991763778151360233489),(583,15705260128),(588,133604018970807),(589,12282306713),(591,15705358563),(592,16242229475),(593,16242262243),(594,16443400371),(599,1892581),(603,279803768244540444497489870862),(605,1094503916765667503),(608,819742001720664094),(613,15503999151),(618,128657491427352),(621,2271889873847502041422045460684834),(622,133603213631631),(623,891425031574052344718489354278),(624,510079051633395754579089604622),(625,106391301806169801298804766),(626,15638249640),(627,15638003880),(630,10738720922),(641,103916332564659),(665,8670992143371077992590),(666,1675403390463148084),(669,299616552525263421529146122272),(670,134706416484532),(671,111225640025567413313937456),(676,134706483552362),(683,1751962934324183098),(684,1089973926376087722),(690,1103512213384478890),(693,1751936541212688394),(694,1860017436120989718),(695,1769950939722170378),(696,87971601793177),(697,1787965338231652362),(698,14315123789751604543522),(699,2312442300355490579888528234397714),(700,122406174417886809864421391),(702,15089887040847405711394),(703,3449143),(704,515036254908655010448426500232),(705,3514655),(706,3547439),(707,114363102060686),(708,8671010157771131052174),(709,564566854129938724361998688400),(710,14942272563556993196059),(712,3514641),(713,3735528645998027023593271840337698645522653198),(714,14499591230488700059682),(715,3318037),(716,3350805),(717,1040432681274703918),(719,3449113),(720,3514649),(721,3547417),(722,14206428078128464511811598),(723,3416349),(724,14631256171),(728,12214599737),(729,3547423),(730,14647165183078376472610),(731,14794739135668052885538),(732,1783488131715776570),(733,1837531327244222522),(736,252569993078376515249381892130),(738,3186987),(742,750248187656341085507639566350),(744,3481903),(746,34155991687194967395319822),(747,3186995),(749,127007485984943),(750,3187015),(751,1053956124741918895),(752,299601136580997818180438376462),(755,3547447),(756,3383611),(757,1058448728514674833),(758,4316799350066922192914),(764,3547457),(765,3252579),(766,1720409),(767,14647165200672710262850),(768,14942313105852063088706),(769,3579064710499651502097),(770,15052993570294320398402),(771,8929287102147990094003),(775,34156139261164601313984526),(777,3481935),(778,3514703),(781,3514721),(783,11806208973589243494429),(785,1058459725644292241),(788,34156139369260889183739936),(789,8043627195683594027164),(791,1053945129088696474),(792,1445717610041311280),(795,500915750973232424705161973518060919259202),(796,2941263),(797,129207784399021),(800,63169953139549035506647062),(801,13318999609771288756258),(802,36574286156395326617550880),(804,15503917215),(805,11437508310082001494038),(806,34156139261156903793066016),(809,11806425149670160719904),(810,24181431311140196295327758),(815,222109201236019),(817,23879015370781403396653070),(819,8670996659618042249416),(820,13577348635934461657136),(824,8634058125577939419334),(827,1094495120471482569),(828,15638003897),(829,299615645461891771489036132384),(830,14497136799),(834,16926990841650492131713038),(839,113259362132049),(842,8486322008206566809616),(849,34156139337730741036646417),(857,8486186877128538316823),(879,5829855740962542395422),(894,34155991763778153507848224),(907,824246703410585742),(910,15638143153),(911,96722588789153246367678496),(912,1062978719374221482),(913,102816485294234),(914,8966176092744169619654),(915,8375664079363223412878),(916,34156139369260888915304480),(917,767592344306962147308412084274),(919,10671571086),(941,15704998003),(990,1035926881885814886),(992,15705350362),(1009,133605361385670),(1010,1639370194860736556),(1011,101167352111254),(1012,9664077871),(1013,133605428519114),(1014,12322934001327489499206),(1015,125359158403281),(1016,1896081971361808440),(1017,113813011112078),(1018,15503917209),(1019,8412692695292820635790),(1020,120409073991837),(1021,11142342353119804121105),(1022,3383655),(1023,16309248089),(1024,3383583),(1025,279794096099992167325771186190),(1026,19647258430245742634549270),(1027,15705260218),(1029,2398346975798534291481),(1030,126451421356128),(1031,126454038577241),(1032,69518842983037269615321177),(1033,2629935),(1034,10201464921),(1035,279803768576604364068803043350),(1036,1058459725644046478),(1037,100953866267494516076961806),(1038,1950094376537817120),(1039,19647110820264355939172366),(1040,103366643826715),(1041,3449209),(1042,15571149026),(1044,279803768724178316658479456278),(1045,3088753),(1046,1697919188905623600),(1047,1026937277300465809),(1048,837722313356206107),(1049,15503868057),(1050,119311240405144),(1051,1026940026280878283),(1052,8929061902373466005673),(1053,125358889861273),(1054,1769615),(1055,14497218767),(1056,10604380193),(1057,3383599),(1058,14631256184),(1059,1058449279075868826),(1060,1697910392007360544),(1061,299615645461932312132019552281),(1062,36574286124865180886564896),(1063,119859250970654),(1065,32947139713123221101887532),(1066,13872496542763753201752),(1067,8412557571909225906326),(1068,927794302950825999),(1070,14631256176),(1071,126458468450406),(1072,16309330098),(1073,33853022344527157685223464),(1074,1058466873409683663),(1075,14497210518),(1076,1020099166546597742856454406176),(1077,269902968788123804504984715298),(1078,111526358554691710335696904),(1079,1508768004556062768),(1080,1058448728514674830),(1081,11142297321521979711530),(1082,119859251167286),(1083,23878056036510077672480790),(1084,127558852591791),(1085,1094478076094898346),(1086,11806425149669892284448),(1087,981870488190722141),(1090,12987016787981636935697),(1091,100615985512590),(1092,11437526296992653131814),(1093,972878685924491417),(1094,14027399318),(1095,299615645646426784365235789894),(1097,14508844018487257410519054),(1098,10551974489564368805902),(1099,1589895470011703334),(1100,7490080713748104462364),(1102,14508844000472858901004302),(1103,12987485162342346924063),(1104,19647258394216945615552526),(1107,29319845686888028321480733),(1108,24181431311148993462222862),(1110,87421711761561),(1111,127007553347786),(1113,3383607),(1114,36574286084320138514333728),(1116,19647073926779507122053142),(1117,195611453197918226425913270294),(1118,2547999),(1119,10738720913),(1120,1040432131183337622),(1121,125359158419656),(1123,14315123807345938333762),(1124,1589797059895279630),(1125,29319845722916825407553568),(1126,986391133402873998),(1127,8670811988390934077609),(1128,1094503917571219669),(1129,1062978718233223343),(1130,1094504467595583658),(1131,19647258394225192422604814),(1132,3383631),(1133,29319698112943136232964110),(1134,114363102470286),(1136,24181431293125797785845777),(1137,127008090243279),(1138,1044962120432017583),(1139,1040432130981970062),(1140,8929061886975671803965),(1141,13208413754460270542886),(1142,19647110820264355939139598),(1143,116560246309013),(1144,3481969),(1145,1044962122311000233),(1146,1089973376687325334),(1147,127007553347726),(1150,113256207884352),(1152,8486484158686758821927),(1153,12214255646),(1154,103366643761203),(1155,767579650770084912868771586086),(1156,13893189774),(1157,65289669010057027776749704),(1158,127008761307319),(1160,2398328957001978265617),(1161,16624574905800796888285198),(1163,102816619552880),(1164,13872496542212319518776),(1165,13872496542762679066649),(1167,19647258394225192691040270),(1168,83567246254135),(1169,127558852665510),(1170,990912328639144095),(1172,1062978719844098255),(1173,13208332681418425950255),(1175,129207784259693),(1176,101716705263788),(1177,1058466322848465038),(1179,111225640025575111036100625),(1180,13872496541113814548536),(1181,109413219557518),(1182,1058448728581857422),(1184,1026941125658230984),(1185,134706416222358),(1186,279794095952431733781381193750),(1187,19647258430258388293386262),(1188,103915594293390),(1189,96218677321870),(1191,1693481561116835896),(1192,95667175825457),(1193,79169199677487),(1194,10201014327),(1195,118761148981398),(1196,133605361270938),(1197,3449191),(1199,115461070446742),(1200,1720487),(1201,1026942225169875094),(1202,936862535503962271),(1203,114363102478503),(1204,87420771614784),(1205,14496882838),(1206,14094508182),(1207,120410617782426),(1208,99517681959056),(1209,71335294313374946251989142),(1210,747680009636225049),(1211,14094557334),(1212,12416557208),(1213,1693488158186733624),(1214,932356186829086879),(1215,1042418959786412277015595376678),(1216,1094477526070509718),(1219,1094477526070542490),(1220,12987016787981636993041),(1221,1099011914909311159),(1222,133605361385622),(1223,129207314784410),(1224,125358017396889),(1225,1094498968963555482),(1226,1058466322915647686),(1227,19647110851799450076315670),(1228,6715263390866586460175),(1229,7600878300365559554063),(1230,34155069322960886986653713),(1231,14160887867),(1233,127007620407462),(1234,8634067138824709456076),(1235,16926990841650492131688462),(1236,1035927977369919527),(1237,986391685037965471),(1238,71032767710572707816292511),(1239,29319698112917294823981070),(1240,15503868054),(1241,8412665670396320243912),(1242,127007687565462),(1243,1094490172064940138),(1244,114363102445735),(1245,129207784661197),(1246,129207784562893),(1248,986376289995956366),(1249,127558852665527),(1250,1589814654229102662),(1251,29319698112943136233275424),(1252,102815746965565),(1253,29319698112917294823981078),(1254,13577312604388730871887),(1255,133055538471123),(1256,12987052816778052313120),(1257,819708463931842614),(1259,15503868063),(1260,1053962173465280654),(1261,1067478470241165512),(1262,13356171447),(1263,8670987648019868377263),(1264,100953275647418391828496463),(1265,1769682),(1266,127008761389254),(1267,13960339658),(1268,29319845686895725909377038),(1270,111225344855148633803726895),(1271,14094090329),(1273,12349530290),(1274,73148683074333634425585778),(1275,13208413754460270772294),(1276,824256049930616982),(1277,1040455771153162409),(1278,127008761307302),(1279,7969930276536218427532),(1280,1058466873409683661),(1281,3579082724901046706193),(1283,133604958249113),(1284,8707921672962785812686),(1285,36573843362462369485094944),(1286,10551893412126692425745),(1287,819754099772031030),(1289,100065759207481),(1290,1040456872140914830),(1291,15503917239),(1292,101167352111257),(1294,1040428282691272873),(1295,113811735707807),(1297,34155991687204313848217632),(1298,96768768680078),(1299,14094090383),(1301,11806735945873540644896),(1302,7748465777505060724878),(1303,125359158263965),(1304,2744641),(1305,11806461196059701379097),(1307,10551947455322220896270),(1308,100957333674368742474727496),(1310,15200626076826045120544),(1311,127008090169494),(1312,114363102478481),(1313,16309305557),(1314,133605831155925),(1315,118760544854169),(1316,133605830860978),(1317,133605830877365),(1318,130305953980587),(1319,247616118703174372530829410332),(1322,7564079388915934544008),(1323,15503868087),(1324,13960339601),(1325,16309248216),(1327,1094503914618151085),(1328,14497136807),(1329,1058466321506099357),(1330,1058448728514699406),(1332,10551785325185745502233),(1333,113647550331341190040584248),(1334,15503917206),(1337,14093443095),(1338,1058448728111824942),(1339,8412701700842472407194),(1340,133053592027315),(1341,1089973926376063130),(1344,133603213639863),(1345,133053390503966),(1346,1026941125658214554),(1347,1058466323519676623),(1348,8670996659617572446408),(1349,73148683042801838890270862),(1350,8412701705241055789210),(1351,71032804604058107328569498),(1352,1062970472500002995),(1355,14497210551),(1356,129207314809039),(1357,8670996655768945770638),(1358,121510666248348),(1359,123616834470152191827386402),(1360,1288114707726852110),(1361,125358218535071),(1362,1026942225639629000),(1363,2373324208112046637570627813646370),(1364,133605831172274),(1365,127005942538393),(1366,71946493676246668789299004826024402958),(1367,1094498968963334326),(1368,1040432681274695830),(1369,977382834770772112),(1371,11806208973588706598929),(1372,14295883926),(1373,52780920610863),(1375,15503999142),(1376,73450766964291902237212876),(1377,1058470171944542378),(1378,837748699420827695),(1379,129206173147179),(1380,995409330659524750),(1382,1089973376486047912),(1383,1026940026213752974),(1384,19647258394225192691089440),(1385,15638012054),(1387,15503999119),(1388,15638249622),(1389,13288783961),(1390,120410080534685),(1391,127008760971415),(1392,101167352037535),(1393,1035927976296177703),(1395,927828394320977935),(1396,12322785372643577421855),(1398,10671562897),(1399,134156727894235),(1401,7674638245172531699743),(1402,12322934001327489499150),(1404,927828388952268815),(1405,1089970077414260850),(1406,837768498281513018),(1407,986391134678106271),(1408,96218006151321),(1409,11812593834),(1412,98967590600768),(1413,103915594293407),(1415,36574286124867380446691360),(1417,1040445325658235025),(1418,1094503917571063974),(1419,1094503917638443174),(1421,101716571013289),(1422,12282380463),(1425,127008761307311),(1426,129207784300717),(1427,842269349196808334),(1428,1058442131310518414),(1429,68916852234211894783967389),(1430,702645111263797276),(1431,981868288160776281),(1432,36574175471427282584936465),(1433,116562326651030),(1434,981886983817895994),(1435,29319845682389374684241934),(1437,56524034363536096271450254),(1438,1053962723422486682),(1439,11745353882),(1441,130307833036971),(1442,986391685037899935),(1444,8929070911222122463386),(1445,53199082463666751791022216),(1446,102816485359786),(1447,1058470170803527855),(1448,1058448728514551950),(1449,8670811983991813693582),(1451,36574175493945280184918033),(1452,1058448728514478119),(1453,127008761053359),(1454,96768768680081),(1455,1040455770481934478),(1456,11812593815),(1457,1720463),(1458,13577348635934797389872),(1459,127007553347729),(1461,990912328639144093),(1462,15638143161),(1463,1094503917571219657),(1464,1053962173465305230),(1466,1089973376687399062),(1467,7600761199081552486428),(1469,1932097572362125344),(1470,12349530255),(1471,127008760987814),(1475,1053968764226060393),(1476,98967590600824),(1477,711654513232969761),(1478,8043618117555973234715),(1479,101167352135833),(1481,8412557571359201657000),(1483,13872496542763753201720),(1484,129205167063215),(1487,14508844018487257410486286),(1488,113811198918822),(1489,12349530278),(1492,8412557571909225906343),(1493,153824247165813226898073070772647151149090),(1494,15571148966),(1495,128658431565990),(1496,12323339334091253866510),(1497,1040432681274720431),(1498,133055538389142),(1499,8375664084311025746090),(1500,19647258430254539801411598),(1503,8486430115490425069607),(1504,981870484633411611),(1505,1026942225572528328),(1506,8929151952371149299727),(1507,711654509138894875),(1508,69518842685763405895426071),(1509,86871620321313),(1510,113811735838895),(1513,1035927977906790439),(1514,1094500068474699926),(1515,133606300934298),(1516,1950089428668399654),(1517,14094295210),(1518,129206509478058),(1519,10588940058399664103456),(1520,15237276345301798739990),(1521,1945608371244236832),(1522,1089933789570408527),(1523,129206173704365),(1525,113652751966364216383176756),(1526,819740898450939932),(1527,8523422704279452508362),(1528,113811266068646),(1529,3288653839),(1530,842269349196734606),(1531,127558851551271),(1532,10551893420373096783894),(1534,86869472190497),(1537,128657491869774),(1538,23878683284360327426474001),(1539,819734301381173264),(1540,96720780832567248749453344),(1542,91281500151093737711550502),(1543,981870488190181403),(1544,279803768724178326555694850080),(1546,65889888668765151050661916),(1547,15938405764483546472462),(1548,123314123386407213708361757),(1549,8377647825138995449960361045000223),(1550,8412692665052626559117),(1552,12987449133545864831007),(1553,1058466323519627465),(1554,8117346603139205382289),(1555,6863008500583537827867),(1556,8117382631936224346265),(1560,819741997962543137),(1561,128658095661223),(1562,15705260144),(1563,927841584031473721),(1564,6715425585332478287929),(1566,86871888822305),(1567,16241279009),(1568,10604478497),(1569,981870487184056384),(1570,12483190848),(1571,1026919682966642856),(1572,1053944579467083944),(1574,128656686399566),(1576,511822898926746058105587992600947309428764),(1577,3579078221848289452046),(1578,15704998008),(1579,128655343992862),(1580,7600896314764337471503),(1581,15705260152),(1583,128658297274470),(1584,128655344189494),(1585,126456320385126),(1586,11806704430571753766944),(1587,83570400698401),(1592,119859250921496),(1594,711654513232846881),(1595,98967590600816),(1596,927825092632322126),(1598,837753100084912186),(1600,1035894442332856384),(1601,12987435652984156684320),(1604,91281943089141334170525734),(1605,15704998000),(1607,1058466322848464977),(1608,128658297012326),(1609,981886985429156008),(1611,1094501716937040022),(1613,119310770569368),(1614,127007486197841),(1615,279803768576604378913216659487),(1616,16241868896),(1618,13577312604388730609711),(1619,127008090218646),(1620,119860593377358),(1621,14161494128),(1622,8523422702080093708430),(1623,8670987648569691291822),(1625,1040455771018895529),(1626,702640713217220636),(1628,127005942538399),(1629,100616052662417),(1630,16309248143),(1631,85769423691809),(1632,12322861933837510909966),(1633,8043483056850581823504),(1635,990912328102273183),(1637,102264246001680),(1639,102264782872600),(1641,128655343943704),(1642,119859250855952),(1643,1058466322848464911),(1644,1040455771018879144),(1645,12483190896),(1646,12483231859),(1648,15704997984),(1649,1884256),(1650,13208765039629923311714),(1652,73450656103665879947215002),(1653,299615645461891771488432029721),(1655,837753100084658209),(1656,788217356233130129),(1657,14630674496),(1659,1950076232918056974),(1660,8412701702492075384986),(1661,102815075917981),(1662,57128054056024804384047118),(1663,463043377573595008880301309966),(1665,833266547921461360),(1666,14631256128),(1667,15975389310328250949664),(1668,16240869435),(1670,16309199026),(1672,113262180851790),(1674,120410617389210),(1675,1035914782559707169),(1676,66497856869826268782346380),(1678,851282596235411485),(1681,85771571437601),(1683,71032804604059206840533146),(1684,3204997087722713151561456230334494),(1685,68915671633582329186009230),(1686,986391135013560462),(1687,1089991518629257375),(1688,65289853522512868277403784),(1689,34154552733070276633559054),(1690,96218677297201),(1692,120409073909919),(1694,96217938993297),(1695,684626315714240545),(1696,113810192195737),(1697,1053967121334788255),(1698,15680241426590918516753),(1700,53499136950526345413591072),(1701,6862837375893064073265),(1702,113810125045910),(1703,13892837530),(1704,15772459210),(1705,65289816399338940839149704),(1706,12215058489),(1707,128657491476510),(1708,5313130711024602046502),(1713,127005405601937),(1714,837756952133451792),(1715,11843318655411645177888),(1717,981897974974726225),(1720,16926990787607296603275286),(1721,37887460552264118936831550390198853646),(1722,1040450825162997960),(1724,11806425149670160793647),(1725,927828391167139870),(1727,102815008792729),(1728,15571148975),(1729,299615645461932318730632953888),(1730,102815008792718),(1731,1585388571379499040),(1732,2398324453952576544793),(1733,1058467422225785007),(1734,31074314910561873258641492229551808526),(1736,34155991687204313848209440),(1737,96722736381154319414001696),(1738,15705260096),(1742,113261912113209),(1743,102816283967645),(1744,96722736381093845670412320),(1745,710614156725252678529719926816),(1746,12148154542),(1747,279798327561762288056119066655),(1749,12987016787981905428497),(1750,12987016787981637378080),(1751,1058466322714157231),(1752,127007485976746),(1755,1012721392766666868564733173774),(1757,8633923006042299809964),(1759,108207346902780901425987648),(1760,113647513365766309310562358),(1762,102258474164279),(1763,85769960300575),(1764,981886980864598043),(1765,96722994613019821327376416),(1766,11142342363015744405542),(1768,1089985472926007438),(1769,1072087206259336866963938205728),(1770,8929264576998329434135),(1771,1288112508703596570),(1773,120410080764061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35c444480bb04e1 0x19742eb85b7039e 0x12ac20685350cb6 0xcb418883130492) (w 0x208c2bf85ef0652 0x12d414285ad1002 0x27c049801b0a2e 0x5bc40382e900f6)) (q (w 0x30d2124c0c90882 0x18aa142c543099e 0x201c0a081150612 0x17cc41182848527) (w 0x104404982930652 0x6c24f85270a5a 0x924064844102de 0x1c242c181748193))) (q (q (w 0x1c3444485510bca 0x3240c9818f0dfe 0x20cc24f40c980f6 0xb3404f84051552) (w 0x92600d807b1aaa 0x6ca149c4051361 0x73c2ca85c30836 0x1bbc36e85e7055e)) (q (w 0x6cc05a82928367 0x6ce25a89ab0dc2 0x73c06c80970aed 0x30c15782ad19a6) (w 0x315c3808293016a 0xcb40d98c6107d6 0xc4c2fc85a30bce 0x22d433783090622)))) (q (q (q (w 0x110429682290a8a 0x2aa40b78529093e 0x1ec0498517080a 0x6ce12480c90036) (w 0x36ec60183bd1b01 0xecc28483b913ce 0x30d404985011686 0x8a64038301091e)) (q (w 0x1c454e8aa517dd 0x192422082290ad2 0x127c4eb851d10c2 0x110453543b38036) (w 0x127c12486490382 0xca42f9882306c2 0x127c1d98309086e 0x70640382490126))) (q (q (w 0xece324836113c9 0xcb40d382431449 0x6c42fc81f500ce 0x133c2a1853b0cde) (w 0x30d418083b30822 0x92443080930aba 0x149c2968a49100e 0x6cc6ab81c10036)) (q (w 0x32612481150192 0x6ce36a85510d95 0xa4a0e0c80703a2 0x704554849f019a) (w 0x5d462b41c18036 0x62c0ba86bc8527 0x151433785b30526 0x5bc29484410a5a))))) (q (q (q (q (w 0x704124801b080a 0xa9c60142938192 0x8742b48c350a92 0xc7400d81b103fe) (w 0x1efc38688070366 0x222c09380e883ff 0x135469580c7004a 0x110422581b9107a)) (q (w 0x14b429c884d034e 0x49e24788070036 0x112c21e80c709a9 0x127c11483610882) (w 0x123c00d85270ad2 0x49c1f18c02843b 0x30d4247821d0a92 0x7d400d88610126))) (q (q (w 0x7fc403831d0606 0x6cc2a882490126 0xa4c06481c11aae 0x7fe4178a58824f) (w 0x201c18e81270601 0x49e14980c90366 0x2e422580a11869 0x28bc13f848f09aa)) (q (w 0x6c4308093024e 0x355c03d809f0492 0x32414981b30382 0x17bc10682ac824f) (w 0x35c42d688010afe 0x83605c880b0286 0xe9210ecda31869 0x110410e81450096)))) (q (q (q (w 0x21841ae843d091e 0x83426a80c70036 0xba409387090f3e 0x27c0e08d57100e) (w 0xa4c04982490192 0x2ac623421d80f6 0x61c043813f04ba 0x11441d80e48453)) (q (w 0xc041818229025a 0x1a440d88187003e 0x514506804b00b2 0xa14208412d818e) (w 0x1c9c29384cb0a5a 0x3052114c8070036 0x33044e884430716 0x1a4424782250c06))) (q (q (w 0xc04114804b00ba 0x184c2d688230f4a 0xcb412186210b5e 0x1c409688010bde) (w 0x83426a821d1806 0x27c17487090f3e 0x355c0d9831d024e 0xa4c40380c90382)) (q (w 0x24c03d801b10c2 0xa9c61a412d8492 0x874601812d0362 0x355c09387090f3e) (w 0xa4c04980c90382 0xcf2093cd950193 0x10fc41180c71aaa 0x1b940ba83610b5a)))))) (q (q (q (q (q (w 0x2aa424f84051356 0x32403d81270036 0x6c20285290aba 0x326064808b024e) (w 0x5bc68683771ae9 0x1014554849f0a52 0x32462d81278036 0xd6c6568a608193)) (q (w 0xf4a096c9fd15ae 0x3220bac7f313b6 0x18ba0e0c8071042 0x83640380c901da) (w 0x149c2168879093d 0x151c29684cd0a52 0x17cc4118441116a 0x83462d82490652))) (q (q (w 0x7046ca83090036 0x2ebc224421d8126 0x20f40dc822903ce 0x17cc4118317011a) (w 0xc1c62d82490652 0xc6c10680c901da 0x201c0e08d950612 0x70600d821d0126)) (q (w 0x3643b481170651 0x1b3435885f90b46 0x24c2a28b0f0cde 0x2d42208d15024e) (w 0x20ec233846d17aa 0x324076896f10c2 0x1014294852d02de 0x334a049c01b0382)))) (q (q (q (w 0x24c1a88c6105a6 0x49c4b785291076 0x3b40e0840502de 0x6c03d88610192) (w 0x1ec13c88068127 0x3265e08b8c80f7 0x1d4a08bc0510d31 0x2e439c412799de)) (q (w 0xb6c3b0416f8d5e 0x79c50e41c18d4e 0x2a84182420d91e6 0x1e2c080874e843b) (w 0x7dc58142298dd2 0x9260ee89f883ef 0xa160ab813b1881 0x1bea149cbfd0eed))) (q (q (w 0x371439842a78982 0x1dcc16687de867b 0x2e5c37d43518e8a 0xb6c42543778de6) (w 0x1aa404187728717 0x1da43b2876f0eee 0x1bcc69486fa8767 0x233c0f18348877b)) (q (w 0x2e445d41b7836e 0xfae42c86ec877f 0x1ab43cd8c7919d5 0x1e5a208c7930f2e) (w 0x20a20dc6f700b2 0x27f462f444985a6 0x355a260c1a9035e 0x55c0f084d599f6))))) (q (q (q (q (w 0x17e446c832d15d2 0x14044f686590c9e 0x365412788070ad2 0x278437544eb87c6) (w 0x304446c847315d2 0xc9c0f081b30bde 0x13ac18482fb063a 0x10e421e8521068e)) (q (w 0x24c13c809f059a 0x93c62d88070016 0x30d424783e31b2a 0x7840b584d48367) (w 0x22cc43481e182ae 0xf8c0d980b5055a 0x27c166848f04ce 0x201c005809304f2))) (q (q (w 0x30d46ca824f18b6 0x36540f088068367 0x127c29188e283c3 0x6cc0318c030982) (w 0x36541668c3504ce 0x78462d8279013e 0x2c4038093091e 0x1ac1ae89d88367)) (q (w 0xcb4280863089ab 0x8fc17c82430ad2 0x278c41e85210482 0x6a426a8c0307c6) (w 0x27c6ca82cd186a 0x123c0f08c5b04f2 0x6c400588070126 0x20f451244eb8366)))) (q (q (q (w 0x17bc63281f5034e 0x222420f88b30486 0x7840d981b109d6 0x99c6ca8c5b059a) (w 0x24c13c809f04ee 0x123c3e088070016 0x2dc41db8bc28367 0x1c43e0883d107e)) (q (w 0x15b20d9c00b0366 0x21f44da85ef016a 0x1304166849f0a46 0x13540d88c3518b6) (w 0x365413c809f04ce 0x201c049848f03c2 0x133c2e044c18016 0x151c0e782530522))) (q (q (w 0x12ac43e832d0652 0x189442685f91046 0xf8c6d682cd0c5a 0x13046018c3518b6) (w 0x9e404f8d9503c2 0x123c403800b0126 0x73e0c781b30882 0x199424a850d0a8d)) (q (w 0xb342f288b30c36 0x30d462d8889083e 0x11040e78d9503c2 0x9e404f848f0366) (w 0x24c403800b04ce 0xf2431c88ea813f 0x73e12482648367 0x786398854f0e8d))))))) (q (q (q (q (q (q (w 0x6940cf81a31599 0x12ae684874a891f 0x13063d085550ead 0x1b343b481730d25) (w 0xf8c3ae41739a46 0x7c0c280e489ab 0x1e4c5b2879a830b 0x2702275c51307c6)) (q (w 0xb6c37d44ef8302 0xae45c780cf0d42 0xdac0ea45098582 0x1dbc334877683ab) (w 0xa84072436b8ee6 0x2f1c36142a181d6 0x142e5e0875101ea 0x2ba228cc2670125))) (q (q (w 0x1ce229ac4c9068e 0x57436b4541984e 0x93c28945678dee 0x15ee16d86c48adb) (w 0xca424981d50921 0x169c2f786210656 0x75618785ab1002 0x24a2bdc57b0d3d)) (q (w 0x214a2c7c01b04ee 0x21b428a459586e2 0x1d21b9c37106e6 0x164430d8dab0232) (w 0x27ec5bf407587de 0x100422784388233 0x1ac40bb86a88b23 0x308c33345ab8d3e)))) (q (q (q (w 0x2a1c61183448b6f 0x12c5ac874a8b7b 0x179c44a82af04da 0x1a2a136c0b90b66) (w 0x23f4442829700be 0x18b424a83d90ee6 0x112c2a6876704da 0x6fc6aa87330eee)) (q (w 0x12c342426d8d52 0x15343b3851b052e 0x6fc337891b11fa 0xdbc20945bf87b2) (w 0x36c06c80530b83 0x16cc2d188950286 0x125424883a70b7e 0x112c38187630ed6))) (q (q (w 0x197a2dfc0b9037e 0xab448d89190af2 0x179c4118895012a 0x18b431285b30b46) (w 0x2e413681b10b7e 0x112c3818763037e 0x355439987770d52 0x33c10c801a812b)) (q (w 0x2cac559883c837f 0x9b63b68b9303f2 0x2d5c0c685010145 0x1aa43b987e90ed2) (w 0x53c13682df0eee 0x6c415e82bf0432 0x33c02d868b00ce 0x8643ba8cf3110e))))) (q (q (q (q (w 0x6fc443800f019e 0x175426787768147 0x1dcc3f481af07ce 0x12c68284dd0e66) (w 0x25a40078b150ede 0x16c34580670362 0x35a0dfc011197a 0x4043a589df0a46)) (q (w 0x1a2c3b2860301da 0x6fc372805d00d6 0x10f42208b630ece 0x4060088769001a) (w 0x1d9c07a831d0d89 0xb5460e828484db 0x35541d942858eda 0x1db402289910b7f))) (q (q (w 0x2c5408081bf00de 0x16fa2e1c00f0022 0xa142e1813b030e 0x3b407a86c504da) (w 0x3421e87670dca 0x1c408081bf00de 0x3c0088b1509ba 0x12c47e89ae81eb)) (q (w 0x10f422081bf0dca 0x3d40088769001a 0x17541218af281eb 0x23f428e84cf1412) (w 0xc7428285690ee6 0x1143bb87690ede 0x3d462082d51076 0x12c26e8733035e)))) (q (q (q (w 0x1b943b780050eda 0x2c545b1800d087a 0x1bc0d8800f0022 0x34140388101037e) (w 0x9b61f7877281eb 0x8c4117820503e5 0x163431685c90b0a 0x9b44d7849501fe)) (q (w 0x1d2c26e8733035e 0x17c34588410aaa 0x1da408081b101ea 0x12c3b3843d0882) (w 0x34381876309d2 0x2c540df86e50ede 0x32f407ac00f0022 0x23445b783448203))) (q (q (w 0x17449d8990837f 0x163c5ae81a684db 0xb52142c93d17ea 0x21922c6c157143e) (w 0x2a6c201810d08fa 0x32c6a644038676 0x9340268aac8b1f 0x163e085858e8b7f)) (q (w 0x268c499867916f9 0x279c0e4835f1386 0x259c15e45c3872e 0xf461e880150b97) (w 0x175e0ab8a1f1081 0xf461e8800d0b95 0x161a03dc07b0015 0x110454b4587801a)))))) (q (q (q (q (q (w 0x182e577801a8b97 0x18663b681010749 0x26444178a551481 0xec400f805f06ba) (w 0x31455c81571976 0x9840f745d78bae 0x17c03582608c57 0xe4c1c8807a8c5f)) (q (w 0x18c665e83a48723 0x9d413c849b1891 0x151a319c01b0126 0x21f42f988230b96) (w 0x18cc66982db02c6 0x13340f58ae118ae 0x6f46458c550116 0x24c13a82791892))) (q (q (w 0x163433d46338036 0x22c66982db0b96 0x24c13c8c8b18aa 0xb7c1bf46398036) (w 0x18cc4e18c910c72 0x31240de8bcd0362 0x6c049827504f2 0x18ce4a581b086ff)) (q (w 0x270c648849b0c72 0x31241bf81e70c5e 0x24c13c82750402 0x341c33742018036) (w 0x133462b854702c6 0x18e464889c31972 0x25e466985cb05b6 0x8046458c550116)))) (q (q (q (w 0x24c13c85df0362 0xfbc670437f8036 0x59c55582c11446 0x11146a1836718ae) (w 0x270c4868b13099a 0x6c412782010336 0x9e4645808b0bbe 0xd9e1bf801b0126)) (q (w 0xb0422085d70cf5 0x22c2ef81b1152e 0x31541b38c9106fe 0x6c04982791916) (w 0xf441c8883a888b 0x8040d1837f088a 0x1bf46704201952e 0x2a5c220820107b2))) (q (q (w 0xd9c64884cf0bae 0x177c0d8824f06fe 0x9e40458c551916 0x1bf2100c01b0126) (w 0x2f340d84367849e 0x23c428a83670486 0x25da1bfc4950c4e 0x20d420c839181a2)) (q (w 0x133c4e1885e87a3 0x103c1bf8419899a 0x1864318885d108a 0x11041e880c50bae) (w 0x21721e8c3d90402 0x163220cc8450832 0xf4454b44458bae 0x349c034810c87a3))))) (q (q (q (q (w 0x3441ae83a5111a 0x8041e8800b008e 0x103c2e5837e87a3 0x1064682885d088a) (w 0xdfe10083d11532 0x103c1f78a5919a9 0xf4454c885d06fe 0x12842db437f8402)) (q (w 0x2ae41ce84070b86 0xdfc54b80d112ee 0x13021bfc2010786 0x35441cb800b1316) (w 0x8041bf84ad0966 0xdfe1ea86c88403 0xf8c65a8a590d91 0x6c21e8c6d707b2))) (q (q (w 0x2d9c364441996c2 0x1b5c1ec83e3196a 0x5f457685aa888b 0xa522c6c1731882) (w 0x6744b845ab8352 0x170e0098ade8b6f 0x1a042bd8b310d3d 0x904623825d0936)) (q (w 0x70c36d86d1047e 0x175e12c8a228b97 0xb042efc681196a 0x16342e58b7d00ba) (w 0x1b4c2678a4b0d9a 0x172e36b86db05a2 0x1a0465a84cf0bad 0x1b6c56b805d0da6)))) (q (q (q (w 0x18be366858d0dae 0x288a2efc5df0dad 0x1b342c68bed07a2 0x18c636d86d7099e) (w 0x1ffc4998dad0d91 0x1b0c09285550d96 0x5c4bf8625050a 0x18c412182950352)) (q (w 0x1b6c36884cf0bbe 0x1b342c686c10dae 0xa162e58bed0c5e 0xa1436981c716bd) (w 0xa162e58bed0c5e 0x2a0429682c10a75 0x1ffc1b345cb9316 0x155436486cb07c6))) (q (q (w 0x172c317c6c30402 0x133c36686310b1a 0xa140d8824f0db6 0x46415e42858dae) (w 0x7ac5bf41198392 0x279453641eb898a 0xa1436985c3002e 0x1b1414286d3157e)) (q (w 0xf641f1837e850b 0xe0c0f684e686ff 0xb0415e8bec83db 0x15ec5558bec8707) (w 0x2fb2262c6db0582 0x20f22e5c2c11502 0x17c36446318882 0x186c2c68dad0bbe)))))))) (q (q (q (q (q (q (q (w 0x133c31885470cda 0x177e36286cd0db6 0x1274049852316c5 0x177e14285df0da6) (w 0x31c51182550879 0x110459683d10b1a 0x145212ac6c50d9a 0xd1c0d4837f052a)) (q (w 0x1ff447889f70972 0x9542a386650cd6 0xa1424b86db099e 0x9562ef86c50d9a) (w 0x1b0419685ab1111 0x99c13c85f90bce 0x125404981250c5a 0x177c36286cd0db6))) (q (q (w 0xdfe2c686cc824b 0x111409243d18d8a 0xa1424e83d10d9a 0x11043fa8b2c824b) (w 0x1b4a092c6cd024a 0x1afa092c12504aa 0xe0c26781c30c5e 0x314369858d0b96)) (q (w 0x4942bd8bed098a 0x1b5c36d86cd0d8a 0x1afc6a4823e824b 0xf8c36283831b22) (w 0x1b2406386db099e 0x5c1ae86d30dae 0x31c21e883d14da 0x9563668441165a)))) (q (q (q (w 0x1b64142c54f0d85 0xdfc12a4383824a 0x2cec0aa42558d8a 0x32c1bfc0670386) (w 0xf9405b8be2888b 0x1b240ab804b0d9a 0x9546a684ed02aa 0x2a262c24d0196)) (q (w 0x1a0426285ab8216 0x49422286bf15da 0x172e6b3887c898b 0x95436686d70b1a) (w 0x163c5da45df8d8a 0x32c09285df0d92 0x1b6c36284c50af6 0x13141bf86be898b))) (q (q (w 0x49436c82850196 0xdb41f48a4e850b 0x24642a384950922 0x17cc2fb88230c36) (w 0xdfe127832d0a9a 0x1b3c36686d70b1a 0x49436c86db0d8e 0x1b141428bed04aa)) (q (w 0xcb412c86d687d3 0x2ddc24a862d0bf2 0x954030806d0d02 0x42c5a8815480c3) (w 0x2c00d854f0d86 0xf4403081250db2 0x1b141428bed0d9a 0x1b22030c3e90d7e))))) (q (q (q (q (w 0x12546d683d9052e 0x364c2fb86cd0c36 0x4941c1800b0036 0xa1636286d704aa) (w 0xb042bd8a1917d9 0xa1636286db050a 0x1284092863b0035 0xe0c55580c510ae)) (q (w 0x1b44160857b17da 0xf4636286db024a 0x1b1c367837f0dad 0x95409286d90db6) (w 0x1afc1e8837f8d9a 0x11a2142c6c5050a 0x186c2b18dad1132 0x364c07685f7108e))) (q (q (w 0x6c2a6854b028a 0x1b5c1c18da30016 0x1b641bf86bf0d9a 0x1b1412a86db024a) (w 0xa1402580610d7a 0xb045be8bec824b 0x31043628285024a 0x4c1d2406180c2)) (q (w 0x9ec2818d18824b 0x12c11b881a84ab 0xa1616983be846f 0x1fec44980750ba5) (w 0x36aa03ac04d04a2 0x1e621bfc2511192 0x36b41ec83839532 0x17dc00d861b092a)))) (q (q (q (w 0xb6c0be872d10fa 0x1ae43ee844b0eea 0xfa605c8bf887a3 0x1edc00583d10fc1) (w 0x4c4236831e87a3 0x1f1c3c3871107c6 0x1cb43ba824f0f6e 0x13161ae8932863f)) (q (w 0xc7c3cc801b0016 0xc7e18f879900be 0x119c1c3846d13d1 0x361c232446b88d6) (w 0x195440083870c42 0x11ae23580ed028a 0x1f1c3c384750841 0x2c22a801b09d2))) (q (q (w 0xc7e18f87dc8843 0x214c527820b00e9 0x15b41b9840b075a 0x9341f789891b56) (w 0x18b432c87dd009a 0x1f1c3c387110b7e 0x1dd461f87b70e5a 0x1154274831f0d36)) (q (w 0x2a026c00b0036 0x2bb41e8407588aa 0x2ada18fc04d0df2 0x41c3af86d902c2) (w 0x35043cc85710216 0x1edc06987c70f0e 0x93402686f907a2 0x1d43d4831f0d36)))))) (q (q (q (q (q (w 0xfda1b9c72d0eea 0x2fc6a643f7863e 0xf443ba88e90216 0x2852281c04d0df2) (w 0x247c234804b0296 0x124c25081f108da 0x140430d84f909fa 0x140c329864d0bee)) (q (w 0xfdc00d83970fba 0xf6461f87b70f92 0x1ea418f869b049a 0x604396877500ea) (w 0xf4402686f906e6 0x293c0b0838280eb 0x26241d6840b06e2 0xfbc3268dab0a2a))) (q (q (w 0x23c430d801b0fba 0x93419585f50bee 0x2c22a831f0d36 0x34c39687c70f0e) (w 0x1dd461f87b707a2 0x84c2ca407580ea 0x26242b685150816 0x93431686591b56)) (q (w 0x11c474414b87de 0x15f42dd82e90303 0x111c3f043738426 0xe0e3c3821310a6) (w 0x3041008bc5016d 0x1be461f83d11b96 0x1dd434d824d009a 0x1f740a585f90e5a)))) (q (q (q (w 0x30fc3db878709d2 0x1dd418f869b00ea 0x1f82026c01b0e5a 0x102c1c1407590d2) (w 0xb3469787468297 0xcb43f0800b009a 0x52c28986590bf2 0x16d20a5cc3f09d2)) (q (w 0xcb4323828903b6 0x84c1d685f90fca 0x2624351848b0c5a 0x13a43e387110296) (w 0x52e61f825907de 0x145414481db06e5 0x17e4478832d0a26 0x52c249862d0c4e))) (q (q (w 0x1f1c388800b08aa 0x9641f78c3f09d2 0x1340338b528297 0x9340c08774849b) (w 0x1edc0a5869a849b 0x9343ee88e90306 0x52c2d588468297 0x52e3ba8309009a)) (q (w 0x2642126c8470ebd 0x2c0c08daf06c2 0xc7e02687750f92 0x208c5f584d90ae9) (w 0x17cc32d83110626 0x1fe46c985570db2 0xb6c0c082e903f6 0x1ae400584550eea))))) (q (q (q (q (w 0x1f1c38887e1063e 0x30fc3ee84e9009a 0x6a41648bd885b7 0x14442f587470cb2) (w 0x734269869b1726 0xc4c3cc85750076 0x99c28083970622 0x155c12180ed0db2)) (q (w 0x1fe418083f3169e 0xba40fd8b99108e 0x1f243e387110302 0x134592830909d2) (w 0x1f743ba800b08aa 0x12843e9814b0df2 0xea4435414b85b6 0x4c00688708593))) (q (q (w 0xc7e2fc861e85b7 0x3b407b8a9b0f51 0x51437c40f78f92 0xdce026804b00da) (w 0xe0e1b98dd50285 0xf8c3cc83731ba1 0x1b640ea88a707b2 0x1c4423684830f6e)) (q (w 0x1f7417487c70f0e 0x37420eac00b0eea 0x25c053437380ca 0x112c10a85990242) (w 0x27446d688531832 0x17c42fb85a70c36 0xcac32682f708ea 0x11c36c88e9114e)))) (q (q (q (w 0x1f1c3c388690bd2 0x13a414087750fba 0x29e3db82e90fc2 0x1341b9879917ca) (w 0x2192090c2e90fba 0x29c3cc882f07fe 0x2c0ea812107b2 0x99457d801b0f92)) (q (w 0xd1c2c440a78486 0x236427383c5046e 0x1edc29e88690676 0x1f842b48799079a) (w 0xe1c00581d5072e 0x6c59284fd0942 0x85c10f825b0446 0x1f7402680a70342))) (q (q (w 0x1ae2053c7750486 0x246c20e89ef018e 0x208c296853d116a 0x17cc2808569059a) (w 0xcac32683230e8e 0x1340a580471072 0x1dd43db819b033a 0x1edc1f787dd0fc2)) (q (w 0x1a6c0f182430fba 0x754174804d04ba 0x29e00d80a70486 0x13400d82ef0499) (w 0x2bea090c30901da 0x52e026825b04ba 0x66e35c844b0fc1 0x231c01985dd0699))))))) (q (q (q (q (q (q (w 0x274422184770c6e 0x23c430d84950926 0x17bc2fa85f711b2 0x28643a3403387c6) (w 0x28cc16082cd0d72 0x68661f804d0c3e 0x255a0eac5db0099 0x12844dd89f50b7a)) (q (w 0x2c1cb87c903aa 0x1e640268b610036 0x1b643f081a10066 0x1e1c3af8181008e) (w 0x6c2748c3f0f8e 0x6063ba800b08aa 0x6020d0c20104f9 0x1f74026801b1732))) (q (q (w 0x7561f187dc8303 0x8560c083170295 0x8de10f819d04c9 0x140446c8bb111a5) (w 0x1dd4025864d00ea 0x13411b8afb14ca 0xc24121801b187e 0x6040ea8215043e)) (q (w 0x36c425040758fba 0x1d43cc8397169e 0x13400d81fb0016 0x11dc1b2842080eb) (w 0x30fc11288e10c06 0x2d1437c80ed05d2 0x211c08486d903f6 0x2c026801b00ea)))) (q (q (q (w 0x107c3f0421583aa 0x1a6c3ba85eb0352 0x90c00d8c3f009a 0xd7403583d6844b) (w 0x8943a34237872e 0x85434d814b04e6 0xc0413382370f32 0x6c02681fb00ea)) (q (w 0x1dd203ac1810016 0x90c61f814b8656 0x30c4f042158302 0x186c24a84410336) (w 0x8542f785f711b2 0x75461f80ed0242 0x1e1c01987dc8187 0x6c2748c3f0f8e))) (q (q (w 0x11c36c800b08aa 0x29a090c0750fc2 0x30fc061821505da 0x48403a875f0302) (w 0x29c176814a8187 0x48406186f901e6 0x1d7c0c08243187e 0x30e03a80470db2)) (q (w 0xe0c40085ef0295 0x7c417684ff0942 0x90c61f80f3014e 0x11c36c875f0302) (w 0x2c00d839700ea 0x2e82090c0c30f32 0x3dc05381f1002e 0x48437c806d12fa))))) (q (q (q (q (w 0x1b640618799072e 0x60403a875f008e 0x30fc026801b0016 0x79c0ee84c8809b) (w 0x13602687b680eb 0x2ecc180821f176d 0x21ba053c1c50476 0xf9c26483c7099a)) (q (w 0x96c1c3868b0022 0x1db40f18b9317ce 0x8ec12188710096 0x1dcc0e28ba10eca) (w 0x7144388b7d03f6 0x30c09988c08187 0x88c46a40c383f6 0x2d6c0f38c471612))) (q (q (w 0x1db458b849d04ea 0x10ea07bcb1d038a 0x12aa090c4bf16da 0x30e38c80c301ee) (w 0x148c09040f78036 0x2d6c00888c111ca 0x48607b871916c2 0x99410f887b0115)) (q (w 0x3dc061823503c6 0x30e5be81210e32 0x79c0f189dd11c9 0x8fc473821704ca) (w 0x30e38c81c50186 0x3dc13a80d11181 0x1c6412d825d1612 0x1c640618d630186)))) (q (q (q (w 0x3de58a804c8187 0x4862378471118d 0x1cda099caa90099 0x1e6a0a5c687009e) (w 0xf220c0c69d009e 0x330c248419b8c2e 0x289c0aa41d59312 0x85e295804c842b)) (q (w 0xad2112c3750099 0xe1c0944235958a 0x132094c4f909f6 0xbfc049424d8a4e) (w 0x4945d0426583f6 0x49603587cd04ca 0x1f344998aa30225 0x49462a835d00d6))) (q (q (w 0x996035894a824b 0xc145c4806b1291 0x49609282650e46 0x6e4132c31b1711) (w 0xad618287230476 0xf1c5ea845d0f55 0x51c0a283e7016a 0x200446c81810d3a)) (q (w 0x1f7c5c485ef0472 0xad4121821f0656 0xc24092879b0f9a 0x60639183050df6) (w 0xc6434e82391711 0x1ddc0c08dc702ce 0x60637d83050e46 0x19c585894b1711)))))) (q (q (q (q (q (w 0x60639183050302 0xad60e188710035 0xf9c326892f0035 0xad402e869d02ce) (w 0x34d43ef80810df6 0xc2453c81c30eee 0x60425081250f36 0xc12040c307060a)) (q (w 0x6060fd872304ca 0xc1c16d8ab114f1 0x79c58b8b1b060a 0x6040408a1d0376) (w 0x54401d418183f6 0x1f7c3bb8167133a 0x1bec0c0879b01da 0x1740fd81250d3a))) (q (q (w 0x32f400d403b80ce 0xec62d41518076 0x63c489403b82a2 0x1f5a0a8c1910326) (w 0x36fc3b94167970e 0x45e08b87968303 0x1bea0c9c8d50099 0x101402641bb8dbe)) (q (w 0x9d613a804c84cb 0x13213bc2770099 0x149402642b58a72 0xbde294804c85db) (w 0x14f218cc49d0099 0x145c25143238a2e 0xdce28f804c869b 0x1321bac5230099)))) (q (q (q (w 0x145c13e43838a3a 0xea628b840684fb 0x1321e8c5370099 0x100402643f78a92) (w 0x1016290804c8803 0x13213cc2790099 0x145c250440792b2 0x10864c9804c883b)) (q (w 0x13224ec9810099 0x290c02644a1936e 0x12ae503804c8947 0xcd225fc7e30099) (w 0x1c9402643358a2e 0x1366522804c89a7 0x132273c6770099 0xa740264503955e))) (q (q (w 0x147628b88f4853b 0x13228fc5171691 0x2bbc026452194b6 0x1496540804c8a47) (w 0x132293c98b0099 0xd24026452990f6 0x14ae524804c8693 0x13225dc4bb0099)) (q (w 0x2f5c0264537931a 0x14f65ea804c8a73 0x1321c4c3890099 0x145c4a1437986f2) (w 0x155e64b804c8a93 0x32820b6c16d0099 0x343402645718a2e 0xd0628b83408af7))))) (q (q (q (q (w 0x2a0a15dc5170575 0x145c545457d8a2e 0x163628b8d2e8b13 0x132038c0710099) (w 0x33a4026458f8fd6 0x166652f804c8b2b 0x1322d3c51714f1 0x25fc02645ab9582)) (q (w 0x176e4c3804c8b7f 0x1322eec5170c0d 0xe7402645df962e 0x236046804c873b) (w 0x29ea10cc2190099 0x145c4e745e98a2e 0x2e28b800a8be3 0x13200dc5170035))) (q (q (w 0x218402644dd89ba 0x126624c804c8c0f 0x7822acc5170ab1 0x145c02341e18a2e) (w 0x187e3ff804c808f 0x132247c517091d 0x4d402641b7836e 0x6fe0df804c826b)) (q (w 0x132080c1010099 0x145c5ba40f581ea 0x16462c8804c8c5f 0x13230cc6190099) (w 0x32f402644038806 0x68628b81a0809b 0x211228bcc070d15 0x21ca318c875059a)))) (q (q (q (w 0xe0400c46398416 0x114e5998453085a 0x232323c871013d 0x127c0fa82ff0712) (w 0x932046c93d1606 0xc040fac4370aba 0x4941ba89de8c9b 0x319418482cd0602)) (q (w 0x18b42fc81fb1196 0x23f41b546578922 0x90c47886570c32 0x27c248893d0c4e) (w 0x1114020815719c6 0x3340a98441038e 0x42c4b085f100ce 0x111600b8a61167e))) (q (q (w 0x9ac0d382230ad1 0x193417d8277094a 0x1114236808d0466 0x6e453089610be2) (w 0x2cfc08581c7002e 0x2cfc085864700ce 0x99459e408d80ce 0x8ce089813a8447)) (q (w 0x9ae28984290a21 0x271a17dc3ed1755 0x57c481442987c6 0x2c6d7801a888b) (w 0x1cda252c73f1076 0x1d1439d85bd0066 0x15342a58daf1b26 0x1cd439e800b0036))))))))) (q (q (q (q (q (q (q (q (w 0x1b840ae87490e7e 0x129450986c1011a 0x1414390415d8e66 0x6d441d81f1094b) (w 0x21f418883131456 0x1d143998653049e 0x2c00d85f90b0a 0x1bfc39e84910c5a)) (q (w 0x6c436084410e7e 0x1bf20dac4b502ba 0x12521f6c4d707da 0xcc30d8737191e) (w 0xfb430081990bee 0x1d143998361049e 0x1bfc39e801b0a96 0x1ce43a484410e6a))) (q (q (w 0x6d4239847708ea 0x11140ae81b10d82 0x1d120ccc73b0d82 0x1cfc41d86a519d6) (w 0x6d639987490882 0xf8c39b8a890035 0x1d1412784cf0dfa 0x5dc0da8339067e)) (q (w 0x1d0420e873b0e66 0x5740d887490332 0x78436084410e7e 0x66619c8c9a82bb) (w 0x144c18984d710a5 0xfd20dac32b0a2a 0x8962c78225075e 0xebe0208c310e65)))) (q (q (q (w 0x335219ac33500e1 0xfb6682840f02fe 0x1d2c36181770ea5 0x26c143857682ef) (w 0xb52222c2ab055e 0x3d46ca447788a2 0x42c1a040f58016 0x34007849d0146)) (q (w 0x22a41c3858a8147 0x6c2f481f1131e 0x134085814f0eda 0x44006804b01ea) (w 0xf9c03387190fd2 0x28c4b4805b0d16 0xbfc279824c8147 0x125c296852289af))) (q (q (w 0xd1c3a089f710aa 0x144e39f84bf0b56 0x6fc41d8d551b81 0x11ec23f87450a26) (w 0x208c31087fd0e7e 0xebc23684910c4a 0x355458745138e92 0x110441d87490e76)) (q (w 0x1cfc291852d075e 0x119c236896f093e 0x2714249457784ca 0x1cdc39d83af13a6) (w 0x15dc25f84e7068e 0x25bc1a2846d070e 0x9942108467080e 0x1d12210c73f093e))))) (q (q (q (q (w 0xebc3998d550142 0x110405a87490dc2 0x249407684bf0e76 0x10fc2818467018e) (w 0x16cc6eb40a184ca 0x124423f862d12c6 0x1b8429084410e76 0x140c13283af0216)) (q (w 0x108225fc46d0e7e 0x5422084c70a26 0x14f429c852112c2 0x1086132873b0e7e) (w 0x108621080ed097d 0x1cdc39d89d3138d 0x14841ae8441097f 0x163c0508387068e))) (q (q (w 0x23da050c3af0842 0x3b418c89a50c82 0xd1c25f442188ce 0x9941d7843f12ee) (w 0x1484220858f070e 0x1cdc6d68744897f 0x1484220858f072e 0x50c40086210e76)) (q (w 0x2d41d780cd0dc2 0x99423380ed097e 0x127c0cc8420898f 0x334370873b098e) (w 0x110425f80b5018e 0x2841d7804d0a42 0x1cfc461842184ca 0x144c4b08bae897f)))) (q (q (q (w 0xde4220873b0142 0x14841328421097e 0x6c2de800a8143 0x76c144831486f3) (w 0x21f432983670426 0x18b42fc83e313da 0x1ccc6d6862711e2 0x1cdc53187450e2a)) (q (w 0x153c00d800b06f2 0x1bfc39e844103c2 0x57408a873f075e 0x42454741db8e76) (w 0x1cfc0f0801b0016 0x5760ed833902ba 0x6c20edc2cd0651 0x2c2934289811a))) (q (q (w 0xc5626084ad0966 0xde625884ad1251 0x108625684b30a45 0x12c02c8d2d0de1) (w 0xfcc0d8824f0252 0x67c58484b1095a 0x1e441f181a3034a 0xa92094c7af06f2)) (q (w 0x7c426788730b0a 0x6bc27d87cd1872 0x4a439f84af0f7a 0xfcc0d8824f0842) (w 0x67c58484b1095a 0x4a63e281a3034a 0x12b4094848f0a45 0x13b41d841298966)))))) (q (q (q (q (q (w 0x13ec20f82ff02ae 0x1ef412781af0f9a 0x1cfc25782670362 0x130418a860707e6) (w 0x12c425681290016 0x68c0d2819f1612 0x182c3e041298f8a 0x4a625984ad0252)) (q (w 0x14520cfc0d10c5d 0x94403b41a38c9e 0x4a420081fe834b 0x24040b481a4854b) (w 0x5a637586910f4e 0x5a20d2c3f70499 0x2f2c11a840f0aaa 0x7bc31d81a682d3))) (q (q (w 0x5a41c4826105c6 0x10dc18042358252 0xdd413082e303de 0x6c411a816909ee) (w 0x3dc00382a5016a 0xd141be83d70026 0x1004219800d090e 0x10bc10080c7107e)) (q (w 0x13dc5d041698252 0x16dc13d81a4846b 0xa9411a8bf109d2 0x10cc00683d70026) (w 0x2c100816905b6 0x5a4006893282d3 0x6c13241698866 0x3340b4809f02d2)))) (q (q (q (w 0x10c422787f682d3 0x5a421a41a58252 0x12041d48070846b 0x4a41a242a5867e) (w 0xcfe0948836862b 0x230a1a2c1291075 0x4a44c843798252 0xea609489b286fb)) (q (w 0x69a1d8c1290fed 0x4a43f741a78252 0x103e094847c87af 0xe92210c12909a5) (w 0x4a455143a58252 0x10c60948a2e885f 0x29da23ec1291429 0x4a454644818252))) (q (q (w 0x12b60948940891f 0x2b3a257c1291509 0x4a45c944b18252 0x12fe0948ba88967) (w 0x215a260c12912c5 0x4a429e44c78252 0x13b60948bc289a7 0x33e2289c1291a4d)) (q (w 0x4a42ca45278252 0x15de09485aa8a7b 0x311a2c5c1291ae5 0x4a441745958252) (w 0x16de0948a888b57 0x4b20ffc12903fd 0x4a40ba412d8252 0x18060948a9a82eb))))) (q (q (q (q (w 0x9b20dfc129037d 0x4a4201426d8252 0x4a609485bc8807 0xe9c06c85c101b5) (w 0x238c0b48ca6874f 0x1dea2e0c4410b7b 0x182e28186078aaa 0x1df230cc4cd12f5)) (q (w 0x34e4373862782d6 0x1e143b1887d02ae 0x1fb42ab87788c5f 0x1df43c28331065e) (w 0x22cc46c82ad016a 0x17bc317455784ce 0x1e243b182cd0aae 0x1e22317c0930036))) (q (q (w 0x12f431f85e71112 0xcbc3178781035e 0x24c13387630666 0x18be2a8877b09d2) (w 0x1906199832f1255 0x1de2323c9051111 0x18043bc464d8b7a 0x236411687ed0096)) (q (w 0x55c19685ef1086 0x2d1469c810b03e2 0x195e1278331065e 0x16f445784411841) (w 0x19043bc8781072e 0x23643fe861b005e 0x189c19685ef0bee 0x2c3be86570dce)))) (q (q (q (w 0x1e141278331065e 0x193232bc789059a 0x2364198832f005e 0x19363fe86410f02) (w 0x110432686490dcd 0x19043c082cd0a8a 0x6843bc465b8ffa 0x12c0ab83cb19fe)) (q (w 0xcbc0858155029e 0x248a0d0c00b0662 0x19343bc8441129e 0x2d40d086e7005e) (w 0x146c44482ad0352 0x208c32087810cb6 0x17cc45988d90ffa 0xc2418b83270bde))) (q (q (w 0xcbc3c482cd0cae 0x1d8c3c2824f0662 0x68638d862f0f06 0x241a1e5c0b509a5) (w 0x179c6bc88730612 0x27dc31f85f90b0a 0x93c199832f035e 0x150a326c2cd0f0a)) (q (w 0x133414885111056 0x6a40d585df0aea 0x6ae3c287050efe 0x1444148c4cd1049) (w 0x93c32385e311e2 0x64c28083190f0a 0x6ac38d864d0f02 0x64c0f985010b8a))))))) (q (q (q (q (q (q (w 0xba400081f1040e 0x1e041668785049e 0xc2438d87830c9a 0x14b414885428003) (w 0xc641558267049a 0x1df20d5c57f1046 0x133428a8547091a 0x193c0d581a90bbe)) (q (w 0x1e142e788431046 0xab406a86aa840f 0x934219826701d6 0x151c296844102da) (w 0xc64411857f0a86 0x23c34640d582ae 0x194428a83d900e6 0x13340f681e701aa))) (q (q (w 0x3dc2ef8b7f03d6 0x8ac11681a90096 0x1e141278001040e 0x19343c08319059a) (w 0x55c3c1871b0f12 0x13340f680d48003 0x6a407b85df03d6 0x419385f30356)) (q (w 0xc641668785049e 0x1c6c3c4864d0f02 0x155c12640018f06 0xc643c485430a5a) (w 0x64c2b2824c80e7 0x373415581f104ce 0x1cc26685df0352 0x17cc42188b31046)))) (q (q (q (w 0xc64000832d0bde 0x1e24166864d0f02 0x1e0c3c28763049e 0x60d0871b0c5e) (w 0x18f430a87ed0ef9 0xc643c0864100e7 0xcc419786070a06 0x1d343c2871b0552)) (q (w 0x153c00083fd0f06 0x1d3206ac0010e9a 0x64e000816d8a9e 0x4b20d0c0af0959) (w 0x4b618c85bd09b2 0xe5c2568c2309cd 0x15543bd81ab84ca 0x1de41fe81930f06))) (q (q (w 0x6000874d01aa 0x9941cb84e70959 0x219a06ac74d0c0e 0x35600080d505b6) (w 0x20f41ae852113b1 0xd741d840d581aa 0x424f84d900d6 0x1ac1d240d581aa)) (q (w 0x79e000819385b6 0x1d342aa82370ef5 0x35600080d503ce 0x6c0058397169d) (w 0x35420e816d0002 0x1ce03989f681ab 0xccc198832f0f12 0x3543bc87850f02))))) (q (q (q (q (w 0x1fb45188d9281ab 0x189c3c4877d059a 0xcbc04686e70ec6 0x1d3400d87850662) (w 0x1de20b6c0010a9e 0x1d340fd816d1b62 0x354000854f0036 0x18ec10681a682db)) (q (w 0x79e18c81fb0712 0xc640f3860b0e99 0x198a0f3c0010552 0x904025805d1082) (w 0x3b408582ff0dce 0x71c2658375167a 0x11843bc8331065e 0x24c2a8877b0002))) (q (q (w 0x5b40f38783084a 0x295c3c0400181aa 0x18444ad878913ee 0xccc198832f0fda) (w 0x1e143be80010e6a 0xe443bc40d584ca 0x439a826501aa 0x4068873481ab)) (q (w 0x5b40e4849c82db 0x1e020f3c0010e6a 0xcc419781e700e6 0xe743c287890666) (w 0x1d32039c0010e6a 0x3543bd80730aaa 0x5c2f8843c80e7 0x41c082851d12c2)))) (q (q (q (w 0x439a80cf00e6 0xf9422589c681ab 0x1aac198832f0f12 0x60c3468157115a) (w 0x1cd406780d5029e 0x8043bc40d58002 0x1df4000873501aa 0xf8c2c9868c81ab)) (q (w 0x12c02d89530fda 0x234443871b0f0a 0x2c3bc874d0216 0xcbc100854f0a96) (w 0x1d8c382877f0662 0x1b1c000873500e6 0x1e2206ac77d01aa 0xfcc2808785111e))) (q (q (w 0x1de400d8333065e 0x1d3400087350402 0x1e120f3c0730a9e 0x185c103c0b7049e) (w 0x79c38d8059005e 0xcc419782010ef2 0x1d8c06a86e702d6 0x10743be80010e6a)) (q (w 0x5b60b680730f02 0x79e2de83d7115d 0xcc419787ed0f09 0x198c1ee832a841b) (w 0x185c02582430bf2 0x7ec10688710476 0x5ac198832f038a 0x1df43b180d50dce)))))) (q (q (q (q (q (w 0x5b400d82010ef2 0x1cd4039854f0e9a 0x2d410340738002 0xbc1d180590c2e) (w 0x8043bc80730e36 0x1df406a86e702d6 0x1cd43b18331065e 0xd5418a40018002)) (q (w 0x3561c9831480e7 0x1540b6c0ff0289 0x108c2428568840f 0xa8c26b8568841b) (w 0x34415f81bd034e 0xbf413c820100e2 0x1ec0fc800b0a4a 0x2c940e7823a8457))) (q (q (w 0x73e20e801b03f6 0x2722148c9170eb9 0xadc15e832b0256 0x207c40082c10bde) (w 0x8ec0258243028a 0x89c06181fb10e2 0x13346a242a3838a 0xd1c21384c90b5e)) (q (w 0xa8c01e8d111996 0x153c0a080c3038a 0xf600d82270402 0xf9c40088690ae1) (w 0x33746658259084e 0xa8e1008c451a22 0xa8c0e182db039d 0x153c00d8291007a)))) (q (q (q (w 0x67c00d81c30bd6 0x93c23a81b4807b 0x336c361813107c6 0x33742a580470ae2) (w 0x42a787550e02 0x16bc40088f10bde 0x31146888c59028a 0x6c4100854f0282)) (q (w 0x192c2a1403d807a 0x22ea0dac8230afe 0x12fa0b1c1630596 0x9fc1d441cf83f2) (w 0xa8e1ff83148523 0x17842e7851b0fe1 0x1cba15bc2cd0462 0x16c0aa43278216))) (q (q (w 0x42c198c0cd065f 0xd56019887c8667 0x152c2a6857102ee 0x153c361875519ba) (w 0x2bb40e08001188a 0x336c0288c450d12 0x6c0d885891a22 0x2c2a788cd008e)) (q (w 0x112466741c18096 0x1a240e38d3d18c6 0xcb41218259047e 0x16340f08c45067a) (w 0x1d5402386c30066 0x152c66e854d0a9e 0x2c00d82371a22 0x23342a787530002))))) (q (q (q (q (w 0x1d74005815302ae 0x153c00588cd0382 0x43423441c18096 0x13e41ac841c821b) (w 0x4341bc855f15a6 0x8de00d80470016 0x10a21acc45f0981 0xe2621f89ef068e)) (q (w 0x8c13f81890111 0xd8c1c483a9111a 0x344402786891652 0x153c3718cdb0096) (w 0xe1c0238c410ae2 0x2c0e08237072a 0x2c11b83970036 0x3162027c1c10036))) (q (q (w 0x6c00581b10b12 0x13c11bc04b0a9e 0x118c2f4404f8382 0xe261d58bbe86c7) (w 0xe4620880590779 0x72426184f70bd1 0x6423184410722 0x8c59982d5087a)) (q (w 0xcec569827f06ae 0x2be41f58ae70096 0x70400d800b072e 0x11041a283908047) (w 0x10fc21c8c4106c2 0x2be401183a916d6 0x13c1ca835907d6 0x70400d800b072e)))) (q (q (q (w 0x70c1b189608047 0x8c0d881fb10e2 0x13c025801b0016 0x2d3c0e3841c8047) (w 0xe441f5435990e2 0x10f457c82d50882 0x10744dd836386fa 0xd640d881c11212)) (q (w 0x12c02780230016 0x8821c8c0170036 0xdf441a82218312 0x1bec15383548747) (w 0x437786e90dee 0x3734409887c86ab 0xd5402c87971b3a 0xe8c28284fd03e2))) (q (q (w 0xffc1f580611882 0x724536896115f2 0x6a400b80090722 0x2b9c6ed854b0a9a) (w 0xd640d881c11212 0x12c02780230016 0x7b400c43918036 0x11920f6c3610992)) (q (w 0xd8c2af83570546 0x7b420e89bb09f2 0x6c40e089090722 0x13c011800b06b2) (w 0x1042011c01b0096 0x2be41aa89a300b2 0xfac63a806107ea 0x4242a5854d009f)))))))) (q (q (q (q (q (w 0x5449982db0362 0x33400980c70096 0x2c00d802301a2 0x6c457381090442) (w 0x12c00a893305b6 0x8c0668007018e 0x2a0e0c00b0036 0x704151c01b094a)) (q (w 0x13e027822086ab 0x1c068854b0a9a 0x6c457380c70026 0x5449980cd05b6) (w 0x97a110c04b0046 0x2d2c4dd841d00ea 0xd540fc81890382 0x2b9c06380070212))) (q (q (w 0x24cc06682db0362 0x2c00d8023002a 0x177418141c18096 0x7044c7822084bf) (w 0x88618e800b0036 0x88412f8a4d0bd1 0x5449980d108d2 0x80c025801b0046)) (q (w 0x13a110c00b0382 0x7044c782210906 0x153416d81b115ce 0x1c06680d10a96) (w 0x5449980c70026 0x12c005801b0046 0x90c0198a2a800f 0x2d8466d8c450ae2)))) (q (q (q (w 0x3374068854b0a9a 0x11c36181590eaa 0x333c2a780cd0dc6 0x8dc6888001018e) (w 0x33400a8933000e 0x12c00d800b0046 0x2c9c39181a6800f 0x131a00ac1fb14ca)) (q (w 0xc6c13e802381a2 0xb0418383050e46 0x56613f8d54809f 0x80c18a82c10046) (w 0x13c0fc800b131e 0x8c1a8404f8036 0x8860e78ba28383 0x21943b288fd08d5))) (q (q (w 0x8de1bc831507fe 0x48c11b89f302b1 0x31c00e41598582 0x9f414d8d55068a) (w 0x29d40d3401d8582 0x74180831702b2 0x13c08482c10046 0xa8c00d80070016)) (q (w 0x3444ee8972803b 0x2c00d85590a0e 0x13c160801d02b3 0x7b40638d54803b) (w 0x6a439981af0ede 0x6c401181230462 0x7c40fd81f905fe 0x5142d785d1003a))))) (q (q (q (q (w 0x1c02780ed0582 0x8c153401d8036 0x56200ec01d0582 0x704011c01b03f2) (w 0x13c011801d0582 0xa2c196401d8582 0x13cc2518314809f 0x8ac10c41598a0a)) (q (w 0x1dca0e0c00b01a2 0x1bdc35b879702c6 0x5a41d889e283db 0x343a289a903da) (w 0x6c405a80d1019a 0x9fc09a833b03f6 0xe92006c3570016 0x5940f685a50096))) (q (q (w 0x1adc0f886f70172 0x1d1400687b504fe 0x4d40fd81b11352 0x1a41d241ed8016) (w 0x174c0bd8b7a8457 0x16c1188699079a 0x6320bdc7b50096 0x72c02481dd005a)) (q (w 0x5ec22981531b0a 0x7c44d481ed0456 0xcec0fd81b103f2 0x110413f86b7026a) (w 0xd5c005800d087a 0x69a006c1c10672 0xbf40ef8569056a 0x88410c849d00e2)))) (q (q (w 0xb60fc800b0402 0x21fc34c8117166d 0x1e5c0e88aed197e 0x106c6c641178f6a) (w 0x45e3da81170dee 0xbfc2f082150835 0x4d60f88267080a 0x2c3c0a9816b0ded)) (q (w 0x2d8c4f185fd01c2 0xe1c22b84f90706 0x1ed42968135022e 0x1d143d381f10ad2) (w 0xb8c3b987df0582 0x7ec0d889a900e2 0x8bc00b005a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,1805979736741134346),(3,942095),(5,1785971),(6,8670951609875725377648),(10,1058448728514576526),(13,1917043),(14,56523111877685581651058720),(16,87421241901089),(17,842274296999141491),(22,71335294308865300183212182),(23,12322780866295170981919),(25,436942665992095992667242488631925756133405),(28,62870636585529175610343564),(29,102816082419832),(30,6863013017375828336666),(31,8043613682685285965914),(32,12215115830),(35,12483534963),(38,14698012786),(39,19647110820272603014627342),(48,1277980),(49,279794095989347741577211330592),(56,121510666289266),(57,127007821758663),(58,127006882013353),(59,14508844000472858901004305),(60,96768164479022),(61,15705260215),(64,8486344543255389225080),(65,299615645461932311582263738393),(69,15704997952),(70,12550791327),(73,1917106),(74,71031107201812666079772703),(78,34456821090472030252523530),(79,1917146),(80,120408737988662),(81,842260551090184256),(82,63474139989883294159470606),(83,69823841746828046554751146),(87,1058466322848489614),(88,871610736541923756916582121486),(91,1072111387911702669827462397966),(94,1765440742353985554),(97,127005874454574),(100,8043618171432042995739),(106,1058462474557808840),(107,1058448728716075162),(111,4464548965583463874585),(115,12282380454),(122,14630903872),(123,1058472919313989746),(124,10201727009),(126,117570471175457090184601610),(128,129202213765184),(129,222849156487367541195838472202),(134,8117553791813754798236),(136,14497161399),(139,321265605111236104376821330255672650154096),(140,127008761110678),(142,11437274089914821189654),(144,117269494288334069109948482),(145,463043376060961994285355622414),(146,932347938948333688),(147,102264782405665),(148,1058466323519627468),(149,6899906540717217112215),(150,129208120107122),(152,18777373921610477701906416211834716191),(153,124259512238194),(156,817074581993870206836018864138),(158,2398324453952106733582),(164,10551893420373029634070),(165,7600878292668978028559),(166,96768432914478),(168,247723820377620494),(172,1067482317726244978),(173,86871888756769),(174,119309226369078),(176,53337301812014360908795231627752177681),(177,195614173281012359341489201174),(179,128658296356969),(180,14161666199),(182,10551947455322220773387),(183,8043600154838469697559),(184,702645112270495777),(185,10470162465),(186,1067469673812541582),(187,102265050841121),(192,13208904651217364893760),(194,7969709596305985274001),(197,120409074057373),(201,129206509330607),(202,194621209395299),(203,129205167022126),(204,14564303000),(205,1945599024791339022),(207,102266863738995),(208,8670956118424497504398),(209,1855545175863590960),(210,977394928861765774),(211,12081004712),(213,129207314800754),(214,2089335797133173826439968242941962),(216,1425454),(217,299615645461855750389538013198),(218,127243907144476693860114454),(219,8670811988390866919538),(221,711652310518538270),(223,1058472920589369458),(231,8670811988941159620775),(233,2398328957002448101393),(234,871575679870109442291643645984),(235,239478555724302879372056982676053456799775627191435274),(237,11806461178467179749408),(240,102266796138550),(242,981851246267523162),(243,127008425763018),(245,127008761127078),(249,10994736881380184383498),(250,851283145856974962),(251,129204428857517),(255,14228775057),(256,1695927),(257,14698586266),(259,10551947481160811274251),(260,9003074078441150505131),(262,1062968823366779037),(263,927841585306673206),(264,34155991763780352463994912),(267,124258908258418),(268,842273745968218226),(269,1058472916629209118),(270,86445132920484291737280526),(272,1058448729118793899),(273,1053962723153625202),(274,990912328572190834),(276,8043708259925788049435),(277,13892837526),(281,544759510679549847462653173900),(282,118761148956823),(284,96218677321873),(286,1945617168411000880),(292,100617193595030),(294,134155586650226),(298,66497783087353573571510412),(304,11879694480),(305,71946493708433412669367604883407241247),(306,14698569842),(309,61146921975065661993044060364001869858),(310,918831092752130193),(312,11289920815357093109778),(314,100617462112370),(315,102816485367922),(316,102816619585650),(318,100067639189619),(319,1646745),(322,299605367821352953635194265625),(324,12550660142),(326,29319845686869884500394006),(327,8117553796211801309340),(328,950372784764706969),(329,10604183585),(330,747675611052908593),(331,1058466322915647630),(332,463043376061025054576750100511),(334,124259512262770),(336,7969808679346279465096),(337,13758709875),(338,995411529951715485),(339,100066161795102),(346,16443154546),(347,2454456314849654114736089136939022),(349,70428452365695938834120819),(355,123617129618052973334986786),(356,269902968788146322503121567778),(360,127008761110703),(362,10604445729),(365,129205167054999),(369,12416630936),(370,11806208971939372072977),(374,134155586912370),(378,34155069282443334821085215),(379,134154512908402),(381,18777373921608059924054163248659177506),(394,14228750536),(396,129208120270962),(399,15975173134247602159645),(401,134704402956403),(403,120409073901710),(407,87421510402193),(408,10671571089),(409,120409073901713),(410,995415378443747529),(411,14499591248083033849922),(414,102266795671609),(415,119311240405195),(416,14630903923),(417,12987485171139580911648),(418,14564294809),(420,842274297670320242),(421,179225630408775),(422,15705333875),(424,12214730809),(425,55916988589755603762937888),(428,8670879544584300511347),(435,279805884528870633537433624608),(436,86864707313694),(437,1657451112078770224),(441,134705409581170),(442,124808731189362),(443,113647513257681569198833694),(444,14832853192),(446,13691830425),(447,279803768724034196522601160718),(449,134705409843314),(452,569514684466311547505743290383),(453,299615645461932312132623532057),(455,113254932553775),(461,986375740105891990),(462,102816619053134),(465,4401807832231591905886900413644936),(466,13892763790),(467,25577393817150391245302906748612852972202871668746),(471,12214255649),(473,8486430098996811202592),(479,195611453197918226425913270297),(480,102815747006621),(485,120406858940439),(486,13825605713),(487,1589806406348177440),(488,16443416690),(491,14832836817),(496,123314603015258981840576578),(500,86441110935733452277014553),(501,927828391099752463),(502,119859250855969),(504,63173938059685388611739663),(505,1062978719843836079),(507,134704066871402),(508,12987016787981905813536),(512,14295916658),(513,581898015011997952938223976562),(514,134704335839346),(515,120410080493682),(519,121510733349021),(520,569514683359232170312969084960),(521,2028471240184721324206693776793610),(523,15089733922307694649371),(524,11812397102),(525,927828392173494287),(526,15436898419),(527,36572404367797585294180384),(528,1058472919448469618),(532,34155733468823776722993184),(535,13892968607),(536,14832697501),(539,124807254859944),(546,421969577253844349444863903249165602570274),(548,299615645461932311582196629529),(550,297135835857880420980431011864),(553,8006841782380614828174),(565,542281209391555010140188172302),(571,119310501789729),(574,127007485771918),(576,986403230916870298),(579,113813212414094),(580,1445708812606111776),(581,34155991763778151360233489),(583,986407629500252314),(588,109413957820530),(589,12282306713),(590,842273746773524594),(591,15705358563),(592,945869733147590762),(593,15168348274),(597,117108525703282),(598,120410617757896),(599,120410617741466),(600,119311173279886),(601,842273747646120104),(603,279803768244540444497489870862),(605,1058466321506099314),(607,842274297670369447),(610,129207314800782),(611,842274297670369430),(617,120406859235442),(618,837722862441324602),(620,124259378307186),(621,2271889873847502041422045460684834),(622,102816619290738),(623,891425031574052344718489354278),(624,510079051633395754579089604622),(625,106391301806169801298804766),(626,15638249640),(629,111229661834623443360555056),(630,121510532055240),(631,986375740105891982),(641,1017933924792713330),(644,824256592706215966),(645,8043618172539943247899),(649,8670956116774760267930),(651,100065222270992),(652,1916979),(654,837770147146154099),(655,6936818046562150334579),(656,14698610802),(657,134155586986098),(658,102816686727282),(659,986404880519848090),(660,846779546565165170),(661,124256962101362),(665,8670992143371077992590),(666,827014072463315075702471385119),(667,120411019985010),(668,128107802738802),(669,299616552525263421529146122272),(670,6936818041063652671602),(671,111225640025567413313937456),(672,8043618185727237677083),(676,134702255226995),(691,711654510548230177),(693,1751936541212688394),(694,13577312604387119996975),(695,1769950939722170378),(696,12483190880),(697,1787965338231652362),(698,14315123789751604543522),(699,8523382169133691535474),(700,122406174417886809864421391),(701,14295646322),(702,102265185525790),(703,3449143),(704,515036254908655010448426500232),(705,3514655),(706,3547439),(707,13960339607),(709,4462672394016559073049172209033230),(711,120960977551474),(712,117108257243250),(714,98967926169768),(715,3318037),(716,1058448729051603058),(717,1040432681274703918),(719,3449113),(720,3514649),(721,3547417),(722,14206428078128464511811598),(723,103916064104563),(724,14631256171),(725,116562259992721),(728,12214599737),(729,3547423),(730,14647165183078376472610),(731,1058470171474780360),(732,1783488131715776570),(733,1837531327244222522),(734,15503917263),(735,1042382087290659613793833115686),(736,15503843417),(737,15503999127),(741,279803768576604373966018437152),(742,750248187656341085507639566350),(744,3481903),(746,34155991687194967395319822),(747,34155991687204313848086545),(749,842273747041992818),(751,1058473471284396146),(755,3547447),(756,842273197286178931),(758,4316799350066922192914),(764,3547457),(765,3252579),(766,1720409),(767,14647165200672710262850),(768,1058466322848104590),(769,3579064710499651502097),(770,15052993570294320398402),(775,34156139261164601313984526),(777,3481935),(780,1693488165703065656),(781,3514721),(783,14697775193),(785,1058459725644292241),(788,34156139369260889183739936),(789,70124486723186872284217480),(792,981886985562497081),(793,93469830922286),(795,500915750973232424705161973518060919259202),(796,91277921235013572783104045),(797,129207784399021),(801,13318999609771288756258),(802,36574286156395326617550880),(804,15503917215),(809,11806425149670160719904),(810,24181431311140196295327758),(815,222109201236019),(817,23879015370781403396653070),(824,8634058125577939419334),(830,14497136799),(834,16926990841650492131713038),(839,113259362132049),(842,8486322008206566809616),(857,8486186877128538316823),(894,34155991763778153507848224),(907,824246703410585742),(910,15638143153),(911,96722588789153246367678496),(913,102816485294234),(916,34156139369260888915304480),(917,767592344306962147308412084274),(919,10671571086),(941,15704998003),(1011,101167352111254),(1012,9664077871),(1016,1896081971361808440),(1018,15503917209),(1020,120409073991837),(1021,11142342353119804121105),(1022,3383655),(1024,3383583),(1025,279794096099992167325771186190),(1026,19647258430245742634549270),(1027,15705260218),(1029,2398346975798534291481),(1030,126451421356128),(1031,126454038577241),(1032,69518842983037269615321177),(1034,10201464921),(1035,279803768576604364068803043350),(1036,1058459725644046478),(1038,1950094376537817120),(1039,19647110820264355939172366),(1041,3449209),(1044,279803768724178316658479456278),(1046,1697919188905623600),(1048,837722313356206107),(1050,119311240405144),(1054,1769615),(1056,10604380193),(1057,3383599),(1058,14631256184),(1060,1697910392007360544),(1063,119859250970654),(1065,32947139713123221101887532),(1066,13872496542763753201752),(1070,14631256176),(1071,126458468450406),(1073,33853022344527157685223464),(1075,14497210518),(1076,1020099166546597742856454406176),(1080,1058448728514674830),(1081,11142297321521979711530),(1082,119859251167286),(1083,23878056036510077672480790),(1086,11806425149669892284448),(1087,981870488190722141),(1092,11437526296992653131814),(1094,14027399318),(1097,14508844018487257410519054),(1098,10551974489564368805902),(1099,1589895470011703334),(1102,14508844000472858901004302),(1103,12987485162342346924063),(1104,19647258394216945615552526),(1111,127007553347786),(1113,3383607),(1114,36574286084320138514333728),(1116,19647073926779507122053142),(1117,195611453197918226425913270294),(1118,2547999),(1119,10738720913),(1123,14315123807345938333762),(1126,986391133402873998),(1129,1062978718233223343),(1131,19647258394225192422604814),(1132,3383631),(1133,29319698112943136232964110),(1134,114363102470286),(1141,13208413754460270542886),(1142,19647110820264355939139598),(1143,116560246309013),(1144,3481969),(1150,113256207884352),(1152,8486484158686758821927),(1156,13893189774),(1157,65289669010057027776749704),(1160,2398328957001978265617),(1163,102816619552880),(1164,13872496542212319518776),(1165,13872496542762679066649),(1167,19647258394225192691040270),(1168,83567246254135),(1169,127558852665510),(1173,13208332681418425950255),(1176,101716705263788),(1177,1058466322848465038),(1179,111225640025575111036100625),(1180,13872496541113814548536),(1182,1058448728581857422),(1186,279794095952431733781381193750),(1187,19647258430258388293386262),(1192,95667175825457),(1194,10201014327),(1195,118761148981398),(1197,3449191),(1199,115461070446742),(1200,1720487),(1202,936862535503962271),(1205,14496882838),(1206,14094508182),(1210,747680009636225049),(1211,14094557334),(1212,12416557208),(1214,932356186829086879),(1223,129207314784410),(1226,1058466322915647686),(1227,19647110851799450076315670),(1228,6715263390866586460175),(1229,7600878300365559554063),(1231,14160887867),(1235,16926990841650492131688462),(1236,1035927977369919527),(1238,71032767710572707816292511),(1239,29319698112917294823981070),(1240,15503868054),(1242,127007687565462),(1244,114363102445735),(1245,129207784661197),(1246,129207784562893),(1251,29319698112943136233275424),(1253,29319698112917294823981078),(1254,13577312604388730871887),(1256,12987052816778052313120),(1260,1053962173465280654),(1262,13356171447),(1263,8670987648019868377263),(1265,1769682),(1266,127008761389254),(1270,111225344855148633803726895),(1279,7969930276536218427532),(1280,1058466873409683661),(1281,3579082724901046706193),(1285,36573843362462369485094944),(1287,819754099772031030),(1289,100065759207481),(1291,15503917239),(1294,1040428282691272873),(1297,34155991687204313848217632),(1299,14094090383),(1301,11806735945873540644896),(1302,7748465777505060724878),(1307,10551947455322220896270),(1308,100957333674368742474727496),(1310,15200626076826045120544),(1311,127008090169494),(1315,118760544854169),(1318,130305953980587),(1322,7564079388915934544008),(1323,15503868087),(1324,13960339601),(1332,10551785325185745502233),(1334,15503917206),(1337,14093443095),(1338,1058448728111824942),(1352,1062970472500002995),(1356,129207314809039),(1358,121510666248348),(1359,123616834470152191827386402),(1363,2373324208112046637570627813646370),(1366,71946493676246668789299004826024402958),(1369,977382834770772112),(1371,11806208973588706598929),(1372,14295883926),(1373,52780920610863),(1377,1058470171944542378),(1379,129206173147179),(1380,995409330659524750),(1384,19647258394225192691089440),(1388,15638249622),(1389,13288783961),(1390,120410080534685),(1393,1035927976296177703),(1398,10671562897),(1402,12322934001327489499150),(1404,927828388952268815),(1406,837768498281513018),(1407,986391134678106271),(1408,96218006151321),(1409,11812593834),(1415,36574286124867380446691360),(1422,12282380463),(1425,127008761307311),(1426,129207784300717),(1427,842269349196808334),(1431,981868288160776281),(1433,116562326651030),(1434,981886983817895994),(1439,11745353882),(1446,102816485359786),(1454,96768768680081),(1457,1720463),(1458,13577348635934797389872),(1461,990912328639144093),(1470,12349530255),(1477,711654513232969761),(1483,13872496542763753201720),(1484,129205167063215),(1487,14508844018487257410486286),(1488,113811198918822),(1489,12349530278),(1494,15571148966),(1499,8375664084311025746090),(1500,19647258430254539801411598),(1503,8486430115490425069607),(1508,69518842685763405895426071),(1513,1035927977906790439),(1517,14094295210),(1518,129206509478058),(1519,10588940058399664103456),(1520,15237276345301798739990),(1526,819740898450939932),(1528,113811266068646),(1529,3288653839),(1531,127558851551271),(1532,10551893420373096783894),(1538,23878683284360327426474001),(1540,96720780832567248749453344),(1542,91281500151093737711550502),(1543,981870488190181403),(1544,279803768724178326555694850080),(1547,15938405764483546472462),(1548,123314123386407213708361757),(1549,8377647825138995449960361045000223),(1554,8117346603139205382289),(1556,8117382631936224346265),(1561,128658095661223),(1562,15705260144),(1563,927841584031473721),(1566,86871888822305),(1568,10604478497),(1569,981870487184056384),(1570,12483190848),(1574,128656686399566),(1576,511822898926746058105587992600947309428764),(1577,3579078221848289452046),(1578,15704998008),(1579,128655343992862),(1580,7600896314764337471503),(1587,83570400698401),(1592,119859250921496),(1595,98967590600816),(1598,837753100084912186),(1600,1035894442332856384),(1601,12987435652984156684320),(1604,91281943089141334170525734),(1605,15704998000),(1609,981886985429156008),(1614,127007486197841),(1615,279803768576604378913216659487),(1618,13577312604388730609711),(1620,119860593377358),(1621,14161494128),(1623,8670987648569691291822),(1625,1040455771018895529),(1629,100616052662417),(1631,85769423691809),(1635,990912328102273183),(1637,102264246001680),(1639,102264782872600),(1642,119859250855952),(1643,1058466322848464911),(1644,1040455771018879144),(1645,12483190896),(1646,12483231859),(1648,15704997984),(1649,1884256),(1650,13208765039629923311714),(1656,788217356233130129),(1659,1950076232918056974),(1662,57128054056024804384047118),(1665,833266547921461360),(1666,14631256128),(1672,113262180851790),(1674,120410617389210),(1675,1035914782559707169),(1678,851282596235411485),(1688,65289853522512868277403784),(1689,34154552733070276633559054),(1694,96217938993297),(1695,684626315714240545),(1701,6862837375893064073265),(1702,113810125045910),(1703,13892837530),(1705,65289816399338940839149704),(1706,12215058489),(1708,5313130711024602046502),(1714,837756952133451792),(1717,981897974974726225),(1720,16926990787607296603275286),(1725,927828391167139870),(1727,102815008792729),(1728,15571148975),(1729,299615645461932318730632953888),(1730,102815008792718),(1732,2398324453952576544793),(1733,1058467422225785007),(1736,34155991687204313848209440),(1742,113261912113209),(1743,102816283967645),(1744,96722736381093845670412320),(1746,12148154542),(1747,279798327561762288056119066655),(1749,12987016787981905428497),(1750,12987016787981637378080),(1755,1012721392766666868564733173774),(1760,113647513365766309310562358),(1764,981886980864598043),(1766,11142342363015744405542),(1769,1072087206259336866963938205728),(1773,120410080764061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xca43a282c10441 0x28dc40085ef03b6 0x6c437b841b1882 0x4d636b877303f6) (w 0x55c02d8c050d31 0x4d4066814f02aa 0x7c4184831d05fa 0x1dcc3cb81fb0362)) (q (w 0x2b6408b862a82f7 0x19240c28025002e 0x2c3c22088150cfa 0x1ed40fd887f0166) (w 0xad40d383d10a5a 0xb41a881f90ad2 0x1e9c3ef817b019a 0x34005815900e2))) (q (q (w 0x36140cc883c804b 0x32fc012402d9afe 0xf4418a8773005a 0x1e9c3ef817b0ad2) (w 0x34005815900e2 0xc942218b0e804b 0xc4c44983df10c6 0x4d46078c530622)) (q (w 0x1e5c0f886d710fe 0xf4418a839f0a5a 0x15a415a81a7039a 0x7ec0d8841b03f2) (w 0x1ed401286f702d6 0x1dcc3d387df02f6 0x34005815900e2 0x10f40088086805b)))) (q (q (q (w 0x20540638029030e 0x33dc33740298882 0xa4587854508b6 0x13c12187e9008a) (w 0x1ed40b587df03e2 0x14941a840298ee6 0x106c01680290582 0xc540d380250dee)) (q (w 0x15a429683d1056a 0x7e403887df02f6 0x5643d381fb0362 0x15a2012c00d0016) (w 0xc74218802987ee 0x20540638866805b 0x26c2f6404f8882 0x1cac15781d9048a))) (q (q (w 0x17e42f385bf065a 0x2c3c248862d0c4a 0x11b43da8cbf009e 0xba43ef83510052) (w 0x4b44d487d10e8a 0x1dcc10081fb0362 0xa62748159005a 0x32fc56881ff0fd1)) (q (w 0xa418482f90af6 0x4b44d48773005a 0x340ac80250402 0x6c40f8800b09d2) (w 0xf3c6d5400d83f6 0x5e4172402582fe 0x177c30c824c8053 0x99c0d480930632))))) (q (q (q (q (w 0x15fc41182ad055e 0x27c13289b0805b 0xc540df8a3e809f 0xce41b084208167) (w 0x13c18c84a30166 0x27941ba843e809f 0x140a059ca6d06c2 0xd1c4754117893e)) (q (w 0xc120acc43d026b 0x22f40a141798636 0x12cc5a6417b855a 0x13d4104417f834e) (w 0x29b415d84c8830b 0x70602783610392 0x6c04982791915 0x342cc817e83a3))) (q (q (w 0x12740de896104ca 0x11e20ecc1d101a2 0x37c30e89791a3a 0xf6c18485ff057a) (w 0x9d44e3856907be 0x15ec35b8c6709e2 0xd1420484d90846 0x1ed41c38395062a)) (q (w 0xde42568347002e 0x14dc4b6843f0882 0x217465587df0aaa 0x1dcc3e181d90eba) (w 0x74406882010f2e 0x310433141d98002 0x1bdc5b580ed070e 0xde425784ad068e)))) (q (q (q (w 0x289c4b6843f119a 0xccc2c041df8f2e 0x1fe4347804903db 0x614498817d11b6) (w 0x11041c086b70f6a 0x44413f854912f2 0xe1c1ca8315111a 0x34410087970ee6)) (q (w 0x74448b80070016 0x5f60ec8cdb04e6 0x5f423482ff09fd 0x1c0ef83ff083a) (w 0x8040e880d119b6 0x25420bec1d90016 0x24c402480b703da 0x320c1c089790c5a))) (q (q (w 0x32fc446811104fe 0x120c1bc847f0f6a 0x245c0d8877308da 0x4440e0817c8223) (w 0x2c0688201057a 0x4460ec8cdb000e 0x69c0e7802302f1 0x9cc08881bd0566)) (q (w 0x8e0ec8cdb03a2 0x1a640f882a30745 0x159c2e681d30462 0xffc21e88cd0dee) (w 0x244b08017001e 0x245c0d880070ee6 0xafc0d4800b0316 0x336c01182b90582)))))) (q (q (q (q (q (w 0xa004c0d103b2 0x9c45dc85d900ae 0x111404d8287048a 0x17bc4598889055e) (w 0x1f7c1a881db116a 0x7340d881570f2e 0x69c04681530456 0xc7418b831b021e)) (q (w 0xc1c18087730612 0x1f0c3878265001a 0x6a417480090e8a 0x10f4220800f12c2) (w 0xe0008013002e 0x8c41be81f10545 0x16bc1df85d10d6e 0x6c40af8145003a))) (q (q (w 0x3b423183590f6a 0x1e5c00380090e8a 0x7637b800b1266 0x6c40f882b70fbd) (w 0x7406b85e90ee6 0x1c466818b0dae 0x10f422080030016 0x4c4b08017001e)) (q (w 0xe0d480090e8a 0x3409984f7080d 0xd8407b401d860e 0x15e05c81628047) (w 0x37a04dcd9f021d 0x1adc3ef87b510fe 0x25440b08c0881bf 0x2bb43da8cbf0d32)))) (q (q (q (w 0x1b5c18480df01a6 0x23408283010362 0x1e5c00487c30136 0x26e0008773003a) (w 0x1ed42d9815f0289 0x1f441a384bd0c7e 0x137c102864281bf 0x16944ad82c5059e)) (q (w 0x16b41df828510ee 0x31c0a486b71716 0x106c06f843f016a 0x21c436b81b11352) (w 0x13408484970dee 0x1c3c1328133135a 0x1f4400487450f86 0x3b43cb80030046))) (q (q (w 0x3404d401d803a 0x2d4115401d803a 0x34fc6c488b90dee 0x25441be89a90d6e) (w 0xd740ff8bdd0362 0xc2bd80230326 0xe3b980090e8a 0x278c3da889f0ded)) (q (w 0x2ae420083d9019a 0xa434c81ff14b2 0x1794459861b0bde 0xdf435b82cb0556) (w 0x6c409689a917ba 0x1dcc3a2819306ba 0xd44155402984ce 0x2c01480028137))))) (q (q (q (q (w 0xe61a800d0012 0x20543da887f0921 0x1d1420f895115da 0x186c65f87df0012) (w 0x341e0872b0bca 0x2340d889a9186a 0x99c3b987df0012 0x2c61a8003003a)) (q (w 0x1ed40b5821c8053 0x1cac20d85e50b06 0x7413380090362 0x2f6a046c7df0dee) (w 0x1dca06fc9df06ea 0xc00e80df011a 0xa461a800b001a 0x16b42bf809a811b))) (q (q (w 0xc7436b8c41146e 0x1bdc4d4841b011a 0x243a287a70052 0x7406f81b104ce) (w 0x30d4005800d0006 0x13c00980228007 0x30d40058003001b 0x21fc0b884908007)) (q (w 0x7629582e68027 0x15ca001c00310b9 0x431b40238002 0x23600088c68053) (w 0xcda04dc0010c09 0x42b540df8002 0x416000856e81ef 0x6b2088c001082d)))) (q (q (q (w 0x42bc41498002 0x3f600080fc82bf 0x30620b0c00110a5 0x408141638002) (w 0x276000809c8207 0x104a0b8c0011559 0x460d41798002 0x6160008db682fb)) (q (w 0x4c20c9c00103ad 0x422641318002 0x70600083e0835b 0xbea0e7c00104c5) (w 0x401941d38002 0x48600081208067 0x50a000c001074d 0x168c0c988950062))) (q (q (w 0x248431685f90b66 0x11b43a286b70922 0x119c05a80d1018e 0x99438787c309a6) (w 0x64e0b585210882 0x188406c811f0921 0x29a42d688010b3e 0x5ac16580b91016)) (q (w 0x39e13c80e6823f 0x96c12e829d18ed 0x106c01c849f0362 0x1a642c583b5072a) (w 0x180c23f8225095a 0x10fc3cb834706c2 0x9fc063834512ee 0x42436b811f0d6e))))))) (q (q (q (q (q (q (w 0x5040b5819301da 0x110402687b50ee6 0x258407387450a42 0xc9c37b403984ca) (w 0x1bda01cc04d0072 0x32fc633816b1afe 0xa073c7b50ee6 0x45406440398072)) (q (w 0x4560a0850a8193 0x2320b5c26508cd 0xab448c826f01ee 0x64e00f8a54811b) (w 0x5e20ebc0d10749 0x124424a836f08e2 0x168430d80db01b2 0xab40bd80310bca))) (q (q (w 0x36e05c81650d0a 0x124424a80ff0001 0x16842c1861b0286 0x197a000c0b902ca) (w 0x25c20a80a90b2e 0x25e143816501b2 0x11c41b6808d0139 0x50c248849501fe)) (q (w 0x16742d188010c5a 0x246c2a38287012e 0x36c000866d0bca 0x622581650172) (w 0x11aa046cd3d0361 0x2a602c809787c6 0x4a206cc0b50561 0x48206dc5bd0332)))) (q (q (q (w 0x11641e2836501ee 0x2f2090c20701f6 0x7c15040bd820a 0x4143044129818e) (w 0x354c6988438820b 0x11f40d285bc82cb 0x6964808c8882f3 0x5cc1cd8d7f07d9)) (q (w 0x21a0b9c05b019a 0x54a043c08f0776 0x23e066815702e6 0x33407c805b0041) (w 0x64c1a24021811e 0x55c2c782d51082 0x16e02685210042 0x148402d8477081d))) (q (q (w 0x103a02dc0211882 0x8416a8c4104fe 0x424023805a811f 0x31020b9c0211882) (w 0x4ec0238021063a 0x55c1a2804502e6 0x2104620808f00b6 0x69a02dc02105aa)) (q (w 0x24409d81e3043e 0x69c1ab890a811f 0x10e0228043062a 0x2b4021883d0111) (w 0x16c09480e501d6 0x310442080c7003e 0x16e010815705aa 0x84420815713fd))))) (q (q (q (q (w 0xb5209dc02105aa 0x2b402141738042 0x7c09480eb01ca 0x4ec0b980c71082) (w 0x592021c02102ae 0x30f40ad80c7003e 0x10e01081570086 0xa09dcd170f61)) (q (w 0x8bc2e785bf099e 0x12c09d81af01ea 0x210402e81b10486 0x23a001c3410042) (w 0xebc26e82bd0226 0x31c38e84c90006 0xd04008800f0526 0x2d8c1528da500b6))) (q (q (w 0x22402e809100be 0xd140228157003e 0x8402188411882 0x2102001c02105aa) (w 0x7c16a40438042 0x165200fc0210086 0x10e11f824103c6 0xc8c20282bf05c1)) (q (w 0x24c410f80458ad2 0xee4043804303c6 0x10f418a82a5002e 0x16ac13f89e3107a) (w 0x4a407580e5015a 0x310400f800302ae 0x8416a80c71082 0x44c023822480b7)))) (q (q (q (w 0x37409b813f063a 0x16ac1eb8c4102ae 0x210422783450776 0x8416a805b0006) (w 0x7f427e88068113 0x62047c84116ba 0x69c047807f03ba 0x4bc18e83210902)) (q (w 0x38c05588410772 0x1fe16a8c4102ae 0xe0c13284f9013d 0x2ac03f85690646) (w 0x55c216808901c6 0xf5c0638c41003e 0xd141dc833f06f6 0xb5402d8003089e))) (q (q (w 0x133c416407f8042 0x8cc29680e710aa 0x110462083d90ad2 0x11941dc83bb0526) (w 0x21c121833f07ae 0x55c1a2801f16c6 0x1fc21f83610276 0xb5402d844f018e)) (q (w 0x22600180211082 0x4bc12a804705ed 0xb540ab89dd01c6 0x78c0d3408f9882) (w 0xc74190808f053e 0x10fc04380890aba 0x7c0ab807f16c6 0x21041eb80c71882)))))) (q (q (q (q (q (w 0xb5402d83450776 0xf4a001c0030042 0x25b418a401f8b56 0x16e20084348043) (w 0x5aa03fc0650361 0x60c45f40878906 0x16ac19a83148113 0x12c421f408f876e)) (q (w 0x5a40a940ab887a 0x31c4bb40ad80da 0xa601483f881bb 0x13a071c503013d) (w 0x2c9c0d840e5816a 0x1da404a86e481cf 0x179c5f082ac812b 0x6c2075c66f0cca))) (q (q (w 0x20c43ce4015802a 0x6440c7823081eb 0x4a612d81f68227 0xcac19482590a2d) (w 0x4de221809a825f 0x4ee0e280d10a39 0x26ba09fc0fd0ae9 0x16f40bc84410096)) (q (w 0x56e18c82d082a7 0x116c0b2c4570ca9 0x56c0d88c590262 0x1c043a983e3100e) (w 0x5ce2aa81410eaa 0x32a20adc15b0361 0xbd40ad417382e6 0x5cc3c58751100e)))) (q (q (q (w 0xfe40908dac82b7 0x16b431286110286 0x1d4c1f180e5005a 0x1c043b08731067a) (w 0x56c2aa800b0eaa 0x486654800b10ba 0x16b40ed82ef0285 0xb34072802d0be6)) (q (w 0x4843a887ab0e72 0x48642e800b02b6 0x201c090800b0259 0x6c2090c0031a0a) (w 0x1b0c08d81310276 0x1c043ae803d008e 0xcc38f403d8eaa 0x115402386c3007a))) (q (q (w 0x1d4c3b0875509d2 0x3da01ec75d0e9e 0x58a07bc0f101de 0x46e14689cb088e) (w 0x26bc1c68447026d 0x46c07e80550caa 0x95c54f857501ee 0x76c19683130622)) (q (w 0x11c361803301ef 0x115401e8731067a 0x1c043aa84e90242 0x1d3c3a983e30ec2) (w 0x15da01ec54f0eba 0xc644dd81bf0946 0x79a01ec03d0242 0x11c08640fd872e))))) (q (q (q (q (w 0xf41cb814101fa 0x2c8c65740fd8242 0x48401e80fd0632 0x54a01ec00d188a) (w 0x114428983d901da 0xe5c2de835b115e 0x76c01685f281fb 0xf6001803c8237)) (q (w 0x4de25384a91399 0x315209dc03d0035 0x99452b4153807a 0xb20adc13b0242) (w 0x36b40278625016a 0xcf4398861f02e7 0x4ec090874f0eba 0x46a0c1c15b02a6))) (q (q (w 0x99c05a817b05de 0x2841668093009e 0x54c09d81210306 0xf4670803d02b6) (w 0x3734387411b8006 0xa6c13d4153831e 0xf642c3415b8856 0x16f422080ed1396)) (q (w 0x25844914183816a 0x9944da81830a72 0x48409d811b0307 0x46e001803d19c2) (w 0x46e08d803d0115 0x93c2ea81a90a39 0x67c0d880c518b2 0xe2c35384cf0282)))) (q (q (q (w 0x1d743ac874f07c6 0x1cc419e80f68243 0x11c36180330242 0x1154274874f07c6) (w 0x1c043aa800b19ba 0x9207bc11b0eba 0x194344802584b2 0xcf4236847b02ea)) (q (w 0x13e40238201021a 0x1d7407b8caf072e 0x46c0058141083a 0x6c207bc5710a9e) (w 0x3dc00d410d833e 0x145410982c881ef 0xb5c16c832516ca 0x3dc6224121899e))) (q (q (w 0x1f9c614804281ef 0x1a9c0c3805d0386 0x4c41c58cd50362 0x1c406883e31406) (w 0x217c42282010e9e 0x296209dc7010eaa 0x23e2558071011e 0x17e44118c5103b5)) (q (w 0x844316862504a6 0x5d6380875507f2 0x7340ba81ff0e9d 0x23c6148c251926) (w 0x1a9c66a84ab030e 0x1cc419e8001004a 0x32407680f70276 0x372426787010eaa)))))))) (q (q (q (q (q (q (q (w 0x4543a8845b08ba 0x1d4c08d885f108a 0x141c1908044804b 0xfc25582df16c6) (w 0xaf413a8c710086 0x70c0688b1d0716 0xbd40d880f51ad6 0x504100822900e2)) (q (w 0x217c4228115100e 0x155407b87a70236 0x654672843c807f 0x4442a386350882) (w 0x17cc05a87fd1046 0x18c40ed89470bde 0x1e9c267803f0a82 0x217c42285a901ee))) (q (q (w 0x1c2417782f30236 0x16e2012c0250aaa 0x140c24f84e90046 0x1b0c07880ef01a2) (w 0x115413284d31a2a 0x3dc08d870101da 0x3442694023804a 0xfe01280f701da)) (q (w 0x2fb436083cb128d 0xbcc177803f010e 0x3b4012802301e6 0x594098402381ee) (w 0x1c043aa814118b2 0x352a012c74f07c6 0xb740218a2300ba 0x6c43f381c30582)))) (q (q (q (w 0xe2c35380c5004a 0x133c100874f07c6 0x1d843ae8ce30eb2 0xad42b4403f8ea2) (w 0x9b45ae850515fa 0x186c01440458252 0x17dc221844711e2 0x133c0ed8a0b0bea)) (q (w 0x1c4022402987c6 0x96466a80290612 0x1a9c51181b10486 0x1d5422483e3004a) (w 0x1cc42d488070ea2 0x1d843ae84cf007e 0x96671874f0eb2 0x1a9c63e811f0001))) (q (q (w 0x63b087010eaa 0x13b2022c3ef0bad 0x1c61a2808f153a 0x23e2d588dd0629) (w 0x10041e8815b0af5 0x1941a28071011e 0x17ca032c8070c46 0x23e43e80718b7e)) (q (w 0x335403281b1035e 0x4032c4cf008a 0x338c39887510ec2 0xfc19e875d004a) (w 0x46c07b80230eb2 0x20f422089ae8003 0x9d402140258096 0x3440e18b1d057a))))) (q (q (q (q (w 0xfa021c1b1007f 0x6c467183e3004a 0x804654800905ea 0xc2c553885c804b) (w 0x151c0ed8543081a 0x200441185ef03ca 0x21140a2881f0b5a 0x3162aa879f0e12)) (q (w 0xc3412b813f02f5 0xa451182eb0616 0x15543cf87091ad6 0x15442e8ce3099e) (w 0x31442285a91952 0x217c01288750c62 0x3dc01180010236 0x2cbc07585468053))) (q (q (w 0x21d42aa806502de 0x15642284cf0c62 0x19640282eb02f5 0x9442f805519c5) (w 0x46c000802910ba 0x82000c02301ee 0xa3c1ca84f1041a 0x127c1bc84ad0612)) (q (w 0x140c29b896d03b6 0x1d4a012c2650142 0x12b41a383870852 0x14dc4b6843f0882) (w 0x1d3c132875d01a2 0x13401f40298402 0x1561ca84ac807f 0x3442c8827f0042)))) (q (q (q (w 0xbd440183eb0822 0x994004803f0362 0x8601482010282 0x338c30f83e30c89) (w 0x315424f85230a5a 0x59c1008c4d03a2 0x46c01485530042 0x8600080f70046)) (q (w 0xa63ef80970f71 0x1943a980970eb9 0xa41668025016a 0x5040a288010bde) (w 0x36b2014c0a104ca 0x1541a240c58c3e 0x14dc4b686bb00ab 0x16cc0a180b50172))) (q (q (w 0x1f7c3dc80c50c5a 0x3143ae40c984ca 0x9405a80650ea6 0xb340a085ef0c42) (w 0x5c29940258142 0x2d44b6843f095a 0x32401288010286 0xa402580590362)) (q (w 0x46c13280a10a06 0x3dc00080210046 0xa60d5879a804b 0x14dc4b680550d59) (w 0x1d3c03280b50172 0x99405081ab059a 0x8401180250052 0x8408b80f70002)))))) (q (q (q (q (q (w 0x607b811b0002 0x352010c05d0361 0x255c18a4023869e 0x46824025868a) (w 0x3cc04386c48053 0x60202ac74b01da 0x140c21f8497068e 0x6c40a1803f016a)) (q (w 0x188457c85b30ffa 0x99406280970c5a 0x3dc01480550282 0x1ddc08d87650ee6) (w 0x15600087690002 0x163a02ec1010805 0xa5c02e85ab1592 0x1540808141072e))) (q (q (w 0x22c014800101ee 0x5c2000c0030002 0x1d3a014c5850226 0x7245d6405589aa) (w 0x10f41ff807280bb 0x1ce1a280658872 0xd2a043c0a110e9 0x272045c0bb020a)) (q (w 0x6bc15882af0506 0x8d401240318062 0x9618a834f068a 0x51a04ec9bd0946) (w 0x16cc2f381430062 0x32616985468063 0xe5c056806d0341 0x31444b8502815b)))) (q (q (q (w 0x3ae30d80c481ab 0x1b44b280af07f5 0x754009406d872e 0x11042de880e8027) (w 0x3be4b281b0815f 0x14412881af045d 0x1b2436b86810da6 0x1a9c064876081e7)) (q (w 0x3d611381ca8193 0x6c2035c06b0361 0x6e40d840f7838e 0x19e03381b0820b) (w 0x6c2088c23b0361 0x7140d841158482 0x46e12e81b0822f 0x98208fc25b0361))) (q (q (w 0x25f40d8413b844e 0x56e46981b0827f 0x6c20b2c42f0361 0x2c040d84167943a) (w 0x5d611c81b082df 0x6c20bdcb030361 0x21c40d8418193be 0x1be113806e830f)) (q (w 0x6c20c9c22707e1 0x2edc0d8419f8976 0x6e65d081b08343 0x32ba0dfccd90361) (w 0x14f40d841c5844e 0x72e6c581b0838f 0x6c20e6cd810361 0x35c0d841d1963a))))) (q (q (q (q (w 0x75648b81b081af 0x6c20ecc3f30361 0x2e640d841dd964a 0x4ae09581b083bf) (w 0x6c20f1c93d0361 0x6dc0d841e599e2 0x79e5f881b0836f 0x6c20f6c2db0361)) (q (w 0x29c0d841f7967e 0x20604081b0814f 0x6c201dc03b0361 0x70c0d84125824a) (w 0xfe01f81b08387 0x6c2056c0ad0361 0x1b40d841298252 0x15f40d5884e80db))) (q (q (w 0xc6d641b18002 0x133c2a3866d0c36 0x1ba4427861f03f3 0x1bb437b857d0362) (w 0x415386f30df6 0x5c0f341b18552 0x3bc09f80ad010a 0x26f41cb81c500da)) (q (w 0x1b60d8800b083a 0x1146678aed1995 0x133c02381770892 0x1d4c3ac875d0e9e) (w 0x6c42a78c45059a 0x322036ccdd00da 0x23459a8c7d1092 0x1a240d587530112)))) (q (q (q (w 0x1d2c3a9806d008a 0x1d8426782a9067a 0x49a042c1b10eb2 0x6c4042815702de) (w 0xcf4047874a810b 0x6bc3b084cf0552 0x1d7404280030113 0x3412042c06d0eb2)) (q (w 0x6c2046c06d0356 0x133c2df408f82ca 0xaa40d5890110be 0x2b6166887d0be6) (w 0x155405681ab10b9 0x23c046808500da 0x335c46b40ad8006 0x1b6c25e830f068e))) (q (q (w 0x71431f8add092e 0x93c4228dd3072e 0x23c5e980030fbe 0x21404680ad0faa) (w 0x292042c1b10552 0x122c13280d517e6 0x187c05f8aed0d16 0x133c22486a91a0a)) (q (w 0x1da43b988fd0eca 0x1a9a046c2a90ede 0x133c1c580451aca 0x182047c75900aa) (w 0x7dc5058107061e 0x133c16682650bfa 0x18b414a881c80c3 0x29613280c512c2))))))) (q (q (q (q (q (q (w 0x19c042879300da 0x234166808f00c2 0x1860d8808500da 0x11405f81e519a9) (w 0x217c04184cf18e2 0x23416680611952 0x1860d8806d010a 0x20e1e685d70d25)) (q (w 0x12b2030c06119c5 0x25844b6811509ee 0x1d744cf8503019a 0x1b4030885d00ce) (w 0x18600181b10552 0x1e6c3bb80670149 0x21442287df0f72 0x23603081b100da))) (q (q (w 0x96455b80eb0bed 0x2bb4277869d0db6 0x2114046892100ce 0x1ddc3b081b100da) (w 0x1f7c3dc80850f36 0x3412030c00300c2 0x1d9426781af01aa 0xaa43b787690ee6)) (q (w 0x21cc1788062811b 0x210c12781af0112 0x217a044c87d0bde 0x186c0448793018a) (w 0x214036887d0bee 0xc7c31f408f80c2 0xd1c083892b0dae 0x10fc4b68497091e)))) (q (q (q (w 0x267c2818521019a 0xb3442e875d0552 0xb340d8808f0fa2 0x184042806d011a) (w 0x1ec404487b4811f 0x1b404682cd011e 0x2260018061010a 0x21146e9862d0189)) (q (w 0x93c3ea879b0ec2 0x1ee400187770fbe 0x1b404280610112 0x1b62c8802480c3) (w 0x1ff41578a731255 0xdf2042c1af1166 0x1c7403c408986ba 0x192407b8067039a))) (q (q (w 0x18401e857c80f3 0x125201ec06100f2 0x1d3c2e08397193a 0x1d5427487530066) (w 0x1b0c2fb861b0ec2 0x21f400580470a9a 0xaa43a5833d0eba 0xc2a78061007a)) (q (w 0xf40068060807b 0x186280826a807b 0x13a03cc03d0eb5 0x38a046c079019a) (w 0x1e401e82a9093e 0x1e40468c5680f3 0x15f201ec03d0002 0xf40f040798002))))) (q (q (q (q (w 0x80401e8087011b 0x1a406683a4811f 0x1b8401f884e80d3 0xfe03c803d0002) (w 0x2961178bf70791 0x1bf2056c0010dc9 0x1bec267884f0c3e 0x1bdc04786e907c6)) (q (w 0x1bb410d824f0de6 0x1e405680010dee 0x462b403f807e 0x4340464001807e) (w 0xf40208000807f 0x21f429f8dac80f3 0x2dc019862d0cb2 0x1c3aa80550d86))) (q (q (w 0x11c2a6854b1a22 0x31141278cdd0a9e 0x4067808f007e 0x2dc0cd403f80f2) (w 0x15c401f8cda808f 0x1e40338042807f 0x21a021c001007e 0xb044af4055807a)) (q (w 0x341430f826503f2 0x1ddc3b7808f0eca 0x172c2084067819e 0x257c51684410582) (w 0x33c1328537009a 0xb044b582bc80f3 0x133c1b38d910882 0x32a442f884507c6)))) (q (q (q (w 0x33c0338079011e 0x10c000803f00aa 0x33c0274043811e 0xfc000805500cf) (w 0x243a240438086 0x338c021c043007a 0xfc021873b00ce 0x6001803d0002)) (q (w 0xf60ab8cbb01f1 0x61201fc2e90001 0x19640b185b3000e 0x1ca44e68629088e) (w 0x32043b2876b0e06 0x1ddc3b48c410d8a 0x1fe41cb87730dca 0x10740ec84ff0a02))) (q (q (w 0x68a021c001032e 0x12e449987fd11fa 0x6540d480170486 0x17ec2678115029a) (w 0x1ddc3b4876f0202 0x13a422a85b90ee6 0x10c01f8001032e 0x14c429781d28087)) (q (w 0x23c45cb84eb0a1e 0x133c2f985f51046 0x1c1c3c7878d1b42 0x140461b87970f36) (w 0x156000841d03b2 0x193c46c800715e9 0x207a033c4cf139a 0x3b40bd8243000e)))))) (q (q (q (q (q (w 0x65c37b83510bd2 0x14bc0e040798002 0x208c0c283c7172e 0x17cc003880111b2) (w 0x1b342d88da10bde 0x19c37687ad0e16 0x25a033c0011882 0x1bec3dc8463000e)) (q (w 0x1e402a80670102 0x140427f8387072e 0x10743fc8c4103b2 0x1560008043032e) (w 0x1b4c16680331b41 0x1f543dd87930f62 0x310403c80550e82 0x107427f87f9072e))) (q (q (w 0x10c0cb84e908aa 0x67c00040558002 0xe601c800080cf 0x131a02ac05500cd) (w 0x17e46d081ed0582 0x7740ea8b650cb2 0x420e81d90a02 0x1e4c1f1860e80cf)) (q (w 0x90c62080670f62 0xe1c1cb804b0076 0x14040c381110ff2 0x10740ec81c309fe) (w 0x1540ea8043032e 0x9e40fa40438002 0x1540218529036e 0x2a42021c001032e)))) (q (q (q (w 0x62c2418d15149a 0x4084831d1bb6 0x19e021801a80ab 0x203cc2770001) (w 0x4240004081832e 0x2360858000810f 0x2047c2ff0001 0xc1400040ad8602)) (q (w 0x3161818000817f 0x2064c31d0001 0xfc0f940d5860e 0x3ae13c800081c7) (w 0x2077c2f90001 0xbf400040f98636 0x42624e8000820f 0x2085c03f0b75))) (q (q (w 0x147c000410d82b6 0x4fe0c08000824f 0x20a6c1870001 0x1fe400040e781ce) (w 0x56e259800082af 0x20b1c4bf0001 0xd2400041658a52 0x5de0d0800082df)) (q (w 0x2081c03f0205 0x72c0004181838e 0x61e6bf8000830b 0x20c5c5db0001) (w 0x331c00040d781ae 0x65e0ea8000832b 0x20cdc1df0001 0x4ac000419f94ea))))) (q (q (q (q (w 0x6861ce80008257 0x20d1c4370001 0x78c00041b18c76 0x70e10c80008383) (w 0x20e2c5e90001 0xa6400041238246 0x72e26e8000838f 0x20e6c4990001)) (q (w 0x6dc00041d38a4a 0x29e0538000836f 0x20eac7230001 0x1664000403b8076) (w 0x496092800083b3 0x20eecaff0001 0x28c00041df8512 0x7866ed80008147))) (q (q (w 0x200ac0150001 0xfc018400182fe 0xfe31981a68063 0x156c0b540e781ce) (w 0x23c099416b8a46 0x10c033849f02d6 0x1344b081148087 0x10e021806704ca)) (q (w 0x24a033c06b03ad 0x6a0b5c01b01d6 0x5c4ec417f8102 0x78e021800a83af) (w 0x7960218081013d 0x6e407c8105034d 0x4160f281d5017e 0x17f41e68489025d)))) (q (q (q (w 0x4fc1ba80210202 0x27c01c8309002a 0x32462080d5020a 0x78c0f280bf0086) (w 0x1da40ba8082802b 0x543da85b1101a 0x32407c8c41034e 0x4140f281d5017e)) (q (w 0x8609b878e802b 0x54082c08f0125 0x2d41d2412f8102 0x4de0a281430096) (w 0x50e0dc806b03ad 0x43a09bc0ed026d 0xdaa087c0ad0192 0x90c1ea83d910d2))) (q (q (w 0x6e40bd806b002e 0x4942d7880111e2 0x43c03c803e802f 0x114341807f0252) (w 0x1bcc15386e5099e 0xe40928017026e 0x10c00a800b025e 0xc09780430286)) (q (w 0x68c1ba80ac802f 0x12c0a6819f12c2 0x1d9201fc081028a 0x3240ed8c4307f2) (w 0x6141cc40458612 0x13ac280810d0ad2 0x66c056824306e6 0x23c42f78621008a))))))))) (q (q (q (q (q (q (q (q (w 0x3b401f85af1002 0x2b2022c13f0102 0x4a40d18a0f00f2 0x204025814b033e) (w 0x51422b8bde80d7 0x1ce439b806b0caa 0x4fc0768045041e 0x288c121819a808b)) (q (w 0x35ec15386e5099e 0x11601c80450de6 0x12541b8846f0359 0x256c31084b90926) (w 0x16b44008d89147a 0xfc1f181a90486 0x1e6c3d5814d0382 0xec3ea87490eee))) (q (q (w 0xe402287cb0df6 0x10c09f849701da 0x27c0f18017002a 0x5667180030086) (w 0x10c20e8067027d 0x68c09f4017802a 0x6840db81650786 0x540218081002e)) (q (w 0x77c00a804300f6 0x5e0ea80e6802b 0xee08d811f02b5 0x1f7a01fc0d70125) (w 0x10e3a2877303b6 0x2cc1b080750831 0x54077817f0302 0x19e0e28045807e)))) (q (q (q (w 0x1ae02280f9017d 0x5c0b3801100e9 0xfc03c806b034e 0x414022801500ce) (w 0x1c7441e40178102 0x5ec08a80110992 0x5e00a801701ee 0x6fc0f58cb30b35)) (q (w 0x5dc5be403f822e 0x20408880bf043e 0x45c01f834d029a 0x288a022c015002e) (w 0x21041e684c9099a 0x4ac15e80110582 0x90c01d81b9008a 0x2040a68111014e))) (q (q (w 0x65c08b80c3069a 0x4600a8017007e 0x5c00880eb03a1 0x93c48f401183be) (w 0xe5c0038291012a 0x15842b184f908ce 0x7c4184898f083a 0x5600880c91882)) (q (w 0x17bc42180070461 0x310400a89a90086 0x7c400883090192 0x5413e80c4802b) (w 0xe2200ac01b0016 0x93c6e6822d10e6 0x256c1a28158802f 0x2d405c85cf0d52))))) (q (q (q (q (w 0x2be40d785a5181a 0x1b943b787770e66 0x1964090403b8022 0xd1c1f181b2807f) (w 0x2d41a2843d0ed2 0x6bc1df88bb0d52 0x1952021c0110e66 0x35201bc037006a)) (q (w 0x1ec200ac01504fa 0xd408187bb0066 0x207c5df81af0176 0xb3443e8d3311da) (w 0xce008824f0322 0xd1c1e48139005d 0xd40be843d0c1a 0x23b440f85ef016a))) (q (q (w 0x1d2201ac24f10fa 0x11639e86ff0242 0x8b40f88ac30065 0xb3443e85ef1086) (w 0x1f4400887d50ede 0x164300879280cf 0x1bcc03380110096 0x1f44127876e80cf)) (q (w 0x1dda033c01100ce 0x1aa41a2843d026a 0x9fc35d406b8ee6 0xc54035832d059a) (w 0x2e44ad85ef0406 0x22742e78843016a 0x440d7898f045e 0x1ae003801b0016)))) (q (q (q (w 0x6bc37282a71a65 0x1d600386f70022 0x6c2a5806700d6 0x1ae20e800b0a9a) (w 0x11ec2d585271329 0x1da203dc39708d2 0xec071803711fa 0x16d42e3807b0eca)) (q (w 0x1c0c3b5824b048e 0x1fa44c782810ee6 0x1f41c240378022 0xac15083570032) (w 0x22ec35b80b508a2 0xc540ff879700ae 0x93c27283510406 0x6bc0ce80f5006e))) (q (q (w 0x443f4898f00ce 0x164300838e8033 0x6c2a580190096 0x107400a800b0a9a) (w 0x1ac1b4806b0022 0xc4c0a440198022 0x2e7c360809901e2 0x7c40f08893123e)) (q (w 0xae39e8ac3072e 0x133c28a820f0e75 0x34ca01bc7450e92 0xdc01588d7008a) (w 0x1cf414080290cb2 0x18044cd40298e8a 0x1cca015c0110096 0x6c00580110052)))))) (q (q (q (q (q (w 0x93c39940378a96 0x1b843a2802b006e 0x2c00d80190e82 0xc0088015083a) (w 0x1fa402f84c4802b 0x2b0c0f880ed1126 0x2c20e80070022 0xc4c03084fa8033)) (q (w 0x93c0f880330586 0x1b4c00b887d0ca6 0x13a400887d10ede 0x17bc2d785d111e2) (w 0xd1421d402b9002 0x15c6b886b7016a 0xde008877306a2 0x1ddc021837d12a9))) (q (q (w 0xbc1a38037049e 0x13fc1c38463071e 0x6bc117823103e2 0x174430981130056) (w 0x26ec00381450b5e 0x21c2a680ed0022 0x107400a800b0032 0x5403a86f2802b)) (q (w 0xa413e8122802b 0x2c3a084e9083a 0x1c0088745049e 0x5600a86e10e66) (w 0x660c881530e05 0x138a00ac0150035 0x10cc4f140298882 0x2d40da84cd0992)))) (q (q (q (w 0x17cc005802900ca 0x1b9443e85f70c36 0x8b40f882a30022 0x34cc2f781a91086) (w 0x93c15386fb10fa 0x4400a86e50dee 0x2364052402b8dd2 0x36442f784cd1086)) (q (w 0x15b2017c24f10fa 0x210c478822d158e 0xde12785ef0bea 0x1a0c01b82a705c9) (w 0x2a6449983d900be 0x2c015839706be 0x5400d86e50022 0x1ca015c0070dee))) (q (q (w 0x14b43f8403b931e 0x5142b484410b5a 0xa8c07681070fea 0x1cc282847f131e) (w 0x1ca021c00b0d6e 0x7c435880458546 0x10c0178da707c6 0x2c00880b50172)) (q (w 0x15141b884da805f 0x146c1348823036a 0x23b44d385ad049e 0x12d4017814702a2) (w 0x2d4022402f8022 0x4f447681f10d76 0xbc3ef824f1b4e 0x71a017c00b0022))))) (q (q (q (q (w 0x2c4c782a3011e 0x10c1a287f48087 0x4401783511242 0x3b405a803a805f) (w 0x4f440f84e10d5a 0x44017838f1b3a 0x5400d802b0016 0x1da43108342805f)) (q (w 0x3b40a288010fea 0x2d405c86a90076 0x143429a403b8ee6 0x22ec0da81a9099a) (w 0x110c1d0809a808b 0x20a440b84b713a2 0x91c02282c70ed2 0x1dcc3b587030022))) (q (q (w 0x16bc30985ad0eee 0x1160a388010c42 0x133405283e30ed1 0x184c2e885ad036a) (w 0xac00881470b5e 0x31c0394057802a 0x7c4151805712aa 0x2c01d8045173e)) (q (w 0x1dcc3b280110056 0x5400d802f0eee 0x3f41a0402f800e 0xac04a876902f2) (w 0xee01780150036 0x16c455d80370659 0x265407e83d90f6a 0x2c1ad839701b6)))) (q (q (q (w 0x6c008803b000e 0xae017802b002a 0x2d447687f51425 0x2c127804300ca) (w 0x1ccc0ae87450022 0x1b84008899b0e6e 0x16f401580150036 0x5600a802b02ba)) (q (w 0x172015c5c901c5 0x7240688a170576 0xde02a8156805f 0x25d2017c02f0029) (w 0xecc35482c102c6 0x25c1ff831504fe 0x1d943bb876901a2 0x114c048806e8077))) (q (q (w 0x63c01a8203106a 0x207c6998da701da 0x62430b82c103d2 0x126c05b82491746) (w 0xdc02480d1037a 0x104201ac011049e 0x48c0ad80350936 0x338c4dd81b10076)) (q (w 0x13a42a6800b000e 0x54008802f083a 0x36b2004c0150012 0x11c316834715b6) (w 0x93c00380d1016e 0x1ba400880150dca 0x1bb40048d7b0dee 0x1f0a004c01b0012))))))) (q (q (q (q (q (q (w 0xbe25384a9194a 0xc00a82010011 0x77467e80c48013 0xd6046800a802b) (w 0xee3b980a30e5d 0x169c477812701d1 0x54002818d068a 0x53c01b898f0406)) (q (w 0x334198800702aa 0x1fa400d80090022 0x2401d80110662 0xd40048d4f0016) (w 0xdc55940058012 0x2c007883d1746 0x554197814f1a9a 0xd400280090196))) (q (q (w 0x1ab2002c0030012 0x2c2003cbbf023a 0x172c0dd8b2f00b2 0x26671841107c6) (w 0x2d4003817d0051 0x134c05085210216 0x44127800508aa 0x186c00c80091166)) (q (w 0x17bc2fb884311b2 0x4400683b310fa 0xe416a8d5509d2 0x16440f4009800a) (w 0x338c20885cb0376 0x3b400683b3049e 0x355400280390012 0x1a004c01105aa)))) (q (q (q (w 0x23b4459899b00b2 0x1e43e824f0bde 0x1418c85c30231 0x3e16081d28017) (w 0x6ec2e540158766 0x3b40c5401b8dda 0x1646d3881f03e2 0x93c00281a10036)) (q (w 0xe4002800f0022 0x3e00282d5002a 0x51405a80ed0385 0x140d0801117f2) (w 0x140d0801100b2 0x24005800e802b 0x1ab416587368013 0x1f7c0168744801f))) (q (q (w 0x2fe447685ad049e 0xa6002801100b2 0x24c1338d550559 0x16b42bf80b90012) (w 0x1d9439986e507d2 0xb616a80110d52 0x355400280e50051 0xd628c89448053)) (q (w 0x1ab439b80b90f2e 0xb5400480110052 0x2f246994029805a 0x140148039000e) (w 0xb46aa801100b2 0x28404f400785aa 0x1e0048005000e 0x35c40768223013d))))) (q (q (q (q (w 0x1cdc5df800f0172 0x2400280070d5a 0xa401682d50022 0x4400d8038800f) (w 0xb2c37482d5000a 0x1c350802d0dc2 0x5ba003c00902d6 0x21f411782c10352)) (q (w 0x17bc0028011049e 0x1642d788010ba2 0x140d08011002a 0x134c13380d88013) (w 0xeca007c08d0266 0x6e0028003001a 0x1d9401c81730765 0x1da43bb844b0006))) (q (q (w 0x1ccc0028d550d52 0xae4160801a8053 0xa40758007019e 0x30cc00e401b800a) (w 0x33c08482b9037a 0x1c00d80eb003b 0x134a00dc0050052 0x32014c08d019a)) (q (w 0x18e43a4400d800a 0x102c1b8881102c2 0x172c2758a23101e 0x210c1278c8307c6) (w 0x186c2fa88f10bde 0x16fa016c87d0bee 0x2b8c3d887b9101a 0xde00280110e76)))) (q (q (q (w 0x3401b802d0821 0xc43e85f309d2 0x6c00880050072 0x65404f402d9aaa) (w 0x37c3048a39070e 0x11b41d6840b06e2 0x30444f68dad1446 0x17bc46c824f07c6)) (q (w 0x23c401785f70c36 0xbe001887d0bea 0x1cec01ac0e50069 0x4400180050d62) (w 0x1ab401a87368077 0x1c25a803b005e 0x355401680110036 0xd600280390006))) (q (q (w 0x10400781af005d 0x127c01b809f0822 0x17bc2f988b3006a 0x14001803910fa) (w 0xb4008801b000e 0x7c46e6400f9aaa 0x6f42f780011086 0xe4084887d0352)) (q (w 0x50400880cf0a12 0x1c00281d901d6 0x1a000c00f0036 0x1400780eb003a) (w 0x3c003803d0002 0x1ddc22589388003 0x2e4018866f1aaa 0x1aa4399876f0ed2)))))) (q (q (q (q (q (w 0xf0c0d0812d0dca 0x1e0008011000a 0x3e2a28b97015d 0x7fc21e84410025) (w 0x22543a4401386ba 0xddc007804b0d76 0xd3c29681690156 0x4b42db824d042e)) (q (w 0x142bd83c30342 0x8b40258908801f 0x4405681f109ee 0x6c06480128037) (w 0x15ec00784a102d2 0x1427481ab0072 0xab435986f2801f 0x278c2208dc1010a))) (q (q (w 0x22cc008849706ea 0x7ba009c00504ce 0x7fc56c89b90276 0x5a41a7888d004e) (w 0x6c417685b7034e 0x3c03c80130946 0x208c01b861b07ee 0x17cc2fb88011086)) (q (w 0x1c1278a2b0bde 0x44096803909d2 0xf0c0d082e31aaa 0xf52003c0050002) (w 0x27a007c3d30046 0x4e37287690306 0xf64338804d07a9 0xec2fb861b092a)))) (q (q (q (w 0xe40cc801310fa 0x16f4220835b0022 0x41e181a11aaa 0x151a009c007000a) (w 0xc4267844b0cde 0x1da43b787770172 0x4437286a90e66 0x41e181a11aaa)) (q (w 0x2d4156401b800a 0x28413288b31666 0x24c04f85ef04ce 0x3554008801b10fa) (w 0x1400083c30342 0xe4009849f0946 0x1a416a8005000e 0x11744d740018002))) (q (q (w 0x1441bf4007993e 0x6e00285208027 0x6c1a2847f1401 0x6e000800504ca) (w 0x764148457096d 0x2d421e8441000d 0x23f40d98347003a 0x1a2a003caf90eca)) (q (w 0x2d449b806d1032 0x18fc3fe80310c9e 0x27408084970972 0x6bc2678001000e) (w 0x1d9c00880050ede 0x6c39987690eee 0x21dc3cd4007801a 0x2efc157401d97a6))))) (q (q (q (q (w 0x23b42f780591166 0x93c00e82cd10fa 0xd1402d8024803b 0x12c25e8819068e) (w 0x1dc44e863f0d3a 0x443ea8bd30062 0x92011c0050002 0x1a5413388190af6)) (q (w 0x12c45982af055a 0x21f448888ed0bde 0x27424b8023059a 0x441278001003a) (w 0x305c098401d800a 0x1e6c02c83e3039e 0x1f2c38987b90f56 0x1640194023849e))) (q (q (w 0x4c2012c0110f16 0x34cc40f8bbf08b6 0x17d44788021049e 0x57c015402190fa) (w 0x82c012802100a6 0x23c400c801709d6 0x17cc2fa8843006e 0x8c166887d0bde)) (q (w 0x5b200bc011049e 0x1344243808b0096 0x160c25e84b9068e 0x21cc2e785d312b6) (w 0x1f543898bd30f56 0x7c34a40198786 0x373411687fb0096 0xb3443e85ef1086)))) (q (q (q (w 0x2f741c981f10032 0x5c04e806d092e 0x7405a80bb0b22 0x6c2748001000a) (w 0x44003824f001a 0x83c0e7823c802f 0x1cf437f824f0e6e 0x23b401f88a08033)) (q (w 0x200ec24f02e2 0x12c4cc88190112 0x1bfc00884e9003a 0x2f200ec7490e7a) (w 0x4444980ff01f6 0x3a00fc00101a6 0x7c400f804b0326 0x442c8806d17ba))) (q (q (w 0x2d437f8001000a 0x1d242678019003a 0x5c39d87390e82 0x4400d8007049e) (w 0x133c0384007801a 0x1bcc37d887d035e 0x1c37286e1054e 0x1e008800d000a)) (q (w 0x1e00380050071 0x1da43b388fd0161 0x4402c83c30012 0x16bc30980050342) (w 0x2600a88010c42 0x40028d0303a5 0x133c1a981d2801b 0x1bcc37d8d7b049e)))))))) (q (q (q (q (w 0x3400486e50dda 0xf0c00d81d90016 0x4400280070342 0x1dcc2678d58800f) (w 0x1e00180068013 0x13a005c0a90021 0x360008005018e 0x265a007c007013d)) (q (w 0x2c3b94015849e 0x1d9200bc00504ca 0x43b4801701ba 0x18a00bc00504ca) (w 0x440058d9d177e 0x1ee42d8853a8017 0x99401c800b101a 0x5c13385230a5a))) (q (q (w 0x4424f80050266 0x99406e800d000e 0x140508001000a 0x2d400a400b801e) (w 0x14008804f0dee 0x1bda007c2670dc2 0x3c37981af00c6 0x1b84008809304ce)) (q (w 0x2c15386e5000e 0x2c003816a8017 0x457680078006 0x1d940d780088017) (w 0x26399876f0eee 0x3e2d8880d0105 0x1eac34e84730025 0x4e5e9879b0db6)))) (q (q (w 0x11cc30d83f90f25 0x288c07985f7099e 0x21a442182cd10fa 0x1d042398d82802b) (w 0x69400a87370d82 0x3c00988691086 0x140c380290072 0xf343f480070002)) (q (w 0x2c008800d0012 0xe001800700d2 0x73438b80e1148d 0x3ac06082b90396) (w 0x400280070006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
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
  intro h55 h59 h61 h67 h95 h107 h123 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z1074 u69 69) u81 81),(R u107 Z2093 107),Z3635⟩,⟨Z393,Z1288,Z2364,Z3896⟩,⟨Z634,(R (R Z1495 u95 95) u125 125),Z2753,Z3985⟩,⟨Z804,(R u98 Z1840 98),Z3335,Z4091⟩⟩,⟨⟨(R u67 Z173 67),(R u82 Z1114 82),(R u98 Z2154 98),Z3758⟩,⟨Z460,(R u82 Z1328 82),(R (R Z2538 u81 81) u97 97),Z3919⟩,⟨Z692,(R u126 Z1546 126),Z2948,(R Z4025 u112 112)⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),Z3437,Z4126⟩⟩,⟨⟨(R Z272 u2 2),(R (R Z1181 u95 95) u119 119),Z2223,Z3794⟩,⟨Z544,Z1394,Z2636,Z3944⟩,⟨Z724,(R u98 Z1740 98),(R (R Z3092 u59 59) u64 64),Z4044⟩,⟨(R u67 Z953 67),Z1955,Z3498,Z4144⟩⟩,⟨⟨Z334,(R (R Z1232 u96 96) u120 120),Z2311,Z3849⟩,⟨Z610,(R (R Z1442 u96 96) u124 124),Z2683,Z3964⟩,⟨Z782,(R u107 (R u67 Z1792 67) 107),(R u128 (R u126 Z3218 126) 128),(R Z4063 u124 124)⟩,⟨(R u82 Z1000 82),Z2017,Z3575,(R Z4165 u124 124)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R u18 Z1082 18),Z2117,Z3644⟩,⟨Z401,(R u18 Z1299 18),(R Z2377 u112 112),Z3902⟩,⟨Z654,Z1500,(R u126 Z2799 126),Z3997⟩,⟨(R (R Z826 u96 96) u112 112),Z1854,Z3357,(R Z4099 u124 124)⟩⟩,⟨⟨Z184,Z1135,(R u98 Z2163 98),Z3762⟩,⟨(R Z484 u2 2),Z1341,(R u34 (R u18 Z2560 18) 34),(R Z3925 u96 96)⟩,⟨Z700,(R (R Z1629 u31 31) u64 64),(R (R Z2961 u123 123) u125 125),Z4029⟩,⟨Z917,(R u34 Z1917 34),Z3460,Z4130⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1187,Z2241,Z3816⟩,⟨(R u107 Z548 107),Z1399,(R (R Z2645 u119 119) u123 123),Z3949⟩,⟨(R (R Z750 u31 31) u47 47),Z1752,(R Z3097 u64 64),(R Z4048 u124 124)⟩,⟨(R u67 Z963 67),(R (R Z1983 u47 47) u55 55),Z3524,Z4148⟩⟩,⟨⟨(R u67 Z344 67),Z1239,(R (R Z2326 u111 111) u125 125),Z3861⟩,⟨Z615,Z1447,Z2700,Z3969⟩,⟨Z786,(R u34 Z1803 34),(R u126 (R Z3228 u125 125) 126),(R (R Z4070 u96 96) u112 112)⟩,⟨(R u82 Z1010 82),Z2025,Z3589,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u18 Z1089 18),(R u34 Z2134 34),Z3683⟩,⟨Z405,(R u18 Z1306 18),(R (R Z2458 u47 47) u64 64),Z3908⟩,⟨(R (R Z669 u69 69) u73 73),Z1512,(R (R Z2881 u55 55) u64 64),Z4011⟩,⟨(R u18 (R u1 Z836 1) 18),Z1880,Z3397,Z4107⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1155 u31 31) u55 55),(R u107 Z2205 107),Z3769⟩,⟨(R (R Z509 u66 66) u73 73),(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),(R Z3931 u112 112)⟩,⟨Z705,(R u34 (R u1 Z1666 1) 34),Z2969,Z4034⟩,⟨(R Z938 u3 3),(R u98 Z1936 98),Z3465,(R Z4135 u112 112)⟩⟩,⟨⟨Z310,Z1192,(R u107 Z2258 107),Z3828⟩,⟨(R u107 (R u67 Z558 67) 107),Z1403,Z2653,Z3954⟩,⟨(R (R Z774 u95 95) u111 111),Z1778,(R u63 (R u61 Z3138 61) 63),Z4055⟩,⟨(R u18 Z972 18),(R Z2006 u111 111),Z3540,(R Z4154 u120 120)⟩⟩,⟨⟨Z353,Z1260,Z2331,Z3865⟩,⟨Z620,(R u61 Z1465 61),Z2732,Z3974⟩,⟨Z790,(R u34 Z1813 34),Z3320,(R Z4074 u96 96)⟩,⟨Z1023,Z2041,Z3615,Z1023⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R u82 Z1107 82),(R u98 Z2145 98),Z3708⟩,⟨(R u1 Z417 1),(R u82 Z1319 82),Z2499,(R Z3914 u120 120)⟩,⟨Z680,Z1534,(R u61 Z2917 61),(R Z4019 u96 96)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1900 u69 69) u97 97),Z3420,Z4111⟩⟩,⟨⟨Z249,(R Z1176 u95 95),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3787⟩,⟨Z518,(R (R Z1390 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3937⟩,⟨Z720,(R u98 Z1735 98),(R u126 Z2998 126),Z4040⟩,⟨(R u67 Z949 67),(R u98 Z1943 98),Z3491,(R (R Z4139 u112 112) u124 124)⟩⟩,⟨⟨Z320,Z1202,Z2285,Z3832⟩,⟨Z588,Z1412,Z2665,Z3958⟩,⟨Z778,(R u67 Z1782 67),(R u128 (R u126 Z3214 126) 128),Z4059⟩,⟨(R u18 Z983 18),Z2011,Z3559,Z4159⟩⟩,⟨⟨Z379,Z1274,(R Z2354 u62 62),Z3872⟩,⟨Z630,Z1478,(R (R Z2747 u119 119) u125 125),Z3978⟩,⟨Z794,(R u98 Z1828 98),Z3325,Z4079⟩,⟨Z1058,(R (R Z2062 u112 112) u120 120),Z3619,Z1058⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z1075 u69 69) u81 81),Z2096,Z3639⟩,⟨Z394,(R u18 Z1290 18),(R u126 Z2365 126),Z3897⟩,⟨Z643,(R (R Z1496 u95 95) u125 125),(R Z2778 u62 62),(R Z3987 u96 96)⟩,⟨Z805,(R u98 Z1841 98),Z3337,Z4093⟩⟩,⟨⟨(R u67 Z174 67),(R u82 Z1115 82),(R u98 Z2157 98),Z3759⟩,⟨Z471,(R u82 Z1329 82),(R (R Z2539 u81 81) u97 97),Z3922⟩,⟨Z694,(R Z1547 u96 96),Z2958,Z4026⟩,⟨(R u82 Z912 82),(R u34 Z1911 34),Z3439,Z4127⟩⟩,⟨⟨Z287,Z1182,Z2235,Z3800⟩,⟨(R u107 Z545 107),Z1395,(R (R Z2641 u119 119) u123 123),Z3945⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1742 98),(R (R Z3093 u59 59) u64 64),Z4045⟩,⟨(R u67 Z960 67),Z1958,Z3500,(R Z4145 u120 120)⟩⟩,⟨⟨Z335,(R (R Z1233 u96 96) u120 120),Z2320,Z3854⟩,⟨Z612,(R (R Z1443 u96 96) u124 124),(R (R Z2694 u120 120) u124 124),Z3965⟩,⟨Z783,Z1799,(R u128 (R u126 Z3219 126) 128),(R Z4065 u96 96)⟩,⟨(R u82 Z1007 82),Z2019,Z3577,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u18 Z1083 18),(R u34 Z2128 34),Z3661⟩,⟨Z402,(R u18 Z1302 18),Z2446,(R Z3903 u96 96)⟩,⟨Z660,Z1501,(R Z2802 u120 120),(R Z3999 u112 112)⟩,⟨(R (R Z827 u96 96) u112 112),Z1855,Z3359,Z4104⟩⟩,⟨⟨Z185,(R (R Z1151 u31 31) u55 55),Z2166,Z3763⟩,⟨Z497,(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3926⟩,⟨Z701,(R (R Z1630 u31 31) u64 64),(R (R Z2964 u123 123) u125 125),(R Z4030 u120 120)⟩,⟨Z922,(R u34 Z1918 34),Z3462,(R Z4131 u124 124)⟩⟩,⟨⟨Z300,Z1189,Z2242,Z3817⟩,⟨(R u67 Z555 67),Z1400,(R (R Z2646 u119 119) u123 123),Z3951⟩,⟨Z751,(R (R Z1768 u3 3) u43 43),(R u63 (R u61 Z3135 61) 63),(R Z4050 u96 96)⟩,⟨(R Z965 u81 81),(R (R Z1984 u47 47) u55 55),Z3525,(R Z4149 u124 124)⟩⟩,⟨⟨(R u67 Z345 67),Z1245,(R (R Z2328 u111 111) u125 125),Z3862⟩,⟨Z616,(R u61 Z1454 61),(R u61 Z2708 61),Z3971⟩,⟨Z787,(R u34 Z1810 34),Z3317,(R Z4071 u96 96)⟩,⟨(R u82 Z1011 82),Z2026,Z3602,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u18 Z1094 18),(R u34 Z2135 34),Z3684⟩,⟨(R u1 Z408 1),(R u18 Z1308 18),(R (R Z2459 u47 47) u64 64),(R Z3909 u112 112)⟩,⟨(R (R Z670 u69 69) u73 73),Z1514,(R (R Z2883 u55 55) u64 64),(R Z4013 u124 124)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1881,Z3399,Z4108⟩⟩,⟨⟨(R u1 Z207 1),Z1156,(R u107 Z2211 107),Z3773⟩,⟨(R (R Z510 u66 66) u73 73),Z1369,(R u98 (R u82 Z2587 82) 98),Z3934⟩,⟨Z706,(R u34 (R u1 Z1669 1) 34),(R Z2987 u62 62),(R Z4035 u96 96)⟩,⟨(R Z940 u3 3),(R u98 Z1937 98),Z3467,(R Z4136 u112 112)⟩⟩,⟨⟨Z314,Z1197,(R (R Z2275 u112 112) u124 124),Z3829⟩,⟨Z565,Z1404,Z2654,Z3955⟩,⟨(R (R Z775 u95 95) u111 111),(R u67 Z1779 67),(R u63 (R u61 Z3139 61) 63),(R Z4056 u112 112)⟩,⟨(R u18 Z973 18),(R (R Z2008 u111 111) u119 119),Z3542,Z4155⟩⟩,⟨⟨Z362,Z1262,Z2333,Z3866⟩,⟨Z621,(R u61 Z1466 61),Z2733,Z3975⟩,⟨Z791,(R u34 Z1814 34),Z3321,(R (R Z4075 u96 96) u120 120)⟩,⟨Z1048,Z2044,Z3616,Z1048⟩⟩⟩,⟨⟨⟨Z159,(R u82 Z1108 82),(R u98 Z2148 98),Z3726⟩,⟨(R u1 Z420 1),(R u82 Z1322 82),Z2513,Z3915⟩,⟨Z681,(R u126 Z1535 126),(R u61 Z2919 61),Z4020⟩,⟨(R u82 Z906 82),(R (R Z1901 u69 69) u97 97),Z3424,(R Z4112 u124 124)⟩⟩,⟨⟨Z255,(R (R Z1177 u95 95) u119 119),(R (R u107 Z2220 107) u123 123),Z3789⟩,⟨Z524,(R Z1391 u123 123),(R (R Z2619 u55 55) u59 59),(R Z3938 u124 124)⟩,⟨Z721,(R u98 Z1736 98),(R u126 Z3010 126),(R Z4041 u112 112)⟩,⟨Z950,(R u98 Z1944 98),Z3493,Z4141⟩⟩,⟨⟨(R u67 Z331 67),Z1211,(R u61 Z2286 61),Z3842⟩,⟨Z590,Z1413,Z2670,(R Z3959 u124 124)⟩,⟨Z779,(R u107 Z1789 107),(R u128 (R u126 Z3215 126) 128),Z4060⟩,⟨(R u18 Z985 18),Z2013,Z3560,(R Z4160 u124 124)⟩⟩,⟨⟨Z381,(R (R Z1282 u73 73) u81 81),(R u126 Z2361 126),Z3875⟩,⟨Z631,Z1479,(R (R Z2748 u119 119) u125 125),(R Z3979 u124 124)⟩,⟨Z795,(R u98 Z1836 98),Z3327,Z4083⟩,⟨Z1064,(R (R Z2063 u112 112) u120 120),Z3620,Z1064⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u18 Z1077 18),(R u107 Z2102 107),Z3641⟩,⟨Z399,(R u18 Z1293 18),(R u126 Z2374 126),Z3900⟩,⟨Z647,(R (R Z1497 u95 95) u125 125),(R u126 Z2787 126),Z3989⟩,⟨Z808,Z1850,Z3339,(R Z4095 u120 120)⟩⟩,⟨⟨(R u67 Z175 67),Z1126,(R u98 Z2158 98),Z3760⟩,⟨Z472,(R u82 Z1332 82),(R u34 (R u18 Z2551 18) 34),Z3923⟩,⟨Z695,Z1617,(R (R Z2959 u123 123) u125 125),Z4027⟩,⟨(R u82 Z914 82),(R u34 Z1912 34),Z3445,Z4128⟩⟩,⟨⟨Z288,Z1184,Z2239,Z3810⟩,⟨(R u67 Z546 67),Z1397,(R (R Z2642 u119 119) u123 123),(R Z3946 u96 96)⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3094 u59 59) u64 64),(R Z4046 u120 120)⟩,⟨Z961,(R (R Z1979 u47 47) u55 55),Z3517,(R Z4146 u120 120)⟩⟩,⟨⟨Z336,(R (R Z1234 u96 96) u120 120),(R (R Z2323 u111 111) u125 125),Z3858⟩,⟨Z613,(R (R Z1445 u96 96) u124 124),(R (R Z2695 u120 120) u124 124),(R Z3966 u96 96)⟩,⟨Z784,(R u34 Z1801 34),(R u126 Z3221 126),(R Z4067 u96 96)⟩,⟨(R u82 Z1008 82),Z2020,Z3578,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u18 Z1087 18),(R u34 Z2131 34),Z3670⟩,⟨Z403,(R u18 Z1303 18),Z2453,Z3904⟩,⟨(R (R Z665 u69 69) u73 73),Z1502,Z2878,Z4007⟩,⟨(R (R Z829 u96 96) u112 112),Z1856,Z3378,(R Z4105 u112 112)⟩⟩,⟨⟨Z186,(R (R Z1153 u31 31) u55 55),(R u107 Z2198 107),Z3764⟩,⟨Z498,(R (R Z1364 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),Z3928⟩,⟨Z702,(R (R Z1631 u31 31) u64 64),Z2965,Z4031⟩,⟨Z924,(R u34 Z1922 34),Z3463,(R Z4133 u112 112)⟩⟩,⟨⟨Z308,Z1190,(R Z2247 u43 43),Z3823⟩,⟨(R u107 (R u67 Z556 67) 107),Z1401,Z2647,(R Z3952 u112 112)⟩,⟨Z755,(R (R Z1770 u3 3) u43 43),(R u63 (R u61 Z3136 61) 63),Z4051⟩,⟨Z970,Z1985,Z3536,(R Z4150 u124 124)⟩⟩,⟨⟨Z346,Z1248,Z2329,Z3863⟩,⟨Z618,(R u61 Z1456 61),(R u61 Z2709 61),(R Z3972 u112 112)⟩,⟨Z788,(R u34 Z1811 34),Z3318,(R Z4072 u96 96)⟩,⟨(R u82 Z1012 82),Z2028,Z3613,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u18 Z1095 18),(R u34 Z2137 34),Z3686⟩,⟨(R u1 Z411 1),Z1311,(R (R Z2460 u47 47) u64 64),Z3912⟩,⟨Z671,(R Z1525 u62 62),(R (R Z2884 u55 55) u64 64),Z4017⟩,⟨(R u18 (R u1 Z840 1) 18),Z1886,Z3403,Z4109⟩⟩,⟨⟨(R u1 Z211 1),Z1158,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3774⟩,⟨Z512,Z1381,Z2594,Z3935⟩,⟨Z715,(R u34 Z1723 34),(R Z2990 u62 62),Z4036⟩,⟨(R Z941 u3 3),(R u98 Z1938 98),Z3488,(R (R Z4137 u112 112) u120 120)⟩⟩,⟨⟨Z315,Z1199,Z2276,Z3830⟩,⟨Z572,Z1406,Z2655,Z3956⟩,⟨(R (R Z776 u95 95) u111 111),(R u107 Z1780 107),(R u63 (R u61 Z3140 61) 63),Z4057⟩,⟨(R u18 Z981 18),(R (R Z2009 u111 111) u119 119),Z3543,(R Z4156 u124 124)⟩⟩,⟨⟨Z377,Z1265,Z2342,Z3868⟩,⟨Z622,(R u61 Z1467 61),Z2736,Z3976⟩,⟨Z792,(R u98 Z1826 98),Z3323,(R Z4076 u96 96)⟩,⟨Z1051,(R (R Z2058 u112 112) u120 120),Z3617,Z1051⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R u82 Z1109 82),(R u98 Z2151 98),Z3745⟩,⟨(R u1 Z423 1),(R u82 Z1323 82),Z2525,(R Z3916 u124 124)⟩,⟨Z689,(R u126 Z1536 126),Z2946,Z4022⟩,⟨(R u82 Z907 82),(R (R Z1903 u69 69) u97 97),Z3432,(R Z4124 u112 112)⟩⟩,⟨⟨Z261,(R (R Z1179 u95 95) u119 119),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3791⟩,⟨(R (R Z536 u3 3) u43 43),(R (R Z1392 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3940⟩,⟨Z722,(R u98 Z1737 98),(R Z3015 u124 124),Z4042⟩,⟨(R u67 Z951 67),(R u98 Z1948 98),Z3495,Z4142⟩⟩,⟨⟨(R u67 Z332 67),Z1214,(R u61 Z2296 61),Z3847⟩,⟨Z607,Z1423,Z2671,Z3961⟩,⟨Z780,(R u107 (R u67 Z1790 67) 107),(R u128 (R u126 Z3216 126) 128),(R Z4061 u120 120)⟩,⟨(R u82 Z997 82),Z2014,Z3566,(R Z4162 u120 120)⟩⟩,⟨⟨Z388,(R (R Z1285 u73 73) u81 81),Z2362,Z3881⟩,⟨Z632,Z1481,(R (R Z2750 u119 119) u125 125),Z3981⟩,⟨Z796,(R u98 Z1837 98),Z3328,(R Z4085 u112 112)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2064,Z3632,(R (R Z1070 u69 69) u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R u18 Z1081 18),(R (R Z2115 u73 73) u97 97),Z3642⟩,⟨Z400,(R u18 Z1297 18),(R u126 Z2375 126),Z3901⟩,⟨Z648,(R (R Z1499 u95 95) u125 125),(R u126 Z2788 126),Z3993⟩,⟨Z814,Z1852,Z3341,Z4097⟩⟩,⟨⟨(R u67 Z177 67),Z1129,(R u98 Z2160 98),Z3761⟩,⟨(R Z483 u2 2),(R u82 Z1334 82),(R u34 (R u18 Z2557 18) 34),Z3924⟩,⟨Z698,(R (R Z1628 u31 31) u64 64),(R (R Z2960 u123 123) u125 125),Z4028⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1916 34),Z3452,(R Z4129 u120 120)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1186,Z2240,Z3813⟩,⟨(R u107 (R u67 Z547 67) 107),Z1398,(R Z2644 u123 123),Z3947⟩,⟨(R (R Z749 u31 31) u47 47),Z1746,(R (R Z3096 u59 59) u64 64),Z4047⟩,⟨(R u67 Z962 67),(R (R Z1982 u47 47) u55 55),Z3521,Z4147⟩⟩,⟨⟨(R u67 Z343 67),Z1235,(R (R Z2325 u111 111) u125 125),Z3860⟩,⟨Z614,(R (R Z1446 u96 96) u124 124),(R (R Z2699 u120 120) u124 124),Z3967⟩,⟨Z785,(R u34 Z1802 34),(R u126 Z3222 126),(R Z4069 u96 96)⟩,⟨(R u82 Z1009 82),Z2021,Z3579,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u18 Z1088 18),(R u34 Z2132 34),Z3680⟩,⟨Z404,(R u18 Z1305 18),(R (R Z2456 u47 47) u64 64),Z3906⟩,⟨(R (R Z666 u69 69) u73 73),Z1503,(R (R Z2880 u55 55) u64 64),(R Z4009 u120 120)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1877,Z3395,Z4106⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1154 u31 31) u55 55),(R u107 Z2200 107),Z3765⟩,⟨Z504,(R (R Z1366 u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),Z3930⟩,⟨Z703,(R u34 (R u1 Z1663 1) 34),Z2968,(R Z4032 u124 124)⟩,⟨Z935,(R u98 Z1932 98),Z3464,(R Z4134 u112 112)⟩⟩,⟨⟨Z309,Z1191,(R u107 Z2253 107),Z3826⟩,⟨(R u107 Z557 107),Z1402,Z2652,Z3953⟩,⟨(R (R Z773 u95 95) u111 111),(R u107 Z1777 107),(R u63 (R u61 Z3137 61) 63),Z4053⟩,⟨(R u18 Z971 18),(R (R Z2005 u111 111) u119 119),Z3539,Z4153⟩⟩,⟨⟨(R Z350 u69 69),Z1251,Z2330,Z3864⟩,⟨Z619,(R u61 Z1457 61),(R u61 Z2720 61),Z3973⟩,⟨Z789,(R u34 Z1812 34),Z3319,(R Z4073 u96 96)⟩,⟨Z1021,Z2031,Z3614,Z1021⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u82 Z1103 82),Z2140,Z3688⟩,⟨(R u1 Z414 1),(R u82 Z1316 82),Z2488,Z3913⟩,⟨Z677,(R u126 Z1533 126),Z2912,Z4018⟩,⟨(R u18 Z894 18),Z1892,Z3418,(R Z4110 u120 120)⟩⟩,⟨⟨(R u1 Z213 1),Z1161,(R (R u107 Z2218 107) u111 111),Z3784⟩,⟨Z513,(R (R Z1389 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),(R Z3936 u120 120)⟩,⟨Z719,(R u34 (R Z1729 u2 2) 34),(R u126 Z2997 126),Z4038⟩,⟨Z948,(R u98 Z1942 98),Z3489,(R Z4138 u112 112)⟩⟩,⟨⟨Z316,Z1200,(R u61 Z2284 61),Z3831⟩,⟨Z573,Z1407,Z2664,(R Z3957 u120 120)⟩,⟨Z777,(R u107 (R u67 Z1781 67) 107),(R (R u61 Z3149 61) u62 62),Z4058⟩,⟨(R u18 Z982 18),(R (R Z2010 u111 111) u119 119),Z3553,(R Z4158 u120 120)⟩⟩,⟨⟨Z378,Z1268,Z2344,Z3869⟩,⟨Z628,(R Z1468 u31 31),Z2745,(R Z3977 u120 120)⟩,⟨Z793,(R u98 Z1827 98),Z3324,(R (R Z4077 u96 96) u124 124)⟩,⟨Z1053,(R (R Z2061 u112 112) u120 120),Z3618,Z1053⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u82 Z1113 82),(R u98 Z2152 98),Z3756⟩,⟨Z429,(R u82 Z1325 82),(R (R Z2537 u81 81) u97 97),Z3918⟩,⟨Z690,(R u126 Z1545 126),Z2947,Z4024⟩,⟨(R u82 Z909 82),Z1905,Z3434,Z4125⟩⟩,⟨⟨Z262,(R (R Z1180 u95 95) u119 119),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3792⟩,⟨(R u67 Z543 67),(R (R Z1393 u95 95) u123 123),Z2623,Z3943⟩,⟨Z723,(R u98 Z1739 98),Z3091,Z4043⟩,⟨Z952,(R u98 Z1949 98),Z3496,Z4143⟩⟩,⟨⟨(R u67 Z333 67),(R (R Z1230 u96 96) u120 120),Z2307,Z3848⟩,⟨Z609,Z1428,Z2673,Z3963⟩,⟨Z781,(R u67 Z1791 67),(R u128 (R u126 Z3217 126) 128),Z4062⟩,⟨(R u82 Z998 82),Z2016,Z3572,(R (R Z4163 u120 120) u124 124)⟩⟩,⟨⟨Z389,(R (R Z1286 u73 73) u81 81),(R u126 Z2363 126),Z3895⟩,⟨Z633,Z1490,(R (R Z2752 u119 119) u125 125),Z3983⟩,⟨Z797,(R u98 Z1839 98),Z3333,Z4087⟩,⟨(R (R Z1072 u69 69) u81 81),(R u107 Z2091 107),Z3633,(R (R Z1072 u69 69) u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
