import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 548875) (lf 66524816023593) (lf 123709890928797) (lf 136349643374616)) (node (lf 1253401) (lf 1876169) (lf 108807751456828358694338600) (lf 15369453626)) (node (lf 1482921) (lf 4058707078566841499662) (lf 68727597867123) (lf 133055940280416)) (node (lf 4058562945234340462606) (lf 119311441748119) (lf 3211559) (lf 4058562945234340462606))) (node (node (lf 110511187435657) (lf 67624059232299) (lf 436900847076180048) (lf 10469900316)) (node (lf 14698373275) (lf 15503909063) (lf 129207851638955) (lf 917568)) (node (lf 12282355879) (lf 62127843434513) (lf 16712114409) (lf 15704391786)) (node (lf 97318524526737) (lf 53332287332377) (lf 3342681) (lf 97318524526737))) (node (node (lf 13892722831) (lf 68723570860085) (lf 106994141352965631956762658) (lf 117659421818926)) (node (lf 10805764239) (lf 8560262142083443769480) (lf 7584210991) (lf 123159127523406)) (node (lf 1400875) (lf 50033618214931) (lf 8255266875) (lf 1400875)) (node (lf 12416622771) (lf 136904298930377) (lf 95667175669776) (lf 12416622771))) (node (node (lf 5570224147) (lf 35738222010401) (lf 495453140528414758) (lf 119858981978166)) (node (lf 53330676293649) (lf 6241755211) (lf 508967238280806448) (lf 136353804124246)) (node (lf 4094042157) (lf 16443416787) (lf 1007679) (lf 4094042157)) (node (lf 101717107957927) (lf 120960977617098) (lf 10200834072) (lf 101717107957927)))) (node (node (node (lf 1368201) (lf 136901614297269) (lf 1008927827197264028) (lf 100066027552796)) (node (lf 119307817394313) (lf 1630279) (lf 1117020815994978472) (lf 133053390143546)) (node (lf 1876149) (lf 114912858300559) (lf 112434528969722038816768052) (lf 15704342629)) (node (lf 96768768688270) (lf 118761685926038) (lf 3211577) (lf 96768768688270))) (node (node (lf 2885902347) (lf 4501284809600976371738) (lf 15101305049) (lf 11677319203)) (node (lf 121506840682651) (lf 5973286983) (lf 1062978719843958954) (lf 13825065027)) (node (lf 1384489) (lf 123709085573325) (lf 16712016057) (lf 16241279088)) (node (lf 63225878470707) (lf 123709622509781) (lf 3309923) (lf 63225878470707))) (node (node (lf 1433743) (lf 68723839311901) (lf 133056343867619) (lf 15369355310)) (node (lf 10738647182) (lf 99739700883462732043010058) (lf 7449927759) (lf 13825343566)) (node (lf 90068884532266470469812234) (lf 133605361377491) (lf 68727732019261) (lf 90068884532266470469812234)) (node (lf 12685090997) (lf 8265118743802991411352) (lf 113259361976336) (lf 12685090997))) (node (node (lf 1237015) (lf 292768064666468384) (lf 127008828350631) (lf 128655075131446)) (node (lf 10805780625) (lf 14027432139) (lf 549502933931933778) (lf 15369715802)) (node (lf 15906218155) (lf 16443482325) (lf 67077592039486) (lf 15906218155)) (node (lf 101167352135830) (lf 1810525) (lf 10201071640) (lf 101167352135830)))) (node (node (node (lf 1630351) (lf 136901614280857) (lf 6510338135) (lf 113260167282716)) (node (lf 7969822190145161576596) (lf 127007486189767) (lf 59930564976683) (lf 13825065024)) (node (lf 10846928735012546469922) (lf 114363102445710) (lf 1117027413064843444) (lf 16242221170)) (node (lf 35737416622125) (lf 53332287348821) (lf 3227973) (lf 35737416622125))) (node (node (lf 112710479126669) (lf 103366643826858) (lf 15101272273) (lf 15704342563)) (node (lf 6936696433977169445004) (lf 14027399367) (lf 62129722712141) (lf 827459)) (node (lf 12416524455) (lf 123709085573265) (lf 8389615731) (lf 16241361010)) (node (lf 133603213631667) (lf 136904298930391) (lf 3211631) (lf 133603213631667))) (node (node (lf 1187857) (lf 103915929829532) (lf 893029) (lf 133052584837166)) (node (lf 35736342732825) (lf 129206509478091) (lf 62129856946281) (lf 119861129461846)) (node (lf 129205167055019) (lf 133055538446547) (lf 68726792364093) (lf 129205167055019)) (node (lf 16443220149) (lf 4501428942933745877066) (lf 15369109520) (lf 16443220149))) (node (node (lf 14429659287) (lf 614467) (lf 127558852591782) (lf 12214829110)) (node (lf 123705863938193) (lf 14832771277) (lf 134706483716307) (lf 133055537627226)) (node (lf 12684992653) (lf 52232775721031) (lf 3187075) (lf 12684992653)) (node (lf 1515577) (lf 68725987057749) (lf 119856968712216) (lf 1515577)))) (node (node (node (lf 891803995751956616) (lf 1116994424628740248) (lf 6376054863) (lf 10469810204)) (node (lf 50031738724379) (lf 15503794375) (lf 4501501008774590709802) (lf 827456)) (node (lf 127005338443943) (lf 53331750412361) (lf 66528238960728) (lf 15435956326)) (node (lf 62125695688721) (lf 53332287348761) (lf 3162443) (lf 62125695688721))) (node (node (lf 43433863553039) (lf 1548349) (lf 1013430876934635680) (lf 102266258800686)) (node (lf 8117414155484147122316) (lf 15638077641) (lf 130307430383788) (lf 16643981379)) (node (lf 15637815465) (lf 1008921229187940496) (lf 8255332459) (lf 15637815465)) (node (lf 3825639475) (lf 136903762043033) (lf 3187075) (lf 3825639475))) (node (node (lf 114910844690577) (lf 4228341815) (lf 1941733) (lf 12214337590)) (node (lf 53330676293661) (lf 128656686547147) (lf 62129722695729) (lf 126458199326806)) (node (lf 128655344124075) (lf 7852466261) (lf 563017030879117372) (lf 128655344124075)) (node (lf 279253966913945638) (lf 121510733439179) (lf 133050571571216) (lf 279253966913945638))) (node (node (lf 1499287) (lf 630851) (lf 62129454243913) (lf 117660227125306)) (node (lf 352291) (lf 14832738445) (lf 134156727763122) (lf 15369764960)) (node (lf 61026184060967) (lf 423386749323591702) (lf 3227941) (lf 61026184060967)) (node (lf 66524816023607) (lf 123709890977997) (lf 126454038577176) (lf 66524816023607))))) (node (node (node (node (lf 1161964990027153418) (lf 66524816023577) (lf 123709890863261) (lf 10201563160)) (node (lf 101715094462613) (lf 1745101) (lf 136904835915977) (lf 126456320278586)) (node (lf 1876137) (lf 4058707078566841466894) (lf 68727329415253) (lf 136354475212896)) (node (lf 97318524510375) (lf 119311441649815) (lf 3162411) (lf 97318524510375))) (node (node (lf 900812294652559497) (lf 4501284810151336230954) (lf 436900847076180000) (lf 133051376877596)) (node (lf 119859250954395) (lf 1035945575865450695) (lf 129758144512202) (lf 16241279040)) (node (lf 127005875364007) (lf 62128917192781) (lf 16712114361) (lf 133056611369066)) (node (lf 97318524493969) (lf 66526963769417) (lf 3318163) (lf 97318524493969))) (node (node (lf 11745239183) (lf 68723570860061) (lf 106994141370980030466244642) (lf 119858445107246)) (node (lf 10403111055) (lf 1663051) (lf 7449960551) (lf 15369617486)) (node (lf 58827831894059) (lf 120410953392339) (lf 8255135803) (lf 58827831894059)) (node (lf 12685058227) (lf 123709622395033) (lf 100065222246416) (lf 12685058227))) (node (node (lf 117108525703317) (lf 35738221944865) (lf 495453140528185382) (lf 123157516910646)) (node (lf 10805813401) (lf 6241787981) (lf 508967238012370992) (lf 14362312790)) (node (lf 11879686315) (lf 14295916693) (lf 909407) (lf 11879686315)) (node (lf 101717107957911) (lf 120960977617050) (lf 95667712540696) (lf 101717107957911)))) (node (node (node (lf 1630345) (lf 101717107875993) (lf 995415378645057692) (lf 102265050841116)) (node (lf 119309428072601) (lf 56630687948871) (lf 1925227) (lf 136351925076026)) (node (lf 125356406571176) (lf 114363102478534) (lf 136905641320661) (lf 15705350250)) (node (lf 96768768655502) (lf 118761685827734) (lf 3350935) (lf 96768768655502))) (node (node (lf 5033385995) (lf 103916399648939) (lf 15101305041) (lf 12482723875)) (node (lf 121506572230805) (lf 5973352521) (lf 129207784521898) (lf 14362001475)) (node (lf 3825606697) (lf 114912858316945) (lf 16711884985) (lf 16643981424)) (node (lf 102816619602099) (lf 136903762043093) (lf 3342691) (lf 102816619602099))) (node (node (lf 1695887) (lf 103916399665309) (lf 133056612303075) (lf 126455514972206)) (node (lf 10335993998) (lf 99740291179273090748661770) (lf 7449927727) (lf 133054732320846)) (node (lf 102816082665643) (lf 119861130461395) (lf 68727731888189) (lf 102816082665643)) (node (lf 12416622741) (lf 9150562459341049888920) (lf 117657408552976) (lf 12416622741))) (node (node (lf 47832447000599) (lf 292768064398032928) (lf 127558852821190) (lf 12214730806)) (node (lf 15100813465) (lf 14832738507) (lf 549502933931933746) (lf 126458467762266)) (node (lf 12685025453) (lf 14832803989) (lf 2040033) (lf 12685025453)) (node (lf 828762948696850582) (lf 68725987057755) (lf 10201096216) (lf 828762948696850582)))) (node (node (node (lf 1368215) (lf 136901614182553) (lf 6510338127) (lf 117658213859356)) (node (lf 7969822186296669536392) (lf 13893181639) (lf 4501501009324950700106) (lf 14362001472)) (node (lf 10847144907794660253730) (lf 113813011087502) (lf 2039929) (lf 16644874360)) (node (lf 35737416622121) (lf 66526426882133) (lf 3293509) (lf 35737416622121))) (node (node (lf 112161729937549) (lf 103366643826842) (lf 123709622460577) (lf 917539)) (node (lf 8117288054694580748428) (lf 14564270279) (lf 68727060930637) (lf 15435874371)) (node (lf 15637749927) (lf 123709085556881) (lf 8389615723) (lf 16644014200)) (node (lf 102266796671155) (lf 123709622509721) (lf 3309941) (lf 102266796671155))) (node (node (lf 114910844559501) (lf 4362592315) (lf 958565) (lf 136351119769646)) (node (lf 53328528777241) (lf 129207314784459) (lf 62129856946225) (lf 123159664394326)) (node (lf 102266259734699) (lf 5973385299) (lf 563017031416119388) (lf 102266259734699)) (node (lf 16443154581) (lf 4501428942933745877018) (lf 126453501706256) (lf 16443154581))) (node (node (lf 12282175639) (lf 680003) (lf 127008761233574) (lf 12482773050)) (node (lf 123705863905425) (lf 15906513101) (lf 133605898215603) (lf 136354072559706)) (node (lf 15906349229) (lf 48934106488855) (lf 3350935) (lf 15906349229)) (node (lf 35737953558581) (lf 68725987057741) (lf 123155503644696) (lf 35737953558581)))) (node (node (node (lf 10268844169) (lf 1116994424628641944) (lf 1843297) (lf 15369207836)) (node (lf 12550643867) (lf 127008023109831) (lf 130307900334283) (lf 1876032)) (node (lf 12282306727) (lf 62127843434569) (lf 66528238960696) (lf 133056342933606)) (node (lf 62126769446957) (lf 66526426882121) (lf 3195211) (lf 62126769446957))) (node (node (lf 43433863536651) (lf 35738222026797) (lf 1859683) (lf 11677466670)) (node (lf 8117414157133615890572) (lf 15638143177) (lf 7584211051) (lf 1015875)) (node (lf 12416524425) (lf 1728595) (lf 8255332443) (lf 12416524425)) (node (lf 4094107701) (lf 136904298930389) (lf 3219847) (lf 4094107701))) (node (node (lf 6493974569610265067656) (lf 4228341807) (lf 2007269) (lf 12214362166)) (node (lf 35736342700049) (lf 128657491853515) (lf 62129722499121) (lf 128657222615126)) (node (lf 1417261) (lf 7852499029) (lf 563013732344234044) (lf 1417261)) (node (lf 279253966913945622) (lf 121510733439131) (lf 136349106503696) (lf 279253966913945622))) (node (node (lf 1761431) (lf 11953940565911115726914) (lf 62129454243881) (lf 119859250413626)) (node (lf 811043) (lf 15906480269) (lf 1099011914909499570) (lf 126458870415456)) (node (lf 4058562945784431853606) (lf 423386749323493398) (lf 3309861) (lf 4058562945784431853606)) (node (lf 66524279136281) (lf 123709890977949) (lf 128653061865496) (lf 66524279136281))))) (node (node (node (node (lf 1171593) (lf 94300641405253634983526424) (lf 1008927827197329612) (lf 10469269532)) (node (lf 119307817394327) (lf 1876173) (lf 136904835915945) (lf 128655343566906)) (node (lf 1482925) (lf 4058707078016750108686) (lf 68727597867093) (lf 15033401440)) (node (lf 792729753094504590) (lf 118761685926086) (lf 3244331) (lf 792729753094504590))) (node (node (lf 2885804043) (lf 4501284810151336230938) (lf 436900847076114464) (lf 136349911810076)) (node (lf 1286173) (lf 1646665) (lf 129758144512170) (lf 16643981376)) (node (lf 15503581351) (lf 62128917192777) (lf 136905641107641) (lf 136355146301546)) (node (lf 97318323159184) (lf 66526963769369) (lf 3162467) (lf 97318323159184))) (node (node (lf 13892722831) (lf 68723839311925) (lf 133606435250403) (lf 123156980039726)) (node (lf 10738679958) (lf 58829979623499) (lf 7449960527) (lf 126457662455886)) (node (lf 90067113590792198824411146) (lf 133605092925651) (lf 68727732084829) (lf 90067113590792198824411146)) (node (lf 12148170901) (lf 136903761928345) (lf 102264245534736) (lf 12148170901))) (node (node (lf 116560313385109) (lf 292768064666533936) (lf 495452590436827174) (lf 15369420854)) (node (lf 10805813393) (lf 7315529805) (lf 1990771) (lf 123159932829786)) (node (lf 12684992683) (lf 14832836821) (lf 909375) (lf 12684992683)) (node (lf 828762948696850582) (lf 120960977551514) (lf 100065759117336) (lf 828762948696850582)))) (node (node (node (lf 1237135) (lf 136901614297257) (lf 1008927826794610844) (lf 10469507100)) (node (lf 119309428007049) (lf 12027664488512367419458) (lf 59930565173323) (lf 12483264570)) (node (lf 1368103) (lf 936862535504150670) (lf 136905641320629) (lf 917605)) (node (lf 96218677297294) (lf 118211594469526) (lf 3178821) (lf 96218677297294))) (node (node (lf 5033517067) (lf 103916399648923) (lf 123709890896033) (lf 548899)) (node (lf 121508719730843) (lf 7047094345) (lf 1941613) (lf 14630469699)) (node (lf 7046897705) (lf 123709085573321) (lf 136904835801273) (lf 1015920)) (node (lf 133602945179827) (lf 119311441764505) (lf 3211625) (lf 133602945179827))) (node (node (lf 13892968591) (lf 103916399599773) (lf 827491) (lf 128654538260526)) (node (lf 1318945) (lf 99740291233316286277107722) (lf 7449731119) (lf 136353267253326)) (node (lf 129204361732267) (lf 133055269994707) (lf 68727329366109) (lf 129204361732267)) (node (lf 16443187381) (lf 9150593986187708924056) (lf 119856431841296) (lf 16443187381))) (node (node (lf 1253527) (lf 292766964886405152) (lf 127558852821158) (lf 133053121708086)) (node (lf 15100813457) (lf 15906480331) (lf 549502933931802674) (lf 128657491050586)) (node (lf 11879686285) (lf 16443416725) (lf 2031840) (lf 11879686285)) (node (lf 101167352037526) (lf 53332555816989) (lf 113259898847256) (lf 101167352037526)))) (node (node (node (lf 1630359) (lf 833265998702641304) (lf 6376087639) (lf 119857237147676)) (node (lf 7969822190145161576584) (lf 127008023060679) (lf 4501501009324950700074) (lf 14630469696)) (node (lf 100617059377319) (lf 1712209) (lf 66528306077753) (lf 1876092)) (node (lf 35737416622097) (lf 53332287348809) (lf 3342661) (lf 35737416622097))) (node (node (lf 112161730035853) (lf 103366643761306) (lf 15101272225) (lf 16643981347)) (node (lf 8117414157133615939732) (lf 15638012103) (lf 68727060930605) (lf 15704342595)) (node (lf 12416589993) (lf 123709085524113) (lf 8389615707) (lf 12416589993)) (node (lf 133053122248883) (lf 136903762043081) (lf 3342709) (lf 133053122248883))) (node (node (lf 97317584773257) (lf 4362592311) (lf 1876195) (lf 11677958190)) (node (lf 35736342732817) (lf 129207314800843) (lf 62129856716849) (lf 14362124374)) (node (lf 128654538801323) (lf 6241820755) (lf 563017031416119356) (lf 128654538801323)) (node (lf 9002857885867424759956) (lf 4501428942933745811482) (lf 128652524994576) (lf 9002857885867424759956))) (node (node (lf 14429659287) (lf 811075) (lf 1908841) (lf 12482797626)) (node (lf 1008894837687255184) (lf 14027432077) (lf 134156727894226) (lf 14630748250)) (node (lf 15906218125) (lf 52232641470487) (lf 3178789) (lf 15906218125)) (node (lf 35737953558569) (lf 68725987057693) (lf 10201374744) (lf 35737953558569)))) (node (node (node (lf 11342651529) (lf 1116994424494424216) (lf 53332555800657) (lf 126454307012636)) (node (lf 14698127515) (lf 14430101703) (lf 130307900334251) (lf 15435874368)) (node (lf 127005875314855) (lf 62128917192783) (lf 66528238829624) (lf 136354877866086)) (node (lf 62126769446953) (lf 66526426882073) (lf 3244363) (lf 62126769446953))) (node (node (lf 1187983) (lf 35738222026781) (lf 63229100089443) (lf 11677491246)) (node (lf 10805797015) (lf 14564270217) (lf 7584211047) (lf 117661569302606)) (node (lf 15637881001) (lf 50033618231379) (lf 8255332411) (lf 15637881001)) (node (lf 7852204085) (lf 123709622493337) (lf 83572547584016) (lf 7852204085))) (node (node (lf 7674566190327676371080) (lf 4228309039) (lf 1892455) (lf 113261912113206)) (node (lf 53328528744465) (lf 1679437) (lf 508967238281003088) (lf 14362214486)) (node (lf 3288703019) (lf 14564368595) (lf 1007727) (lf 3288703019)) (node (lf 279253966913847318) (lf 121510733373595) (lf 9664692240) (lf 279253966913847318))) (node (node (lf 14429905047) (lf 1679561) (lf 66528037642313) (lf 123157785346106)) (node (lf 10773348927599370633250) (lf 1695823) (lf 133605831098546) (lf 128657893703776)) (node (lf 4058562945784431853582) (lf 423386199232135190) (lf 3326245) (lf 4058562945784431853582)) (node (lf 66524816023605) (lf 121510733455517) (lf 10201464856) (lf 66524816023605))))) (node (node (node (node (lf 1237129) (lf 101717107974297) (lf 1008927827197329564) (lf 95667980976156)) (node (lf 101715631349897) (lf 125358554317000) (lf 1049465172316979368) (lf 12483166266)) (node (lf 1876141) (lf 114912858300615) (lf 68727597867061) (lf 15436914790)) (node (lf 96768768688294) (lf 972895731106496662) (lf 3326251) (lf 96768768688294))) (node (node (lf 5033287691) (lf 4501284810151336165402) (lf 436900846807679008) (lf 10469998620)) (node (lf 88521223397525) (lf 5436416071) (lf 129758144315562) (lf 1015872)) (node (lf 15503646887) (lf 62128917192721) (lf 16712016089) (lf 15704490090)) (node (lf 1466419) (lf 103971162662587912732344344) (lf 3228003) (lf 1466419))) (node (node (lf 113811198713999) (lf 68723839311917) (lf 128658297356515) (lf 11677769774)) (node (lf 10738679950) (lf 58829979639883) (lf 7449960495) (lf 128656685744206)) (node (lf 90068884478223274941366282) (lf 133605361361107) (lf 68727732019293) (lf 90068884478223274941366282)) (node (lf 16443154611) (lf 9150593986187843240136) (lf 9664200720) (lf 16443154611))) (node (node (lf 116560313417877) (lf 292768064666533920) (lf 128108608643271) (lf 126456051843126)) (node (lf 15100813469) (lf 7315628109) (lf 63228563054643) (lf 14630559834)) (node (lf 11611234445) (lf 16443449557) (lf 778303) (lf 11611234445)) (node (lf 101167352135846) (lf 120410617757850) (lf 102264782405656) (lf 101167352135846)))) (node (node (node (lf 1368207) (lf 136901614297241) (lf 6510338139) (lf 10469531676)) (node (lf 7969714099905612644488) (lf 118211393167559) (lf 67627280850987) (lf 548928)) (node (lf 56628540203047) (lf 114363102478478) (lf 1103514964915290292) (lf 1876080)) (node (lf 1450033) (lf 1777753) (lf 3195205) (lf 1450033))) (node (node (lf 95118293082253) (lf 102816351084699) (lf 15101304993) (lf 14362001443)) (node (lf 121508719763613) (lf 7047159881) (lf 68727060930667) (lf 15033172035)) (node (lf 11879653543) (lf 114912858284177) (lf 1121530463204868280) (lf 136355683172466)) (node (lf 133603213615283) (lf 123709622509769) (lf 3342697) (lf 133603213615283))) (node (node (lf 13892968591) (lf 103916332548268) (lf 860261) (lf 11677859886)) (node (lf 18143888220177) (lf 120410416455883) (lf 110620845065368920025317422) (lf 13825441870)) (node (lf 129205167038635) (lf 133055538430163) (lf 68727329366077) (lf 129205167038635)) (node (lf 12685058197) (lf 1794139) (lf 123154966773776) (lf 12685058197))) (node (node (lf 12282175639) (lf 581699) (lf 1044962122311188646) (lf 136351656640566)) (node (lf 123705863938201) (lf 13758980237) (lf 549502383035138098) (lf 14630649946)) (node (lf 15906250925) (lf 1761367) (lf 3162371) (lf 15906250925)) (node (lf 100617260679318) (lf 68725718605853) (lf 117657945423896) (lf 100617260679318)))) (node (node (node (lf 1630375) (lf 1116994424628740264) (lf 6376087631) (lf 123155772080156)) (node (lf 1269787) (lf 14430052551) (lf 4501501009324950503466) (lf 15033172032)) (node (lf 11745435815) (lf 62127843434573) (lf 66527500640313) (lf 128658296356966)) (node (lf 62126769446959) (lf 66526963769431) (lf 3211591) (lf 62126769446959))) (node (node (lf 1171471) (lf 102816283967642) (lf 15101206689) (lf 100067235512366)) (node (lf 8117414157133615939724) (lf 14564335817) (lf 130307900154029) (lf 917571)) (node (lf 11879653513) (lf 941365585509941392) (lf 8389615675) (lf 11879653513)) (node (lf 133053390684339) (lf 119311441666201) (lf 3252619) (lf 133053390684339))) (node (node (lf 114910844559497) (lf 4362592303) (lf 1908965) (lf 102266795671606)) (node (lf 53328528777233) (lf 119860593524939) (lf 62129722695761) (lf 15369683030)) (node (lf 128655344107691) (lf 6241853525) (lf 563017031415988284) (lf 128655344107691)) (node (lf 1499191) (lf 4501428942383386017818) (lf 9664593936) (lf 1499191))) (node (node (lf 118209782161559) (lf 598083) (lf 66528037642343) (lf 113262180548666)) (node (lf 319523) (lf 15906611405) (lf 134156727894194) (lf 15033213024)) (node (lf 1433647) (lf 423386749323591750) (lf 3195173) (lf 1433647)) (node (lf 35737953558553) (lf 123709890978005) (lf 15369175064) (lf 35737953558553)))) (node (node (node (lf 13490135177) (lf 1531963) (lf 53332555735073) (lf 128653330300956)) (node (lf 120409073885339) (lf 15503843527) (lf 130307900137643) (lf 15704342592)) (node (lf 15503532199) (lf 53331750412305) (lf 66527433523256) (lf 15436054630)) (node (lf 62126769446929) (lf 66526963769429) (lf 3342667) (lf 62126769446929))) (node (node (lf 11745239183) (lf 68723839311931) (lf 106993846205060452603936802) (lf 113261375242286)) (node (lf 10805797007) (lf 15638012041) (lf 7584211023) (lf 119860592590926)) (node (lf 15637749897) (lf 63228026216531) (lf 8255266907) (lf 15637749897)) (node (lf 7852236853) (lf 136903762026649) (lf 85771570872336) (lf 7852236853))) (node (node (lf 7674638256168252850312) (lf 35738222010417) (lf 495453140528414790) (lf 117659958689846)) (node (lf 53330676293657) (lf 5436448843) (lf 508967238281003056) (lf 133055269191766)) (node (lf 4094009387) (lf 14832804051) (lf 1007711) (lf 4094009387)) (node (lf 279253416822489110) (lf 120410684874907) (lf 85772107743256) (lf 279253416822489110))) (node (node (lf 14429905047) (lf 1745097) (lf 66528037642281) (lf 12483076154)) (node (lf 1417385) (lf 4058707078566841499718) (lf 2007157) (lf 15033303136)) (node (lf 4058562945784431820814) (lf 119311441748167) (lf 3162407) (lf 4058562945784431820814)) (node (lf 35737953443865) (lf 121510733389981) (lf 133051108442136) (lf 35737953443865))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ea39ac3490709 0x171a39bc199033e 0x1ce639b85c1032e 0xc7425f841305fd) (w 0x12f425f86c48e77 0x1cfe15b82868e7b 0x1d0618982b1061d 0x138a3a1c0750715)) (q (w 0x130432547458e72 0x132c32747478e32 0x9aa3a3c747097a 0x43c2324749832a) (w 0x1d3611e82688e97 0x1cac37f83a50bf9 0x11c195830e8e9f 0x1d4e0cf826a8ea3))) (q (q (w 0x11aa3aac0970465 0x341c54757888a 0x19f23adc3110eb3 0x95c129864502a2) (w 0x1d7e1db82868ebb 0x18da3b0c4770a31 0x9aa3b1c25704aa 0x150c2b447658406)) (q (w 0x1da600783108ecf 0x1dae12a81f903b1 0xc4a3b6c10d08c1 0xb541f0476f801a) (w 0x1dce09984888ee3 0xc443bac2e90e7d 0xcac19782868eef 0x1dee008830e8ef3)))) (q (q (q (w 0xdda3bec0150191 0x5440c6477f8512 0x5ea3c1c1210f03 0x6c40f44785821e) (w 0x1e2609081ec8f0f 0x9aa3c5c315084d 0x65c3c2478d832e 0x1e4611e86208f1f)) (q (w 0x1d823c9c3970a39 0x11d428c4795872e 0x1e6612d863a8f2f 0x1e6e12982550cad) (w 0x1e7625d84c30e31 0x1e7e20784110da1 0x1e7c36984150dc9 0x1dde3bb83128f43))) (q (q (w 0x474238813d03cd 0x1d1623b87448f47 0x18e23d2c14302f9 0x184a3d3c25704a6) (w 0x1b442f783ed01c6 0x109c2128397074a 0x145c27147a9819a 0x1eb609284708f57)) (q (w 0x3223d7c3310621 0x1f406547b181da 0x1ed611f82648f67 0x5ea3dbc1cd0a21) (w 0x9042aa47b9832e 0x11dc23142418a0e 0x1ef623b851e8f77 0x6ca3aac2390ea9))))) (q (q (q (q (w 0x8fc13347bf8382 0x184416a861e8f83 0xd743ba47c38c2a 0x1f1e091846c8f8b) (w 0x31a3e4c0710191 0x13c32e47cb809e 0x94c13447cd8c6e 0x19ec29a868c8f9f)) (q (w 0x9ec2b985948fa3 0xcb414347d38afa 0x1f5e14d830a8fab 0x1d7a3eac3f90fa9) (w 0x13c35f43ad875a 0x1064368475f8c86 0x106436947d9882e 0x104434947db8826))) (q (q (w 0x104432247dd8d2e 0xca414347df8c82 0x1f8e34d86910fc3 0x1f9632f84150cc1) (w 0x1f9e37c840f0dd1 0x1a4c32f81f90dc1 0x1fae09181ee8fd3 0x198c32f83970cdd)) (q (w 0x1a5c0fc87028fdb 0x6223f8c6630fdf 0x14c42ab47f3809e 0x1fde36b810a8feb) (w 0x42a3fcc58d04f5 0x12fc34847fb8e2a 0x15cc2be47fd8d42 0x116c27b457381fa)))) (q (q (q (w 0x32a3ffc4550afb 0x104433c48018142 0x97431d48038cfa 0x1a4432c804f100b) (w 0x95c12a87cc900f 0x54425347cd900e 0x1a5c12a8662900f 0x202e02780ca9013)) (q (w 0x1092406c4450949 0xa6c188480f8822 0x204e19f83d29023 0x63240ac12308e1) (w 0x8f431348178246 0x14c42b44819847e 0x1a9423b86a09037 0x92432a481d8ad6))) (q (q (w 0x1334348481f8c0e 0x19a411c63b1043 0x19a412c36b0156 0x116c27a4827838a) (w 0x12f4390482988aa 0xba419c482b8986 0xc4418982b7105b 0x1c84263864e905f)) (q (w 0x130425d864c9063 0xe5c32948319062 0xfbc37248338c82 0x129a41ac6170e0a) (w 0x12e241bc16502e6 0xce241cc45905e6 0x147241dc27f0506 0x1ac0ee483d8a02)))))) (q (q (q (q (q (w 0x210614f8310907f 0x89a421c24904cd 0x862422c2430286 0x1d2210cc21b0202) (w 0xcec1f3421b8ace 0x12bc24a48478586 0x212e23b84dc9093 0x38c062484d895e)) (q (w 0x85a428c071109f 0x62429c0ff020a 0x43c3754855853a 0x12bc2a948578cc2) (w 0x216e0d484ea90b3 0x213242ec2f10819 0x724119484d8ac6 0x284063485f8382))) (q (q (w 0x218e0a0818090c3 0x219636084170dc9 0x1732433c5b90add 0x76a434c0a1007a) (w 0x159c2af84ed06ea 0x21ae086846486eb 0x21b639281f90d3d 0xa437c19502f9)) (q (w 0x15622b7c5710ade 0x541884571895e 0x21ce28084ec90e3 0x55a43ac1f703b9) (w 0x159c3e0487782c6 0x21e608681dc8f83 0x21ee0fb81f90c01 0x18ea43ec43d0931)))) (q (q (q (w 0x1b2a43fc63703f2 0x1972440c7010826 0x1b32441c6630826 0x1c12442c7030826) (w 0xf8a443c6cf0826 0x104c35f48898142 0x1472432c865081e 0x6a4114488b83f6)) (q (w 0x602446c5670abe 0xfa42a9488f821e 0x1f740fb85ee9123 0x112622a84489127) (w 0xc4a44ac04b0191 0x14041ba489785aa 0x1b0420886bc86eb 0x1f6c3d082d51133))) (q (q (w 0x22760fc826a9137 0x99a44fc0170315 0x228e2b388a1847a 0x2232452c1a903b1) (w 0xdc0be48a78282 0x22ae0d484ee9153 0x223a3edc7db1131 0x5fa447c5670ac6)) (q (w 0x5ac0c44899821e 0x4bc0c448ad82ca 0x22c61a383e0915f 0x22ce2b3856302f9) (w 0x19f245ac04b1105 0x219245bc6770826 0x104c36248b98096 0x104c34848bb8df6))))) (q (q (q (q (w 0x22f644287ef03f2 0x16342ccc5b90b31 0x1b3a164c27b0592 0xfdc3ea48bf8a02) (w 0x230616a83e68fab 0x1d4a461c4750a3d 0x13c31d47538ace 0x193c0ca85d6918b)) (q (w 0x23261ce851e918f 0x232e0bb8197118d 0xc4a463c739118d 0x233e34888cd8096) (w 0x1382468c6930832 0x1ce40bf48d38e72 0xdc0278045118a 0x106434885670ac6))) (q (q (w 0xc4246ac6a10d26 0x5c06488d7886e 0x1f7408688d50026 0x235634984190d22) (w 0x32a46cc1fb0d49 0x237602588db8026 0xe341ae87750ed1 0x4c46a80170716)) (q (w 0xf7c06547758d36 0x238620b869511bf 0xe3447087750d21 0x23540078013002e) (w 0x1dd600b800f0626 0x1a5c470c4350191 0xe2c3ba86910826 0x23540078013002e)))) (q (q (q (w 0x23561a483e68eeb 0x312471c4af09c1 0xa6c18948e5886a 0x1a4419687e291cf) (w 0x23a61fc83e48fc7 0xf82475c3f9050d 0x90c30648ed87f2 0x23c623b851a91df)) (q (w 0x4c479c0170719 0x23de1b2828691eb 0x1a4247cc04f061d 0x10dc06448fb8096) (w 0x23fe00b838a91fb 0xe2a480c1050349 0xe3434947c58f8a 0xea41d782869207))) (q (q (w 0x7ec0f68658920b 0xa741c6490783e2 0x32414e88d69213 0x105420786930d2e) (w 0x28a485c0a10d2a 0x1a5c486c0c901ce 0x1a72487c695081e 0xe7448389118f7a)) (q (w 0x1a8418885e9053e 0x15ac21b80eb0d4a 0x32448486930fba 0x242c48783df0eea) (w 0x10d41ef83889217 0x1a5c34a86930192 0x1a4420984170832 0xa1a485c0cb1216))))))) (q (q (q (q (q (q (w 0x140427443c18782 0x244e43e869c921f 0x87248ac04b1215 0xf7c472491781fe) (w 0x104c34b838d0716 0x106434984170d2a 0x1a9a48ac9150d22 0xbac1f14919907a)) (q (w 0x242c00889149237 0x1a9448389189217 0xe3c1d983b10bd2 0x1dd41a486a30716) (w 0x23ec1894915871a 0x242c48a88d09233 0x1a5c20988ce91a3 0x2462468c90b11a2))) (q (q (w 0x1a5420b86911216 0xd7c14348d191a2 0x2344485877a922b 0x247648583e09233) (w 0x17a428089070a35 0x207407586a50d4e 0xd2421c86a30ad6 0x1a743ba891d06fe)) (q (w 0x1a4c46886950542 0x247648c86910832 0x247448fc3f711d5 0x1a4420c8693052e) (w 0x1a54468869b1232 0x2476280851a9233 0x105c34888fb061d 0x62a485c90b1232)))) (q (q (q (w 0x4447e4919834a 0x1a42485c8d11216 0x234434b8413053a 0x1ec468c90b0fba) (w 0x248608784609217 0x248e34e843d0d3d 0xe12492c42f018d 0x10dc0634927860e)) (q (w 0x24ae23b84de9253 0x1a5a496c56309c5 0x10ec249492f8ad6 0x213434e84731263) (w 0x15ac35286a7095e 0x157c18883150d42 0xb0c3ee87750ac6 0x106434882d50d3e))) (q (q (w 0x105434a80150186 0x1dd6468890b0d26 0x1dd43ee89290621 0x1064348801511f6) (w 0x1dd6468890b0d26 0x10643ba8015119d 0x1dd6468890b0d26 0x1f823eec4af09b9)) (q (w 0x13c18947e1865a 0x1b0c20b86e8919f 0xc433858c91a3 0x11dc490400384f6) (w 0x242e0e8851090cf 0x248636684170de5 0x1972433c56310cd 0x17c2494c661082e))))) (q (q (q (q (w 0x13da499c5ed082e 0x6c40f749358876 0x1afc20a86bc926f 0x11dc27149398fb2) (w 0x1b5c20c86c29277 0x24fe0d88236927b 0x17224a0c7d301f9 0x19024a1c5cb0832)) (q (w 0x1b224a2c63f0832 0x9aa4a3c6dd0832 0x105437549498ace 0x1054321494b8db2) (w 0x10542f8494d8c82 0x1054377494f8bde 0x115422349518dba 0x1b1c20986fc888f))) (q (q (w 0x18fc209864492a7 0x101c141840892ab 0x10261938426880f 0x1d0a4abc3490711) (w 0xda427a4743875a 0x256e1a383e312b3 0xc2a4aec23d0f9d 0x25863f0895f85aa)) (q (w 0x1114325828b0c7e 0x231a4b1c2890c92 0x108a4b2c18f0312 0x246c1f3496787d2) (w 0x25a60d884fc9237 0x11c24b5c4690891 0xf824b6c2b90562 0x284119496f85b2)))) (q (q (q (w 0x25ce3b1856892e3 0x25d625f831d0601 0x14cc25d84af0925 0xd0419e800292ef) (w 0xf0c1de82868007 0xd061dd83c0867b 0x8c21e0c2c70931 0x109a4bcc1c703a2)) (q (w 0xe9428f497b863e 0xa6c1c6497d88ee 0x14d41f583d492ff 0x22be457818c9303) (w 0x15a23bdc77b0615 0x80c28f4983899a 0x261e3a38568930b 0x3224c4c9850c75))) (q (q (w 0x67426f498b81d2 0x168c2bd80fd08f6 0x6fc123827b0b26 0x26362a9855906b2) (w 0x32a4c7c1b109ed 0x284022899180f2 0xc424c9c7630f4e 0x10443208045053a)) (q (w 0x11e419284dc932b 0x39404d80c688f3 0x207c4ccc045132f 0x9b431f85c10f4e) (w 0x4b418e832704d6 0x18ec0ce84df09c2 0x15644cb881e9337 0x264c022864307d6)))))) (q (q (q (q (q (w 0x108a4c9c63b0f4e 0x9ec1f8898d132a 0x168c2d685930902 0x3f42bb857b0b76) (w 0x9ac13481bb048e 0xc9431f85c11326 0xc5418e8323064e 0x18a431e84df09c2)) (q (w 0x15b4289863b0c8e 0x1f4a2d6c99b0836 0x266c21180fd06b2 0xc8c32386290c7a) (w 0xe4432047d3864a 0xb5404f827b11aa 0x194431c86430b26 0x14d440f85a30c9a))) (q (q (w 0x15ec29985310a6e 0x1f4c07e85530ab6 0x18a431e86551336 0xc94191863b0c8e) (w 0xc9c2e089950846 0x1f4e18a831d0c7e 0x1f4c2b0824504d1 0x16b631d84e10b5a)) (q (w 0x9142ad81bd04cd 0x263604e80c691ab 0x190c022881f01ca 0x157c20789550ab2) (w 0x15624c9c6550836 0x1f4c12288d50ac2 0x16b439c8993084a 0x190a2d6c63b0caa)))) (q (q (q (w 0x14c429a86510692 0x235628584888fa7 0xdea4c9c31d09b9 0x1a41bd499580d6) (w 0x266e23b8992932f 0x19524cec3ed0845 0xc64213499f8a6a 0x26861f584228633)) (q (w 0xdea4d1c31f0b81 0xfac2a949a58516 0x26a61fa8422934f 0x19524d5c4c90ad1) (w 0x82c0f649ad87d6 0x165413d49af8236 0x26c629b85688b2b 0x11ac4d9c01708d9))) (q (q (w 0x12e407f88d5136b 0x2356141844509ea 0x26de25c80ff090d 0x117a4dcc7610c9d) (w 0x193c3a389bb88ee 0x26fe03b85e2937b 0x192a4e0c43b08bd 0xc5421249bd937a)) (q (w 0x271629a85689387 0x212a4e3c3eb0841 0x212e325864f0e8e 0x266a4e4c1fb0a3d) (w 0x1e9c2b4499b8992 0x15ac32249cb8c76 0x13d421d89bc939b 0x5a44e084aa939f))))) (q (q (q (q (w 0x192432784b908ee 0x274631f84c90506 0x193c4e9c4c91375 0x275e4dc864a93ab) (w 0x272a4ecc7a70c75 0x26411249cb8362 0xc5426e49db8486 0x277e06680c893bb)) (q (w 0x27861c280150711 0x1ec1c682891379 0x10ec1d589e38ca6 0x27964f0836709ea) (w 0x142c32984ff13ad 0x27a606f842293cf 0x15b41df85e30c76 0x83c29749eb8c8a))) (q (q (w 0x27a424385e313db 0x192425c863b01fe 0xfac14189eb0ada 0x279c321894d0c8a) (w 0xa2446649e993ca 0x27ae2b58653137a 0x194c4de828b0c7d 0x10ec4f4856b13d6)) (q (w 0x279432089e709ea 0xc5421049e78c96 0x18ea4f5c77b13d3 0x27c629a89ef92e6) (w 0x193c2b587450ca5 0x27ce3bd83150662 0x27944a689e713e1 0x26dc29749e78c86)))) (q (q (q (w 0x142c2f189f1041e 0xa0c32488330732 0x26de1c789e50c82 0x27cc31f828b13a1) (w 0x194a4e8c50b0ca6 0x18fc145856b13aa 0x274427a843b13e6 0x191432589e50c82)) (q (w 0x27944a689e7136e 0xa743b749b78c86 0x1d1c4db476f9212 0x13fc4d349b78caa) (w 0x272c4f749a78a6a 0x25344e5c5350e8e 0xd9c4f089d18caa 0x26dc24d84f509fa))) (q (q (w 0x3642d649b78c86 0x193c25c863b02b6 0x1d1c30384ad0c92 0xfa41fe83f70c8a) (w 0x16b64db828307c2 0x146a4eac9b10c71 0x1e9c4d849e590fe 0x11dc4f281b10c72)) (q (w 0x19544a2864f0c76 0x142c26489e10ca6 0x13f431f84ff06ce 0x16b424d82d509ea) (w 0x222a24dc64b136e 0x5406545ad873a 0x26de1f783d49117 0x18e24f2c22f02a5)))))))) (q (q (q (q (q (q (q (w 0x235424d49e78462 0x13fc2a9449b8c92 0x27c63b1863a91ab 0x17024f9c74713dd) (w 0x540f649f5808a 0x272a4fcc01713ef 0x235427c49fb881e 0xfac29a84ad13f6)) (q (w 0xc7427048d58caa 0x27f61c7842093f7 0x18fc20b89cb0ca9 0xa1c17682f30ef6) (w 0x7a24ffc49b0c92 0x280e0f38a018026 0x13e42b587b713de 0x1dec31f841713fe))) (q (q (w 0x14d43a382f305da 0x192424d82870caa 0x190a46ac8d50c8a 0xbdc17688d507c2) (w 0x2356324849b050e 0x14444f7c4851369 0x13d427e81c70216 0xa1c25b88d5088a)) (q (w 0x88a24dc6490936 0x18ec46ac253047e 0x6c425586390282 0x27fe24d81a709e6) (w 0x279e11c823f13cd 0x269c27b849d0ab2 0xfac4f989ff0c76 0x103c25686550a6a)))) (q (q (q (w 0x1dec4c9863e934f 0x269e4d386449327 0x1e9a4ffc28b06ed 0xfac1e84a058362) (w 0x269c16186550a6a 0x191424d833b081e 0x281e2088376934f 0x19c049807313e5)) (q (w 0x84c0a9801d013e 0x13c428684ab0216 0xe3c17b83e50822 0xa2c50383990bc6) (w 0xbb425b877b0c7e 0x19241a3828705e6 0xd24320833b0c96 0x191424d89a70c86))) (q (q (w 0x18ec208897293e7 0xd24504c6410e8e 0x126c4d386430c8a 0x178c1c789f313da) (w 0x281c26e84750732 0x18fc18e828b0676 0x191417682f30ef6 0xd1c143864f0e8e)) (q (w 0x190c1a486410c92 0x12b4325849b134e 0x27ce050863893db 0xf944f68a078a6e) (w 0xa1c32a82f705da 0x126c4d38643068e 0x11dc4c949ed8c92 0x193c3a389ed0ca6))))) (q (q (q (q (w 0xd1c14382ed05e6 0x192432289a70c86 0x264e325849b095a 0x272431b49a78ad6) (w 0xecc4c485e29393 0x3cc2f14989871e 0x147c39c820313db 0x7ba505c63b09be)) (q (w 0x28360d8807d11fe 0x1d1c2b4897313b2 0x18fc20b89890c76 0xd243e986430ef6) (w 0x1f4e325864f08ee 0x9ec2d285b90b19 0x170419084dc8b1b 0xe7421c85e301e6))) (q (q (w 0x18fc4a289ff071e 0x19543e986410ef6 0x12b417682f705e6 0x1d1c4c9849b0676) (w 0x269c329864f08ee 0x39c30347d38c96 0x1dec16183d107de 0x10e419d8345129a)) (q (w 0xd1c32186550a6a 0x126c143835d06be 0x25ce32487d31326 0xfbc4c4c2c307a1) (w 0x3bc21d86070956 0xddc1ce85e313a6 0x5a44b9863f0516 0x10e432a84b90a6a)))) (q (q (q (w 0xd144a686410c9e 0xd741af83470c86 0x194c3e98649050e 0xcec3258993134e) (w 0x1d1c23b89dd0936 0x269c32984ad0c9e 0x4d40f647d38c96 0x264e419842292e7)) (q (w 0x12aa4d3c31d0841 0x12e41e881690586 0x540f749d38506 0xa1c25b810a941f) (w 0x11b2508c3610a1a 0x27bc5084a13823a 0x1f4c222849b0c92 0x11d4150846a93df))) (q (q (w 0x18fc25f831d09ba 0xd2c17682f30fae 0x11142568649050e 0xfac4e9849b0fa6) (w 0x19241e7840f0a6a 0x1f4c222849b0676 0x27941f249d38c9e 0xbb417b84b70956)) (q (w 0x27962228347050e 0x27bc4e984f70c86 0x126c32a87d3088a 0x9ea4e9c9cd0c92) (w 0x12244da45918b22 0x11d44da49ef81fe 0x285614f84729423 0x1dce235877308e5)))))) (q (q (q (q (q (w 0xa841e7834b0935 0x1f4c32484450ee6 0x27bc25c4a1793a6 0x19242228a170506) (w 0x26ca50bc9d30fa6 0x13dc28881010912 0x285c321834713ca 0x126c32489d30ee6)) (q (w 0xf4a24dc7d3088a 0x27f44f047d3812e 0x103c4e349b3863a 0x1d1c4e249c7863a) (w 0x1dba4f2c40f13a7 0xfac21249fd85a2 0x2866070863a942f 0x18fa50dc40f1389))) (q (q (w 0x27841c7864f138e 0x192414389fd0caa 0x27ce12c89f2938f 0x1dbc31f89551365) (w 0x190c16983e107d2 0x1924143841b138e 0x7a24d9c9cd0c9e 0x104421045258a4a)) (q (w 0x14d450449c7863a 0x287600d805c9413 0x27cc503ca070ad1 0x104450486431236) (w 0x19043a38649050e 0xb443bd49f38c6e 0x287e14387e11413 0x27ce4d989f31399)))) (q (q (q (w 0x1952476c2d311d9 0x38440749f393e6 0xc5419585c10c76 0x203e32082d10ef6) (w 0x2762510c133090d 0x83c03781e90362 0x15a44e383990bc6 0x193c3a3880f0c7e)) (q (w 0x14d41f586410822 0x246c05089d8901f 0x1d1c5038649050e 0xa1c48d86410822) (w 0xa1c40786430c92 0x27344f989b30c92 0x27f4143480f8caa 0x164c13d49b38c92))) (q (q (w 0x190c16983e08b27 0xe3c4d383e907d6 0x26cc31f895513c2 0x193c32482870c8a) (w 0x271e10185e29367 0x13d427e81c70a21 0x27ce4de8652939b 0x27f632489cd0876)) (q (w 0xa241c6807d1391 0x193c329847713fa 0xe3c1d985e30c96 0x26ce40789b313c2) (w 0x269c31f82d113d5 0x190420a883307d6 0x18fc145845e9393 0xa1c4e48645143e))))) (q (q (q (q (w 0x193c32984770e8e 0x203c4e6843b0c96 0x27264d986410c92 0x18fc4a28833134d) (w 0xbc41fc877b0c8a 0x190c16983e107d2 0x192414389b31392 0x99a407c80f0c9e)) (q (w 0x272610189b381a2 0x27d2407c80f0ca9 0xf406449eb81c2 0x17044fec07b13eb) (w 0x2782503c0cd01c2 0x28642124a238756 0x27c650289f0944b 0x13e451183cf13a1))) (q (q (w 0x27524e8c80f0a16 0x275625383e7045e 0x18fc502c28b0e75 0x2754513c2c305aa) (w 0x142c27c89f10caa 0x18ec51186410822 0x15ac322864f0e8e 0x192c24d89d10c86)) (q (w 0x2641ea49d1901e 0xe7428c49d58a86 0x288e25984dc93e3 0x2514514c3a913c1) (w 0x3444514a2b92aa 0x1e9c0d88762945b 0x31400680c6945f 0xce2519c09b1463)))) (q (q (q (w 0xce63bd8313008a 0x12c51ac0790191 0x28e64e584f8946f 0x38c51dc06d1129) (w 0x28e651c8654947b 0x32251fc2d70945 0x3ac03781ef001e 0x27c42f14a418ec6)) (q (w 0x11dc4e585691482 0x194c32787470c76 0x14d427f864b13a2 0x20cc4dc49cb8caa) (w 0x28e427f89cb0c8a 0x190432589d10ca6 0x272e03e87629373 0x274427a843b13c5))) (q (q (w 0x80c4df49f19372 0x27824dfc63b10fe 0x203c4f88a3986ce 0xa2c4e749b99372) (w 0xfdc4e7c7710c7e 0x15343b049f18c96 0xce22a6c9a71336 0x18fc16a89bd0512)) (q (w 0x10ec32582830a9a 0x27c4322883309ea 0x194c4dc86430c82 0x195432789d1101e) (w 0x192c26482fe8673 0x266e07685c08a9b 0x153418a83210872 0x1536325828b0c9e))))))) (q (q (q (q (q (q (w 0x193a4f8c0a10f4d 0xa2c2a686450e76 0xf843b882c30c7e 0x192c407833906d2) (w 0xce632089b90c86 0xce41b38365139d 0x194c407864b0c82 0xce64dc864313a2)) (q (w 0x10ec19c89d113c5 0xb543b7454d89ea 0x273e1b289e09373 0x203c19c8a390a99) (w 0x1dc41fb86448673 0x1536320894d0822 0x190a4e8ca2b1452 0x2744322840f1372))) (q (q (w 0x203c19c8a2b0a9a 0x203e1fb87708673 0x54a4e8ca2707cd 0xb5c1f1822f13de) (w 0xda42858773053e 0x278e27e84f50506 0x27be115816502a5 0x27324f1c64913c5)) (q (w 0x128c32489e30ad6 0x126c19c880d088a 0x26d4419879693c7 0xd9c27f89e10ca6) (w 0x1e5e32284f50a16 0x1e5a513c29b0709 0x1e5e4f18339088a 0x19243b982890e75)))) (q (q (q (w 0x26d2515c63f0c9e 0xb4427a8a2b0a42 0x278c3228797050e 0x111425182c30c92) (w 0x18ea19cc49b0672 0xa241814797945e 0x28ae0fb826a93c7 0x29042f1839d1309)) (q (w 0x194c327863b08ee 0x192c3cb89858ad6 0x14d44a689868f2f 0x19043cb86550c86) (w 0x143e22d850e8f2f 0x14423dbc45b0f6d 0x115c243451188b6 0x122622b8488890f))) (q (q (w 0x242a25cc4590971 0x3e40a3490b86d2 0x90629b8240828f 0xb2a166c2710599) (w 0x3e40a442cb84e2 0x120622784808293 0x442229c4530a11 0x3e40a2411181ee)) (q (w 0x3de07b8112828b 0x1102089c26f0519 0x3ec21f428d81f6 0x3ee07d8442887f) (w 0x2602220c073135d 0x94c3da4443881e 0x1ed610189068a13 0x1ea2422c5371089))))) (q (q (q (q (w 0x12f43a2479f8f3e 0x1ea6208837a8e8b 0x109a483c53507a1 0x103c4d049818826) (w 0xe1398002935f 0xf4a51cc4bd09b9 0xe644ca4a41881e 0x15d62ba80fc932b)) (q (w 0x3f22bbc57701f9 0x15ec07e45798af2 0x9ee2c7827a81fb 0x1692267c5b1099d) (w 0x16e42bf457b8b72 0x160e2dc85828aff 0x15da2c7c5bb0b35 0x16ec13d45778b76))) (q (q (w 0x166e2db85a684f7 0x16422bcc5b70af1 0x168c2c945918b6e 0x161e2c585868b27) (w 0x10fa146c2750519 0x9d407d443f84ea 0xa36226828c81f7 0x3ea21fc44d087d)) (q (w 0x115422540fb889a 0x113622d890a8897 0x25d22c5c25b1089 0xd1c3cb45a38826) (w 0x192419c8287068a 0x28bc4c286408b4b 0x23841c545a78c76 0x272c0f78017001e)))) (q (q (q (w 0x18ec51787630b4e 0xe4c2c945a78c96 0xca450445b18736 0x1d122dbc4170c7e) (w 0x274a2dcc3150666 0xc2a2d3c5b70b4e 0x169c32a45b78512 0x27ca2d3c6430b4a)) (q (w 0xb4c251843b0ad6 0xb4c32084a312c6 0xce424d85a70692 0x1dca2d2c5a50506) (w 0xd1c16b829f0ad6 0xa841a545a7850e 0xb4c2b587730b77 0xce432485a70506))) (q (q (w 0x169424d84450946 0x169e07585e28b4b 0x11dc26e84af0ca9 0x194c2d2864d0986) (w 0x146a3cbc64f0ad6 0x211626f855504be 0x194c27f8477095e 0x13d431d86550c9e)) (q (w 0x192c26184470ad6 0x169432686430a7e 0xc543cb864a9217 0xe744f687388f2f) (w 0x1e5c21c8a0b09be 0x193c32984af08ee 0xd74320856b0caa 0x130c485835f068a)))))) (q (q (q (q (q (w 0xa1c2d2864d0c96 0x211431d47978c92 0x193c29984af08ee 0x13fc28586550ca6) (w 0xa1c3cb834709ea 0x192c26184470c92 0x7ba3cbc5a50c9a 0x14fc2b4490b801e)) (q (w 0x261616383d092eb 0x5524e9c2ab1281 0x8dc11989f382ca 0x29163aa83d29487) (w 0x8fc3e74a478aae 0x26fc08681ec9493 0x147c23181f110fe 0xd2c2ca82ab054e))) (q (q (w 0x137c0cd819d0ae6 0x2114283850509ba 0x18ec314863d0c8e 0x194c4e684af08ee) (w 0x14fc2b586550c9e 0x130c22386490c86 0xa0c2d2864d0c96 0xde2153c79705ba)) (q (w 0x290c3d349bf80d6 0x3f2525c9f1145e 0x137c2d8819b033a 0x191c4228a0b0a0e) (w 0x16c631d86290c7a 0x15a2505c2cf0ef5 0x16e45258a0b128a 0x193c32985330692)))) (q (q (q (w 0x15ac31d8655139a 0x19243cb8283054e 0x193432584c3088e 0xcec27d42a78b4a) (w 0x1e5e1af89588b73 0x256627b836109f9 0x25d2526c2c712ed 0x20c42b44a4f898a)) (q (w 0x294e262856894a3 0x193a52ac2db0615 0x190a52bc64d12ee 0x251420b834512de) (w 0x207c2ac4a598c7e 0x14cc52dc3e90802 0x195252ec655095e 0x297e327864d12ee))) (q (q (w 0x26d427f84751089 0x18ec52f843b09ea 0x12bc29986531062 0xb1c327864d0caa) (w 0x29742b5896f0c86 0xa1c31d864f0c7e 0x169432682a70c92 0x193c21d897694c3)) (q (w 0x1ec44b24a638c9a 0x122407f815509be 0x26d4008801508ea 0x190c1638a630ee6) (w 0x20c42b58649068e 0x193c31f8655095e 0x169432682a70c76 0x2986324828714c2))))) (q (q (q (q (w 0x234a52dca5b0ca9 0x7ba469c3150662 0xc2c18784690182 0x297c16188d30872) (w 0x28bc3b184fd0876 0x195425788310c76 0x15a2532c64f0c9a 0x29a632a8a678a66)) (q (w 0x29a2535c2470ae5 0x193c2578a5b14ca 0x20c432686550a66 0xc1bb4a658c76) (w 0xa2423e802d058a 0xc2c28f84950c86 0x10ec52f82c307c2 0x19042f184f50406))) (q (q (w 0xea421883bd06ce 0x191c52d8a65071e 0x194c418863b0c52 0x195425785330ad6) (w 0xc4a52dc64f0c9a 0x298c1618a5f853e 0x18ec51789590096 0x14541334a658caa)) (q (w 0x5042d889e70aaa 0x13cc5318495058a 0x193c257863b0876 0x334418864d0a66) (w 0x1ce440f8268858b 0x178c07980ef0b63 0x1dcc1448377073a 0x234c21c80cd058a)))) (q (q (q (w 0xd74321864114ca 0xcec1a3835f068a 0xa1c1538a6114b6 0x194c418863b0c92) (w 0x193432a84af0ad6 0x2962162c64f0b4a 0xc424f3c64d14ba 0xa9c025829f11a6)) (q (w 0x193432a84af1062 0xb144f3864f0b4a 0xa1c2d2863b0c9e 0x12c40842c58c92) (w 0x178c39c87649023 0x279e09381ec91a7 0x7ba52cc13d0911 0x1d8c1a589cb024e))) (q (q (w 0x4140aa897894b7 0x28bc52d84f90a22 0x16942b5863b0f4e 0xf3c1628283054e) (w 0x296e21d8a4c92f3 0x25d252ec24904d1 0x16944bac64d1062 0xcec27c497992f2)) (q (w 0x298e101851c94c3 0x18ea49ac1a71269 0x1932525c5a51496 0x190c525883114d2) (w 0x18e22d2c5a512f2 0x99c303823f013e 0x27430349799086 0x25e6101897901a2))))))))) (q (q (q (q (q (q (q (q (w 0xf82525c53314a1 0xca44084a6585d2 0x190c4a684170c7e 0xf841a489449023) (w 0x29a61fc82e90652 0xe32536ca0b1289 0x29c603d8a6f8542 0x20445348a6d0692)) (q (w 0xa9e15382c50b4a 0xb1631d881f0aad 0xb122d2c06f0121 0x14ec200865507d2) (w 0x194428083f70c86 0xa9c32482870caa 0xb1c48342c58ca6 0xb162b582c49023))) (q (q (w 0x1372534c09907a5 0x69c2764a6d897e 0x155a539c53b148e 0x14ec1f78a758492) (w 0x29e6329850114ef 0x26c53dc0790189 0x15a431d87a70ec6 0x18fc25f8a790c0e)) (q (w 0x195431d864f0a76 0x18ea53cc2a70ca2 0x194c53bc50114ee 0x29fe02580c694fb) (w 0x18ec3d38a818136 0x178c03180b49507 0x9ac13482030472 0x8fc04d8638950b)))) (q (q (q (w 0x21fa542c269150a 0x18e428481f10b4a 0x36c2f180631502 0x170432a863b150a) (w 0x181c54184390662 0x29e4198873914fa 0xb1432482870872 0xa9c32886550c9e)) (q (w 0x80c2d340638ca6 0x207c076873904da 0x18ec03180cd01ce 0x18ea031c64f0ca6) (w 0x12e22d3c0ef11a6 0x29e625588d382d2 0x80c41e4a7d8946 0x2a0e29d85689503))) (q (q (w 0x18fc542c4bf0ad1 0x18ec5408654950f 0xef42f1838f0ca6 0x1944324828700c6) (w 0x80c3de4063854e 0x2a264ff864a9503 0x29ea4ffc33f13fd 0x2a2e31d876313e2)) (q (w 0x80c073881f04d9 0x178c066863b0e72 0xf92546c0ed01d6 0x2a345454a8f85aa) (w 0x14043b04a8b8c9e 0x190c5458652951b 0xcec1bb4a8b80c6 0x2a4e542864e9523))))) (q (q (q (q (w 0x2a1c3274a958a62 0x192a543c6550a62 0x112c52b8773087a 0xb0c54bc3070c9a) (w 0x194432483e10ee2 0x2a6e0f8826a9533 0x23f454ec0150625 0x2a861ef804b153f)) (q (w 0x192416182d5152d 0x2a841f24a978ca2 0x19545438a99152e 0x10e415386511516) (w 0x2a1e0318643058a 0x194254bc34313c1 0x294254ac2a7152a 0x1dea54cc5310ee2))) (q (q (w 0xb545284aa387be 0x18fc54c8aa307ca 0x14c45438437152a 0xa9c32882c50caa) (w 0x2a1e54580630c86 0xf8c31d89790ca9 0x2a1c1ae83bd0bc6 0xa1c03186431516)) (q (w 0x18e32982c50c92 0x3223e4c0eb0f91 0x2a1e025897980f6 0x2a1c0738a770c0d) (w 0x253420b863f0caa 0x80c3a9494d8c86 0x207c257855494ef 0xf8c2a6809d0c9a)))) (q (q (q (w 0x251432a863b0abe 0x10e455080c68a9b 0x2a8c4454a878096 0x12c54384370622) (w 0x193c4a285010a9a 0x19444a68a970caa 0x253643880c88a9b 0x25140258431086a)) (q (w 0xa9c031854d0752 0x194c1628649050e 0x131416382fe80c7 0x12d42598940858b) (w 0x80c06d826a8967 0x29f616a8a7c8a9b 0x169a031c56b00c5 0xe32078c0f1019a))) (q (q (w 0x192408545a78022 0x2a2e4c484a2950f 0x13ba54ac0710711 0xcec1e84a978876) (w 0x111419d8a8a9533 0x14042a94a8b8672 0x2a961a783849543 0x11aa553c0cd0849)) (q (w 0x11144e64aa9852a 0x2ab622284a29557 0xe2a557c18f0f9d 0xb8417f4ab180ee) (w 0xd1c19c42e185c6 0x1d5a559c649050e 0x20cc2134ab58532 0x2ae601e80c6956f)))))) (q (q (q (q (q (w 0xc0c17f80270599 0xb3603f8a6e804f 0x16ba537c34913c1 0xb4c55945af8ae6) (w 0x2af614a83849577 0x1924555827f0671 0x1d5c15d8384957f 0x2162560c339052a)) (q (w 0x14c432a4ac38a02 0x12e2562ca930ca2 0x12ac24d816904fa 0x236a563c445155a) (w 0x2acc14c8473001e 0x2afc56382d307be 0x11ca55fcac5088a 0xa6452c4ac98532))) (q (q (w 0xa66239846d03da 0x109a52cc12700f2 0x230c2384acb863a 0x2b360f882669187) (w 0x2afc32685330ca9 0x14dc32a4abf9526 0x2a4c4448639159f 0x2b4e3db8a0295a3)) (q (w 0x1034226809f0465 0x6c413e827f09f2 0x14dc32686390672 0x312226c6550a66) (w 0x268c4c04997932e 0xa2c4cb80cd01ca 0x19044198abf0c96 0x9f413f840d013e)))) (q (q (q (w 0x2b14299864d0672 0x14dc31c841b15a2 0xa2c5488a930caa 0x20cc3208abf0c96) (w 0x267e4cf8642932f 0x28fa4cbca93132e 0x268e2228aad05d6 0x6d255fc2a10715)) (q (w 0x6d611b82350386 0x2222568c297050d 0x2b1456786390692 0x25f2567c9971526) (w 0xe141db85e303f6 0x273421d89bd0512 0xce4560827f0c96 0x113429986370c9a))) (q (q (w 0x106c32986490caa 0x2b3c562864f0692 0x2a4c4cf89971526 0x6741008508876f) (w 0x25f626c851a889b 0x18ea4cbc2c31531 0x207c4e445b18b62 0x3542d8499f8c0e)) (q (w 0x16c62e086070c76 0x18ec2d8899f13d9 0x27b6257864c9393 0x27b254cc7570c95) (w 0x1ce432584e10eae 0xcd415c82b10e8a 0x9923a2c2a7062a 0x12cc10089ed833a))))) (q (q (q (q (w 0x15642ab85070a0a 0x2b3e0a784b89583 0x29ca4e4c0f11391 0x2aaa539c501067e) (w 0x2b563248ac707b2 0xf0c4e3838f0a3d 0xaec15c8438938f 0x271c3a2843895af)) (q (w 0x2b5c55a864b08ee 0x193c153855d0ca6 0x1944299864d0c76 0x191454986550a62) (w 0x1cc04a4745876e 0x17a43fc1f110fe 0x21fc132818f007a 0x267c2d885e30042))) (q (q (w 0x207c2158429054e 0x128a2d8c63b07f6 0x1d1243fc4ab159e 0x14d432186530b62) (w 0x195454985310ca2 0x1d1632783b70c8a 0x194a4e3c3171445 0x193c1db86451392)) (q (w 0x272421c43b78e8a 0x27264e286428e8b 0x79a511c2d907c9 0xb1c1804ab58362) (w 0x2b5e1fa8424959f 0xff61ff83fd050d 0x234a1ffc09d1461 0x2b6625184ab05ee)))) (q (q (q (w 0x2b6e2bc8585028d 0xe2a56ec07b157d 0xc742124adf80f6 0x9c2cc87f895c3) (w 0x2b8e14b838a8b33 0x2b9604e80e51571 0x6da573c037018d 0x2ba60f781ed0382)) (q (w 0x278a575c079024e 0x278e065838b006e 0x2bb61da83ab050d 0x128c25584b702a5) (w 0x2bc6241846a95df 0x2afa554c4831551 0xefc1434af380fe 0xbc439f4af5878a))) (q (q (w 0xd341f0473f86ca 0x11d426e864e95ef 0x2bee28184e895f3 0x5162ba85830289) (w 0x160e13f828300c5 0x26d257ec4bf0c9d 0x149427b4aff888a 0x120c24d8a8a8a4b)) (q (w 0xce415a83849517 0x2aec56343858692 0x12bc5364abb8906 0xf82580c31d14db) (w 0xa32581c2f705da 0x1cc4f3458d8b1a 0xf941618976960b 0x2c261788286960f))))))) (q (q (q (q (q (q (w 0x2a4a585c1b10465 0x14cc5294b0d8a6a 0xed419c8a538c9a 0x2c3432183b70692) (w 0x2ab45444b0f958a 0x126c559833b05a6 0x193219cc6430672 0x2bf419c849b94ce)) (q (w 0x2b14586838f0576 0x274219ccb0f0c82 0x14dc31c8a910142 0x190c1c786451356) (w 0x2bfc325828b161a 0x2c3c3208ac50672 0x14340d784f88673 0x294c19c864e9357))) (q (q (w 0x2c3432a43398caa 0xa241458a9893a3 0xe444e3859894a7 0x192c14589a7072a) (w 0x18f4323831d1576 0x190423a8afd0caa 0xe163268643070a 0xc741c2854709b9)) (q (w 0x14cc57e84750c9e 0x27c06343858caa 0x269e06680d90c0e 0xc741818037084a) (w 0x190457e8a530c76 0x193429b863914de 0xe1432186550a66 0xce432289d11526)))) (q (q (q (w 0x299e32783b7158a 0xb0c23c8ac70c95 0x18f4323873b0b32 0x151c57e831d0c9a) (w 0x190452983f307e2 0x19343218a6714de 0x2a4c1c286550a66 0xedc322833913a2)) (q (w 0x280a19cc64f158a 0x111455443858362 0x3ec2bd85748b33 0xedc2b5833893a3) (w 0xede07280c68673 0xa0c57b4a53808a 0x11aa533ca7d15b2 0x1144bc4a898536))) (q (q (w 0x2a4606680dd0b82 0xdda164c02d0591 0xd743b84a93867e 0x178c54884229533) (w 0xefc16882869523 0x27ac2f1830f078a 0xe3c324842301be 0x18fc541883113d2)) (q (w 0x194431d838f0672 0x181c57285c0877f 0x190c21180d901c2 0x19141c7863b077e) (w 0x2aa60b48152877f 0x11ca3adc29d0eb5 0xa6c55dc38b0026 0xc9457d8590958b))))) (q (q (q (q (w 0x163c2cd84cf087e 0xb7c01582cb0b3a 0x18f432383d107a6 0xe644df402b8a76) (w 0x133e020830e8597 0x19142c7c9c30eb5 0x191419c863f140e 0x10922c8c63b077e)) (q (w 0x18fc18789eb0056 0x122c40d833f0672 0x14c431d89890caa 0x294422e833f0caa) (w 0x31a015c6550a62 0x109404b80cd13d6 0x166e19c863f07a6 0x166a2cec9eb14bd))) (q (q (w 0x14c431d802b062a 0x206a015c33f0caa 0x1644320802b0e8e 0x194432a86450c86) (w 0x18fc503858e8057 0x299a2c7c63b0672 0x133c2e0459185aa 0x167421284cf864e)) (q (w 0x193c19c863f05aa 0x27ac4d3459b8c76 0x16744e1859a9313 0x294416a85910892) (w 0x18ec298802b0b1e 0x191419c863f0caa 0x24a015c3bf0ca2 0x2a421dfc0150016)))) (q (q (q (w 0x19243eb82d1075a 0x163e1c783390c7e 0x140428c84d10aa5 0x166e3a38a8289a3) (w 0x167613f828f1549 0x2a824d3c3651531 0x163c3ad49bf8a62 0x178a2c7c3390c7e)) (q (w 0xe3c1d2838b00ea 0xa6c2c783150842 0x194c32283390c7e 0x190c2cd80758056) (w 0xb543bd458f8ca2 0xc54256884a8b37 0x1d422484a30b36 0xac329858f05aa))) (q (q (w 0x195203ac3390c7e 0x14ec541864f09a2 0x18fc267842089a3 0x2a8c1f244cf8672) (w 0x193a2c7c2d50ee2 0x134432182d5099e 0x27a419c863f0ca2 0x194c32280751066)) (q (w 0xa6c3b440758056 0x134628087f4899f 0x19523fac2bb0ee5 0x193429c864f1586) (w 0x194403a802b0ca6 0x1d613d85968057 0x9ee0cd819d0ae5 0x165e14f80410621)))))) (q (q (q (q (q (w 0x193c19385c1130e 0x18fc3228421062a 0x262431d484b8672 0x14dc29a86390c86) (w 0xce431f84231096 0x32a425c6550c8a 0x16cc22949878096 0xa741c545b38b26)) (q (w 0x27a6525864c9313 0x26e24f5c2d5158d 0xaec3ad49b98692 0x11143ab87730572) (w 0x190a503c29b0c92 0x14cc29a864d13d6 0x286c3214a4b8caa 0x294432a89eb14cf))) (q (q (w 0x2a4619c863f1496 0x190c14f8a8b0ead 0x292c548883113d6 0x292e32983390c7e) (w 0x16ce0df83590b65 0x154a545c50b09e9 0x27222d9c5590b66 0xce431f86411372)) (q (w 0x299a4dcc6550056 0x117c144830b05aa 0x164c26b85a901f6 0x191c18a83230b66) (w 0xe441ca848b0c7a 0x272614983108b53 0x2aca533c041065e 0x104533830f0656)))) (q (q (q (w 0x2794321832b85aa 0x16a42128a190b82 0x1d1c325864f09ca 0x28922d4c3390c7e) (w 0x190c19585c1064e 0x193c4dc85a90a6a 0x212c32a8a4b0e8e 0xce431f86450056)) (q (w 0x25d2195c65513d2 0xa6c39a8643140e 0x18fc1c785131066 0xe5c4dc45a98672) (w 0x212c19585a90e8e 0x195424d86450056 0xac42585a90e8e 0xc2a015c32b0c8a))) (q (q (w 0xb44185432b86fe 0x16a616189068937 0xf1e13e8283078d 0x7a2419c1c30365) (w 0xbac48a484b80de 0x25d60d384ee922b 0x11cc23a89dd099d 0xb22267c29b1512)) (q (w 0x10f452b849508f2 0x14c419c863d0c8e 0x193432784af1062 0xfa43c5858e8593) (w 0x191401583eb0c86 0x192a23cc3390c7e 0x20c416484af099e 0x18fc23c864d0896))))) (q (q (q (q (w 0xfac1f983f10672 0x193c32886450056 0x11245778a7c88f3 0xa74189800d157e) (w 0x133e16a83e5013e 0x112c1648ac50c95 0xfa423c838f099e 0xfd430383f307e2)) (q (w 0xac32a83eb0c86 0x194419c863f0c8a 0x20ec0208a5e8593 0xb542c88af70892) (w 0x18fc1648a510b1e 0xfac32183e90672 0x194429886450056 0x109c32242c98caa))) (q (q (w 0xac1f4858f062a 0xf8a23cc3390c7e 0x181c1f48349013a 0xfac32182c907ea) (w 0x133e322802b0caa 0x11c22c8c1271429 0x26e6093878b853e 0xfac321847913d1)) (q (w 0x11e601586450caa 0xf9416182d514ad 0x277619c863f0caa 0xce431f89eb14a1) (w 0x277404f86390a6e 0x181c272845d051a 0x19541f5864307ea 0x277601583e90c8a)))) (q (q (q (w 0x1384160832f0e71 0xa4c00f84af15f2 0x193414384c30c9e 0xf8c16a82cf068e) (w 0x18fc32a864907ca 0x1d1c4d842c18672 0x192c160809f0c72 0x1fe42f1857b13ba)) (q (w 0xe3c20e83950732 0xb24267864108f2 0xfc41f986430c0e 0x191c32a83eb07ea) (w 0xac1f486450c7a 0xb261ae834e8583 0xe2a197c7f508d5 0xa44578441d8026))) (q (q (w 0x133e179828688f3 0x12c3fac0cd1319 0x190c1fa86070582 0x1914015865507d6) (w 0xde2015c3390c7e 0xcfc3bf42c1867e 0x8fc53986388eff 0x18a431e86471582)) (q (w 0x18a62ce86410a6a 0x206c3eb82d11061 0x18fc2c187e1120a 0x191e01586490672) (w 0x1dcc18582d10895 0x1dfe272877f04fa 0x1dfc19e8a630bc5 0xe3c4eb86470c82)))))))) (q (q (q (q (q (q (q (w 0xce431f85830fc2 0x194c280863b0c92 0x18a2323c02b0ad6 0xfa42018063054a) (w 0x1f8427286470872 0x192419c863f0b06 0x15ac329863b0c9e 0xc42314c6430056)) (q (w 0x19242c187e10096 0xa4c01583390c7e 0x18fc3148651054e 0x3c432a802b0672) (w 0xac2b586530c9e 0xfec2c789e881e3 0xac2c187e101e2 0x195432483390c7e))) (q (q (w 0x190c1f7855681e3 0x18ec40f85310c0e 0x15ac329850101e2 0x1122314c6550056) (w 0xc2c56c80630522 0x29442c782d507f2 0x1f8427285310c52 0xce431f802b0b06)) (q (w 0x26f2031c6550c92 0x2b5453e843b12c6 0xf0c4cf85e28523 0x18c32882a701e2) (w 0xac2b586530c76 0x1f8420587448c53 0x192419c863f0b06 0x18c32882a704fa)))) (q (q (q (w 0xac2b586530c9e 0x1cd2078c62901e2 0xa442c7428f851e 0x9f432485830fc2) (w 0xa3c320856b0ca6 0xac153862901e2 0xce431f80630ca2 0x10bc2d840f194a2)) (q (w 0x14d432686430b1e 0x193c32980f10a66 0x1f8403186510ad6 0xce431f802b0b06) (w 0x2bda015c6550c92 0x18e1a083b107f2 0xf52078c2c307a9 0xc9c56b428f87da))) (q (q (w 0xce61fa85568523 0x15621a0c06f0191 0x10ec230458f87ea 0x141c28284b28b63) (w 0x191e17780328c53 0x138a3a2c3990c81 0x11143b9477f88ea 0x62c092844692c7)) (q (w 0x1ec32f499f82a2 0x26f633184110196 0x108a4ebc07b0195 0x62c31b49dd8822) (w 0x19c24f2c18f032e 0x39430489e987ea 0x19a24f5c31f0b86 0x259c1f24a078a7e))))) (q (q (q (q (w 0x26864d0867092cf 0xf450cc06d0191 0x38406f85c30bca 0x129c3344a25819a) (w 0xb0c525c4ad095e 0x294625f84e10602 0x14d432b80a10cc1 0x5040be4a578a6e)) (q (w 0xe2a528c4bf14a2 0x10645284a638766 0x170c1908a630cbe 0x197431b87630e72) (w 0x12c024803d0022 0x196403680c9006e 0xc845284a678cd6 0x19c433588cb0ec6))) (q (q (w 0x10642e186370cb2 0x12c024803d0cba 0x257432b4a51806e 0x3944d4860894e7) (w 0xc7c51284269523 0x2a660248636944b 0x170a550c2030cdd 0x299c01e85e50a9a)) (q (w 0x15ac3378671017e 0x1964335819704ae 0x44472838a94cf 0x197c53388e5801a) (w 0x289432c4a6794a2 0xe2c32e85c3071e 0x34025803d0022 0x197c5338663116a)))) (q (q (q (w 0x54411b48b594a2 0x22d645a8a98944b 0x12aa528c0130315 0x80c2844a67888a) (w 0x2a662b586710cde 0x108c1fa898d0c11 0x26843388aa38cc2 0x198c20880df0732)) (q (w 0x197c05e88b51532 0x268603685e500f6 0x295c54cc4c10ad1 0x2843f286710cd6) (w 0x268603d89a10cae 0x11d423b87ad0ccd 0x19bc1ce82030a3e 0x2a8a552c65f0ad6))) (q (q (w 0x19c420888b5135e 0x2a9433180df0732 0x2f44d086370cd6 0x179403d865f002a) (w 0xc4c32e49a180da 0x26864d086589547 0x2a8e16182c71545 0xf54552c3ef0ce1)) (q (w 0x182433086691546 0x63404d80a102a2 0x159c32c87630f36 0x4c00a89a10ac2) (w 0x27924d0c097116a 0x22d432c866b0026 0x27a421249a19342 0x136c52b858e93cb)))))) (q (q (q (q (q (w 0x1ec4331866b0ce2 0x3943048657047a 0x22d44d080c90cb2 0x1ec433189e50b86) (w 0x3240728609019a 0x2842e188b51342 0xa741ef831289b7 0x104432f858f9212)) (q (w 0x1ec433184db1106 0x136e2e188b51342 0xa741c5835d0eed 0x2a4433849e99212) (w 0x19944f4865f0732 0x32407485e5019a 0x1ec43318661081e 0xc744f24a91916a))) (q (q (w 0x334548865d0cd6 0x198420780e50c12 0x3243d8866309b6 0x136e2e188b51342) (w 0x19c419d8a5707a5 0xe3c1cc865f0712 0x198c07485e5012e 0x3943048aa50f62)) (q (w 0x170c45a89a10192 0x3943048aa50846 0x3342e187b10cc6 0x279645a89a10192) (w 0x279433080a114e5 0x196426d80e50c12 0x268406480cd0b86 0x27a432f44db916a)))) (q (q (q (w 0x198c26d88830822 0x19942e189a10f62 0x26c32b44db916a 0x27724d0ca490c12) (w 0x11fc25949dd8732 0x12ec47149e588fa 0x29ce03d89e891c7 0x19c40508a490cad)) (q (w 0x196426d866b033e 0x2a8e0cf82689523 0x3c45254ab38492 0x1564257866902a2) (w 0x9240518ab30ec6 0x295c04b80a5154a 0x196426d866b0ce2 0x19c44d08a910cc2))) (q (q (w 0x196426d866b033e 0x24a453987e4814b 0x22d43328a91014a 0x1f9606d8658814b) (w 0x3243f2806d0bc9 0x22d426d80a5019a 0xe642088426814b 0x19744f584228fcb)) (q (w 0x5406683150622 0x104403685e50732 0x31c065807b0cbe 0xe6421388b5014a) (w 0x31c066806d0bca 0x32c03d865f0822 0x9b24d0c8b5014a 0x18241248203033e))))) (q (q (q (q (w 0x19c4337866b0b86 0x198c2b580ed01ce 0x32c03685e51342 0x22d405280c7019a) (w 0x14dc32b48b58cb2 0x15c629985709343 0x6324f5c19704d1 0x292e09284730942)) (q (w 0x295e2018401050d 0x64e0c8819301f9 0xf9a539c2d10ea1 0x70c11b4a918142) (w 0x3c2384aa5846a 0x2b161f68a409567 0xd9e1b3835d09e9 0x8d2563c03f0315))) (q (q (w 0x6545244ad582a2 0x2bc6222836695cb 0x63257cc35d0695 0x21dc0c64afb802e) (w 0x39c06348778316 0xc42586c09b15fb 0xba416d4b0f809e 0x129417682d69623)) (q (w 0x42a58ac4ab1627 0x2c02e4b178cca 0x10862af84209633 0x29e6556844514f1) (w 0x2bc44da82bb050d 0x143427b4af1888a 0x441c54b1b835e 0x61a58fc0c9163b)))) (q (q (q (w 0xca590c189001e 0x2ce05980b502e2 0x1c0205ac2c707a9 0x14dc298867d0362) (w 0x7b4295838a82e3 0x2c962b382669647 0x236046813b0045 0xd96143836507c5)) (q (w 0x11ca593c19f09c5 0x1dfc238487990f2 0x86e0fb821a8eff 0x2ca619d855f09dd) (w 0x1a5a595c97503dd 0x221c0c5818f1492 0x334050867d11ea 0x1f6c432807b0192))) (q (q (w 0x25743ba4b2d8092 0x3340c58b2f831e 0x2cbe0668b2e9663 0x2cce59788a70311) (w 0x220459881211106 0x1ec0648b2d0692 0x28404e867d0c2e 0x12443287db012e)) (q (w 0x2cd60fb8266965b 0x2cb44eb4b378ace 0x942596c0490fb6 0x8f459b4b398386) (w 0x2cf60fb81da9677 0x33459fcb370ee9 0x284065806d0be6 0x22d25a0c0490cfa))))))) (q (q (q (q (q (q (w 0x2840658b4100f2 0x17ca5a0c67d0092 0x1f40388663166e 0x2d043d089e9019a) (w 0x1dd459680490df2 0x1ec37c89e89683 0x22d25a1cb2d0092 0x69c2f98079167a)) (q (w 0x32c119806900da 0x8e45a187a10142 0x19f402485671682 0xb241c54b418eea) (w 0x28403d87a09687 0x2d0433e80c9018e 0xd7c5844b418092 0x2c2615883e707ca))) (q (q (w 0x4c467889b10ed 0x1245a2c07b002a 0x2d1e5a0821f165a 0x13f427a81c70365) (w 0x111c59987011693 0x198c46782d507be 0x2cc40928121002e 0x32404b809d0c2e)) (q (w 0x2cb40248b470196 0x6225a3cb41043e 0x2c441884b2f965e 0xc425a5c8cf1623) (w 0x242446787c58f8a 0x12437c8b4d853a 0x2d145a387a1165a 0x1245968b41043e)))) (q (q (q (w 0x2d064bc87da965b 0xd2427e4b478092 0x13d40e384fc969f 0x6cc27e41c78692) (w 0x22025a8c349038e 0x2cc447a83491666 0x28433b8097168e 0x1ec065809d0c22)) (q (w 0x219402484110d7a 0x2cf2599cb2d0826 0x246c1b24b3d8ace 0x2d4e0cf8a4886cb) (w 0x2cfe11a8239167d 0x19dc30881211661 0x104c050809d017e 0x220c5a38865165a))) (q (q (w 0x1243d94b479666 0x1af45998883168e 0x2cce59684110826 0x26425a3c12303d9) (w 0x99a5aacb33009e 0x1d4a5abc56710f6 0x172c36e87751126 0x26f4188818b00b2)) (q (w 0x1ec00a801300da 0x31c06580cd16aa 0x2ccc0278b2d0822 0x13f444686de9127) (w 0x5040ab81050366 0xf7c2238b2f0cbe 0x5c09288cf05aa 0x200c3098b310242))))) (q (q (q (q (w 0x27404b8b2d0822 0x224c0508b450192 0x233a446cb33009e 0x223414e890907be) (w 0x13c44980a1168a 0x1ec5a6488d9666 0x159c5154893809e 0x2cbe2b38874937b)) (q (w 0x223437488930da1 0x2cb4208840f1666 0x1ec45c80c8911b 0x37c51548b98f42) (w 0x2cc606f85f0965b 0x2572599c0d11675 0x2d160ca895d81aa 0xa74484835d0715))) (q (q (w 0x2d561b18090969b 0x25225acc0db0ea5 0x17ca4a4c19501b6 0x9a25adc06d1666) (w 0x2d6c0644b5d8ace 0x27433e86170096 0x28dc33188b90142 0x7bc4414a7f94fe)) (q (w 0x173a5adc1a70352 0x19f430b803d168a 0x223432280a1013a 0x2d8603d80c496bf) (w 0x29fc3ed8b4116be 0x2aa42514a7f9172 0x29fc34b4aa98956 0x254c54b84aa94ff)))) (q (q (q (w 0x18fc2af81410286 0x2a5e4408413111a 0x2a5c45981990d91 0xf7c1a4888116b6) (w 0x442e4838d0676 0x30c33b803d001e 0x1af401b88b90142 0x104c446863f0822)) (q (w 0x22ce00680c514fe 0x22ca54bc29b08e5 0x2d0606488b38096 0x25c050858b1005) (w 0xb5436d80c70dc6 0x1f6c45988b90626 0x29fc208888d0c82 0x2d7c4c6861296bf))) (q (q (w 0x104445988b9002a 0x2c2418748b394fe 0x22cc5a048b98626 0x1a5a459cb4100f6) (w 0x29fe4468645032e 0x27a2584c43b08c9 0x163c45980bd0fce 0x137a2c7c8b3017a)) (q (w 0x1d408947e788ea 0x65c515407584de 0x275a5a0c5670227 0x2a24383458f8b1e) (w 0x2cf25afc45508ae 0x2bc3ba8233034e 0x2cfe0668b3e815f 0xa6c47387c512fd)))))) (q (q (q (w 0x118e08784628f8b 0x25fe36184130df1 0x1d325b1c18f1491 0x1d3645980cd0ace) (w 0x27430b80a10cfa 0xa8445d4b6590ca 0x2554086810f0032 0x1dd25b3c88d0b1e)) (q (w 0x163c0658a7f16ca 0x228c3ba4b658dfe 0x3340f681f116d3 0xe40bf4b6b9166) (w 0x254c2c586ce96db 0x162e209888d12aa 0xd24224888d1552 0x19dc5b5812711ea))) (w 0x23d41ef88650826 0x28433b809716d6 0x2745b284130c22 0x2dae2c788650196))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,247615514129579597174357114890),(19,6693467548053696636604553487810630),(21,95663820357678),(49,616567287988934789903635087562),(58,30226318708691662164000839),(70,977391082718494857),(82,12215083062),(87,4482875560646769106649696996368406),(89,66498447071048940483936400),(90,36876185524866912287842330),(120,7489927584763838423066),(123,1324114368627277863),(125,194621209395299),(126,14905419600110310195234),(136,1324087980348211239),(137,34154552760096273048272921),(162,2028384577127457100133599765872650),(163,10994736874783114616842),(164,10994736881380184383498),(184,8264965602168368226400),(201,122105197422654854925770786),(218,1089973926376063130),(227,1094498968963571893),(268,136351858475160),(269,28714386540300845317300241),(288,563016481123033141),(317,123616834470152191827386402),(326,194621209362531),(327,36875816589984887199735834),(328,37783101264018663117398033),(332,9150625516330956406934),(339,1094498417932353582),(352,4243174525351855054870),(354,3948026620171965292614),(356,133055538471123),(357,3579091736498885025817),(358,127008023134391),(368,4058707085713667104838),(396,3579091737048439660576),(405,8006855317922267128010),(407,9150625517433354133702),(412,4612235521360111566877),(414,1026944424662892697),(416,100616052613262),(434,8412701705241055789210),(435,133605831155925),(442,309521584070567438007627341874),(450,133603213639863),(470,1026940026482163865),(475,86321998733454),(479,972886933268275348),(480,36876296263881448235851818),(483,1117015867454570701),(510,1026942225773822109),(511,14698152093),(515,123160135155868),(516,4169401061505165950993),(526,118761685827751),(528,553996086655254608),(543,194620672491619),(544,12282306713),(545,563003285842771994),(547,15705358563),(548,16242229475),(549,16242262243),(550,4612231016109069262889),(553,13724918087124272185396),(561,4058752127206894788655),(572,1121523315976560841),(576,13282196222757367775272),(579,128108541313192),(580,136355079848104),(589,1058460275534569670),(601,20771479616325677961960456857401491490),(604,15906472108),(615,1067478470241165512),(616,563016481593065532),(621,100065960443920),(644,562985691509096496),(647,134706416484532),(648,136355885252788),(658,75264598406563314047271062),(678,4464404833901572464657),(695,1751936541212688394),(696,563012083009683516),(697,15089887040847405711394),(698,14315123789751604543522),(699,14499591230488700059682),(700,14647165183078376472610),(701,3187043),(702,133606032556210),(703,3186983),(705,123709353738286),(707,3350827),(709,579423645831951847649525866522),(710,282281160255261593010564563010),(711,1008924527923675231),(712,127008761307319),(713,14942313105852063088706),(714,15052993570294320398402),(715,127007553347729),(716,9187573052624927908041),(717,129207314809039),(718,8929206035155875651785),(721,508960089509019662),(722,7969822202790015082644),(723,118211594076303),(724,7489941095562720534610),(726,544999332425162777),(727,13318999609771288756258),(728,1022377595532795942),(729,170161456621576387110593497139729249402946),(731,114363102478407),(732,1099011914909237331),(733,1040451374918820039),(788,20771641895413477735266988153133924386),(803,111611974123661),(922,1094495120471548102),(923,95665095319569),(924,95667176218673),(925,508960089509019718),(926,126457662546031),(927,125359158403281),(928,113813011112078),(929,1026938926232289433),(930,7895990143215137570841),(931,15436464239),(932,2398355983548618637329),(933,4058747620858488348719),(934,8264569222724567040029),(935,1117015863091658841),(936,932357836364963985),(937,4169392038360845123601),(938,102816283074587),(939,1094503917638443206),(940,118761685827727),(941,118761685909711),(942,8670978614974707408959),(943,981863339888590894),(944,544999334170386520),(945,100067235602495),(946,4464404833901572522009),(947,495447642164674619),(948,114363102445735),(949,544971292731129894),(950,752161617890566242),(951,118211594543306),(952,1058466873409683663),(953,9150625517433353994438),(954,778304),(955,8412692695292820635790),(956,1026937277300465809),(957,13960339658),(958,13355974798),(959,69822771741057691754823728),(960,1058448728514674830),(961,1058448729051619470),(962,33249260347934903160397866),(963,1094477526137757846),(964,101167352111254),(965,127558852665510),(966,4169256928722756689952),(967,279807698138857391678005043242),(968,702623118883528763),(969,544999333096513592),(970,4464634545523806445655),(971,133605831188693),(972,95661807099963),(973,102266795728959),(974,15435948139),(975,8043744274976428793936),(976,123159933796447),(977,1040440377856114857),(978,33249407921889691860066318),(979,102266258858047),(980,436897548205604886),(981,36574175502948083540893744),(982,127558852591791),(983,1013423728900579470),(984,123705125642382),(985,118209782169742),(986,747680009636225049),(987,136355885252793),(988,34156212980577554080808998),(989,4464621033075656671270),(990,544997684231733304),(991,102266998014131),(992,4612113896130075885600),(993,7490080713748104462364),(994,8523422700980246069390),(995,1044962122311065775),(996,123709487784078),(997,113811198836890),(998,100065155334207),(999,292766965087731744),(1000,119859250683962),(1001,5719040153687721467986),(1002,8412728729038447321295),(1003,1040449725382910154),(1004,119861129502799),(1005,123159665295455),(1006,4612194985665601798224),(1007,1008923975952883758),(1008,1026944424327389391),(1009,1013426478417297472),(1010,436896997979717657),(1011,1049400842967154736),(1012,1117010367546572857),(1013,1040432131183337622),(1014,9150593984536427307062),(1015,1117015859333111863),(1016,1117015865104793657),(1017,113811266068650),(1018,120407060496417),(1019,963869287847886934),(1020,14315123807345938333762),(1021,98967590600828),(1022,13825335360),(1023,16309330098),(1024,120409073827982),(1025,1008923976758190138),(1026,95661807099959),(1027,1062978718233223343),(1028,123157516910655),(1029,113811198787734),(1030,1094504467595583658),(1031,8670983144970466771151),(1032,37782879889577884168896591),(1033,36876480672772091640733722),(1034,1044962120432017583),(1035,1040432130981970062),(1036,85766269542459),(1037,563013182722654270),(1038,123702105399360),(1039,783712101432008750),(1040,113257147269167),(1041,113261375512640),(1042,121508115734677),(1043,116560246309013),(1044,16309330130),(1045,15704383591),(1046,1008921229120831632),(1047,8265118739953760731278),(1048,15704899695),(1049,103916332564659),(1050,1008926173768187997),(1051,129206173802669),(1052,15906513068),(1053,123159598211216),(1054,563016481593032760),(1055,3210012722792375828505),(1056,127007553347726),(1057,4611978786491785805853),(1058,2535603294400330632715353228902465),(1059,120406858686539),(1060,37783433377478385054007338),(1061,101167352135833),(1062,37783396483988588099002448),(1063,86321998798998),(1064,118208037339289),(1065,136351858475181),(1066,7933032288087505485960),(1067,8486484158686758821927),(1068,4612235521361185693788),(1069,4501528034770401321015),(1070,1008927826794651804),(1071,102816753819802),(1072,120409073909902),(1073,6309281903255692296206),(1074,123159933730911),(1075,36574175471427834958241839),(1076,842258352066740240),(1077,752161617823416390),(1078,1117021357562339383),(1079,33247858395380902785064974),(1080,114363102060686),(1081,4612235524110098776114),(1082,2398355982998258786326),(1083,1053944579131490446),(1084,69823804902812966394978326),(1085,1116976274834137143),(1086,36876480744837932821069866),(1087,1058470170937868475),(1088,1089994268951330911),(1089,1008919578443243574),(1090,1117015866715603039),(1091,123159127752799),(1092,120960977617083),(1093,13355925646),(1094,15033819231),(1095,3800457151388492054542),(1096,995364245313847404),(1097,125358755668143),(1098,13892845718),(1099,1058466322848465038),(1100,33249260347934903160397838),(1101,1058469072097337439),(1102,4464404833902042415136),(1103,109413219557518),(1104,2398355985198490058781),(1105,3505174140419945267229),(1106,4243030392569445408806),(1107,6309304439396576452634),(1108,5276264235128024588330),(1109,4501523521823851372599),(1110,103915594293390),(1111,96218677321870),(1112,1094495670428672202),(1113,15033696351),(1114,1490998),(1115,1008919578711679034),(1116,8412701699742960402574),(1117,1035951073422786655),(1118,9150593980132542062647),(1119,927808051544481870),(1120,1058466323049865370),(1121,8523287566047618203704),(1122,113809050566702),(1123,95667175825457),(1124,544992735355404313),(1125,79169199677487),(1126,13893189830),(1127,113813011087535),(1128,125908712800351),(1129,15906472107),(1130,4612235493320014839850),(1131,1013423728900710542),(1132,1116927895785627673),(1133,11208441998),(1134,13892903066),(1135,986404330495197326),(1136,123709621977230),(1137,563012083009585200),(1138,123709487792271),(1139,1040449725315760270),(1140,1013430326440575130),(1141,8412728729038447345864),(1142,1058469622188753101),(1143,702630265642000443),(1144,544999334170386488),(1145,118211594215574),(1146,14430126247),(1147,1026942225639637192),(1148,114363102478511),(1149,9597206592),(1150,123709085106318),(1151,118761685573782),(1152,99517681959056),(1153,945864783465988160),(1154,1026944424662982860),(1155,4612109407376003186762),(1156,118211594543254),(1157,100617260548239),(1158,8302016720153049481358),(1159,4612235524110098907218),(1160,8486047271589618647096),(1161,569489294552019764384471973930),(1162,1026942225236975816),(1163,1116994424494465176),(1164,6457135137304368775310),(1165,120410617782426),(1166,563016481593163832),(1167,1026944424931451080),(1168,1117012568180719711),(1169,1053968764360220736),(1170,123709890445454),(1171,7969961829225159319755),(1172,981897980679020598),(1173,4464621033075992485936),(1174,508963938873507888),(1175,16710893632),(1176,8375371309099063795786),(1177,981897978665754648),(1178,134156726853683),(1179,1094477526070509718),(1180,119861130412127),(1181,4464621033075656753200),(1182,125908444364895),(1183,1094477526070542490),(1184,2028448957264014187371642338213922),(1185,963883579619401744),(1186,963883581632667694),(1187,117661569515615),(1188,3505174138770073788433),(1189,1035947775424774239),(1190,114363102134414),(1191,981902376712265752),(1192,119861129642079),(1193,1053965471932301407),(1194,1008919577906372654),(1195,1094495120471548054),(1196,133605831123122),(1197,1094498968963555482),(1198,292766414593564689),(1199,1058466322915647686),(1200,71032804631087402479902918),(1201,74962366992199753001402566),(1202,765691111020175409),(1203,66196141802114401211973664),(1204,1094498968359362743),(1205,133056142303399),(1206,127007620407462),(1207,8634067138824709456076),(1208,120409141239986),(1209,824256049930616982),(1210,806211411226935378),(1211,563012083009732682),(1212,14429716622),(1213,3579091737048439324689),(1214,4464634545524208762929),(1215,125909115453535),(1216,436897547735916576),(1217,549490836887814191),(1218,36876185524866912287866959),(1219,13892796566),(1220,118761685901462),(1221,84122707042446),(1222,120407261945998),(1223,1099011914909311159),(1224,12282183822),(1225,614082943436801837508812193824),(1226,3579091736498079719449),(1227,7785440296906305273947),(1228,113812004118673),(1229,1013405584474882064),(1230,3579091738698310746141),(1231,8375664079363223412878),(1232,837769594638655542),(1233,73450951463264434129682638),(1234,3800452665933491200022),(1235,1058466323519676623),(1236,4612122919274195189789),(1237,1121529911972421813),(1238,783679667718283310),(1239,563003285842886688),(1240,563010432869580859),(1241,2398355985748245848089),(1242,15571149026),(1243,37783433291899544558346266),(1244,127558852665527),(1245,4464621033075656900678),(1246,3505174138220385140761),(1247,563016481593196636),(1248,1022377595532795974),(1249,941305654743367712),(1250,563010432869818430),(1251,4612194985665400266829),(1252,114363102470286),(1253,968369587530244159),(1254,9150679560628882538706),(1255,121510465020114),(1256,282282369181081190045405478946),(1257,16617155289764583561958767352223170594),(1258,3468402267055859392541),(1259,14429667470),(1260,102266258841646),(1261,37783433278372801751171101),(1262,436899747228549145),(1263,10067492897),(1264,14497276114),(1265,534855082416361340200658010191),(1266,20771641885508748347590385332159676450),(1267,127005942538390),(1268,1026938926433222798),(1269,4169256928723025125408),(1270,4169256928723025199145),(1271,103915862737067),(1272,986383986308161599),(1273,128655545450667),(1274,10738647185),(1275,109413756493990),(1276,13356171447),(1277,4169459615997507526704),(1278,14429716625),(1279,34760417766588171598618703),(1280,101167352135847),(1281,12349530290),(1282,4169428084752130891850),(1283,1053942376617959478),(1284,129206576603341),(1285,120410483581133),(1286,1094493471136768183),(1287,109413689344166),(1288,15503999081),(1289,1044962122311065769),(1290,127008761307302),(1291,4612122919274396909600),(1292,10738671758),(1293,563010433071145022),(1294,7674566194725924225164),(1295,8670996659067816632520),(1296,1049465172316979367),(1297,8634067138824441004186),(1298,1058448728716075162),(1299,1040450275608510671),(1300,123709488275666),(1301,2398355982998929932313),(1302,3505174140419945242649),(1303,1094473127419191359),(1304,1310874),(1305,12550668445),(1306,12282232974),(1307,13893034144),(1308,508966138500931664),(1309,13892845721),(1310,13892821145),(1311,8707921672962785788108),(1312,4501442453732627988506),(1313,1053945129088696474),(1314,463043376393134016744292761661),(1315,3793251340320281355636386915115090),(1316,562985691509030944),(1317,8671010157771131052174),(1318,4612194984015730270287),(1319,481936843282702398),(1320,96768768532622),(1321,113809990828177),(1322,8634058125577939419334),(1323,1026944424931295389),(1324,136354945843383),(1325,8375384821547146109007),(1326,4611978786491248934941),(1327,127007486197902),(1328,134156727500883),(1329,1013428126947156118),(1330,990912328639324365),(1331,1094503917571096746),(1332,36875705900513246224801821),(1333,1012672734756945604285477224482),(1334,4612194984016132833359),(1335,133605361385687),(1336,15503909074),(1337,1058459725644292241),(1338,4612235521359776063517),(1339,36574175435380891769315345),(1340,1094503917571113162),(1341,12282232986),(1342,1058470171944542412),(1343,1008868445381189681),(1344,4464621029226359300121),(1345,517974436596113470),(1346,549501283255050302),(1347,810743601982406702),(1348,1044962122311327951),(1349,1121529913046376658),(1350,4612231017211802476632),(1351,1058466873409659034),(1352,120410617757883),(1353,4243174525351855054918),(1354,118761685926041),(1355,1040455773166624934),(1356,549501283254911023),(1357,833201669352587296),(1358,113813010702478),(1359,1013424829016653966),(1360,9150404751430072582169),(1361,4169256928723025002513),(1362,102816485294234),(1363,725132872629583952),(1364,1058470170803519662),(1365,74962366992199753001500882),(1366,1094504467595583690),(1367,797172872199495712),(1368,972895730301067417),(1369,127558852591759),(1370,1094477526137757862),(1371,614082943436801837508006887456),(1372,10738679953),(1373,1040455773233799366),(1374,1040450275608510665),(1375,127008090284182),(1376,1393962652810086960464033542832548501860614178),(1377,37783433413509931254767708),(1378,4501442453182267760666),(1379,96768768655505),(1380,127008761258150),(1381,4169401061505166336032),(1382,833201669352685600),(1383,33249408066022474269712398),(1384,1026938926769209543),(1385,1117027411990864050),(1386,1058449279075868826),(1387,4612122919273658318877),(1388,129207784677578),(1389,2150183021712667094620374800023562),(1390,15503917271),(1391,14497276102),(1392,4169401061505434771488),(1393,118761685852310),(1394,4611978784841914384401),(1395,10738679823),(1396,1089973376687325334),(1397,133056410632375),(1398,1121521666105204940),(1399,8670987640872774353070),(1400,8966176092744169758924),(1401,127008090284215),(1402,1121521666105114777),(1403,8929215044004330766538),(1404,119861331804371),(1405,109413152407694),(1406,123705595478158),(1407,133606435258599),(1408,4612194984016132972623),(1409,130306826453197),(1410,127005942538393),(1411,66499000446331959068418146),(1412,1022377595465416742),(1413,1094478076094898330),(1414,123707608768654),(1415,114363102445743),(1416,8634058125027915120782),(1417,8670987648019868508330),(1418,1058470171877425322),(1419,819754099772031030),(1420,7674741838959682371724),(1421,1121529913046163637),(1422,118761685434511),(1423,118761685516438),(1424,11812593834),(1425,9187446931491174793366),(1426,427877702755090464),(1427,4169459613797343305745),(1428,950322749871218738),(1429,55314481242008778347135058),(1430,3578961118363983937561),(1431,3505174138219713994774),(1432,8043465016613079097377),(1433,3505174140419878133785),(1434,2398355985748178763801),(1435,3505174140969633972249),(1436,103915862720668),(1437,28714386558319641873326105),(1438,3505174138220519301142),(1439,56523554685133183942844441),(1440,34155659578251494503481369),(1441,8929206034605851328662),(1442,292766414526455825),(1443,1040432681274695830),(1444,1094498968359354550),(1445,8634058125027579388046),(1446,118211795869846),(1447,1094498968963571890),(1448,8966135553749580988598),(1449,4612194960923368357905),(1450,65289853522526062886723734),(1451,74959009054183119290556448),(1452,4169392038360845066257),(1453,554659403404555152201276153907),(1454,427877702755024928),(1455,125908511481958),(1456,14429716634),(1457,797205857883873312),(1458,8265109701414666109023),(1459,554662122897317457506066685991),(1460,427874403951575069),(1461,8265109719557145215071),(1462,33248374904215516744040465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dbe44288bd0f79 0x2c0c16988a70951 0x22042248b6f15da 0xe3c33b897f10ca) (w 0x2d42453c58f1176 0x162c5b388a71612 0xa24150800b1176 0x18442b1838d0712)) (q (w 0x2dac33b88830d92 0x25c43280a1013a 0x163c5b284130196 0xd242248aa8914f) (w 0x25c04e86110b16 0x104c33b88a707be 0x219406580a116ca 0x162e22e888d0b1e))) (q (q (w 0x22cc06688bd16d1 0x104c33b809d0c22 0x220c43280a116ca 0x229e2c780cb16d6) (w 0x220c45980cd1675 0x229c1dc85ed0eea 0x2dac2c588bb157e 0x2d9420986770c22)) (q (w 0x219406580a1013a 0x14ba2c5c07b0b1e 0x8fc3ba458f890e 0x157c2b38222914f) (w 0x229c44689550286 0x229c0078b5a914f 0x229e459858b0182 0x13ba447c88f1105)))) (q (q (q (w 0x169a24cc499108e 0x162c45980c11652 0x211e44088bb087a 0x22dc42381a71485) (w 0x2fc4468881114e 0x122c44388b30b16 0xdc0f7888e908f 0x50445d888d12aa)) (q (w 0x22cc2c580c1001e 0x255401b888e914f 0x223e2c588bb111a 0x42c106883d1109) (w 0x223c0f681ab03e2 0x441c5838f114e 0x25fc0a0814f001e 0x211c4a988871102))) (q (q (w 0x22cc06085a70692 0x12a2442c8650b16 0x12a616983e505ee 0x1294443c1730971) (w 0x2fc44282350952 0xd2442389530892 0x162c45980c10b4e 0x2bb458e488590ca)) (q (w 0x112442389530952 0x169c4bf80bf0692 0x22cc2c580c110ca 0x6a445e81d88953) (w 0x22344aa8567021e 0x211e0078ae883b3 0x43c0ec88630951 0x221445b88471106))))) (q (q (q (q (w 0x255401b85630ace 0xd2444088bb111a 0x162c45980c10b4e 0x4423941d990ca) (w 0x5f2431c00f0953 0x149c2b64865832e 0x2afc008800f08e2 0x22cc2c580c103b2)) (q (w 0x1f7a060c58b0096 0x2b920ecc0c1111a 0x1dd40ec88b3019a 0x104406088030dc6) (w 0x1f7e00a84728b17 0x220616a88e30db5 0x17bc18680af10b9 0xf941af806d002a))) (q (q (w 0x1f6c459888107ce 0x1e8405080cb00d2 0x30432f80c10dc6 0x162c05080cb00f2) (w 0x66420880c10f42 0x1f6c025832703b2 0x65c3a640af8182 0x226c45c458b83b2)) (q (w 0x1e432f474d8fb6 0x19e405080cb1682 0x1dd42f786130b16 0x172c02280e901ca) (w 0x1f6c45980cd015e 0x10440ec80c10f42 0x3043a687a0815f 0x8fc05787048b17)))) (q (q (q (w 0xb0c24b474d8eea 0x22060d4837490bb 0x1f3a441c1411151 0x22cc06680af14fe) (w 0x12c3ed474d8e9a 0x1d343ba48858182 0x223e03c81ec8e9b 0x200c05087db11ba)) (q (w 0x226e06087a10e9a 0x261a453c35f0699 0x1e8405087db03c6 0x162c0aa47db8182) (w 0x5040b2817d006e 0x226c3ed8233046e 0x76444685630ace 0x2840578a7f0df2))) (q (q (w 0x3043d0874d1006 0x2844f9823683b3 0x1b459f85f28fb7 0x22cc44687db0456) (w 0x1be42c581d90cc6 0x28444280cb015e 0x3043d0874d1006 0x17cc59e87748b17)) (q (w 0x162c11981a700da 0x198c44280cb00d2 0x1d3440180a103b2 0x2be06087a1015e) (w 0x30436e84110dfd 0x43c37d40af815e 0x173410d894e8183 0x33407680eb0eea)))))) (q (q (q (q (q (w 0x26f20ecc415015e 0x28ec2f8421b81b6 0x76420a89390436 0x162e0228a188437) (w 0x162c4a7806b165d 0x105449c821b0b9a 0x65c4a841d983b2 0x76620a869503b2)) (q (w 0x158c3bf829f1271 0xcc42e68199062a 0x24e40578951082a 0x764086810f1296) (w 0x162e02588408437 0x43c4a589390436 0x65413441d983b2 0x1d3646b80ae8437))) (q (q (w 0x12c00980170192 0x24e40ec8661111e 0x10f424a41d9882a 0x1e863a485cc8eff) (w 0x1f6e37885010de9 0x862401ca371271 0x24e4057856b1476 0x1dd2401c80303b2)) (q (w 0x200c06680ed0f42 0x2bc2b381d903e2 0x15ac05741d9882a 0x200e06a8b528f43) (w 0x253a442c1f90a11 0x15ac37985670a9a 0xcc42e68775033e 0x24e40578951082a)))) (q (q (q (w 0x10543af80c900da 0x32443881d90fb2 0x7643ec84150ebe 0x210c37a41d99272) (w 0x210a2a6c4150ace 0x1f660fb875f8ace 0x634446c22f03dd 0x153410186f29137)) (q (w 0x33420a80af0ad6 0x1dd420a80e70c2a 0x2bc0ec80eb129e 0x15362b3876483b3) (w 0x12aa3b2c43d09d5 0x2c9a454c4a505da 0x138a459c4bf0642 0x201432c48b78642))) (q (q (w 0x26bc37f48058ec6 0x1a5245dc72d0dde 0x30433148bd935e 0x252e12486168183) (w 0x312474c2d311d1 0x130450d49518136 0x12ac1ef82d692a7 0x8d216bc22f1152)) (q (w 0x221e45484a5110e 0xa3e2b38561051d 0x42a4aac7110215 0x124064497f8d02) (w 0xf524f9c06d137b 0x290253fc5670ac2 0xb1c1474ae5867e 0x2ca60a58b20964f))))) (q (q (q (q (w 0xd3a597c33f09d9 0x238a59dc3db06be 0xfbc2b84b3d8642 0x52c0854b3f8492) (w 0x42a5a8c69b1683 0x1cc0f74b5b8d36 0x1eda5b3c12116cb 0x1a8c3dbc4f712b2)) (q (w 0x2dae024818a96d3 0x1a825b7c3eb0ae1 0x6843e685c7167a 0x2d440c3818d031e) (w 0x964339880516b6 0x2dac4024b518cb2 0x16e43514b71826a 0x1a4c1cb8a931482))) (q (q (w 0xa24593869110aa 0x3ac04386970032 0x1a5430683ef1432 0x158404b80a10136) (w 0x73424584470ace 0x70410886a500da 0x9643398b7116a2 0x12403680cb0cb2)) (q (w 0x14043b24087900a 0x12406545b98d46 0x215618f879e8ecb 0x16e25a8c31f0849) (w 0x18ec12d8673126e 0x1bc2b087650b73 0x24dc27686a296e3 0xfac1e944ed8ac2)))) (q (q (q (w 0x13b457483490d2a 0xe5c3498a950676 0x1bc2b38561071e 0x2dc65b8851d012e) (w 0x3a430682910b8d 0x1a8406480cd01c6 0x19cc12d863b0092 0x2dc428086a3126e)) (q (w 0x16e2148c06f0ace 0x3222dcc5610092 0x2dce54a8b718116 0x1a5419d833f0d26) (w 0x24dc05084ed0d46 0x3ac34b4b7580de 0x69c2dc82910192 0x83c03786a516ca))) (q (q (w 0x21e34e81f1010e 0x1a8c28981e10f6d 0x7043db42918a02 0x14043518291042e) (w 0x21c098848b088e 0x2c9c34842918a26 0x183434b86951696 0x38c07580970142)) (q (w 0x12424589f30196 0x96400b867300da 0x21c2dcc8050cb2 0x1594145846496cb) (w 0x2dde2b084e888cb 0x1a4c5bb833b11e9 0x43434e843d08ca 0x2d940f0851316d2))))))) (q (q (q (q (q (q (w 0x122c2238291010e 0x2a543c9869288cb 0x7c4075808b0d2e 0x3c3e980ca8f27) (w 0x1e4c306833b07de 0x1194348889501c6 0x2d9403785670ac2 0x18ea148c291010e)) (q (w 0x284339825b0242 0x1a54007806f0196 0xa460438b650522 0xa44352820f0b71) (w 0x78410b4087810e 0x2012148c1310382 0x2b3a232c127024a 0x16e62b38565063e))) (q (q (w 0x19ca3c9c465010d 0xa7c00c4acf8f32 0x1a444e1858a96cb 0xfd45a883f50ace) (w 0x3ac30685c70d2e 0x159c06680e301d2 0x112c25449c3810e 0x21c3c9848b126e)) (q (w 0x12a60248804810f 0x18ea043c673010e 0x21e043825b0092 0x2864043806f0951) (w 0x69c5ba40879386 0x1a8c28080cb03de 0x18ec12d8673126e 0x1e4e402820f0d4a)))) (q (q (q (w 0x159c2b080f1106d 0x26c34a860d07de 0x8dc11880970142 0x2d6c0a7879303c2) (w 0x96c339820b040e 0x21c34f88050c76 0xcec19f890281e3 0x28427686950022)) (q (w 0x7bc0d389370d46 0x3ac19c869689db 0x183411c8561018a 0x14042768235049a) (w 0x83c35289370d46 0x1a7c0a780f1001e 0x82c1038b5b010e 0x18ec12d8673100a))) (q (q (w 0x96e222847281e3 0x1a4a19cc04901e1 0x11b2276c69d0516 0xce40654793888a) (w 0x96410386588673 0x4d4481c67316b6 0x6340c58151029a 0x129423b85b09387)) (q (w 0x81c5ad816f0d42 0x434043869f0aca 0x60c232869d0262 0x8c43394a1981e2) (w 0x196410b82590392 0x4c407881831432 0x240a10bc2910d4a 0x1832481c151029a))))) (q (q (q (q (w 0x26c1618695136e 0x5bc33984a70142 0x84432c8b5b04b2 0x159c2b08217041e) (w 0x240c0c48339012e 0x21c34f89c30262 0x1b4078804901e2 0x3c60e48230810f)) (q (w 0x85e09a8131030d 0x63219cc0e913e9 0x12443b49038092 0x270e2b08ae4936f) (w 0x1a9a50cc35f0695 0x53443b4087810e 0x22b411a4ae5831a 0x159c55b4b698296))) (q (q (w 0x3342b3856513c6 0x18fc0758645063e 0x31407485c10096 0x95c10780c50116) (w 0x278e0658765010e 0x21c4f187650ec5 0x704078476380da 0x278e19d8a4081e3)) (q (w 0x21c12a80a50ec5 0x4d40988184814b 0xc7c19386c8956f 0xfac1f6862696eb) (w 0x2de6090818c96ef 0x3ac0644b7b814a 0x2dee0248b7a96fb 0x23c1c7883d0ca9)))) (q (q (q (w 0x194c0f8858300ce 0x278c2d34b7f8ca2 0x19141f689c30c82 0x3c49b865116fe) (w 0x25c2b080bf000a 0x294107806f040e 0x26c30389f10c86 0x21c12b87630f4e)) (q (w 0x1bc5b94b8196f6 0x159c19d899316e7 0x27c432183ed041e 0x1bc5be864501b2) (w 0x1e9c04d8607014a 0x290404382570ec6 0x264e5be864507da 0x190c04d86071702))) (q (q (w 0x15845bd89f10f4e 0x1d8c04b808704ae 0x2de24f8c0a500de 0xfb44e14b7b8092) (w 0x1be437487111387 0x42c49b8b7d0c36 0x2a1c03781210092 0x25fc050809b04ae)) (q (w 0x2e0604b82530fee 0x1bc04b85611325 0x26c30380a10c86 0x27c45c0814b04ae) (w 0x1d8c05282070416 0x2dfc3224993810e 0x3c31f8937164e 0x264c05f804b000a)))))) (q (q (q (q (q (w 0x52c32186070c9a 0x95c050809b029e 0x27c45c0806f012e 0x294103820f0416) (w 0x2daa4c9c0870ec6 0x264c3d38b7f8242 0x81c1058b8102c6 0x27c40438763014a)) (q (w 0x3c5b8841c9327 0x1bc11781ef002e 0x2dcc1a480a296e3 0x27cc02481b701c6) (w 0x2dc43d3820716ce 0x1d8c05289f11326 0xec410e4087810e 0x158456240a581ea))) (q (q (w 0xf4a3b1c6430c0e 0x2b3a4c9c5670ac2 0x159c4bd49f18f4e 0x2d9e0e081ee959f) (w 0x21c4f8821d0242 0x4c45b589f096e3 0x1f45b88b6b826a 0x25fc1298b5a96e7)) (q (w 0x27c4090804915ca 0x2dce5b58b730412 0x1e6c33982590cb1 0x2e0e1f683d29703) (w 0x2e162b985ab0519 0x25e25b9cb731701 0x5c5a14b878092 0x2c9c34f4b8991ea)))) (q (q (q (w 0x202434a860d0d22 0x25c26d856b04aa 0xb1c147880889b7 0x1834348869f01da) (w 0x136a593c5c70d2a 0x42444980f102a2 0x1ec065809b0142 0x21c10c8b730092)) (q (w 0xb1c147866289b7 0x1824330866901da 0x2c9c12a85c30cba 0x40c55b889302a2) (w 0x25c04384db042a 0x1ec065809b0142 0x136e5c38b730092 0x136c593c1211135))) (q (q (w 0x2dcc024807b0196 0x2e2e2b3899c89b7 0x2e361f3891b05b1 0x2845c7c07b0ec9) (w 0x1a7c12a86689723 0x29b61908a6c9727 0x7ba5cac6a70d42 0x15ac10c4b978242)) (q (w 0x14404380f5172e 0x2e3c11780bd09b6 0xaf4046421996e6 0x2e3a046c38b0032) (w 0x2dcc10c84db8136 0x3c410a4219970e 0x2dcc10c8049156e 0x85610c8b7b010e))))) (q (q (q (q (w 0x2a1a10cc0bf0469 0x2902543cb5b04ae 0x15843218645135a 0x1a5c562860c935b) (w 0x26b412b8a418d2a 0x5c19d838b0762 0x25c050809b11ea 0x7840788237043a)) (q (w 0x21c5b985610262 0x26b610a880500fa 0x942562c35d1639 0x39c2b5821d01fe) (w 0x201404381ef0382 0x1a5c4bd88fa84a3 0x191258ec5670b8e 0x95c2e0863f12f6))) (q (q (w 0x441c5838f163a 0x3342b382510096 0x8b4065803d018a 0x20145b9807d03de) (w 0x2d0c2d3422d842a 0x8b410c42518022 0x94210ccb73135a 0x24dc10c80c50142)) (q (w 0x854402807d135a 0x2e5434f421996e6 0x1a7434882d7103a 0xd3c2c182570b8e) (w 0x112414e81ef0142 0x201403e89370542 0xb5c21a838885af 0x3243d980ed011a)))) (q (q (q (w 0x201403e8b730432 0x1832046c9ad042a 0x86634a8697133a 0x190c303899d0c89) (w 0x95c10c42d78ace 0x159c1c4838f05ae 0x1a5c5c1860c8433 0xb5e2b385610d2a)) (q (w 0x190c3038b830c89 0x86419d82d704ae 0x33404b80a10136 0x159c2b080c90f66) (w 0x854402807d16e6 0x1f4562408d811a 0xb5e05082348433 0xb5c2d38219069d))) (q (q (w 0x26b449b822d011a 0x854402807d16e6 0x8bc47a81ee811b 0x1f41c680110f66) (w 0x59c1fe80b88433 0x2a1c05283b5020e 0x1a5a052c087043a 0x1d722c1c5670846)) (q (w 0x2e41f485830846 0x39c1e6827d0066 0x5541c780cd0ace 0x3d447489048b07) (w 0x40c10681550b06 0x70403280a501fe 0x24dc0f7822d069e 0x441c5800f06ba)))))))) (q (q (q (q (q (q (q (w 0x1f406280cb007a 0x854402808d0432 0x1d72052c08716e6 0x10d452082570ec6) (w 0x158410e810502aa 0x53c223422d810e 0x8b41048525150e 0xe2c064835d069e)) (q (w 0x49c0988017001e 0x28404d822f03de 0x86419d80a5012e 0x2dcc402807d011a) (w 0x44065408d842a 0xfd437a40a580f6 0x1b2a10acb770c2a 0x14042ec4219917e))) (q (q (w 0xe3c28e422d8bba 0x197c12e86408b07 0x1d8e19f89928ebb 0x199a40ec0390605) (w 0xbd401a46678516 0x138a45fc05b00be 0x124063497b8aca 0x2676402809b1327)) (q (w 0x1ea24d6c327142d 0x264c40246678cce 0x285e0a88b149327 0x29065ad8255162d) (w 0x2b1630482550c19 0x29fe163809714fd 0x29fc58ac3ef0d4d 0x545a5869114ff)))) (q (q (q (w 0x28434a848b0192 0x2c7640288b504aa 0x1e045a1c0130191 0x1245628b1d1726) (w 0x264e4c9899d100a 0x29824cec1510955 0x1ac3d44a6189fe 0x198412a8694963b)) (q (w 0x170c12a85c696e7 0x2e0e1cc87a896ef 0x2e1e13e827f0815 0x1bba41ac2151069) (w 0xf6c50c4b938ae2 0x2e56092818a87b7 0xfc0c24b9990c6 0x2e6e0d18117030b))) (q (q (w 0xcce1998335050d 0x274a19ac00d14a1 0x58409581bb05c6 0x137c2aa855309ba) (w 0x274e26084e282c3 0x294607f8157042d 0x2e7626581971255 0x2502534c54314d1)) (q (w 0x27c1f1494185c6 0x4f415d8488973f 0xacc3ab452d8a5a 0x12142364ba18576) (w 0x2e9629481ec9747 0xc3a5d3c19909bd 0x11c1874ba985aa 0xe742f34bab8662))))) (q (q (q (q (w 0xe742f24bad8d16 0xae42444baf8cde 0x96612c88b49763 0x12403c81210031) (w 0xe5c1ce85f29767 0x18041cc8702976b 0xe942f74bb5976a 0x2ed65da86e10da6)) (q (w 0x1c9a534c3ed14d1 0xe6435e4bb7858e 0x3c0f64bb98bda 0x4cc0c54bbb8192) (w 0x67c2704bbd8272 0x2f0614587a8977f 0x2f0e32f82550d25 0x15a25e2c2f3094d))) (q (q (w 0x131c3d24bc7898e 0x9f414183c88f4b 0x7661b781d89793 0x28825e5c38115f1) (w 0x10541604a2188ae 0xce603683388583 0x276a5e6c07f172d 0x12fc4e349db8a6a)) (q (w 0x27fe20b89fe938f 0x273245bc4bf116d 0x10444ca49cd9052 0x2b0e29c8ac2932b) (w 0x2192089c2550225 0x3644d4486584ae 0x2f3e00685a69353 0xf5a259c4510965)))) (q (q (q (w 0x10541e84bd1882a 0x2f56207842497a7 0x18a24f2c44f13c9 0x95c0be445188a2) (w 0x2f5e12a8a2a8c53 0x1f725ecc2531361 0x10641bb47dd8976 0x2f7612a8b2c97b7)) (q (w 0x1e32031c3bb00c5 0x103c21143bb84ae 0xb2e20882ca97bf 0x167220ac4151525) (w 0x104c570459d876a 0x2b2e2098aca9527 0x2a12570c4c50781 0x105c5274a858826))) (q (q (w 0x2d2e0278b4a949f 0x1044145831f1039 0x20761ee82da8823 0x2f864ac851109ed) (w 0x2eaa5f1c12115d1 0x12f44dd4bab85aa 0x2f9e1f483e297cb 0x17725f4c2d51171)) (q (w 0x1a525f5c6cf063e 0x4840c54415882a 0x87c5bf89f097db 0x116451f4b7f84b2) (w 0x2fc61458bda97df 0x2fce367828b0e3d 0x1832424c8490d4d 0x2b242444bf581a6)))))) (q (q (q (q (q (w 0x340f64bf788da 0x26962b389a497f3 0x2fee38f84770e65 0x3125fec4f30891) (w 0x54c2524bff80de 0x12062d784809803 0x16be5bf818f12f5 0x223a3ccc2530f31)) (q (w 0x1e6412c897b8242 0x87c03c8b709807 0x2d6c601820904b2 0x94c2e381a30342) (w 0xc9c3cc8b7f04b2 0x48416a887696e3 0x32440580e70146 0x1a5c02788f900f2))) (q (q (w 0x87c2e383210d22 0xc543cc825904a6 0x3b451a4c0596e2 0x94c60280430d2e) (w 0x2dc65b8879904b2 0x30162e783210d81 0x1ec25e8c33f17a1 0x1344384c078086)) (q (w 0x129445484b89813 0x1c6c23b872e9817 0x1c5c23b8724981b 0x16be5b885ae981f) (w 0x796090807903c9 0x2b92608c7130215 0x12412c821f0242 0x9641048b5b0f32)))) (q (q (q (w 0x1a941298b7f026a 0x1b4a601cc0304a6 0x304e38086e50582 0x15945a3893b0d39) (w 0x2dfc0c7825904a6 0x24ee6018b710f32 0x11dc0f781230d39 0x4d410e85af0382)) (q (w 0x964129893b010e 0x300c289879916fe 0x1b7c28086e28b5f 0x96403c85ae8f33) (w 0x7a2129c2530d42 0x1dc0f44259811a 0x24ee0d887b68b5f 0x26925b8c4031209))) (q (q (w 0x12bc26f4b7f873a 0x1c4428087149807 0x305e0858c158e26 0x42a60cc4550215) (w 0x14043944c1b8356 0x57c0a24c1d8e5a 0x1340c5415f805a 0x21760a0885c983f)) (q (w 0x297a5d7cbaf0cbd 0x5445904a5f809a 0x308e1a484f49843 0xf92612c3f51525) (w 0x9242b84c27813e 0x8d41268c1a9853 0xfc0c64c2b846e 0x30be0d88230985b))))) (q (q (q (q (w 0x7a2618cc1b1405 0x30ce009811b1836 0x63261ac01108e1 0xacc47b4c37809a) (w 0x8c247bc389071a 0xe741604c398472 0x111c15084709877 0x2fe60078bf8987b)) (q (w 0x22da61fc2930619 0x5bc25248b78332 0xe7441e4c419816 0x311609181e69887) (w 0x306a5f3c33b17cd 0x311e0f481ed023a 0x29861e98a610aad 0x312625785010aa9))) (q (q (w 0x2d1a41fc1fb107d 0x14c42754c4b80fa 0x8241068c18989b 0x4f400a8c46989f) (w 0x314608e846d08e6 0x314e12989930bcd 0x2e9e23b84af174d 0x1cfc1af8a27129d)) (q (w 0x2bc2fb87e10faa 0x158c5d34c558b16 0x16f43d086010bfa 0x17e402780450bc6) (w 0xb5449285fb0c06 0x1dec0578c5507ba 0x10a43ad894e974f 0x62a4a7c0af174e)))) (q (q (q (w 0x6642f1804f1686 0x180423b892d031e 0x10b42fe85bd0ad6 0x17e44a783150662) (w 0x2ba496c0af18aa 0xfdc568442b8856 0x24cc05785f707f2 0x24b42f684190bde)) (q (w 0x24cc1fc890515be 0x10642f780af0bee 0x42a496c92d0bda 0x1b0c085494f8bee) (w 0x89e12982269687 0x2e9e26584c70e2d 0x1e924ecc9d90055 0x131c24b47a584a6))) (q (q (w 0xb0262ac5410286 0x76a62bc06b0732 0x34c2de4c598352 0xcc05d4c5b81ae) (w 0x229612988a48067 0x42a62ec6f90215 0x2bc2b44c5f8e0e 0x246c47b83e298c3)) (q (w 0xaec39a48f78692 0xadc39a4c63856a 0x94c1124c658562 0x31a603981ec98cf) (w 0x3172635c5370e09 0x6240c68b69025e 0x70e11b82350386 0x1dac23084ff1269))))))) (q (q (q (q (q (q (w 0x148c4c749358a36 0x53c6174c6d9276 0x8dc1ef883698df 0x313c27c814f0462) (w 0xe14636856d0a46 0x1b94635867d02e2 0x1bf429887010a6a 0x70a0b8c7050a66)) (q (w 0x70e0a880a10092 0x1a403688750be5 0x38c52e8616906f 0x17ca52eca31019a) (w 0x28c40668a5d17ae 0xf441b80ca94bb 0x28452e81950b9e 0x1a5c0e18645021e))) (q (q (w 0x1b94635867d0ac2 0x1c1429986fd0a6a 0x7b20b8c1710cc6 0xa40a341c39866) (w 0x51e1298223044a 0x1a82112c2fb0971 0x1b1a17dc8cb0e72 0xc0a41bc4cd098e)) (q (w 0x245a465c28b0992 0x2e743494917820a 0x31b41c24a5d8dba 0x280e3db8a0298d7) (w 0xc7435e8a0b14f9 0x1a4a638c6dd062a 0x1d7426586dd0f72 0x1d7632f810f02ee)))) (q (q (q (w 0x16ac2b985070a35 0x146a639c4e501f6 0x18bc36a8c730f32 0x280a639c6e30dc2) (w 0x1b7c33c8a038362 0x274263ac5310a6e 0x19e24e8c5010a0e 0x21c4bd4c779842)) (q (w 0x31ee1f8859298f3 0x29aa63ec2d50da1 0x3344f94a6b848a 0x80c2f7826918ff) (w 0x2c82640c6e104ca 0x19e4641c1511882 0x10ec6408c85847e 0x31fc2f74c818db6))) (q (q (w 0x32043714c7f81be 0x1bc5fc8b7c9903 0x1fa410185ef0ada 0x321e370826503e2) (w 0x146a644c3390b95 0x1b8423b8b9d0a9e 0x254454833c9917 0x7b40e18009029e)) (q (w 0x80c2f780ef00e6 0x184c64581f10fd2 0x8fc124856d0cf2 0x10ec36b8c870dc6) (w 0x190437086dd0db6 0x32242f740ef9902 0x320606f81c381c2 0x12940a784411861))))) (q (q (q (q (w 0x7c44bd4c318dae 0x190463987e9190f 0x11dc0cd819d032e 0x3be07786dd0dc2) (w 0x1a4a639c4bd18c1 0x263c3cc40ef81de 0x95c3494c8989fe 0x19e46418c8d8c82)) (q (w 0x10ec36d80ef04a6 0xfa41c7843881df 0x32461718570991f 0x32442c982ab0f79) (w 0x1aac283850501fa 0x8fc28d862f0daa 0xc42648c4770cf2 0x2182649c041113e))) (q (q (w 0x324c49c80ed0086 0x130c18a8c910ad2 0x1b8c23b87dd0a66 0xc6c50586bc9923) (w 0x10e42c9833d15f2 0x156427a83e905c6 0x1aac42284ff0a0a 0x1f7418a86d70daa)) (q (w 0x7f42f780fd01e6 0x172c648825f0406 0x63c0cf819b033a 0x130c31786d509be) (w 0x12bc29986e108ee 0x1902079c56d0dc6 0x1b7c21d80f3173a 0x1b8c25786e1087a)))) (q (q (q (w 0x217418740f381de 0x1a4a42ec0470312 0x28cc30940f381e6 0x9ac648c0cd01b2) (w 0x1b72649c5090cf2 0x2841a540f381e6 0x7445f04c958466 0x6c44b48959192a)) (q (w 0x94c33c8bc3131e 0x10f436f80f3192f 0x522077c43b01de 0x32045244025804a) (w 0x31f20a4c6e301e7 0x206c36f44438886 0x12f4371856b015e 0x302a63ec0ef0dba))) (q (q (w 0x7d40a0857302b6 0xe1432f875d03e6 0x31f427280fb0b56 0x324c0f8862f0daa) (w 0x19e464186410dc6 0x15ac36986930292 0x52621d86db01de 0x320c33c853718e5)) (q (w 0x5240cb86410ad6 0x3bc34986e30dba 0x51a0a4c43b0db6 0x107c2b841b98372) (w 0x107e471823f1492 0x12f43aec56b18c1 0x3bc36e86e30a66 0xfc42ca40ef8292)))))) (q (q (q (q (q (w 0xc5442e414987e6 0x31b44bd43f18d7a 0x320c36d843d0dbe 0x2f0c12b86790c82) (w 0x10ec34980ef04a6 0x2d1c03985ee81df 0x14240f887e90406 0x15ac37080ef0db2)) (q (w 0x54c605485d8cf2 0x7f42b9815b18c3 0x19e442e8509089a 0x1b6c21d862f0daa) (w 0x1b74077843f0b56 0x311a42ec56b0dc2 0x17bc2b9815b00e6 0x8043f4820303fa))) (q (q (w 0x18bc36b86d503e2 0x3bc21f85ab0db2 0x5fa639c56b0dc2 0x2fdc086817b004a) (w 0x91412385730252 0x19042608c7304ca 0x1b5442e821f1906 0x1b6c36c843b0c5e)) (q (w 0x3bc21f85ab0b0e 0xc62012c56b0dba 0xfcc63d41298746 0x9407986d282ff) (w 0x5040828c0a81e7 0x13dc0d382230366 0x3ce07986788633 0x7fc32f8b050bdd)))) (q (q (q (w 0x914123857303ea 0x1b5464981f104d2 0x3cc0ffcc910c5e 0x16ac36c80250da6) (w 0x1902012c0ef087e 0x3ce36e8c83032e 0x190463f81b904cd 0x1b740cb819b04f6)) (q (w 0x18bc36a856b0da6 0x6e611f85370b0e 0x7f4120897d0db9 0x11340cd827b13a2) (w 0x1b8431786d50dba 0x10fc2d580250372 0x3cc33c41b981de 0x9436d843b0372))) (q (q (w 0xd6c280858c804b 0x155426f82ad05c6 0x12ec25788e30ae2 0x141c5c240f38a66) (w 0x6742aa81b98a02 0x90629984af0336 0x12ec2578a1109bd 0x49450a435b8876)) (q (w 0x15ac20f86d2887f 0x1b5435580f2883f 0x107c370823f01de 0xabc21340f3804a) (w 0x9ec0a483250fba 0x15c42aa8267037a 0x15ac05786d318fe 0x14cc31786d50d56))))) (q (q (q (q (w 0x161e0cb8641095e 0x3cc2c382410dc1 0x3bc31786d50dba 0x3ce33c823f004a) (w 0x1b74648858704d1 0x15522c6c56b0da6 0x10ec13287e91912 0x3cc2c686e10a66)) (q (w 0x314242ec025095e 0x25f60918bf701fe 0x1b5436e824110b9 0x163437080ef0c5e) (w 0x2d1a120c02501e6 0x4b4240485d866a 0x324c47184df064a 0x12bc25d862f0daa))) (q (q (w 0x2a4c1f8842493a3 0x309c36843f18976 0xb0c1f883e907d6 0x172c5908141092e) (w 0x63c0cb819f0c82 0x324425d84af13a2 0x15ac05786d30dba 0x1b721f8c5330a26)) (q (w 0x3bc01286d906b6 0x125e0218b0c86b7 0x146c23a812508d9 0x65c0ce86410372) (w 0x10ec31786d50dba 0x184c1f886e10db2 0x3cc12282470492 0xd6c12f80ef004a)))) (q (q (q (w 0x4f442e40258482 0x1f1c0918bf70272 0x1dac2bf80f681e7 0x9601286e281ef) (w 0x6e62368bbd17ed 0x1a4a120c9f708e5 0x14a44474025804a 0xfc63e3812306b7)) (q (w 0x1a4c5e182570c82 0x9407786d90876 0x95c4be864093a3 0x10ec36b86931786) (w 0x94c33c80ef0db2 0x9a2012c9d1004a 0x1b4c63f86e3190a 0x1f9c3e340ef8ad6))) (q (q (w 0xb40a247e78976 0x914123847b005b 0x9a426f8977092a 0x292425784bb0a66) (w 0x1b6c25787e70db2 0x1b4c3718c7f01de 0x9431786d50ad6 0x321c132414582ee)) (q (w 0x300c36d447b990a 0x1b6423b84bd08f6 0x1a4c0a286e101e6 0x107c37141458dc6) (w 0x7d40f9815e88f7 0x324c1348977092a 0x14cc012862f0daa 0x1b6c23d84af0976))))))))) (q (q (q (q (q (q (q (q (w 0x1b4c3718c7f01de 0x3be32f81770ad6 0x19e427f83190f31 0x11ee64282648633) (w 0x14cc4bb802d0929 0x137c23f84af0976 0x14241328245048e 0x11ec36d84bb095e)) (q (w 0x5dc012862f0daa 0x1fa437180ef0dc2 0xb6349814501de 0x2ad40d384eb0dbd) (w 0x4340f8854f03ce 0x940bd8c9304d2 0x1b4c6408a490cf2 0x14c463586de81df))) (q (q (w 0x12b4252814101de 0x320452486790c82 0x108a077c56b0da6 0x5fc2c982050742) (w 0x91c2bb80fd0b12 0xab4191812d048a 0x137c2708c9304d2 0x144c31786d50d56)) (q (w 0x15ac3698c81015e 0x190426080ef028b 0xd6421140ef83ae 0x3f40bf85930aa6) (w 0x5ec086888e81fb 0x5ee25281410c82 0x137c0bfc5150aa9 0x9940f8817b095a)))) (q (q (q (w 0x31d437086410982 0x30c42f7417b81de 0x1b6464581f10406 0x19e4370864114b2) (w 0x79e077817b047e 0x26c102c0e71461 0x11fc4a084e0855b 0x2114274835508fa)) (q (w 0x1b7c0f384ad0aa6 0x91c33c8c891406 0x1aac0bd8245047e 0x1304012862f0daa) (w 0x3bc63a86e10c82 0x1902077c02d0d26 0x7dc0e1417b9532 0x1b4c32f8c9304d2))) (q (q (w 0x13043ae41c38ad6 0x31c427041e78c82 0x79c29a85490da2 0x15ac36986410982) (w 0x2a3a0e1c6db0386 0x153c26f41e7813e 0x26d436c43a18a36 0xe8423a847708f7)) (q (w 0x70c37087e904ca 0x130434986db01de 0x992077c02d0c82 0x5fe257853302fe) (w 0x11d436c812708d9 0x51437084df14ba 0xb432084c10d26 0x70e0eb80ef095e))))) (q (q (q (q (w 0x91c191832501f9 0x163447181f503e6 0x1b4c33c8c911926 0x1aac2b5841f015e) (w 0x12bc299862f0daa 0x297423a847a81fb 0x1a4c07e86e109be 0x12bc01686410982)) (q (w 0x1b8c0e1865f01de 0x3be0268780805b 0xfd436881e70c25 0x172a0e1c3e907d6) (w 0xc541938311008e 0x1b7c3cc885a83cf 0x992123c6e30a6e 0x69c118841f8472))) (q (q (w 0x9436f879909d6 0x172c0208ba888f7 0xc5418e83270d7a 0x1af4154802688fb) (w 0xfac1f981c30292 0x1b543558427084a 0x110a013c59f0db6 0xb0c2508235012e)) (q (w 0x9ac0f8838487e7 0x12f458286d88887 0x941aa84e88a2b 0xaac28c45538dbe) (w 0x154c4f2859509c6 0x155417384b50ae6 0x111436f879909a2 0x1b8c31786d50d56)))) (q (q (q (w 0xdac2d242ab8a2a 0xfa456082a5143e 0x1aac504833d0872 0x1b8431786d70daa) (w 0xd5c3b042e78ad6 0xc6c56084510966 0x137c18a82e70d7a 0xaac36c847709c6)) (q (w 0x80c0fe85ef0a2a 0x15ac37087e9089a 0xb431786d50d56 0x2924066823f0a6e) (w 0x1b8c349850903e2 0x1b4c63f817a8557 0x14dc52482ab015e 0x79a0bdc6e30d26))) (q (q (w 0x32440e18425053e 0x1af425e86d90ac6 0x79e2608641097e 0x11ea077c12301dd) (w 0x15ac37080ef0fd2 0x11140a881e70da6 0x12fc36c86410d7a 0x1a4c2ae84bd0982)) (q (w 0x5ec33c86e3005a 0x79e1a984e881df 0x16540a485030846 0x7fc0138323064a) (w 0x1aac05786d31922 0x9e29880250daa 0x147412281e713c9 0x9431786ab04ca)))))) (q (q (q (q (q (w 0x2c143f441498a62 0x79e0f882030bde 0x1a4c27084e30292 0x1e6436f80ef0dc6) (w 0x52601684450dc2 0x135c1c788910871 0x9ac28d851d019a 0x79c18a856b0dc2)) (q (w 0x15ac37087990292 0x111436f8531004e 0x19e4371802d0d26 0x9e36d80ef02f6) (w 0x52627085510849 0x135c1f985b708bd 0x9436a86ab0b66 0x70c1928323062a))) (q (q (w 0x1b420f3c31d0d7a 0x108c0f3853508fa 0x52418e86bd0386 0x1b4c64882690472) (w 0x526289856b015e 0x7c43f4876d1569 0x1b8423b802504ca 0xb422484e50292)) (q (w 0xe820e1c6d90d26 0x1b8423b81c304c2 0xb422484e50292 0x1fa20e1c6d90d26) (w 0x70c349826b0886 0x1b6422484e50292 0x5ec33c80ef004e 0x1b6c01686930dc6)))) (q (q (q (w 0x12bc07e8144804f 0x184a016c4bb0dc6 0x8fc1248679055a 0x15b425784df02fe) (w 0xb437084bb0dc6 0x2e52013c693004e 0x12fc36c86bd008e 0x67c2e5818f097a)) (q (w 0x1a4c01381970c82 0x1b8c05789b0805b 0x63c63b802d0ad6 0x1a4c01381970c82) (w 0x91c32f40ef8db6 0x1b8207ec6e1004a 0xaa44dd41458a36 0x13a43b08355074e))) (q (q (w 0x7f413d85a109a2 0x1b6423b81450406 0x1b7c3cc80fd01e6 0x1904012862f0daa) (w 0x106c3708027032e 0x1a4c11f85370ada 0x10c06341498dc6 0x15d40d380f682f7)) (q (w 0x146c27f850709ee 0x1174371862f0daa 0x14dc18c40f78cbe 0x5fe3718679047e) (w 0x1fa407b84d90aaa 0x19040ce819b01e6 0x14dc3708027032e 0x5243718693047e))))) (q (q (q (q (w 0x44423040f78cf2 0x69c2c281468223 0x13fc28384f70af2 0x11dc08841478a6e) (w 0x7f42ba857f0223 0x75c0a381450387 0x66c012862f0daa 0x8fc0138197033a)) (q (w 0xb40a486e30d26 0x51607786e108ee 0x5143f4817f0a35 0x1b6c07b86d908ee) (w 0x19e401680ef0dc2 0x48c56340f78d26 0x16042838576828b 0xb423b81110a36))) (q (q (w 0x65c0ce80ef0dc2 0x9434980270336 0x1b640e186d50c5e 0x18bc36a81d7028a) (w 0x6740cd818f004a 0x67c2e581970c82 0x3bc01686e1004e 0x2b1a088c6e30d26)) (q (w 0x940a2c461021a 0x65c320818f08ee 0x111436c819f0b96 0x44407b86db01fa) (w 0x3bc370802d0cf2 0x63c6108693004e 0x1a4c01381970c82 0x2e64320402d8db6)))) (q (q (q (w 0x9c0c78693032e 0x91411f815e81df 0x12bc2c38977092a 0x18bc36a86e30a66) (w 0x9c0ce8197004a 0x3de01684bb0d26 0x3bc36c84770289 0x65c320818f004a)) (q (w 0x1a4c013819f0b96 0x3dc370802d0976 0x3de0928ac681df 0x19040c780ef088e) (w 0x9c0cf85cb032e 0x9e016848b0d26 0x1dea016ca4b0625 0xb5453e84a305e6))) (q (q (w 0x3f6026887681df 0x1b72088cbf917d9 0x212c2f74027804e 0x9c5e181f10406) (w 0x51e0908936828b 0x2f0c129867900f2 0x52601382570c82 0x5445e18049102d)) (q (w 0x95c32082530cf2 0x1124641415f804e 0x94c33c814902be 0x52601382570c82) (w 0x48c0afc079126d 0x94c33c8c97088e 0x9c12b86411786 0x5242b886da82ff))))))) (q (q (q (q (q (q (w 0x3c49b419b8dba 0x184c04f8b06833b 0xfa41f583f50da2 0x19e401286dd0336) (w 0x52436d802704a6 0x69c0a288f08337 0x1e640798c4d0db2 0x1b840bf86df0896)) (q (w 0x66c369856b0dba 0x95c5e186410292 0x963498027004a 0x245a0a2c0491321) (w 0x2f0c0134149810e 0x184c04d814482ff 0x9c12986790492 0x1a4c0bf86e3004a))) (q (q (w 0x2e8a012c027191a 0x5fe22280278232 0x8fc0cdc25304cd 0x79e12985688387) (w 0x7fe27e89590695 0x319a123c3291415 0x4343b542618a6e 0x98611f82608557)) (q (w 0x1382173c19f0f9d 0x14f436f4319897e 0xcf60cb8a488647 0x22921a9c1970a11) (w 0x94c111417982f2 0x3ee07d84608447 0x238a1abc253178d 0xaac56443a1862a)))) (q (q (q (w 0x58c0b784a68557 0xfce09e8a12874f 0x2a4a221c47713a5 0x80c3e0444d87d2) (w 0x11ee01c862888a3 0x11f631185010c4d 0x12d63ce882b0e2d 0x1b2a268c1f904cd)) (q (w 0x1bb226bc723098a 0x1a9a274c5330a6a 0x7e43044503917a 0x145629886f08a27) (w 0x147228cc1951139 0x14c42294551982e 0x16d417285590ab6 0x7cc0c985730b26))) (q (q (w 0x188a0c8c19103ea 0x14d453041938a62 0x114e421862483eb 0x154e137827306f9) (w 0x129a2adc04d1729 0x14d428a44b7896e 0x14cc29887228a2b 0x15de12486108ae7)) (q (w 0x1d2a2bcc4450c3d 0x544616457f8516 0x12de0a784b68b03 0x161626284bb0d91) (w 0x2dd42e4831d0bad 0x1bd429d87308b0f 0x132c36245158a2a 0x1bf22c6c4cd0b13))))) (q (q (q (q (w 0x121423845938a66 0x168629986708b3f 0x16262b489830b11 0x16960a581a10311) (w 0x16ce43d8aa10bc9 0x16d643d88d90bd1 0x16de2f482570bc5 0x172e0d181150315)) (q (w 0x2b22317c4cb1131 0x7e43c646d3823e 0x1b5e29f86fc8dab 0x27ea36dc0370301) (w 0x14fc363475d832e 0x65423d476b8d7e 0x133426086c8832b 0x176c0fc85c288f7))) (q (q (w 0x1a4401c85c68edb 0x1a5c12b86448f33 0x19444ff864a8f3b 0x17323f3c6430c7e) (w 0x1cb23f4c5dd07d6 0x118a415c6210492 0x157459744638516 0x212e0d38c66908b)) (q (w 0x7b242dc5370de9 0x50461c489183e2 0x22962a582669133 0x1cc020812716c9) (w 0x1e3441548bd8036 0x504314478d84ce 0x1cb429b86868c53 0x216e2a1885a91b3)))) (q (q (q (w 0x16ba07dc57b01f5 0x16fa103c207035a 0x111a2bdc0d901c2 0x14cc3904941824e) (w 0x14fc393497d8e5a 0x147a274c4e90dea 0x1bba4d8c1f9072e 0x1bba4ddc7210a7e)) (q (w 0x1b224e8c72d0a6a 0x18924f2c6c7095e 0x7e460845138a26 0x95c13449f7962e) (w 0x27fe29e867293f7 0x1c9a505c1630215 0x15043634a118a72 0x23c43454a138cee))) (q (q (w 0x1ea250ac6830d0e 0x1bca3d4c28b072e 0x1baa525c7250a7e 0x1a1252ec7170a7e) (w 0x14cc3464a618a6e 0x13a42b44a8f8a82 0x2a8618e88e29533 0x1fea3e8c85b0fa1)) (q (w 0x1cc242dc97f0a6e 0x1a224bfc53d0a6e 0x25fe4bf868d0a62 0x1baa55ac5350b99) (w 0x2ad42ee4ac78a6a 0x14ec2a18688956b 0x19ec29e86f08a77 0x150c2f3453b8a76)))))) (q (q (q (q (q (w 0x1c3c0854b078be2 0x2cbe1458718962f 0x2d962f683a50d99 0x42a05ac53f0169) (w 0xe943454b758dd2 0x177c06e85be970b 0x270c3514b9598b6 0x299c0b48aac9747)) (q (w 0x180c1d287329787 0x2e165c285e6874b 0x1b8a5e3c2db187d 0x1732601c6030732) (w 0x186a613c6bf0072 0x34e085894f01a6 0x279636789e50ab1 0x2c405b836b00c9))) (q (q (w 0x29865478a60985b 0x1a1a618c2d51551 0x24da61cc7210a82 0x28443984c3f801a) (w 0x298439345738ae6 0x150438b4a11951e 0x23cc0f64a8f8d06 0x31361f58a9291e7)) (q (w 0x27a2628c32f0715 0x49c49b4c5b8082 0x2d7c6284c6b80fe 0x2ec41884c518536) (w 0x31ce0098bf698e3 0x2ba2628c45d18a1 0x26bc5ba4c75802e 0x31de22b846a96eb)))) (q (q (q (w 0x1afa63dc29b0715 0x1dda63ec6770a86 0x111c49d4c7f8536 0x6644e9493b98de) (w 0x11b2640c477064e 0x1fea642c11d0272 0x186c0854c878a62 0xb4c56c8af69913)) (q (w 0xe645674c8b8506 0x17f41cc86dc959f 0x16fc1938620991b 0xc5418885869923) (w 0x179c1cc86789927 0x326603c8bba992f 0x2eea4f3c07d13cd 0x49c4474bbb80fa))) (q (q (w 0x27d603c89f49937 0x327601e807d0191 0x2f3a64fc4f308dd 0x328e0518ca18692) (w 0x32962ed80390d99 0x89240ec2eb1039 0x1f412c417582ea 0x9660bb82fa844b)) (q (w 0x276a114c2530451 0x106446542fb84a6 0xb1620b82c49197 0x2b824edc40f14d1) (w 0x13342084a698a7e 0x4a620981288823 0x1d22207c40f1359 0x13242bf441384ae))))) (q (q (q (q (w 0x113e22784808aff 0x1d721abc54106ad 0x95c28c4481899a 0x18be12e862e8a33) (w 0x1b52231c4c908c5 0x13340be46d584ba 0x1d7612b82648e93 0x60244ec2551139)) (q (w 0x130c43e418184ba 0x6460fc819090fb 0x31624d6c44509e9 0x12f44954ae184a6) (w 0x2d620b80b49257 0x21f2624c5331891 0xa0c51145398a72 0x21f65c6834d06be))) (q (q (w 0x1eca511c0a11461 0x2845c44c5997f2 0x7b462c8b8980fa 0x17341f685be994f) (w 0x32ae26086fe9953 0x19da0b8c1710df5 0x1752656c6830516 0x2cf2657c5dd0a66)) (q (w 0x14f42e241998332 0x17142a185cc967b 0x32ce01c88ca9963 0x19e265ac4af1255) (w 0xfbc3054cb7975a 0xc844654cb98cf6 0x1c7465286cd1977 0x12bc3bf4cbd8bb6)))) (q (q (q (w 0x2fec2808c0c8eff 0x19e41cb867c981b 0x1c6426486c88cf3 0x32fe2b4873d8e7a) (w 0x1c6a660c5010c05 0x1c7a661c7230986 0x1b02662c7270986 0x1b3a663c6fb0992)) (q (w 0xe5c3714cc98992 0x130c30f4ccb8e0a 0x130c3764ccd8c3a 0x14c43964ccf8dd6) (w 0x334e298873299a3 0x317a66ac08d12f5 0x2c5c60b851b08ee 0x1fa619387e8962f))) (q (q (w 0x2782207c40f0b89 0x305e1a488ed120a 0x31ca0b0c4b302c1 0x2a2454b8c510266) (w 0x31ce1a483e098a3 0x7ba66bc239044d 0xa1a64fc52d193e 0x1e5c4e64abd957a)) (q (w 0x336e26286c499b3 0x1baa664ccc90e3d 0x22da66ec6830a86 0x12f43414cdf88ee) (w 0x12f437d4ce18d0e 0x5041114ce38dfe 0x19f429e870099cb 0x33a629e868699cf)))))))) (q (q (q (q (q (q (q (w 0x1cac36e83970dfd 0x33b629e868a99d7 0xc8c33c4cef8e5e 0xc8e6738cef072e) (w 0x1bf233cc6790d15 0x28e2677c67d0a82 0x2345dd4cf1895a 0x1cac25e871c9777)) (q (w 0x33d610183ba99e7 0x179a67bc0dd0b8d 0x193a67cc67301be 0x262a67dc6a104ae) (w 0x270c306498b8086 0x33f629f86949387 0x2ffa67bccf70bd1 0x69c1144cff81d2))) (q (q (w 0x340e10184129a03 0x135621384d504d5 0x341633985430d29 0x15a2683c53d0ced) (w 0x150c37744d589aa 0x7c44504d098d0e 0x342e19e87329143 0x1a7a686c0e317fd)) (q (w 0x872687c69d0986 0x344642f80870262 0x344e34184c90ced 0x1c5a68ac4ed0d21) (w 0x14dc6564cdb99b6 0xfd43064cad97e6 0x132436343f58d4e 0xf8266dccdb0986)))) (q (q (q (w 0x1b3a68bc33b07d2 0x37c2de4d198a6e 0x1e5c2024d1b81c2 0x183406b85c69a3b) (w 0x1f440f3457b8af6 0x348607689f49a3f 0x39c0644d23815e 0x243648680ae9a4b)) (q (w 0x67c308895d0ced 0x944a387750832 0x349e04e8d231286 0x39c5fc88a10c21) (w 0x349c06280cb019a 0x1dd401284190cee 0x228603c80af0ace 0x1240f884131289))) (q (q (w 0x32c066877517f2 0x1e445080a1018a 0x2ea2450cd231286 0x1f3a693c0af086e) (w 0x15342ef4d299032 0x2d765ae823d0c4a 0x34ae345854d0bcd 0x1dd45be896516ba)) (q (w 0x56405780cb0142 0x33469187a11a4e 0x32c050889501ce 0x2bc03c88a10096) (w 0x2b9409a81a482b3 0x348c090897b0316 0x1e402580cb0142 0x180a0acc8a102b2))))) (q (q (q (q (w 0x1892450c7330a9a 0x177a4aec5db12ba 0x25742a685bd168a 0x15342f1495d9a56) (w 0x1536463895d0ca6 0x225c554829f0891 0xdc422f495d85aa 0x12bc5ce43718ac6)) (q (w 0x1e8e0d887a28ac7 0x71c61183a90a21 0x5643d080af14de 0x1c3c60a8760838f) (w 0x48407e45118e0e 0xe2c1a18ad092cb 0x2d16057890513c2 0x62c0c681351681))) (q (q (w 0x10cc1ef830c96bb 0x12c44a838b0f66 0x1fc057829d1212 0x2843d9430d82b2) (w 0x1fc090804915d2 0x2bc42388e09a4f 0x32a470c15900fe 0x239605780a111ca)) (q (w 0x239457488e111fd 0x111c0e3815900fe 0x1a244518622838f 0x1a34451862691c3) (w 0x2386470883d1a57 0xa841a4844b08e5 0x5640e38127059a 0x23b44148b44838f)))) (q (q (q (w 0x2bba696c0af0692 0x1f843bd4d2f85a6 0x11dc4594d31815e 0x1c3c2e886c31a67) (w 0xc343d087130e0e 0x2382186cd230eea 0x34a434585e70406 0xe2c064838f019a)) (q (w 0x27463a884714c6 0xc345a288e90142 0x348c6938775118e 0x71c69687a1015e) (w 0x6da186c15900fe 0x40407f81eb188e 0xebc22b84890a5a 0x49c57982a108e2))) (q (q (w 0x1fc0e38d2d061a 0x5663d080af02b2 0x6de0ac81d90049 0x27841c5834515a1) (w 0x24320e3c0af120a 0x12c0f5c7b31406 0x6dc03f81590f42 0x56448687b2861b)) (q (w 0x1bba296c1b700fe 0x1ef436448e18f7a 0x1b12470c8e1082e 0x2382486c6eb082e) (w 0x24cc1c7800f0f6a 0x2bc0088a630716 0x111c0db807f03d6 0x56448687a11242)))))) (q (q (q (q (q (w 0x24220f5c447061a 0x14b2186cb4d069e 0x211e0db807f108e 0x24cc06687b504d5) (w 0x1ecc5be80c91712 0x1e8449080af0ace 0x5640db807f061a 0x211c6918775118e)) (q (w 0x8bc55b810a908f 0x25ec5e689170356 0x1ecc5be852d108e 0x1e8405781eb04a2) (w 0x7ae0db807f02b2 0x12c186898f0a59 0x111c0f5845b11a2 0x7ae0db807f02b2))) (q (q (w 0x211e14182d11a61 0x238637784170d91 0x32449980cd19e9 0x6dc03f80af16fa) (w 0x5643ba87a11242 0x13cc48b8c6095a3 0x2f3c49b81ef14c6 0x2b445fc800f0022)) (q (w 0x1e8413e80af054e 0x1fc0e3884711c2 0x14b2423c159036e 0x211c0908049126e) (w 0x211e0f581b700fe 0x263c60080490a59 0x115422d810708b2 0x2a6a423c1eb108e)))) (q (q (q (w 0x33450b888f118e 0x348c2968b890eea 0xc3412887b30192 0x159c0f588470892) (w 0x7ae0db807f02b2 0x1f6a296c4170b99 0x326a3edc219082e 0xa84093807f193e)) (q (w 0x2bc57983a9069e 0x6dc0f582cd02b2 0xea45e589cc82b3 0x249c1f041b78762) (w 0x1c54561871283d7 0x211e38787110e16 0x1552493ca8d0e21 0x213438a4a8d8abe))) (q (q (w 0x2bda426c70f0e16 0x1b32176c28305da 0x99a370c6e10832 0x210c3084ac3819a) (w 0x19dc20b867a95a3 0x1bd420b86ce979f 0xcbe63b832e98c3 0x31d61bf844b0ee5)) (q (w 0x1852296c52d0b91 0x210c63bc611082e 0x348e3ed8556993f 0xa54693c41d1591) (w 0x10e40668b249a5b 0x1404057823f0b06 0x29944b7458383f2 0x34d6167890494cb))))) (q (q (q (q (w 0x2212195c32b07c1 0xb444824d37833e 0x34ee1a289e09a73 0xec41d78713050d) (w 0x273448a8ad89a7b 0x10a40574d3f8f2e 0x350e1d7875a9a83 0x19c42e18b530cad)) (q (w 0x159c41582669a8b 0x2bc3ba80e7019a 0x194c0cc872a9a8f 0x1b3439987250bb6) (w 0x924511868c9a93 0x3542de4d4b9032 0x352c59280d11a9b 0x36c5a9860a9a9f))) (q (q (w 0x16fc2ef807b11ca 0xecc6a786210c4e 0xe0448d48e5815e 0xe06472809d018a) (w 0x25bc1bf832f0a21 0xe3c0578381120a 0x34459243818896 0xe064fe83808a23)) (q (w 0x27f406480491a91 0x328c4bc48e580f6 0x20a41b280a1013a 0xd9647283810692) (w 0x1ec1508ab30191 0x1dd45ac852c8703 0x2bc47083b31266 0x159c12489b291cb)))) (q (q (q (w 0xd944fe88e49237 0x22d421a87750b6a 0xd9605783b302b2 0x189c2ef84510c15) (w 0x11446a5826688a3 0x1dd405783b30ace 0x16fc06d85de88a3 0x2bc474809d1a9e)) (q (w 0x28404e845113fa 0x1dd405783b311d2 0x41c611855088a3 0x42422a810308b6) (w 0x16cc1c78451120a 0x10d40ac83b30eea 0x28b43124451815e 0x23a4050809d0d16))) (q (q (w 0x16cc2288d3d0c02 0xea41d981590eea 0x246a1b2c365015e 0xe04486445183f6) (w 0xe3c28f87bd08ea 0x2bc1d9893303f6 0x238449081591252 0xd960578365086a)) (q (w 0x31da1c0c4170dd9 0x35041b244179236 0xe061c086c686cb 0x15460ac81f91169) (w 0x3343af48e58eea 0x26ce5ac85dc9237 0x2bc0768d471236 0x9242808a8c9237))))))) (q (q (q (q (q (w 0x180c2fe85ff095e 0x2bc075891b0bf6 0x16fc5ac85de9237 0x2f41f14a2d8c42) (w 0x246c1a489571567 0x39c07580ed145a 0x23943ba80af0872 0x30542ab491b86ca)) (q (w 0x186c6118b258492 0xa1c22a845b0e2a 0xfa41fc83f707f6 0x1dd4057855f1236) (w 0x10e41b588ea9237 0x16cc03880eb0122 0x1dd40ac80af03e2 0x39c22940918e26))) (q (q (w 0x2bc2b38439019a 0x1ccc048891f0eea 0x2bc48d80918e26 0x2acc1c4436b86ca) (w 0x334472875e88a7 0xd943ba80af0872 0x23a4050860a91d7 0x186c31182870b06)) (q (w 0x56445a877511d6 0x10e4229834301ce 0x160e1b2836b015e 0x23a405088a30d19) (w 0x160c38a8627050e 0x39c06688e50eea 0x2bc21c84530686 0x114c1a4836506d6)))) (q (q (q (w 0xdae1b280af0872 0x157c38a8b250c35 0xfec53782870eea 0xdac1f483f907ee) (w 0x2bc0488365015e 0x39c64f409186ca 0x2bc2b38439019a 0x24840ac892903f2)) (q (w 0x2441b28c610eea 0xfe6038898a86d7 0xfa41c0857111c1 0xdac52b8c770492) (w 0x23446308775015e 0x28c51843818122 0xa9c17b880708a7 0xd1448a8867050e))) (q (q (w 0x10ec22289e1121a 0x24a42178d3f11c2 0x295c1b2892102b2 0x2bc04888d106d6) (w 0x2cec06243658702 0x348a1c0c071152a 0x295c63b824906ca 0x2484630836b07d2)) (q (w 0x157c3ba809111a2 0xd1c4b74091815e 0x39c56843658506 0x10640578567019a) (w 0x3541dd436b83f2 0xce44f98943128a 0x2ccc33b43cb8796 0xef41f185ed0142))))) (q (q (w 0x24f448f83cb068e 0x7e420c8939015e 0xef41ff8610877b 0x1dd420c836b0872) (w 0x56401288b5128e 0x24e4057893d123e 0x1064367436b8122 0x1b841b583bd804a)) (q (w 0xe742f6436b8122 0x8e45618a308797 0x19dc0d380a10466 0x1b2c367888106ea) (w 0x22d43ba841903f2 0x24e4370836b004a 0x2460ac85670122 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,247615514129579597174357114890),(18,1753174),(19,1121523315976298665),(21,95663820357678),(22,8671010159970154307726),(25,544755279439118145865691332752),(49,75264561522086766345658570),(58,30226318708691662164000839),(67,12416393279),(70,14429921343),(72,1117007070623236191),(82,14430036122),(87,1835103),(89,66498447071048940483936400),(90,481935743771074586),(96,8486511180284925698087),(105,54408008319310178454085665),(119,129207784661199),(120,102816753819818),(121,1117019716348993711),(123,127005405601937),(125,117572242310625733125136422),(126,1053956124741853350),(136,101167352119471),(137,4169256924873861890073),(148,544988886527975456),(162,12282355866),(163,1094477526070583446),(164,136351858401343),(172,1499231),(175,133603213631654),(176,766339072268365679193342763348224099478623042353416699938),(184,126458870587488),(186,1941645),(188,34760712756848120325087279),(189,96218006110353),(191,9187573052624927580329),(192,4058531420036948869134),(194,792729753094504593),(200,93545240200359732375862656399881901963303197692256290),(201,1089956880120242204),(202,4058639516323945988113),(204,4612194984014454841361),(205,292766965087797280),(206,1094477526070378639),(218,1089973926376063130),(219,73450582483339816570904727),(220,9150625516330419536014),(225,562985691509096480),(227,8966144558749073981535),(236,14630510679),(242,101167352135855),(243,67077592039483),(245,66499000725604620499034319),(250,601692660903777071975251804186),(255,1094498968896454834),(258,15100780698),(259,1094492919233421465),(266,119857237205085),(267,101716571013289),(268,1089984367642452046),(269,2398355985747641892881),(273,549472143847866410),(274,118209782366271),(275,549472143847800858),(276,549471593488007194),(278,1089950282781990928),(288,1040455771086053542),(291,123709756661965),(296,1089990971020722319),(297,516155),(300,9664077871),(301,1094503917571063974),(304,562985691509047322),(317,123616834470152191827386402),(326,194621209362531),(327,3579078218551902052378),(328,136351858450599),(332,9150625516330956406934),(339,1094498417932353582),(341,69823804916356201474089010),(342,15101026461),(352,517963990832963606),(354,481935193277063238),(356,133055538471123),(357,436896998114123801),(358,127008023134391),(363,120409141239978),(368,4058707085713667104838),(371,4169256927623446265873),(374,8929291605748087439565),(381,562999985160208413),(390,1089990971021189270),(396,508966136890122288),(401,74962330049162661013184601),(405,66499000730108219992170698),(407,1117019716349272262),(409,1026944424327389329),(410,11812593815),(412,1253521),(414,4612194960923368480800),(416,100616052613262),(425,4612194960923368554543),(427,58830180802607),(429,136904835522726),(434,8966171583096624423118),(435,133605831155925),(440,3837386691975651729495),(448,8929219545954757378201),(450,133603213639863),(464,941321049181347888),(466,1116976278793887833),(467,129206173704365),(470,1026940026482163865),(475,86321998733454),(477,508942495779250208),(478,117661569613919),(479,972886933268275348),(480,36876296263881448235851818),(483,1117015867454570701),(485,7600743172038122463310),(493,121510397894811),(504,1121523315976364207),(505,1040455771153162409),(506,85768417288256),(508,118209245290641),(510,1026942225773822109),(511,14698152093),(515,123160135155868),(516,4169401061505165950993),(519,460557220555862567430465732640),(520,3800466176182080364561),(521,292764765259038737),(522,8043298378478862778432),(523,539804122564083106440481800217),(526,118761685827751),(527,851216067862134832),(528,553996086655254608),(533,14832771167),(543,127008761307311),(544,12282306713),(545,4464621029225822289967),(547,15705358563),(548,16242229475),(549,16242262243),(550,995357646566055968),(551,297137347494716228791800496162),(552,37783396402900701840384025),(553,119859250987164),(561,3837386685927263756335),(562,15503515711),(572,1121523315976560841),(573,13825335343),(574,1089956879851757596),(576,4169450602749730758703),(579,128108541313192),(580,136355079848104),(587,1013412732240896145),(588,4442229025608296464807049447227434),(589,1058460275534569670),(596,12214984767),(601,2535581007851665260734022372622370),(602,15705358447),(603,1058458625931436205),(604,15906472108),(615,1067478470241165512),(616,4464404833902378016800),(618,2474733775414301797556812239011872),(619,1089999766509469807),(621,118210050777245),(628,15705260155),(630,1035945567341568064),(641,981838050986819616),(644,562985691509096496),(647,134706416484532),(648,3505174140969701056537),(649,9150404801458388541468),(650,16242131067),(652,4464404830053214715921),(658,75264598406563314047271062),(662,981897978128883728),(668,517972787932512298),(669,133055538217083),(678,5030498147994257648614861846356000),(680,66526829355065),(681,51682885525526),(685,127007485984943),(689,37783396483988588098756655),(695,1751936541212688394),(696,563012083009683516),(697,16242262139),(698,14315123789751604543522),(699,7600761188634916823101),(700,8966158076141804273692),(701,85771571437601),(702,133606032556210),(703,3800470679781707800623),(704,1058448728514674833),(706,13825335403),(707,113259362132049),(708,8486430082506150101039),(709,15503851727),(710,126457662529583),(711,75264635318065311360942248),(712,127008761307319),(713,1053965466496622688),(714,15052993570294320398402),(715,127007553347729),(716,9187573052624927908041),(717,129207314809039),(718,9187568539678377894089),(719,1121523314097201318),(720,100063813394486),(721,508960089509019662),(722,842269349196734606),(723,118211594076303),(724,7489941095562720534610),(726,544999332425162777),(727,968375087236792473),(728,1022377595532795942),(729,1116992773347090489),(730,136349642858551),(731,95667712679960),(732,32342344752912631104413710),(733,1040451374918820039),(741,824254950418817166),(788,6309281904905026920462),(791,463901001410535438),(803,111611974123661),(819,569507427775132106981965742102),(828,9150593984536695742522),(873,127008761258153),(874,4464621008333423632416),(875,1053965466362183771),(877,5276264235127957438502),(880,1117010369157464159),(922,1094495120471548102),(923,95665095319569),(924,95667176218673),(925,508960089509019718),(926,15436726383),(927,125359158403281),(928,113813011112078),(929,1026938926232289433),(930,7895990143215137570841),(931,15436464239),(932,2914864813214439653390),(933,4058747620858488348719),(934,932353985322532959),(935,1117015863091658841),(936,932357836364963985),(937,4169392038360845123601),(938,102816283074587),(939,1094503917638443206),(940,118761685827727),(941,118761685909711),(942,292766964886405167),(943,4612113896129874362397),(944,544999334170386520),(945,4243165518152533008410),(946,11745312918),(947,495447642164674619),(948,114363102445735),(949,1053962173397557326),(950,9150404794861318774800),(951,118211594543306),(952,1058466873409683663),(953,9150625517433353994438),(954,778304),(955,8412692695292820635790),(956,1026937277300465809),(957,13960339658),(958,13355974798),(959,309521886302103419106020352042),(960,1058448728514674830),(961,1058448729051619470),(962,33249260347934903160397866),(963,1094477526137757846),(964,101167352111254),(965,127558852665510),(966,5755676919061778128928),(967,279807698138857391678005043242),(968,702623118883528763),(969,1094503917638443174),(970,4464634545523806445655),(971,133605831188693),(972,927820692370874383),(973,102266795728959),(974,123156980039743),(975,8043744274976428793936),(976,2039903),(977,8966158060200966676649),(978,481917598943272974),(979,102266258858047),(980,4464575989931483717654),(981,36574175502948083540893744),(982,127558852591791),(983,1013423728900579470),(984,123705125642382),(985,118209782169742),(986,747680009636225049),(987,1117026313418776754),(988,34156212980577554080808998),(989,4464621033075656671270),(990,544997684231733304),(991,102266998014131),(992,4612113896130075885600),(993,7490080713748104462364),(994,8523422700980246069390),(995,1044962122311065775),(996,123709487784078),(997,113811198836890),(998,100065155334207),(999,292766965087731744),(1000,14631256187),(1001,5719040153687721467986),(1002,8412728729038447321295),(1003,1040449725382910154),(1004,37782437037095381020942361),(1005,8929206029652008542303),(1006,563012083009781840),(1007,127008760971415),(1008,1026944424327389391),(1009,1013426478417297472),(1010,436896997979717657),(1011,599232500292460147552742465582),(1012,8043428996612623147089),(1013,1040432131183337622),(1014,9150593984536427307062),(1015,1117015859333111863),(1016,1117015865104793657),(1017,113811266068650),(1018,120407060496417),(1019,963869287847886934),(1020,14315123807345938333762),(1021,98967590600828),(1022,13825335360),(1023,16309330098),(1024,120409073827982),(1025,4612194960923368333329),(1026,12215238719),(1027,1062978718233223343),(1028,123157516910655),(1029,113811198787734),(1030,1094504467595583658),(1031,8670983144970466771151),(1032,37782879889577884168896591),(1033,36876480672772091640733722),(1034,1044962120432017583),(1035,1040432130981970062),(1036,85766269542459),(1037,563013182722654270),(1038,128657693171867),(1039,783712101432008750),(1040,113257147269167),(1041,113261375512640),(1042,121508115734677),(1043,116560246309013),(1044,16309330130),(1045,85769423691837),(1046,1008921229120831632),(1047,8265118739953760731278),(1048,15704899695),(1049,103916332564659),(1050,123159933321309),(1051,128656685785135),(1052,15906513068),(1053,123159598211216),(1054,563016481593032760),(1055,4464503913093844484121),(1056,127007553347726),(1057,4611978786491785805853),(1058,4280162600086766542898),(1059,1117025764200194140),(1060,36876406957861637647237162),(1061,806211407535628314),(1062,8634107617338104471632),(1063,86321998798998),(1064,118208037339289),(1065,136351858475181),(1066,65894353100606904679915537),(1067,8486484158686758821927),(1068,4612235521361185693788),(1069,837768498281513083),(1070,1040432681274704047),(1071,102816753819802),(1072,120409073909902),(1073,15503999119),(1074,4169459592354651783182),(1075,36574175471427834958241839),(1076,842258352066740240),(1077,752161617823416390),(1078,1117021357562339383),(1079,33247858395380902785064974),(1080,114363102060686),(1081,4612235524110098776114),(1082,2398355982998258786326),(1083,1053944579131490446),(1084,69823804902812966394978326),(1085,1116976274834137143),(1086,8929278094399113904282),(1087,1058470170937868475),(1088,309521584070567438007828676663),(1089,6309430548432681304111),(1090,4612230989720387510320),(1091,1058470169796755610),(1092,120960977617083),(1093,13355925646),(1094,6899906536318566621334),(1095,12349530278),(1096,100616455241785),(1097,125358755668143),(1098,13892845718),(1099,1058466322848465038),(1100,102816283074603),(1101,56524034363536096271450254),(1102,544971292731113504),(1103,109413219557518),(1104,74959009184804001494204448),(1106,37783470180869797893832736),(1107,133055739773139),(1108,129207784546474),(1109,4501523521823851372599),(1110,103915594293390),(1111,96218677321870),(1112,1094495670428672202),(1113,508963937799643153),(1114,1490998),(1115,508963937799495697),(1116,8412701699742960402574),(1117,1008926170815332384),(1118,1040445325658235025),(1119,53199082463666751791022216),(1120,1058466323049865370),(1121,8523287566047618203704),(1122,113809050566702),(1123,95667175825457),(1124,544992735355404313),(1125,463918595744325646),(1126,13893189830),(1127,113813011087535),(1129,15906472107),(1130,4612235493320014839850),(1131,1013423728900710542),(1132,12483256432),(1133,11208441998),(1134,13892903066),(1135,986404330495197326),(1136,119860592771167),(1137,563012083009585200),(1138,8120950841),(1139,1040449725315760270),(1140,1058469622188712090),(1142,1058469622188753101),(1143,702630265642000443),(1144,544999334170386488),(1145,968389380955103382),(1146,14430126247),(1147,8966144560948835467414),(1148,114363102478511),(1149,9597206592),(1150,123709085106318),(1151,118761685573782),(1152,99517681959056),(1153,11745444006),(1154,1026944424662982860),(1155,4612109407376003186762),(1156,118211594543254),(1157,100617260548239),(1158,1035947774887903327),(1159,4612235524110098907218),(1160,8486047271589618647096),(1161,569489294552019764384471973930),(1163,136351858401432),(1164,6457135137304368775310),(1166,563016481593163832),(1167,1026944424931451080),(1168,1117012568180719711),(1169,1053968764360220736),(1170,123709890445454),(1171,73148461258487305503301720),(1172,981897980679020598),(1173,544997684567400496),(1174,121506236194840),(1175,16710893632),(1176,8375371309099063795786),(1177,981897978665754648),(1178,4928925148426160401121841047330854),(1179,1094477526070509718),(1180,119861130412127),(1181,614091710215439258525422248109),(1182,125908444364895),(1183,1094477526070542490),(1184,128658095661223),(1185,963883579619401744),(1187,117661569515615),(1188,3505174138770073788433),(1189,8264843975289668640829),(1190,114363102134414),(1191,810742502202212376),(1192,102815075901590),(1193,4612194978517702131759),(1194,1089970077414260850),(1195,1094495120471548054),(1196,133605831123122),(1197,1094498968963555482),(1198,73148683042801838890270862),(1199,1058466322915647686),(1200,71032804631087402479902918),(1201,74962366992199753001402566),(1202,1053956124741918895),(1203,66196141802114401211973664),(1204,1094498968359362743),(1205,133056142303399),(1206,127007620407462),(1207,8634067138824709456076),(1208,120409141239986),(1209,824256049930616982),(1210,806211411226935378),(1211,563012083009732682),(1212,14429716622),(1213,12349530287),(1214,15704481904),(1215,16241868923),(1216,436897547735916576),(1217,549490836887814191),(1218,36876185524866912287866959),(1219,13892796566),(1220,118761685901462),(1222,120407261945998),(1223,1099011914909311159),(1224,12282183822),(1225,102816552321087),(1226,436896997308817433),(1227,7785440296906305273947),(1228,113812004118673),(1229,1013405584474882064),(1230,1058470170803527855),(1231,8375664079363223412878),(1232,837769594638655542),(1233,73450951463264434129682638),(1234,3800425643785434161174),(1235,1058466323519676623),(1236,4612122919274195460125),(1237,1121529911972421813),(1238,1099011915513651410),(1239,563003285842886688),(1240,4464580493531110973495),(1241,43525904807615919315943449),(1242,15571149026),(1243,128655344132262),(1244,127558852665527),(1245,128657491189872),(1246,11745362070),(1247,563016481593196636),(1248,1022377595532795974),(1249,386272052453430792056094580762),(1250,563010432869818430),(1251,563012082808250445),(1252,114363102470286),(1253,968369587530244159),(1254,1117026313418997970),(1255,121510465020114),(1256,14630740080),(1257,508963937866612783),(1258,3468402267055859392541),(1259,14429667470),(1260,102266259095598),(1261,436899197137412125),(1262,436899747228549145),(1263,10067492897),(1264,14497276114),(1265,7785075491592458690586),(1266,8634004035095692427324),(1267,127008022921399),(1268,1026938926433222798),(1269,4169256928723025125408),(1270,4169256928723025199145),(1271,103915862737067),(1272,12483674175),(1273,11745362073),(1274,12282232977),(1275,74960116241692341310070841),(1276,13356171447),(1277,292766964349526048),(1278,14429716625),(1279,102262836715584),(1280,101167352135847),(1281,1117026313418793143),(1282,4169428084752130891850),(1283,1053942376617959478),(1284,129206576603341),(1285,1026919682966642856),(1286,1094493471136768183),(1287,109413689344166),(1288,15704998011),(1289,1053955574985613390),(1290,9150620990736599302200),(1291,8670987648019868377263),(1292,121510666354899),(1293,563010433071145022),(1294,7674566194725924225164),(1295,8670996659067816632520),(1296,128108541313191),(1297,14698373280),(1298,1058448728716075162),(1299,1040450275608510671),(1300,123709488275666),(1301,2398355982998929932313),(1302,47153715423739523023437852),(1303,1094473127419191359),(1304,1310874),(1305,12550668445),(1306,12282232974),(1307,13893034144),(1308,508966138500931664),(1309,13892845721),(1310,13892821145),(1311,8707921672962785788108),(1312,819754099772031039),(1313,1053945129088696474),(1314,463043376393134016744292761661),(1315,3793251340320281355636386915115090),(1316,562985691509030944),(1317,1117021365079072888),(1318,4612194984015730270287),(1319,58829979639870),(1320,1053944579802652841),(1321,113809990828177),(1322,8634058125577939419334),(1323,1026944424931295389),(1324,136354945843383),(1325,8375384821547146109007),(1326,1053968771272630374),(1327,127007486197935),(1328,128655343722619),(1329,1013428126947156118),(1330,8634067138824709480654),(1331,1094503917571096746),(1332,481939042305957930),(1333,123617277192009961460531234),(1334,4612194984016132825105),(1335,133605361385687),(1336,15503909074),(1337,1058459725644292241),(1338,4612235521359776063517),(1339,36574175435380891769315345),(1340,1094503917571113162),(1341,12282232986),(1342,1058470171944542412),(1343,46849823523169655459405853),(1344,4464621029226359300121),(1345,517974436596113470),(1346,549501283456376894),(1347,810743601982406719),(1348,1044962122311327951),(1349,1121529913046376658),(1350,563013732344258620),(1351,1053968769125146726),(1352,120410617757883),(1353,508960090381475872),(1354,118761685926041),(1355,1040455773166624934),(1356,1053962166954868798),(1357,833201669352587296),(1358,113813010702478),(1359,1013424829016653966),(1360,4612194984015663063088),(1361,4169256928723025002513),(1362,102816485294234),(1363,725132872629583952),(1364,1058470170803519662),(1365,74962366992199753001500882),(1366,1094504467595583690),(1367,797172872199495712),(1368,972895730301067417),(1370,119856432111632),(1371,833262149740863630),(1372,10738679953),(1373,1040455773233799366),(1374,69823878770938177635631308),(1375,127008090284182),(1376,1393962652810086960464033542832548501860614178),(1378,100066027626524),(1379,1035947769452257382),(1380,127008761258150),(1381,508960090113040416),(1382,833201669352685600),(1383,29319661214942590274838545),(1385,1117027411990864050),(1386,1058449279075868826),(1387,4612122919273658318877),(1388,129207784677578),(1389,2150183021712667094620374800023562),(1390,15503917271),(1391,14497276102),(1392,517946396499173398),(1393,118761685852310),(1394,837765749569536142),(1395,10738679823),(1396,1089973376687325334),(1397,133056410632375),(1398,1121521666105204940),(1399,8670987640872774353070),(1400,8966176092744169758924),(1401,127008090284215),(1402,1121521666105114777),(1403,8929215044004330766538),(1404,119861331804371),(1405,109413152407694),(1406,123705595478158),(1407,133606435258599),(1408,4612194984016132972623),(1409,130306826453197),(1410,127005942538393),(1411,981886983549706264),(1412,1022377595465416742),(1413,1094478076094898330),(1414,123707608768654),(1415,114363102445743),(1416,8634058125027915120782),(1417,8670987648019868508330),(1418,51133398122525),(1419,614091407983948317823631040568),(1420,7674741838959682371724),(1421,1121529913046163637),(1422,3579064714900315496473),(1423,118761685516438),(1424,11812593834),(1425,9187446931491174793366),(1427,6899906538516851638414),(1428,102816149790893),(1429,55314481242008778347135058),(1430,3578961118363983937561),(1431,1035889492785487943),(1432,8043465016613079097377),(1434,2398355985748178763801),(1435,3505174140969633972249),(1436,103915862720668),(1438,837748703783444496),(1439,4612194984015260295197),(1440,8412557569709665771688),(1441,927840490828922958),(1442,8412701704141141098591),(1443,1040432681274695830),(1444,1094498968359354550),(1445,1053962173465280687),(1446,118211795869846),(1447,1094498968963571890),(1448,3579091739247462580241),(1450,65289853522526062886723734),(1451,74959009054183119290556448),(1452,4169392038360845066257),(1453,98967590600768),(1454,68915671633582329186009230),(1455,125908511481958),(1456,14429716634),(1457,797205857883873312),(1458,9150512885652569923662),(1459,833266548525547670),(1460,842269349196808334),(1461,102266997907519),(1462,33248374904215516744040465),(1463,4612194984015663161404),(1464,8412728729038313152669),(1465,119858981978175),(1466,539796265136745092988350955552),(1467,100065222320144),(1468,100617059385486),(1469,12282355882),(1470,123705327009934),(1471,36573806464478319221088278),(1472,12483739711),(1473,436896997308571670),(1474,9150422813660022513722),(1475,121510666248348),(1476,8929192508411927126171),(1477,3579078226248483471389),(1478,1053962723422486682),(1479,14429839514),(1480,120410953179311),(1481,8043343424920832655420),(1482,702645114417979425),(1483,100617260753046),(1484,127008761053359),(1485,96218677321873),(1486,4464621031976145002543),(1487,990912328639144093),(1488,1094503917571219657),(1489,599192298822948977579982561306),(1490,1121524412602171542),(1491,128658296397871),(1492,1058466322915647630),(1493,8670983144970063831185),(1494,9150422813659485626426),(1495,9150548930945954291766),(1496,136355079921832),(1497,108863933505672),(1498,1117015867252736089),(1499,1053910488633172043),(1500,7896134288640320413774),(1501,118209782218815),(1502,128104850071694),(1503,4169459615996366561297),(1504,3800466176732373311510),(1505,1094503917571096749),(1506,1058460825156141226),(1507,70730204164734479723208846),(1508,1008925627905581208),(1509,119861331779735),(1510,118209782366383),(1511,981897980947456058),(1512,4501523517975896342554),(1513,4501419935184466886730),(1514,436899747497377824),(1515,292764215570333721),(1516,563010432869605435),(1517,396364601467985990),(1518,436884901674221593),(1519,436899747497443360),(1520,1117026313418735794),(1521,1089973376687399062),(1522,544997684231815238),(1523,120406858768467),(1524,8670996655768945770638),(1525,927820696397815889),(1526,100617126535310),(1527,8671001163217602461900),(1528,463919145969926223),(1529,1035941172315086919),(1530,702614872478982169),(1531,1117019716348870822),(1532,12349530255),(1533,1117019159747502185),(1534,126459072635059),(1535,100616052621465),(1536,8707921672960638042284),(1537,963853891463290969),(1538,8265069165717538734161),(1539,123706803404945),(1540,114363102257303),(1541,129207784276138),(1542,74962330076133126856122473),(1543,9150639029324163661929),(1544,1116991675178483832),(1545,73148277209932459902959638),(1547,8966176091094701007063),(1548,124806650757288),(1549,8412557571359201657000),(1550,133049028092016),(1551,113811266068646),(1552,129205167063215),(1553,1099011914909573335),(1554,4612194978516896579613),(1555,8043708236831480209423),(1556,4612194984015327404061),(1557,68915671624569631903293594),(1558,56826155070416369027842188),(1559,1094478076094898346),(1560,8670987648569691291822),(1561,8412557571909225906343),(1562,127558852329615),(1563,113811198918822),(1564,128655343706224),(1565,4464630029828476837910),(1566,1053969871388991654),(1567,1094477526070509711),(1568,129207784317098),(1569,4612231017210057261081),(1570,1040432681274720431),(1571,69823878640316744065187990),(1572,4612231017211802509372),(1573,1040449723772100783),(1574,4612194978517702271008),(1575,1121521114201645228),(1576,1117019716349255887),(1577,819743103312715800),(1578,486447588594638895),(1579,4243188036150669795353),(1580,118209849516186),(1581,1026938926433222801),(1582,1008905284121591904),(1583,1035926881885814886),(1584,119860592869471),(1585,1094502817254269129),(1586,1094495120404390089),(1587,549472143847866394),(1588,101167352037529),(1589,1094501717473976503),(1590,1094498966815842487),(1591,8966176069101918019757),(1592,9150634513085857333390),(1593,1094495670428688586),(1594,5030636815415312259349856510435528),(1596,100617059246143),(1597,1040450275608486038),(1598,981897980947685454),(1599,69823878775441777262977166),(1600,4464621029226963132433),(1601,129207784399023),(1602,1040455771018895529),(1603,810742502201974899),(1604,810742502202245148),(1605,8929282601847367581901),(1606,963853890657984601),(1607,1013424276105830489),(1608,702640713217220636),(1609,891791900586811473),(1610,7896161342679785365682),(1611,7896044216647773003834),(1612,12349530272),(1613,15503655095),(1614,118209782218897),(1616,133605361377423),(1618,9150512881256066572303),(1619,8929192508411994366102),(1620,8043483056850581823504),(1621,123152752181295),(1622,8486430117692468551751),(1623,128652525133840),(1624,981886983012835344),(1625,3800421136337515962385),(1626,4612231016111888195632),(1627,9150548933144977547322),(1628,8043618171438351753274),(1629,4169428079254035374094),(1630,614087780320883600220469518383),(1631,1035941172180926526),(1632,684613671666475032),(1633,1089999768120082543),(1634,128658296504431),(1635,1035951073422860384),(1636,126457662636143),(1637,1008923972597653593),(1638,1053968767111782428),(1639,1053968771272532058),(1640,8255332464),(1641,136347697217651),(1642,118209782341695),(1643,851247403742085146),(1644,1117026313419071698),(1645,128658297176175),(1646,1035947773545898086),(1647,4464621029225755172881),(1648,126456320352314),(1649,126458870489184),(1650,770182610516664370),(1651,1089994267609227360),(1652,102262836715632),(1653,1117015867252408409),(1654,1116994970424639603),(1655,1053965470590263392),(1656,1067415241073942608),(1657,136354877866095),(1658,4464621008332886638617),(1659,684626314707599393),(1660,837753100084658209),(1661,11677859903),(1662,119855022694464),(1663,100615649960081),(1664,806211407468380186),(1665,4464404825654161514513),(1666,119859250683968),(1667,927843786075037774),(1668,119859250684016),(1669,74957828543627195104747552),(1670,100615851294873),(1671,128658296397888),(1672,9150427335406289895487),(1673,1035941176476033082),(1674,1035945575864393792),(1675,120410079993939),(1676,113257952690235),(1677,684626314707607585),(1678,8966135556498762973388),(1679,981886980730896443),(1680,15100993681),(1682,123705595445390),(1683,8523413694331284431046),(1684,702597279957516320),(1685,56220806554729838962737184),(1686,1040455773233799369),(1687,8670987648569557074094),(1688,1026937277166207071),(1689,4464621029225755320337),(1690,68917073739274662092333259),(1691,37783396483965495401701393),(1692,71032804631086303169601739),(1693,133605160050901),(1695,74962366992198103599915208),(1697,1013428127618687177),(1698,56221765875503560011464736),(1701,8080394565991432429597),(1702,5608458752490387775512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdae06880db0b7d 0x33407585b31085 0xdd60ac80af0ace 0x2cfc37845838eea) (w 0x11f42808c1d0e46 0x20ac478861c8de3 0x157c37885570492 0x210e14e8b0e8aaf)) (q (w 0x17dc2e88a770ee9 0x2bc06680eb01da 0x1c7c59f861c9147 0xfbc2ab48d18dd6) (w 0x188439686ef0aaf 0x1bc6378851a91d7 0x11dc37889b30c05 0x1bc63ba88eb11a2))) (q (q (w 0x187c39385570dd9 0x1caa2abc7750de2 0x1ccc3928625167e 0x10d43ad46f18de6) (w 0x2252468c0af0122 0x1d6c2c58447036e 0x6de46880af0122 0x22d43ba81f90aad)) (q (w 0x2074187455782b2 0x155c378481d818e 0x295c1c0881d008a 0x314446887750872) (w 0x6dc22580af0122 0x155e6a685de8703 0x147428f8c0d1839 0x175c06d85fc8de3)))) (q (q (q (w 0x3241c1877691d7 0x1bc21c1c0af0752 0x22d42da844b18a2 0x252432946f182b2) (w 0x11437886010bb6 0xecc42185b50706 0x2440db8381071e 0x2bc3ba8159116a)) (q (w 0xdfc41441b791a2 0x323c49343818eb6 0x1c3c52a8381108e 0xa14389871516be) (w 0x24405788d1036e 0x177453a85be836f 0x34c2116c55f045a 0x6dc3ad83a91a72))) (q (q (w 0x1c3a0dbc0af0122 0x6dc3898b5f0f7a 0x1d6c1c783b30b6a 0x2440ac80af116a) (w 0xe063ad8090836f 0x27dc6118a89162d 0x116c08384570e26 0x56408484550206)) (q (w 0xe0469a832a8707 0x6dc3ba8383123e 0xc3a0dbc091015e 0x1532195c3e5017e) (w 0x5c06580a110ee 0xb540258311002a 0x39c07580ed0656 0x2bc48f8775019a))))) (q (q (q (q (w 0x2440db802503b2 0xe04025894c8703 0x162c04843818122 0x12c44583108707) (w 0xdc22a6c82907be 0x15343888927087a 0xe0c383877b08ee 0x1c543878a7d0e16)) (q (w 0xe0422a82850e26 0x2440db802503b2 0xebc14a8ade8123 0x6de0488939015e) (w 0xa0413e807b038d 0x71c3ed851a838f 0x23840db890d08ee 0x24449c892111ca))) (q (q (w 0x2bc6a18024836f 0x6de0db81d90122 0x176a0e3c0cd0775 0x1ec5a2422d845a) (w 0x2440db828104fa 0x184c20c861086e3 0xef407383750703 0xe0e057877506e2)) (q (w 0x153620c8b590bd9 0x17402f816d0069 0x250c518803d013a 0xf0c15e81f90a9a) (w 0x7e43af405d928e 0x35419c894280bf 0x7e4288892d00be 0xfec1c08d4b116a)))) (q (q (q (w 0xe0c3708159015e 0x17e0db8371077a 0x10e4012805d1169 0x9f40ac80af00be) (w 0xdc437081b70122 0x1064365405d8706 0x1743ba405f8dbe 0x5b61ba8a2c80bb)) (q (w 0x39c0668a771055 0x9242df80af0eea 0x2bc3ba80ed01ce 0x1cb40cf88a0857b) (w 0xaf459b43718bba 0x56445a8775019a 0xa4c58785e2857b 0x17ec2fe85f90ac6))) (q (q (w 0xb540758775057a 0x6dc217858b0656 0xa4e02e80af0122 0x3b407580cd06e1) (w 0x1caa15ec0af0eea 0xaf414985db0ea6 0x1dd42d980ed019a 0xa4e057815901d6)) (q (w 0x9aa15ec2491519 0x12c40e432b8b66 0x6dc2cd829300ba 0x12c3bb41b780ba) (w 0x9fc05784390566 0xa4c02e80910502 0x106432e405d836e 0x17ba048c1590cbe)))))) (q (q (q (q (q (w 0x2b7a0dbc5ed0832 0x7dc2094293853a 0x1a1c614868c86e3 0x1721c1c60b0d0a) (w 0x29d202ec0af0ad6 0x10ac02e43c38abe 0x1dd42da8b588857 0x3b4499852d0873)) (q (w 0x56449480af01d6 0x14b44fe89388a23 0x56449481fb16b2 0x238428889210eea) (w 0x298c00887c88a23 0x1444499854d80e2 0x14b2288c939015e 0x7ec5ac456393fa))) (q (q (w 0x14422f7c1591252 0x1d4a288c0af0ad6 0x197e0ac80810b66 0x17419489050525) (w 0x2d7a36fc511015e 0xc5436f8713109a 0x197a36fc05d0a22 0x1b7c012465f81b6)) (q (w 0xe8402e46df83b2 0x15ac36f43a1833e 0xdd431046df815e 0x29921bac0af01ce) (w 0x2bc6328349123e 0x1882378c6df00ba 0x2bc1f483fb0786 0x1c4603d8b1e8787)))) (q (q (q (w 0x8e4415809d016d 0xccc17a88eb04ce 0x1c441d983a9120a 0x1cac0fc8c1d0786) (w 0x56405785670cd6 0xdd436f86f100ba 0x2de3ba872d0e1e 0x39c0ac85b302d9)) (q (w 0x5b605780ed01d6 0xbd62ec8b590bfd 0x20f42ed8b590c01 0xbd41bac1590b66) (w 0x16cc5ac822c8787 0xccc1588743125a 0xbc41fb83fb123e 0x1740ac80af07d2))) (q (q (w 0x8b637880b70dbe 0x1cbc0fc854d05e9 0x159e0ac80af0cda 0x67c5ac88850bcd) (w 0x28c404e85be8ea7 0x12bc2808753057a 0x2bc2a68159116a 0x175469b8684857b)) (q (w 0x1b7c15e81590cd2 0xba416c42bd8aa2 0x153636f805d07ca 0x176c34588030c49) (w 0x1534050809d057a 0x29941a183330ace 0x1b7c02e80af045a 0x1dd405b86f102da))))) (q (q (q (q (w 0x352c3a18b56816f 0x189c15885dd01aa 0xfdc1fd891f0666 0x174057842d05e2) (w 0x5b60ac86710dbe 0x34ac06a83330bb9 0x15341a1809d0c4e 0x1b7c02e80af14ca)) (q (w 0x5b40ac867103f2 0x1532116c0b70e66 0x1b7c0b6822d0142 0x27f205bc775016e) (w 0xcdc057816d81da 0x17405b8281050a 0x1743ea80ae816f 0x24141a181ea845b))) (q (q (w 0x2bc1968329050e 0x2dc36f822d00ba 0x1924027897883d7 0x1c1c21e88a310ce) (w 0x1c3c61189551512 0x115c38986650e16 0x1154081845b020e 0x56405b81eb0212)) (q (w 0x2de057856b0dbe 0x19da0f5c70f050d 0x200c4a1422d9102 0x220402f83650666) (w 0x1b7c02e80af03f2 0x1dd405b893d0122 0x941c084190cee 0x1b7c2a680a1013a)))) (q (q (q (w 0x2dc4a386e10856 0x1dd2140c0b7077a 0x3ac31085fd0fb2 0x56433580cd01ce) (w 0x2252158c0af0e5a 0x50c1538c370026 0x174057832d0282 0x1a1c3108243044e)) (q (w 0xf8c04b80a1013a 0xac4390855f068e 0xca419681eb0e5a 0x2bc14086df0856) (w 0x7e43ba424380ba 0x1a1a15ec1590cd6 0x1ca415e888110c2 0x1cb4158804b0486))) (q (q (w 0x1cac05b86dd0dbe 0x90e14081590cd6 0x2bc14083310785 0xac60fc824300ba) (w 0x16f215ec06b15c1 0x1f042e243338742 0x2741998b5906d6 0x2bc198834707c6)) (q (w 0x2d642fb433380ba 0xca419982870ba2 0x174057832d0662 0x175432f85fa8667) (w 0x2bc19881f90666 0x1b7c140824300ba 0x2d642f243338856 0x1dd42d983330b86))))))) (q (q (q (q (q (q (w 0x2bc140833102b2 0x2df2199c24300ba 0xf84184833780da 0x2bc02e87e1068e) (w 0x17441d0877486cb 0x1b7c19983650e16 0x2bc14083310856 0x1802199c24300ba)) (q (w 0x176c1b283a18872 0x564199866f0e26 0xa04198842b0dbe 0xcce121805d015e) (w 0x16cc5d6888105e9 0x2bc14083310562 0x2dc012824300ba 0x2ebc1ba42b182b2))) (q (q (w 0x1dd42d982b105ea 0xa0419880b702b2 0xccc121805d015e 0xac60758a3a816f) (w 0x2de05b8281015e 0x56433783a10485 0xa0419880b70bb6 0x2bc158805d015e)) (q (w 0x197c12140b78502 0x17405783310bba 0x180c3ba80b70502 0xa0405782b1016e) (w 0xc1c3a680c6816f 0x2dc05083e50612 0x174140842b0dbe 0x8b205bc0af0ad6)))) (q (q (q (w 0x1b8402f841903f6 0x17e04883bd004a 0x8b649085ef0ee9 0x24a40fd841718c1) (w 0x36c173415982b2 0x27f447089330a5a 0x2bc11f815901ce 0x24cc490893918c2)) (q (w 0x2bc2b58775179e 0x20a44828a6e82b3 0x2bc639834905a6 0x11440484243816e) (w 0x27410240918dc2 0x1dd2140c0af040b 0xef414083810122 0x6dc21581590486))) (q (q (w 0x2460ac842b0486 0x2bc21884370e21 0x24402f815980ba 0x17c0ac81b680bf) (w 0x8b42b1405f8f42 0x24cc49c843711c2 0xe02048c05d015e 0x288c05780e70b06)) (q (w 0x17c0488159077a 0x24611c875c80bf 0x17e057856b00bd 0x17405784310525) (w 0x203a116c05f036f 0x29f422a8a1f068e 0x2dc116802503b2 0x2bc02f832d0652))))) (q (q (q (q (w 0x6dc012422d80ba 0x225a0dbc05f03b2 0x29f4224804b053e 0xca405b822d036e) (w 0x17602e80af00be 0x17e22a84590945 0x2741c080d51a51 0x27cc39c8943018a)) (q (w 0x174075833900da 0x106433b8775015e 0x14440ac8947004a 0x56603680c4816f) (w 0x3ac28880b70142 0x3ac51d80af00ba 0x155a02ec0af00ba 0x34430540af86d6))) (q (q (w 0x1742b440b78bce 0x7662da8658836f 0x8b62c284bf0e41 0x1d22121cb930dd9) (w 0x443ac42818286 0xb9e02e89848527 0x172217ac05d154d 0xc1e360869101c2)) (q (w 0xc262e680e10d29 0x1092199c0e10ba9 0x1744ea436580ba 0x79e02e81e686d7) (w 0x17ea1bacb310d29 0x108a1c0c69f01be 0xce42e243a180ba 0xef63398cf901c2)))) (q (q (q (w 0x27121e1c1fb10f1 0x102a20bc05d04a6 0x268c22282f70f2e 0x108e22a8bee8833) (w 0x109613e827f0809 0x2d42199c3330df9 0x36c2e7442b80ba 0x28c221ccd1b0be6)) (q (w 0x131434f4451819a 0xbdc68e45118d22 0x1a72296c9a3088a 0x33622a6c6910992) (w 0x87c68f45518876 0x2af22afc05d0aaf 0x17440845639052 0x161411686c68acf))) (q (q (w 0x161602e85570b07 0x273456c833b0b51 0xfa439e84450f2e 0x265c53c45a980ba) (w 0x157a2dac05d1556 0x2f822d4c5850b52 0x155a2f7c10908aa 0x16a437786bf097e)) (q (w 0x160c20b455780ba 0x14b422c8a568b53 0x16a44d185990832 0x1f441298cbf0aae) (w 0x155a2ccc05d043e 0x1241db45578ad6 0x16a610785ae876f 0xc241ba82931439)))))) (q (q (q (q (q (w 0xbc417c8365019a 0xfa44f0835f080a 0x1afc2ab86e5063a 0x1c9a184c5990dde) (w 0x155e38a8a4f0b6a 0x1cb436784bf0abd 0x159c38543098612 0xc2621483088abf)) (q (w 0x1f43d980a90191 0x1f4439e81e68153 0xc242c2852d043e 0x161602e83d28613) (w 0x166622a84571369 0x66a1c0c3810df9 0x1fc571419b847a 0x10e467b86968b5f))) (q (q (w 0x19be2228d2c8cbf 0x2b4a36fc7910d41 0x19ca370c98f0362 0xf405743838706) (w 0x1b3a378c07b0192 0x264c0db45778aee 0x2bcc3a6c5830e73 0xfa4184838309d2)) (q (w 0x1d4e2038429085e 0x1d4c2238a030e99 0xfa4184838309d2 0x1f221c1c407085e) (w 0x10bc203474d8526 0x1742c18a988ea7 0x1a3452686868eb3 0x28a23adc6770d0a)))) (q (q (q (w 0x2e042b4475d86be 0x28c062475f80ba 0x1d4c3e8875f00fa 0x1d7e1c184190e7a) (w 0x1ef23bac8ff126d 0x674064479183b2 0x1cf439c807d0f43 0x1d4c1c184190ebe)) (q (w 0xecc67a86028e73 0x274439986a70e22 0x201c15387390a6a 0x102c17b82eb0ebe) (w 0x2e1c20383830eba 0x32743c847398ea6 0x183434e80cf0b8e 0x1bc435286a10bd2))) (q (q (w 0x1ce4388838f0766 0x101c1c184190ea6 0x1c4612b89ea8833 0x1f2403888690189) (w 0x1c606880d50be2 0x1c4239cc0cd0e21 0x201c153873900e2 0x1bbc20582f705d6)) (q (w 0x1a5412483830eba 0x106437a867b0c2a 0x1c62038b870612 0x170a153c1130c05) (w 0x1c21c1c5d3021e 0x2d02038c4070ad6 0x13a40db4407835e 0x8d420382328817))))) (q (q (q (q (w 0x10660d88bcc880f 0x1a442e1c42b0b8d 0x17412b85688e73 0xef61de867c8ea7) (w 0x17b21e8c05d07a1 0x14923aec65d17ba 0x26c42845259796 0x100c5b885628ebf)) (q (w 0x154452647918802 0x1a3434385670676 0x15461f486770d0a 0x1f0602e8a4513c9) (w 0x1c841e987551581 0x18c438487250d3e 0x1f042ab82e70d6a 0x11542798a57054a))) (q (q (w 0xcec201840107d2 0x69c15542e780ba 0x1b3432e87c114ae 0xaae1f486c30d22) (w 0xf4e2148d2d14ad 0xaae15585570abe 0x264c2b1833b05ce 0xfa420c842f0852)) (q (w 0xb9a217c4030802 0x11543c88c6b100a 0x5043a442e7885e 0xfa440282aa8aaf) (w 0x273419d842f0806 0x15b4635840105ce 0xc2403884e90aa2 0x16ac13d88e28557)))) (q (q (q (w 0xc741228977051a 0x1a1c33e82c70ae2 0x1a1433f868d0ce6 0xa3622e862b0cee) (w 0x14a424281d51831 0xa843d680ab0296 0x13c427982330462 0x4942428c3c8157)) (q (w 0x2ac125824d0216 0x15ac14689e108aa 0x1eb2055c3e909ca 0x2ae05585270542) (w 0x11ca08cc1190b3d 0xa3615081d5824a 0x1c415583090156 0xb9e0f883ba8157))) (q (q (w 0x17b4217c0df0225 0x1a442a8c6c90cba 0xfa43e9455f8d82 0xcec279823300ba) (w 0x10ec3ad84e914e2 0x47c23845638612 0x93460c84850542 0x10ec3ad85630496)) (q (w 0x92e03882ab0612 0x27642b1c1971541 0x1a3433986870cfa 0x15c602e86770d0a) (w 0x32a2cfc2a11575 0x1ec11a82591106 0x26c616858301ca 0xbe463588050056)))))))) (q (q (q (q (q (q (q (w 0xbe602e83b91636 0x14960d8852512d1 0x42c242811f08dd 0x167c17c824d0542) (w 0x101414285711636 0x15ac055824b0f2e 0x2ae03883090556 0x13cc24a88990485)) (q (w 0x13a41f483d30876 0x1bbc37a86ed095e 0x2a1208fc6e90f22 0x1b94635824396e6) (w 0x1bbc33d84e9023e 0x1c418480ab0d7e 0x50459040ab8b06 0x1a142b3868c823f))) (q (q (w 0xcec15683e90cee 0x2ac2238797139a 0x275a125c30900e2 0x92c2b642ab8136) (w 0xab458086e48497 0x1bbc37986eb08ee 0x1afc37a867b0dda 0x2ac03883090496)) (q (w 0xbe63cd8a4e8497 0xbe4054c0490151 0x19dc34286730ae2 0x15ac12542f98ad6) (w 0xc2426d82f887a7 0x6da237c0710496 0x20143ac44958b06 0x1494506446f88de)))) (q (q (q (w 0x1c412582f908de 0x2ae05584470612 0xf4c37284190485 0x19ec37786bf09d2) (w 0x1b92121c3090156 0x1afc34a856b0902 0x90c32186f5095e 0x92c05586ed0dde)) (q (w 0x1f443cd85688157 0x2ac2968d130ce6 0x2a402e82438612 0x9ec4e385948153) (w 0x14142a784771256 0x2b0450a8683037e 0x195c3cd81f90b6a 0x19d433f862b0d02))) (q (q (w 0x16bc343868d0d16 0x100c5b88a57054a 0x1a0403883e90802 0x19cc33b80ab0fa2) (w 0x2a603880a90612 0x19dc4f8898313b1 0x2a418487d100ba 0x27842798a168153)) (q (w 0x27820dfc1510462 0x2b4443823709e6 0x100c2118905037e 0x2b6055815100e2) (w 0x6fe17b82eb100d 0x1014125c35f139d 0x2a405580ad037e 0x34fc5b8866e854b))))) (q (q (q (q (w 0x32fc17cc4450b32 0x201402e80710156 0x7e449a43d3854a 0x2fec20cc10f0807) (w 0x1a9c38f86710e66 0xac1e9853513a2 0xa9417c873d100a 0xa9602e80710156)) (q (w 0xbe65b885af14ad 0x1c415281b10bde 0x1742c442a58152 0xaae14982aa87a7) (w 0x92c155875f0799 0x109405480710557 0x81c60c40a9854a 0x1dd449b83cd0236))) (q (q (w 0x1b8417584b700fe 0x2ac212824b080a 0xa962b580a8840f 0x291a121c05d0486) (w 0x43c33543cd80ba 0x37c54944238e32 0x20141e9802a88df 0x1e3c33843d380ba)) (q (w 0x14d44e886a70e3e 0x1634253814107a6 0x90c0df88050056 0x92c20282eb05ee) (w 0x17415280ab0a5a 0xef45498686837f 0xc241f486770cfa 0x1fc3c34243854a)))) (q (q (q (w 0x128c12184b7189e 0x92c20282f705d6 0x6fc05582a50152 0x43c23b84028153) (w 0x190c39e86ef0dd6 0x2dc452b80ad0cde 0x19ec37480ab00e2 0x1bcc33086950612)) (q (w 0x109415540ab8152 0xc2433d80710156 0x17c2055c56b0152 0x1bbc34a846f0ebe) (w 0x2ac372867b07d2 0x2a418486bf00e2 0x2b637482f88157 0x16a41ba8a930ddd))) (q (q (w 0x1b940d883e9040e 0x2ac03880ad0d7e 0x1c605483090cf6 0x2a62e3825916d9) (w 0x17c2055c18f17ad 0x1982056c5fb0a7e 0x36454941bf940e 0x86610c86cc840f)) (q (w 0x109a121c05d06ed 0x1741ea424b80ba 0xaae02e837a854b 0xde2175c05d06f9) (w 0x1741eb42f980ba 0xc0602e83008613 0xbfa181c05d0605 0x17418242ff80ba)))))) (q (q (q (q (q (w 0xdd602e881a860b 0x10221bbc05d120d 0x174541437980ba 0xb8602e82e086f7) (w 0xaa1bec05d15ad 0x1745ec402b80ba 0xf4e02e89a8877b 0xd5a1eac05d1389)) (q (w 0x1740fa435780ba 0xf5e02e876683eb 0x204a202c05d0aa5 0x17426a440980ba) (w 0x17602e8966884b 0xc22213c00d16f1 0x62401544d5812e 0x14b603582f88a4b))) (q (q (w 0x90a2a9c0e70c19 0xfbc1b545678676 0x15a603582aa86d7 0xaa1b5c2c706d5) (w 0xe2434945718316 0x162616183008713 0xbaa2cfc0371195 0x1f5a2d4c28b067e)) (q (w 0x3412845ab859e 0x16d62b5870084a3 0x10aa2f7c2890589 0x2174015442b87d6) (w 0x1c4413381f1031e 0x2924398462b84d2 0x19be06d84128c63 0x9ac1dd818f0ae1)))) (q (q (q (w 0xdde16183768cff 0xd92370c07f1311 0xc7418146ed862a 0x1d5604f8c2a8e13) (w 0x3123acc3150495 0x113a3adc09b01ca 0xe3c125412d825a 0x17fc19c85d8889f)) (q (w 0x6da3b3c0df01c2 0x1d9c35147758982 0x1b2c26681b68ecf 0x14e02980ba8f0f) (w 0x1e1a3c7c4bf036d 0x27cc12986511476 0x26c04e86890a76 0x176406a862308a2))) (q (q (w 0x14ee35180cd0672 0x1cc428482ad0d11 0x1a2424b8650855b 0x301a24bc25304ae) (w 0x63c0cb802b066a 0x1cbc3948203055a 0x34431184970ad6 0x14ec2ff80db0bb2)) (q (w 0xab63b387010d46 0x1c4224bc10f0f75 0xf6456c453b8492 0x1d4e26087528e03) (w 0xace15b82b312bd 0xade04b809b1385 0xc123b3c56117a5 0x39c4a84787806e))))) (q (q (q (q (w 0x1e5e05083e48f23 0x1a923e0ccbb0d41 0x1f261ce8399125e 0x21c3e9c9dd0bd1) (w 0x2e8a3ecc3ed03d2 0x25c03c87d90362 0x28434a809b0c1a 0x35c4fa85c68fb3)) (q (w 0xe145c447db819a 0x234403c88f1007 0x1f6c3ec86931023 0x7fa3ecc09b0c1a) (w 0x1d8c35181b11612 0x1a542b286931a2a 0x23440147638d3a 0x5c06488d70ec6))) (q (q (w 0x1e4086800f08ca 0x1f6434b80a1012e 0x1a5c1cc8b8a8fb7 0x33405080ed0d2a) (w 0x17a2401c2530ce6 0x1a82401c80301d2 0x16e42e3437986f2 0x206e58883129027)) (q (w 0xc0a40ec06905d5 0xfbc0fa48298642 0x20ae14482ea83eb 0xfac34b83ef0aa5) (w 0xf4619f83d08aa7 0x20f634f82c70ac2 0xf023b3c2c70ecd 0x158421d818d0282)))) (q (q (q (w 0xf06009869f0aca 0x154c2b088590d41 0x13fc12986731326 0x154c3b3833b09ea) (w 0xf0412986731326 0x12a42a9883d0d46 0x1a7c12986731326 0x545a586910d2a)) (q (w 0xde21e0c6a7100a 0x94c3398993019a 0xd321bcc6970b8e 0x2c3c5c682d90506) (w 0x17419a837900b2 0x3341b786970732 0xf0403685e9002a 0x94c3398993017a))) (q (q (w 0x10dc604405d900a 0x201412986731326 0x2f41b7805d10fa 0x94c33983c11326) (w 0x1f8c1a3888880bb 0xb661298673085a 0xb641bcc7e50d2d 0x201417e8c09062a)) (q (w 0x19cc1e08993019a 0x1b42f4805d04a6 0x17a4165865880bb 0x238c35342cb80da) (w 0xcd40c786a10642 0x3b42e3869f100a 0x2e3419d82cb0d2e 0x17434883c1017a))))))) (q (q (q (q (q (q (w 0x17612986731326 0x12a402e80130f01 0x1e41298673100a 0xb2e190830080bb) (w 0x30d216cc3991595 0x2d6c08ec11d027a 0x32c34d8c4710be 0x94c339805d0142)) (q (w 0x245c29484708783 0x3c5fc8011010e 0x19cc05080cb0782 0x171a1e0c05d04a6) (w 0xf447d842d8f82 0x28402e80cb006e 0xf0434e82530ce6 0x1a5405080cb0952))) (q (q (w 0xf0602e82530ce6 0x140443981a70799 0xcfc2b086a70aa6 0xf3612986730782) (w 0x26c2c28b150c19 0x15841e680c5012e 0xcfc02e82530ce6 0x48c23943cd8782)) (q (w 0xa7c3c08b4a8a03 0x32a2c2c04f024a 0x1f6417e805d11f6 0x201434b82530ce6) (w 0x94c15b86728ecf 0x2b3c2f442b78782 0x19cc3ad8d0d0b8e 0x314066869104a6)))) (q (q (q (w 0x1d6e02e8697100a 0x17406280cd0fa5 0x1a5c1e0860d07da 0x1f0407487388f83) (w 0x3343ad860d07da 0x1743b382b7018a 0x1a5a39cc6970782 0x16e434f42b7856e)) (q (w 0xf3c1298673142e 0x10c2e380370782 0x25d451245b98d22 0x15842dc843b0896) (w 0xcfc27282530ce6 0xadc40586970782 0xadc065873900ba 0x154c35342b780ba))) (q (q (w 0x1a942b582b68b73 0x16e43b142b7879a 0x32c064809708ca 0x4341e083cf06de) (w 0x1741298673126e 0x19cc0ce8804879b 0x20141e6819d84a6 0x200c2e143cd80ba)) (q (w 0x19cc04d860d07da 0x32c06683c104a6 0x19cc02e81471326 0xbf41e6814784a6) (w 0x12434b82b70d46 0xadc35182fd079a 0xafc01143cd8ad6 0x4942388019177a))))) (q (q (q (q (w 0xb141808289006e 0xf04163805d0aca 0x2dfc34e86a10642 0x171c32c880500d6) (w 0x1a9407585e901da 0x3c409081548b87 0x7a448b8131043a 0x94c33981b1126e)) (q (w 0x122c02e80eb0b86 0x19cc3d089928b87 0x16e43ed473984a6 0x7a4098821d10be) (w 0x19cc1e081b1126e 0x17439c80eb04a6 0x111427682aa8b73 0x1964402806b142e))) (q (q (w 0x17a434f839d0b72 0xdbc39c80eb0b86 0x19cc1e083cf00ba 0xaae35282fd04a6) (w 0x51e40284a9028d 0x24dc0f487d91a21 0x51c12986730362 0x51e155869700ba)) (q (w 0xaae01b80431025 0xadc35183cd028d 0x30dc11781fe828f 0xdbc40d8447002e) (w 0xadc3518739017e 0x51c34888050b0a 0x19cc02e83c1079e 0x235c34b43cd84a6)))) (q (q (q (w 0x5c46782c3051e 0xf0440283cd0f02 0x1a4439c80bf012e 0x17415b86a3028e) (w 0x94c339809b0c1a 0x235c3ec86968783 0x2fc1e08937002e 0x1a4439c82530ce6)) (q (w 0x17415b86a3028e 0x202c0ce80ca8783 0x1a8c0a386910782 0x1a4202ec05d056e) (w 0x1a4c03d869b13d2 0xe2a0a3c0bf00ba 0x174349807b086a 0x1a8419082c4833b))) (q (q (w 0x3b42e380a10d2a 0x1e0434f8289028e 0x201c40280bf002e 0x94c339819d011a) (w 0x264a0a3c05d0d26 0x23462c419d9776 0x174349819d028e 0x32a15bc2530ce6)) (q (w 0xadc03d82c58952 0x174349819d028e 0x1a4a0a3c2530ce6 0x23d215bc05d00f6) (w 0x2fe406543c193c6 0x6c415b8ca6879b 0x1a4c1298673011a 0xadc16244a980ba)))))) (q (q (q (q (q (w 0x29fc30642c58952 0xb1405086950136 0x23d2276c2530ce6 0x285c3c0846517fa) (w 0x201417e84ed0d3e 0xb1405f80a10952 0x19cc02e8693033a 0xb0c147446584a6)) (q (w 0x1a4414e828f919e 0x284306869508ca 0x201416280970136 0x19cc02e86930952) (w 0xb160a3869704a6 0xa74306828f0d29 0x19cc04b809b0142 0x20140a3869704a6))) (q (q (w 0x17434982c5044a 0xade15b80ca851f 0x89434887cd051e 0xa3e02e8693058a) (w 0xa3c0a382ab0d2d 0x2e4434a8a250d3e 0x1a4c1628225100a 0xadc129867300ba)) (q (w 0x25c05a828e8557 0x1a5404d860d07da 0x94c33982ab0142 0x1e0205ac1470d2e) (w 0xfb405a869f0782 0x28405f860d0d2a 0x201415580970136 0x51c34b82c5044a)))) (q (q (q (w 0x19cc02e8693033a 0x102202ec2530ac2 0x84408540b587de 0x315c2f440bf8426) (w 0x6a434341478cb2 0x17a40358658851f 0x7662d981d88557 0x1bf215bc2cb0b8d)) (q (w 0x201401542c58986 0xf06563871e8597 0x1cf21f6c7ab04d5 0xd92232c583088a) (w 0x14cc0db44a9864e 0x6da2c2c4bb09db 0x12f40db45b38976 0x170e0928c368b73))) (q (q (w 0x1e1237ec4cb036d 0x2845f447398996 0x14dc29a86730d2a 0xa9434a475b8d36) (w 0x1a723b1c2c305aa 0x1d6c3b1476797ca 0x2a7c18747858d4e 0x1e1404b89908f43)) (q (w 0x1e8416a869507de 0x3223c2c60d0d4e 0xc3c18a807905ea 0xfd44c880970ec6) (w 0x1a9c3ad87850d2e 0x154c3e9869685eb 0x1a4c06680e701c6 0x1a5403c89e90192))))) (q (q (q (q (w 0xbd44c8869b013a 0xc5c2ca42f58d4e 0x8fc11343178636 0x1d6e26481b68aa7) (w 0x6da001c0030485 0x1245ae4763896a 0x1e240d581210f0b 0x218c40b47a18e1e)) (q (w 0x4843d081ee8f57 0x12f40f347a180f2 0x1a2c0fc86728f83 0x15a61ce85688f9b) (w 0x2b2a3e9c3970741 0x7c04947d9872e 0x1f8e0cb89d28fb7 0x1e02401c4751361))) (q (q (w 0x6260a88189025e 0x2b2a029c05900a5 0x65c2b84805871e 0x168c3674571831e) (w 0x1d1c0db48078e0a 0x20f61cc85bc9027 0x210e1d08be705f1 0x211e30185310bfd)) (q (w 0xd2426c515036d 0xba45e2403585de 0x214612b805c85df 0x1d162db879d0e8a) (w 0x20ba42cc851036d 0x274a42ec3110866 0x323437f486184b2 0x1cb40cb86a690cf)))) (q (q (q (w 0x21e64a5869690d3 0x161e2c38c050dfd 0xe82440c0cd0f19 0x54425248838e8a) (w 0x1a0c29b871e894b 0x1a34207867a910b 0x150c372440f8d0e 0x22660d881fe9113)) (q (w 0x2286098885f0215 0x19f2451cc970741 0x218c57248d18ad6 0x1d6418848e18246) (w 0x239641a83648eb3 0x264247fc25500b9 0x272450f49078096 0x1d145c5490d8fc2))) (q (q (w 0x5c04388d70f3a 0x6c449b8385044a 0x19023a2c0c9019a 0xfbc2b0830d0812) (w 0x181c3a286510caa 0x190c03c804b0136 0x18e431b80970142 0x1e431b463984a6)) (q (w 0x23fc31f8639130e 0x18e647f88b48c6f 0xa9231bc8510c6d 0x158403c880b012e) (w 0x30da152c8f90586 0x18fe4058121111a 0x13c31f812110ed 0x1e0c33d463f80f2))))))))) (q (q (q (q (q (q (q (q (w 0x13c129863f1752 0x23f2152c2a50c7f 0x7923a2c04f00f2 0x52c11781a5026a) (w 0x48461b818b10ee 0x223602780791016 0x18dc31c87450549 0x1e447e863e854b)) (q (w 0x13c31c82a507de 0x1e431c42a58c6e 0x1d163c1888c8c7f 0x18fc06480e70c16) (w 0x18e40278253054a 0x13c3a242a58c6e 0x18e415282530d1a 0x70408542a58c6e))) (q (q (w 0x62c57281ef026a 0x1a04027897b0242 0x8bc0f2474584a6 0x3d40908c37010e) (w 0x202c06487450136 0x18dc02786390c7e 0xb5405141e5854a 0x8bc5cb42a582ae)) (q (w 0x202c090818d054a 0x68402c88f9009e 0x1e402780c901ca 0x18dc02781e517da) (w 0x2c9c33b41e58c72 0x79431b863904a6 0x1e431b80490196 0xa960db81e58c72)))) (q (q (q (w 0xba618982e90621 0x28da31bc0170ed1 0x5449b463f819a 0xe5c1254745802e) (w 0x31b2446c0250ed3 0x23f61c288d7888e 0x93444a888105e9 0x128461780f11832)) (q (w 0xac08d838503e2 0x6c40f7800f0242 0x49c18988fd18da 0x6c403c81ef001e) (w 0x30fa440c745070a 0xeec01548fd801e 0x3c40a087b8922b 0x2d0c20f893a8f73))) (q (q (w 0x65c0f881e50f72 0x934308441f8d22 0x1b3c5dc83d318de 0x83c3608b43083a) (w 0x107c2b582090a56 0x1a4436483850e8a 0x484015811b021a 0x22040af81270e7a)) (q (w 0x23c4366424d83ca 0x111c27b84ff0a46 0x57c09386c5049a 0xe140f888810d92) (w 0x15f2126c1b103ca 0x24fc0b288a11832 0x2c2c0e481310362 0x7260d881e903de))))) (q (q (q (q (w 0x1f6a20fccf50d99 0x51227fc20f15ea 0x83444741458142 0xa744b745238236) (w 0xe142b94387870e 0x15f409388d68afb 0x28442b98079126e 0x19cc2a0869e8afb)) (q (w 0x17142a085d48f73 0x1b5e36b86e48fb7 0x284427480cd1445 0x8b617e822c9103) (w 0x20a239cc25d0e71 0x12f43dd4829897e 0xbb617b82ec8f77 0x1bc246bc9a503c9))) (q (q (w 0x94c14046f1819a 0x3e607c8ada8503 0x2a23c6c2570f19 0x97c0c840a980ba) (w 0x21ce29888728323 0x6da27fc07309fd 0x1334054491b80ba 0x16862d086688153)) (q (w 0x24863018b350d4d 0x284493c06d0ec9 0x290c50884e91253 0x24b650884e90142) (w 0x14cc2fd8bd70d3d 0x1c12490c5611242 0x63c49045938b26 0x28402480cb066a)))) (q (q (q (w 0x55411c84e91422 0x22042be85a1125a 0x28411b897102ca 0x1cca0aaca1109d2) (w 0x1a7a490c7250a66 0x274427492d99fa 0x4e40268c70909f 0x24be14f87ad0ab6)) (q (w 0x92053c0a700cd 0x14fc30a493394de 0x31fc20e49358c3e 0x24e654b88630536) (w 0x133e3a084cf061d 0x6da49dc097044d 0xe42eb493d8fa2 0x251601c8cba9287))) (q (q (w 0x1c1433e84170dc9 0x1c1429b867c882f 0x25263f285e8928f 0x17c24a5c3991301) (w 0xd941cc8c0307d6 0x19f24a6c36f0496 0x14d4338495199f2 0x179c101868a92ab)) (q (w 0x171c52485dc92cf 0x4bc4b9496f8b8a 0x25e65db86f492e7 0x201e367872d100e) (w 0x195a1f6c19f07d9 0x7e439547cd8f9a 0x6da4c1c66b0d42 0x168c60249859a0a)))))) (q (q (q (q (q (w 0x292438245a38602 0x1d3e3a7824a9313 0x107e364841f0bd9 0x262e32e81130bd9) (w 0x264637285350e09 0x206430582490d19 0x43c4aa88569033 0x132438e48578782)) (q (w 0x3944fa49558d9a 0xf9445383e6932f 0x1f843ea88b087cf 0x1a5a453c95f05aa) (w 0x1f561f487d506ca 0x14cc48d84bb0d41 0xe3c1cc83889163 0x5c18883150496))) (q (q (w 0x33405e80a110ee 0xe2634b85e9009e 0x13c1878c0911bd 0x1a7c45886a691bf) (w 0x1a8a4d1c8c11163 0x77c0d381a909fa 0x10cc1c3869300d6 0x2f433985e90712)) (q (w 0xba41888447021a 0x49400b88cf07ba 0x13c43b81210cb2 0xe1e02e89a30142) (w 0xe2634b83f506c9 0xc4418a838701d6 0x2840278877002e 0xe1e4d180cd013a)))) (q (q (q (w 0x2ea43b883150fa9 0x13c34d80cd070e 0x5444b8876870f 0xe1c44a83dd8026) (w 0xe1e02789a30142 0x202c00a88971161 0x112453e43f5809e 0x1a6c3f08329068e)) (q (w 0x19c22783be8867 0x20ec0d28101026a 0x10cc07a8697062a 0x62c43b8ae500b2) (w 0x237c189829f002e 0x28404e838707be 0xe1e1fa80cd009e 0x31c06480a107b9))) (q (q (w 0x7fa1c3c04f070e 0x2f443518229034e 0x50425086731a0a 0x1ec0c687810d26) (w 0x1a5446782c30026 0x3240638097070e 0x13c0648015009e 0xefe26381e68453)) (q (w 0x112427781a70fd5 0x1a721eec4e50876 0x1e021fac6a1097a 0x13c44f4433802e) (w 0x1dc641d834a898f 0x1c7a3eac09d01ce 0x292444fc72d097a 0x5444a80cd07ea))))) (q (q (q (q (w 0x13c25a843319c2 0x237e39e84c7031e 0x39442e838b0fa9 0x20cc0ff47d58192) (w 0x335c02940338066 0xd8c0a084a10066 0xd441a5818d15ca 0x1e419a80bd07b6)) (q (w 0x28c3ea807b0026 0x225c58788cf05d2 0x25c25a855d11be 0x1d1c39e804f19c2) (w 0x202c04287ca8067 0x21659786c880a7 0x2f6339853d0d45 0x1a9a1edc9a10ce1))) (q (q (w 0x32b412147d58a6e 0x1ba42a186809067 0x1a5c06a85ce90bb 0x13d22bdc57b0c2e) (w 0x14dc2f347018e02 0x270438048df8c06 0x32b444284750aba 0xad450882b912be)) (q (w 0x1f444bf8c63004a 0x221215ac5210906 0x157421d844508be 0x37c3ea47019422) (w 0x1a424afc8df12a2 0x1cd24d0c6a1063a 0x1d5c6568025076a 0x28443e8897f0512)))) (q (q (q (w 0x269668c86769347 0x251c2ae87090e59 0x14dc38486869353 0x1c264a3855d1352) (w 0x1fd654987f50fa1 0x26a601b83e90d0e 0x26a429b87f50e59 0x1034384803707d2)) (q (w 0x9fc13e856b128e 0x1c264d282b51346 0x14bc278809d1181 0x103438482b314fa) (w 0x9f413f82b50ad6 0xad650887d112fe 0x2884080888f0365 0xda429784f9090e))) (q (q (w 0x11542228287068e 0x28221b4c2d515b2 0x1dea1b4c36905e2 0x2b6422a83690e7e) (w 0x28443e8897f05aa 0x81c3534369856a 0x14dc38a83fd0c4e 0x236415a87d107d2)) (q (w 0x81e1b489a5128e 0x26944a38a9311b1 0x1fd606c86728e13 0x1a041fe860b0e12) (w 0xfa44a38369040e 0x99a103c2b50fa2 0x158435380d91032 0x7c44a383fd0c4e))))))) (q (q (q (q (q (q (w 0x1c543e8891f040e 0x20c42743698a6e 0x20c04880b08107 0xbc0bd802b032e) (w 0x8442ee87fb013a 0x1a9c4af80e10426 0x23643e88561019a 0x2a4c017c94703e2)) (q (w 0x10344a3853711b2 0xad413f827d07d2 0x92048c9a506d2 0x1f441448cad0e6a) (w 0x2462b580908163 0xac0cf80470bb9 0x1a9c2b083bb04d6 0x103401781f10a6e))) (q (q (w 0x24416a87410ad6 0xda413e827f056a 0x236450887d10a6e 0x24654989a4805f) (w 0x2ea215ac8d90096 0x28443e883e90dda 0xfa415a8091128e 0x23a048c94711b2)) (q (w 0x1714010808300da 0x19cc4af80e1078a 0x3343fa860b07fa 0xbc34087d10122) (w 0x862b58207128e 0x216a017c31d0d0d 0x20e0848103020e 0x90c14488cd1959)))) (q (q (q (w 0xe3c01083e10676 0x25fc5e183b9004a 0x1f440418af505a6 0x2fc44d240919422) (w 0xad61448242840f 0xcec419804d0626 0x1f4401082d307c2 0x94508897f02fe)) (q (w 0x2824103417f90b6 0x940a98a67110a 0x25fc3e88a1105a6 0x284416983e10676) (w 0x2842103c7d10042 0xbcc1b4c153094e 0xe3c048817f040e 0x20c57a82d30772))) (q (q (w 0x2462048c7d11422 0x1343a88313002e 0x841f0833b1066 0xda44bf8aad0202) (w 0x1f44169810505e6 0x11d4380417f9422 0xcec5f88884840f 0x8450882d307c2)) (q (w 0x2bfa1b4c9a50fa2 0x944bf83690a4e 0x20c57a838f0772 0x2440bf877b1422) (w 0xee457a802505a6 0xe3c0418a110fa2 0xe3c56589a48123 0x15ac4a3895f11b2))))) (q (q (q (q (w 0x269c1e4417f8122 0x1f442b5817f0566 0x2461b780911422 0x5fe2e285370bb9) (w 0x9463982d315d9 0x1f44010897f0122 0x251a048c0831422 0x29c04a42b3940a)) (q (w 0x15ac159401f803e 0x26941618a6f004a 0x24416a8445110a 0x23643e88a1112fe) (w 0x237c4af894a814f 0x236439d89468567 0xb544d282c30ad6 0x26921b4c7d11422))) (q (q (w 0x1f4450882d50566 0x83c00f42b3928e 0x268a00fc4ff00e6 0x29bc0128cad0906) (w 0xf164bf87d10122 0x23644a3831d0565 0xa1c286801f0ad6 0x29c54584f51692)) (q (w 0x24453780250106 0xb544d282d312fe 0x1f4401083e31422 0xa1c1e28368803f) (w 0xb4c4bf801f068e 0x1f4450882d50106 0x7c2b383e0803f 0x29bc01289470732)))) (q (q (q (w 0x25fc01087d10122 0x14dc31340a791be 0x15ac05342b38c16 0x29e40ea8aee814f) (w 0x233405841d5888a 0xa2400f80b183aa 0x25fc5088091014e 0x24414480b0814f)) (q (w 0x2c600f897f1422 0x158401587370e71 0x6945de852e86d3 0xda42638ae5017e) (w 0x13cc0a081ef07b6 0x5fc25184a709e2 0x5c00a8779099e 0x20c46c877b0022))) (q (q (w 0x2444668885014e 0x1f441f083471422 0xda64bf801f0042 0x25fc1b4829f03a9) (w 0x13da1b4c01f1422 0x24c42d850d038a 0x2fc013800b002a 0x11145e181d51552)) (q (w 0x2440418a1112fe 0x128a013c01f014e 0x29bc151827d11a6 0x25fc00f8a110122) (w 0x71601383690fa2 0x216c243850d0a5d 0x620eac09112fe 0x45c00e806d0092)))))) (q (q (q (q (q (w 0x234c05f827d03aa 0x7142518aa902d2 0x7c0538a110106 0x81c297401d804e) (w 0xf8427880b10122 0x25fc3e88021003e 0x5342bf802a8163 0x2c410780bf07b6)) (q (w 0x20c2b0801d0876 0x28440488a6f004a 0x26943e880a712fe 0x76013888506d2) (w 0x15fc01583a71641 0x844107885b07b6 0x29bc01285610162 0x26940538a110122))) (q (q (w 0x10ec013888506d2 0x2c64bf87d1003e 0x11d4253831d19e1 0x23642b5852f128e) (w 0x25fc27880b10426 0xf8405380911422 0x26943e88021003e 0x12ac013888506d2)) (q (w 0x7600f8a11003a 0x2c1c06f888912a1 0x232c38c401f9a0a 0x150c37940218d92) (w 0x3e2013c01d0d16 0x319c111802902ba 0xe3c1cb89328053 0x29e2b981b68123)))) (q (q (q (w 0x118a058c4c90bd9 0x72c04740bf88ee 0x69c0aa408f812a 0x45e48886a081f3) (w 0x5762f881f70d29 0x2efa0b4c01d036d 0x1d422f41c58642 0x72e101860c80eb)) (q (w 0x94c04683850c15 0x72e0e585de83ab 0x81e2b981af02a9 0x84616f82e50925) (w 0x1faa109c2b3036d 0x2e8469342a380f2 0x17a214ac445052a 0xb7e2ef85f301b2))) (q (q (w 0x206a172c0d10c2d 0x13c0c68369802e 0xf26265874a878b 0x1334353805d06e9) (w 0x17402488fb0056 0x1f40e486a30f66 0xbf4411891a87b7 0x10363ea867287fb)) (q (w 0x1a7401b82590c5d 0x174015800f04b6 0x117e008803d0092 0x1a5c2f480dd1595) (w 0x45c35283b10772 0x223c0f8838f0d42 0x341c5845f0cb2 0x23ec007801104b6))))) (q (q (q (q (w 0x1a4a06ec03d0b8e 0xf447d80dd085a 0x4412d869d006e 0xf5435340dd801e) (w 0x1534026802a822f 0x10b634e805d0996 0x96c21681170d29 0x45e02e800f0022)) (q (w 0x1a7222fc33104b1 0x83c63444638dfa 0x11ac293832e8907 0x121e3b486a488d7) (w 0x14e2249cd0f036d 0xc540a1877b0586 0x19cc618824b0d3e 0x7941c380a10056))) (q (q (w 0x112420a86a305fa 0x1a8c144829f0d3a 0x1a4c19c85e90732 0x17a434b83990eb2) (w 0xce44c380cd01da 0x1a4c0208079146e 0x1a7c3dc83be8287 0x21dc1df802a882b)) (q (w 0x7942458541077f 0x131e17e824d0ce6 0x131c34f82d51279 0x9340f2877b07ea) (w 0x1a5c198884105fa 0x1a5c19886370082 0xce40668948898f 0x2612278c315146e)))) (q (q (q (w 0x21041fa824d0b36 0x131c27882fd03ca 0x13d60a180410d26 0x13d434f87b9077d) (w 0xbf4126867303ca 0x131c2788311002e 0x50e02086930286 0xa921dfc4150ce5)) (q (w 0x2594015441585fa 0xefe17e81e5077e 0x19ca263c097120d 0x48461b81411a02) (w 0x4d462283f489e3 0x7940db84f1034a 0x534026818b05fa 0x1f541df8121186e))) (q (q (w 0xbd2263c673098e 0x11d44dc844901ba 0xc54350825913a6 0xac61882d50ef6) (w 0x1a8217ac2fd03ca 0x341417e81e50eea 0xbd417e81e50056 0x6da17ac3bf098e)) (q (w 0xefe17e81e5085a 0x218c0f7843b12e9 0xcfc006800f077e 0xbf417a824d0d46) (w 0x10b643086a0877f 0x26e44208475062a 0x93428a83bf08c6 0xbd417e81e50056)))))))) (q (q (q (q (q (q (w 0xefe34a86930286 0x1a9a231c04d0f05 0x1a7426581b70a62 0x11d421644c78d46) (w 0x1dec18a84c71372 0xac1df82d5049a 0xbd417e81e508c6 0x164424943bf8286)) (q (w 0x124e17e824c885b 0x93422585730859 0x7940a182f5077e 0x284483414385fa) (w 0x4ec0d5821c85eb 0x640f781ed0036 0x1cac0348c3a8037 0x311c2fe87290dde))) (q (q (w 0x3fc09e844113a6 0x11d418a8bb104b2 0x162c093835b08ae 0x112c231802b004a) (w 0x9340f289b90b22 0x2f1a09dc2f505fa 0x90a13ec27d0572 0x79440942b9872e)) (q (w 0x10b617e824d0a2a 0xbd417482db08c6 0x4ec5fc89f90626 0x206c0d58a0e898f) (w 0x134090846316ba 0x104e20985dc8357 0xbf40f281771025 0x52c08181a488c7)))) (q (q (q (w 0x48461b81ab0316 0x118c01541ab809a 0x14540f284c70356 0x4ec17a82fd049a) (w 0x1c743b486fa8277 0x4f460d41ab8db2 0x118e22b81ed03de 0x2162263c1ed122e)) (q (w 0xbd421644cb8e8e 0x17f43f286dc885b 0x1e8c42684c11826 0xcc45d8863f176a) (w 0x79401582f5062a 0x1a445e89b905fa 0xa7c02081270036 0x10b4420813b085a))) (q (q (w 0x122200dc13b0082 0x26e43b1427d84fa 0x16042e5857d04fa 0xbf40f2801b0242) (w 0x6e09d804105ea 0x9f6093835b1371 0x2a6a17ac01b085a 0x62c447818f0c7e)) (q (w 0x4ec02082f50242 0x4ee0a182fd03ca 0xe6453e8b750ff5 0x31744a78c19050a) (w 0x21dc57280250216 0x18fc02681210276 0x191c0ba84a28287 0x50c09a897a82eb))))) (q (q (q (q (w 0x50e02681210316 0x120c0a1820912f5 0xcf438241438242 0x105217ac67d0dfe) (w 0x21c2216c13b003a 0x124c0b444f1801a 0x5dc3a382fd03ca 0xc9c2e8449384fa)) (q (w 0xc34167828703d6 0x2d3418a877b0926 0x10b437083b500fe 0x92c13e81770e8e) (w 0x1d1c21686e1071e 0x10b21dac27d02ee 0x124e13e81770e8e 0x124e249852b0dc1))) (q (q (w 0xe3227ac07f18b5 0x27e43ac44ff8592 0x116c22b852f071e 0x124e1da84930082) (w 0xed424984f50859 0xed613e81770e8e 0x20bc00c80570621 0x50c370807f053a)) (q (w 0x15ac02681210316 0xed437c84f48287 0xbf40f281430056 0xa7441743b58ad6) (w 0xed61da856b0dc2 0xa741da800f1645 0x50c3a3842d00fe 0x27d20a1c63f04fa)))) (q (q (q (w 0x1043bb427d819a 0x10b6444867c876b 0x9341a789610ad9 0x1fc14e8909169a) (w 0x6e0a182fd0036 0x1f4416a80111199 0xd3c486856c869f 0xd3e2be801b0286)) (q (w 0xd3c1a3880f0ad9 0x50c00d897f0fa2 0x263c42e401b8afa 0x116c02f82d50a2a) (w 0x6e2be801b08aa 0x17e2f885350c05 0x2ca21a7c28b0f75 0x9ac40c802b031e))) (q (q (w 0x181a249c2670f1a 0x13d64288ac512f6 0x14c43a981210055 0x183431381b10c46) (w 0x280431084f5111e 0x212c0f4450d911e 0xacc305860d1032 0x14ae03c80970a1a)) (q (w 0x33406f8bff05bd 0xac5b181108acf 0x182c2958567067a 0x18842b586170a1a) (w 0x44627a860d0c4e 0x14363068a490c4d 0x16fc07b87c10c39 0x63c0cb819f0056)))))) (q (q (q (q (q (w 0x14dc27a86210a1a 0xb7a286c60d0c4e 0x37c2bd852b8672 0x15ac30b850d0acf) (w 0x2ce456a450d8c1a 0x16cc30f45cb944a 0x18843d689148ba3 0xdd4311462f8c1a)) (q (w 0x26bc30a83490c6f 0x37c317861d097a 0x149c1bf85df03ee 0x15ac30b838f0772) (w 0x13d430686270c42 0x163a317c1110c12 0xd8c033810103a6 0x24c59685de8b1f))) (q (q (w 0xa5c00585710b1e 0x188456f8017002a 0x44430484f50c1a 0x15ac30b862f0526) (w 0x170a14bc62f15ba 0x184430f858f82a2 0x130425f84bb0056 0x49412d86368c5f)) (q (w 0x32442cb86108c6f 0x18fe3108315063a 0x286c23a87dd0f85 0xc4c1b0c3610a5e) (w 0x186c2cb80410ef2 0x1434305862f0c4e 0x185c31f862109ea 0x96a2cbc6110ad6)))) (q (q (q (w 0xd2c1a68897001e 0xd3441d858a869b 0x16fc0cf88e30c3e 0x183431386110b2e) (w 0x185c31f8621052e 0x1524240434d8ad6 0x187c31b802b036e 0x16fc0cf8aa311c6)) (q (w 0x183431086170af6 0x165e19c85de8a93 0x182427a826b03ee 0x183431081970222) (w 0x14ae06f852a8db3 0xfc2b888e30c3d 0x1b6401581250c6e 0x18fc1a685490a56))) (q (q (w 0x18842b586170c5e 0x182c27a860d0c4e 0x26542cb434d8a1a 0x185c08886090516) (w 0x14ae14b86130ad6 0x310411884f306a1 0x2b5461081510142 0x238c11c802b0c3e)) (q (w 0x16fc0cf8aa31966 0x185c18e852b0af6 0x13d430686270ad6 0xa5c309850d0c16) (w 0x225c3b842318c42 0x12c295c56b0622 0x32440cf88e30c3e 0x189c2b586170b7e))))) (q (q (q (q (w 0x184431082970c1a 0x15261a6861d0462 0xc4c18a83610ef1 0x18442a480410622) (w 0xd3430e84bd0462 0x18842b586170c36 0x3252118c4f50c4e 0xd8c0338827039e)) (q (w 0x2c4ca85df0126 0x185c1188289002a 0x182c08886090ad6 0x73e14b86130a1a) (w 0xe3c309833b0569 0x1842118c297039e 0x186c18e8c91076a 0x92c310856b0c2e))) (q (q (w 0x73c1c7835d0462 0x15ac30b860d0ace 0x18342b3844e839f 0x2a42118c56b0c2e) (w 0x15ac30b8a050586 0x189c29a86150c42 0x1d5c29089ac852f 0x188c30f82970c3a)) (q (w 0xa5e31385310a66 0x28e215ac4f5036d 0x11d430e8a930a8e 0x159c285852f135a) (w 0x188c2b586170c1a 0xad4299861f0a62 0x189c0e78621097e 0x12fc14b82b4869b)))) (w 0x184c286860b0c42 0xa5e0e7823113c2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2028466292051895088908582871384074),(13,13893034107),(14,16711630971),(15,8265123232005428830241),(16,8486430077008122347534),(18,1753174),(19,119859250684024),(20,20272877118744098060168285864786772008),(21,11677450286),(22,8671010159970154307726),(23,837722862441324602),(25,1035943925255463023),(26,111611974221965),(41,977394930338185369),(46,524351),(47,119856968982552),(49,75264561522086766345658570),(56,1094496220117393614),(58,18278994567687247880379334151325188168),(65,15369453691),(66,1035941171509780551),(67,12416393279),(70,14429921343),(71,7969808679346279465096),(72,1094495114095239257),(82,14430036122),(83,133056611336254),(84,648561781346000934),(85,797172871863730201),(86,1053962169773678616),(87,702645114417717281),(88,927825093571960856),(89,66498447071048940483936400),(90,37783433386475137605541914),(91,6862891440529069260833),(94,133053390217280),(95,36574175471421786570547247),(96,8486511180284925698087),(105,54408008319310178454085665),(110,133606434529344),(119,129207784661199),(120,102816753819818),(121,1117019716348993711),(123,127005405601937),(124,15704481843),(125,117572242310625733125136422),(126,1053956124741853350),(136,1121497474567208988),(137,4169256924873861890073),(139,1094503916698198080),(140,1121523314097250473),(142,1040433231030460559),(143,11812593707),(148,544988886527975456),(150,297137347494716231541116469282),(157,117661637238967),(161,16711803063),(162,120409074098351),(163,55011733120631324721995840),(164,136351858401343),(170,15704932475),(172,10738679961),(174,981868287690743863),(175,133603213631654),(176,766339072268365679193342763348224099478623042353416699938),(180,136901680807998),(182,15101255825),(184,126458870587488),(186,1058470168789909645),(188,34760712756848120325087279),(189,96218006110353),(191,102264246067216),(192,4058531420036948869134),(194,792729753094504593),(196,1058448728514699406),(200,11419096704145475143537921923813695223855988465698),(201,1089956880120242204),(202,4058639516323945988113),(204,4612194984014454841361),(205,292766415130460189),(206,118210050654271),(213,74961887327304886346448928),(218,1089973926376063130),(219,8188182590),(220,9150625516330419536014),(223,1053962171786944566),(225,562985691509096480),(226,4169459615996299452433),(227,725141666776154159),(228,1094477526070411414),(229,702645112874147868),(231,1121512318041292828),(234,8966085994358510182428),(236,136351656902713),(242,639039),(243,8188182587),(245,116561924391024),(250,73448811145478948190920730),(255,1094498968896454834),(258,15101288605),(259,128655411290235),(264,4501501008774590767181),(265,837755299980361756),(266,119857237205085),(267,101716571013289),(268,1117025762320228430),(269,2398355985747641892881),(273,549472143847866410),(274,118209782366271),(275,549472143847800858),(276,1058459723630903360),(278,15704383567),(280,1121515614696505372),(288,1040455771086053542),(289,48384350765126),(291,123709756661965),(293,53332220182560),(294,133603213631566),(296,133055538454671),(297,516155),(300,9664077871),(301,1094503917571063974),(304,562985691509047322),(317,123616834470152191827386402),(318,12282109985),(320,3947959048583220944910),(326,127008761372847),(327,837732760126152755),(328,136351858450599),(329,14497276047),(330,1094503917571203273),(331,75262938010411953820393500),(332,9150625516330956406934),(337,127005875388591),(338,8188182606),(339,45943756446828684319776800),(341,819738700904136727),(342,16241279009),(344,15101190297),(345,102265051373596),(346,828748101531320348),(347,43525498965726703334719502),(348,544988887064920134),(350,4243142982560129671193),(352,517963990832963606),(354,1053965465556934752),(356,133055538471123),(357,12215238702),(358,127008023134391),(363,120409141239978),(364,4169401057656271274009),(367,1008892088638775320),(368,495447091603677254),(370,8264843959344669401113),(371,833228057832972320),(372,113813212414094),(373,47834259308566),(374,1090001416650145997),(375,129206643695786),(378,8264979067333490630688),(380,48384350765078),(381,562999985160208413),(383,495439944778072134),(384,495439944778072078),(385,495439944778039310),(386,495439394686681102),(387,1008919575892967457),(388,549489187821797402),(390,1089990971021189270),(395,123314603015258981840576578),(396,508966136890122288),(401,74962330049162661013184601),(405,74960116115532720757932064),(407,1117019716349272262),(409,8634085111984552419361),(410,11812593815),(411,15100747918),(412,1253521),(414,4612194960923368480800),(416,100616052613262),(422,616559429417520290374179479580),(423,4464621029226292305958),(425,4612194960923368554543),(427,7181131823),(429,136904835522726),(434,53332488618016),(435,133605831155925),(436,1053962173465026702),(437,4612167953620597694493),(440,2398324453402418028561),(442,68727195156542),(443,914299450007707730),(444,8264533202174220697625),(445,63229301317694),(446,563003285104230429),(448,1053965468308422689),(449,8486322008206566809616),(450,133603213639863),(451,120410416209984),(452,1008892083807191072),(464,53332488683552),(466,1116976278793887833),(467,129206173704365),(470,1026940026482163865),(475,96217804783761),(477,508942495779250208),(478,68726859243579),(479,1058463574069272640),(480,126458467934310),(481,571996609764109536384212213782),(482,1053962173465092266),(483,1117015867454570701),(484,463924642386993199),(485,7600743172038122463310),(486,101167351939222),(488,4501523518525920698442),(489,563003285641371677),(490,68726859456574),(491,60479246942267),(493,968376736504037440),(494,68613292559673589710610514),(499,1089991520709853338),(502,2454451369739474537410875690844177),(504,1121523315976364207),(505,1040455771153162409),(506,15435948096),(508,118209245290641),(510,95665699545152),(511,14698152093),(513,601675433157490283340068479014),(514,5839020054),(515,73450656103665879947215002),(516,4501523518525920698394),(517,128657491083326),(518,12483256384),(519,8043618164839402651680),(520,3800466176182080364561),(521,5313220775320031191072),(522,13892534382),(523,1008926175781568608),(524,601675433157490283340068479023),(526,118761685827751),(527,74961001559255405843308576),(528,553996086655254608),(529,1035927977369919527),(530,302091525319101603154722488352),(531,100617059385495),(533,4612122917624323768337),(534,1008926175781675104),(535,4169401045560032878617),(537,1058455326389821582),(540,1008889889078911009),(543,127008761307311),(544,12282306713),(545,4464621029225822289967),(547,15705358563),(548,16242229475),(549,16242262243),(550,995357646566055968),(551,119303521828896),(552,1261601),(553,119859250987164),(559,1013424829015400495),(561,8597025012095827361942),(562,133605898174575),(565,127008761389254),(567,4169401060405050613785),(572,1121523315976560841),(573,13825335343),(574,1089956879851757596),(576,4169450602749730758703),(577,136901479940249),(579,9150021957557917581344),(580,136355079848104),(585,6383276046783663767584),(586,128656685875262),(587,36574175502955779451183151),(588,4442229025608296464807049447227434),(589,1058460275534569670),(594,1062978719843836079),(596,508960090381090833),(601,2535581007851665260734022372622370),(602,15705358447),(603,1058458625931436205),(604,15906472108),(611,74961997841119104256376982),(613,126455515136047),(615,8744783628215493673102),(616,4464404833902378016800),(618,698125018559299658),(619,1089999766509469807),(621,118210050777245),(628,15705260155),(630,68726859587646),(632,13960339607),(634,101165539254300),(639,8929206035705631391894),(640,1040455772025577647),(641,981838050986819616),(644,562985691509096496),(646,1121497472754475036),(647,134706416484532),(648,128656685785152),(649,9150404801458388541468),(650,16242131067),(652,4464404830053214715921),(657,16711606441),(658,792727002435534894),(661,616565171852178573245583327374),(662,396364601467789337),(668,517972787932512298),(669,4612194960922563051549),(678,126457662529600),(680,62266395009596707683442735),(681,4612235493320014774298),(683,6309142291667310993422),(685,127007485984943),(687,8265069186610876760111),(689,37783101309056311812956207),(691,1008892084948049953),(692,544983388365709337),(695,1751936541212688394),(696,6124958605745427300401),(697,16242262139),(698,14315123789751604543522),(699,927827290380312637),(700,8966158076141804273692),(701,123155772473377),(702,15704973435),(703,3800470679781707800623),(704,1058448728514674833),(705,15705161839),(706,68727060914238),(707,123159127916625),(708,914291202865094670),(709,15503851727),(710,126457662529583),(711,1058472919918141615),(712,127008761307319),(713,128657893843040),(714,15052993570294320398402),(716,1892581),(717,129207314809039),(718,9187568539678377894089),(719,644071377401937999),(720,128655075270710),(721,554659402592731777021990486030),(722,842269349196734606),(723,118211594076303),(724,4243215057748434214934),(725,8523382168583667310797),(726,544999332425162777),(727,118761685852343),(728,1022377595532795942),(729,67077793472574),(730,136905438937184),(731,95667712679960),(732,67077793439806),(733,1040451374918820039),(737,127007485976746),(741,8670811983992618975386),(744,8633778855115733057564),(759,896275155826376783),(788,6309281904905026920462),(789,69822218100018308717183008),(791,69822365867652073937944604),(792,8928737577771030937632),(796,1491007),(799,1040417282339774492),(803,111611974123661),(815,123155504037921),(819,569507427775132106981965742102),(823,292764765258981393),(828,9150593984536695742522),(831,50175660898266540444942368),(873,127008761258153),(874,4464621008333423632416),(875,1053965472737747040),(877,5276264235127957438502),(879,85769423659067),(886,114905475416096),(888,968359691992703009),(904,508942496047685664),(922,1094495120471548102),(925,508960089509019718),(926,15436726383),(927,125359158403281),(929,1026938926232289433),(930,133604018970807),(931,15436464239),(932,2914864813214439653390),(934,123709555400857),(935,74961665642060753232592928),(937,67077793128495),(938,68916852234211894783967389),(939,1094503917638443206),(941,67077122154558),(942,62266395009596707683442736),(943,118210050629785),(944,544999334170386520),(946,11745312918),(947,8486047271590289784896),(948,544988887064903712),(949,1053962173397557326),(950,9150404794861318774800),(951,118211594543306),(953,9150625517433353994438),(954,67077793103919),(956,1026937277300465809),(957,13960339658),(958,13355974798),(959,309521886302103419106020352042),(960,1058448728514674830),(962,8412557572458780418214),(963,644075225155715142),(964,101167352111254),(965,127558852665510),(966,702597279756181536),(967,67077793243198),(968,123707608768662),(969,1094503917638443174),(970,4464634545523806445655),(971,120960977551547),(972,927820692370874383),(973,102266795728959),(974,123156980039743),(975,8043744274976428793936),(976,102816619552880),(978,481917598943272974),(979,102266258858047),(980,4464575989931483717654),(981,1040455771018879146),(983,1013423728900579470),(984,123705125642382),(985,118209782169742),(986,747680009636225049),(987,1117026313418776754),(988,128655343706176),(990,544997684231733304),(991,102266998014131),(993,7490080713748104462364),(994,8523422700980246069390),(995,1044962122311065775),(996,48934106431513),(997,113811198836890),(998,1116994974383554617),(999,292766965087731744),(1000,14631256187),(1001,544988887400505376),(1003,1040449725382910154),(1004,4464621025927757422624),(1005,1053944577050763280),(1006,563012083009781840),(1007,127008760971415),(1008,1026944424327389391),(1009,508963937866752047),(1011,599232500292460147552742465582),(1012,8043428996612623147089),(1013,1040432131183337622),(1014,9150593984536427307062),(1015,1117015859333111863),(1016,1117015865104793657),(1017,113811266068650),(1019,963869287847886934),(1020,14315123807345938333762),(1021,98967590600828),(1022,13825335360),(1023,16309330098),(1024,120409073827982),(1025,8596727727235715833911),(1026,977343248056573984),(1027,8634085152673194016782),(1028,123157516910655),(1029,113811198787734),(1030,1094504467595583658),(1032,968376736504045631),(1033,126455515136062),(1034,1044962120432017583),(1035,1040432130981970062),(1036,102265050898493),(1037,1053962173465280654),(1038,83018967040070),(1039,783712101432008750),(1040,113257147269167),(1041,113261375512640),(1042,121508115734677),(1043,116560246309013),(1044,508950193299922958),(1045,109407246106646),(1046,1008921229120831632),(1048,15704899695),(1050,123159933321309),(1051,128656685785135),(1052,15906513068),(1053,123159598211216),(1054,5608458770086332391440),(1055,4464503913093844484121),(1056,127007553347726),(1057,66194370657973198062354454),(1058,4280162600086766542898),(1059,133051108515864),(1060,36876406957861637647237162),(1062,133055537594430),(1063,120407060586646),(1064,516143),(1065,136351858475181),(1066,65894353100606904679915537),(1067,8486484158688973414439),(1068,8188182575),(1071,102816753819802),(1073,15503999119),(1074,4169459592354651783182),(1075,1008923974476628057),(1076,8321900591),(1077,752161617823416390),(1078,1117021357562339383),(1079,33247858395380902785064974),(1081,563016481592983602),(1082,2398355982998258786326),(1083,1053944579131490446),(1084,1008892086827352125),(1085,1116976274834137143),(1086,8929278094399113904282),(1087,1058470170937868475),(1088,15704481825),(1089,554661821551351283942427189280),(1090,126456320450662),(1091,1058470169796755610),(1093,13355925646),(1094,963836847220981792),(1095,12349530278),(1096,100616455241785),(1097,125358755668143),(1098,13892845718),(1099,1058466322848465038),(1100,8966135553199758074039),(1101,56524034363536096271450254),(1102,544971292731113504),(1103,15436054639),(1104,8412557572458243481754),(1105,64684394222778556648734752),(1106,37783470180869797893832736),(1107,73450914538247790649794758),(1108,129207784546474),(1109,4501523521823851372599),(1110,103915594293390),(1111,96218677321870),(1112,1916992),(1113,508963937799643153),(1114,1490998),(1115,508963937799495697),(1116,8412701699742960402574),(1117,1008926170815332384),(1119,53199082463666751791022216),(1120,1058466323049865370),(1121,8523287566047618203704),(1122,113809050566702),(1123,95667175825457),(1124,544992735355404313),(1125,463918595744325646),(1126,13893189830),(1127,113813011087535),(1128,136901680693306),(1130,4612235493320014839850),(1131,463919145969770518),(1132,12483256432),(1133,11208441998),(1134,13892903066),(1135,102264782938136),(1136,8523413677836462317741),(1137,563012083009585200),(1138,8265123215509063073824),(1139,1040449725315760270),(1140,1058469622188712090),(1141,684626315714240545),(1142,1058469622188753101),(1143,702630265642000443),(1144,544999334170386488),(1145,968389380955103382),(1146,14430126247),(1147,8966144560948835467414),(1148,114363102478511),(1149,9597206592),(1150,133603213631631),(1151,516151),(1152,99517681959056),(1153,11745444006),(1154,1026944424662982860),(1157,100617260548239),(1158,8670996659067816632462),(1159,4612235524110098907218),(1161,569489294552019764384471973930),(1163,136351858401432),(1165,8188182592),(1166,563016481593163832),(1168,136355146326136),(1169,1053968764360220736),(1170,123709890445454),(1171,11745312921),(1172,120409074032793),(1173,544997684567400496),(1174,128657491189824),(1175,136354945687727),(1176,8375371309099063795786),(1178,1053962170042114076),(1179,1094477526070509718),(1180,8523422707028097401039),(1181,698125016478736426),(1182,119859250577470),(1183,1094477526070542490),(1184,128658095661223),(1185,648579924294492175),(1186,4169428079254035619857),(1190,8043465016612877893664),(1193,4612194978517702131759),(1194,1117019165250486383),(1195,1094495120471548054),(1196,133605831123122),(1197,1094498968963555482),(1198,73148683042801838890270862),(1201,74962366992199753001402566),(1202,1053956124741918895),(1203,9150422813657874776121),(1204,1094498968359362743),(1205,133056142303399),(1206,127007620407462),(1207,837748698749599760),(1208,120409141239986),(1209,100617193595030),(1210,806211411226935378),(1211,563012083009732682),(1212,1053962167894270027),(1213,12349530287),(1214,15704481904),(1215,16241868923),(1216,436897547735916576),(1217,136351656575033),(1219,13892796566),(1220,8264573726324194410528),(1221,510086307918688286936800813088),(1222,120407261945998),(1223,1099011914909311159),(1224,123159933050976),(1225,102816552321087),(1227,12282208401),(1228,113812004118673),(1229,1013405584474882064),(1230,1058470170803527855),(1231,8375664079363223412878),(1232,113256207884352),(1234,113262180917326),(1237,1121529911972421813),(1239,563003285842886688),(1242,15571149026),(1243,128655344132262),(1244,127558852665527),(1245,128657491189872),(1246,11745362070),(1247,563016481593196636),(1248,1022377595532795974),(1252,114363102470286),(1253,968369587530244159),(1254,1117026313418997970),(1256,14630740080),(1257,508963937866612783),(1259,14429667470),(1261,436899197137412125),(1263,10067492897),(1264,14497276114),(1267,127008022921399),(1268,1026938926433222798),(1270,4169256928723025199145),(1271,103915862737067),(1272,12483674175),(1273,11745362073),(1274,12282232977),(1276,13356171447),(1277,292766964349526048),(1278,14429716625),(1279,102262836715584),(1281,1117026313418793143),(1285,1026919682966642856),(1288,15704998011),(1289,1053955574985613390),(1291,8670987648019868377263),(1292,121510666354899),(1297,14698373280),(1298,1058448728716075162),(1299,1040450275608510671),(1301,2398355982998929932313),(1303,1094473127419191359),(1304,1310874),(1305,12550668445),(1306,12282232974),(1309,13892845721),(1310,13892821145),(1311,8707921672962785788108),(1312,819754099772031039),(1313,1053945129088696474),(1316,562985691509030944),(1317,1117021365079072888),(1318,4612194984015730270287),(1320,1053944579802652841),(1321,113809990828177),(1324,136354945843383),(1325,8375384821547146109007),(1326,1053968771272630374),(1327,127007486197935),(1328,128655343722619),(1329,1013428126947156118),(1331,1094503917571096746),(1332,481939042305957930),(1333,123617277192009961460531234),(1334,4612194984016132825105),(1335,133605361385687),(1337,1058459725644292241),(1340,1094503917571113162),(1341,12282232986),(1342,1058470171944542412),(1344,4464621029226359300121),(1346,549501283456376894),(1347,810743601982406719),(1351,1053968769125146726),(1353,508960090381475872),(1354,118761685926041),(1358,113813010702478),(1361,4169256928723025002513),(1362,102816485294234),(1364,1058470170803519662),(1365,74962366992199753001500882),(1366,1094504467595583690),(1367,797172872199495712),(1368,972895730301067417),(1370,119856432111632),(1371,833262149740863630),(1372,10738679953),(1375,127008090284182),(1378,100066027626524),(1380,127008761258150),(1381,508960090113040416),(1382,833201669352685600),(1386,1058449279075868826),(1388,129207784677578),(1390,15503917271),(1391,14497276102),(1394,837765749569536142),(1395,10738679823),(1396,1089973376687325334),(1397,133056410632375),(1398,1121521666105204940),(1399,8670987640872774353070),(1400,8966176092744169758924),(1403,8929215044004330766538),(1404,119861331804371),(1405,109413152407694),(1406,123705595478158),(1407,133606435258599),(1409,130306826453197),(1410,127005942538393),(1414,123707608768654),(1415,114363102445743),(1416,8634058125027915120782),(1417,8670987648019868508330),(1420,7674741838959682371724),(1421,1121529913046163637),(1422,3579064714900315496473),(1424,11812593834),(1429,55314481242008778347135058),(1438,837748703783444496),(1439,4612194984015260295197),(1443,1040432681274695830),(1444,1094498968359354550),(1445,1053962173465280687),(1447,1094498968963571890),(1450,65289853522526062886723734),(1453,98967590600768),(1455,125908511481958),(1456,14429716634),(1457,797205857883873312),(1458,9150512885652569923662),(1459,833266548525547670),(1460,842269349196808334),(1461,102266997907519),(1463,4612194984015663161404),(1467,100065222320144),(1469,12282355882),(1470,123705327009934),(1472,12483739711),(1473,436896997308571670),(1474,9150422813660022513722),(1478,1053962723422486682),(1479,14429839514),(1482,702645114417979425),(1484,127008761053359),(1485,96218677321873),(1486,4464621031976145002543),(1487,990912328639144093),(1490,1121524412602171542),(1491,128658296397871),(1492,1058466322915647630),(1493,8670983144970063831185),(1496,136355079921832),(1497,108863933505672),(1498,1117015867252736089),(1501,118209782218815),(1502,128104850071694),(1504,3800466176732373311510),(1508,1008925627905581208),(1510,118209782366383),(1512,4501523517975896342554),(1514,436899747497377824),(1515,292764215570333721),(1517,396364601467985990),(1519,436899747497443360),(1520,1117026313418735794),(1521,1089973376687399062),(1522,544997684231815238),(1524,8670996655768945770638),(1525,927820696397815889),(1528,463919145969926223),(1529,1035941172315086919),(1530,702614872478982169),(1531,1117019716348870822),(1532,12349530255),(1533,1117019159747502185),(1535,100616052621465),(1536,8707921672960638042284),(1537,963853891463290969),(1539,123706803404945),(1540,114363102257303),(1541,129207784276138),(1543,9150639029324163661929),(1544,1116991675178483832),(1547,8966176091094701007063),(1549,8412557571359201657000),(1550,133049028092016),(1551,113811266068646),(1552,129205167063215),(1553,1099011914909573335),(1554,4612194978516896579613),(1555,8043708236831480209423),(1559,1094478076094898346),(1560,8670987648569691291822),(1561,8412557571909225906343),(1562,127558852329615),(1563,113811198918822),(1564,128655343706224),(1565,4464630029828476837910),(1568,129207784317098),(1569,4612231017210057261081),(1570,1040432681274720431),(1571,69823878640316744065187990),(1572,4612231017211802509372),(1573,1040449723772100783),(1574,4612194978517702271008),(1575,1121521114201645228),(1577,819743103312715800),(1578,486447588594638895),(1579,4243188036150669795353),(1583,1035926881885814886),(1593,1094495670428688586),(1594,5030636815415312259349856510435528),(1596,100617059246143),(1597,1040450275608486038),(1598,981897980947685454),(1599,69823878775441777262977166),(1600,4464621029226963132433),(1601,129207784399023),(1602,1040455771018895529),(1603,810742502201974899),(1604,810742502202245148),(1605,8929282601847367581901),(1608,702640713217220636),(1609,891791900586811473),(1611,7896044216647773003834),(1612,12349530272),(1613,15503655095),(1614,118209782218897),(1616,133605361377423),(1618,9150512881256066572303),(1620,8043483056850581823504),(1621,123152752181295),(1622,8486430117692468551751),(1623,128652525133840),(1624,981886983012835344),(1625,3800421136337515962385),(1626,4612231016111888195632),(1627,9150548933144977547322),(1628,8043618171438351753274),(1630,614087780320883600220469518383),(1632,684613671666475032),(1633,1089999768120082543),(1634,128658296504431),(1635,1035951073422860384),(1636,126457662636143),(1637,1008923972597653593),(1638,1053968767111782428),(1639,1053968771272532058),(1640,8255332464),(1641,136347697217651),(1642,118209782341695),(1645,128658297176175),(1646,1035947773545898086),(1647,4464621029225755172881),(1648,126456320352314),(1649,126458870489184),(1650,770182610516664370),(1651,1089994267609227360),(1652,102262836715632),(1653,1117015867252408409),(1654,1116994970424639603),(1655,1053965470590263392),(1657,136354877866095),(1661,11677859903),(1663,100615649960081),(1665,4464404825654161514513),(1666,119859250683968),(1667,927843786075037774),(1668,119859250684016),(1669,74957828543627195104747552),(1670,100615851294873),(1674,1035945575864393792),(1675,120410079993939),(1680,15100993681),(1682,123705595445390),(1687,8670987648569557074094),(1689,4464621029225755320337),(1693,133605160050901),(1698,56221765875503560011464736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18841f585850f85 0x15ac30b84f50c4e 0xd86317861c86bb 0x1844189835d06c9) (w 0x185c3068567052e 0x15e431142978ad6 0x1874298853310c6 0x184425f88cb056a)) (q (w 0x184c14b80370096 0x189c310823113c2 0x26ac0c94231839e 0x24c1a68067056a) (w 0x177c0058015039e 0xac260826b03ee 0x15c4471861f0f02 0x159c1188011002e))) (q (q (w 0x185c286860b0c42 0x182427a86270ad6 0x159c402860d0222 0x18342b586170c42) (w 0x209439f80928327 0x26ac46083e11752 0x14d431186150f86 0x64c30882b50a62)) (q (w 0x130413581f70bbe 0x238c30f87810056 0x54008800b0ae2 0x188430d8231002e) (w 0x182c30484f50c4e 0x18342b381110a1a 0x4460e7856b0c2e 0x64e29a85330f85)))) (q (q (q (w 0x10418784bd036e 0x324431f86110c3a 0x185c0888315063a 0x13d431386210ad6) (w 0x63c0cb85248223 0x32240a58b7a839f 0x182c3038209041a 0x4441298851158a)) (q (w 0x7c4249860c8463 0x169214bc2310222 0x15ac14b857b0092 0x32240988784852f) (w 0x174215ac1110c36 0x3c40e0815102aa 0x4443108297056a 0x159c13540f18462))) (q (q (w 0x4440f8856b0c2e 0x3c4015860d032e 0x442078c6210462 0x183440c8231159a) (w 0x15ac30b856701e2 0x12f41b040f18c1a 0x8c62b386168223 0x206214bc1011201)) (q (w 0x187215ac239046a 0x2b12187c611125e 0x3ec2ba434d83aa 0xac644835702b6) (w 0x94c25e8477035a 0x18740f4810d0242 0x1cc22081ed0c16 0x8042898385160a))))) (q (q (q (q (w 0x18640f881cb03fa 0x139407886250c0a 0x4c3ef40fb8c42 0x16c0b388be82b7) (w 0x63c0cf81cf0b7e 0x241338265019a 0x16e31080fb001e 0x65c2df803f0c0d)) (q (w 0x16c1328571033e 0x226201fc0fb0c42 0x7543058607028a 0x16e1298851158a) (w 0xfc0788a031031 0x144c13540fb80b6 0x59e07886170ace 0x6e643181250371))) (q (q (w 0x15c43c08cb50c3d 0x1240e7c0f10c4a 0x187423b8403021a 0x189c40c81110372) (w 0x3c431280fb0c12 0x3ee02d803f0c42 0x206450184190c11 0x3ec01584c1007e)) (q (w 0x1894310847700b6 0x49c14c403f81e2 0x11b409e8bf683ab 0x4f414887b6827b) (w 0x209c0e984f6827b 0x20fc2ef809300ce 0xcbc13f8abf0c26 0x43400480170ee6)))) (q (q (q (w 0x182402d86250c36 0x18740ad81d5027a 0x252033c0f1007e 0xe3c1ce85df038e) (w 0xa8423a86130a3e 0x19c239846d0016 0x56c0ea8513027a 0x3ec015803f0c3a)) (q (w 0x1884078862500b6 0x18842dc861c807f 0x10842a2879480b7 0xe5c310861d00b6) (w 0x183202dc0f10c4a 0x4fc244403f807e 0x22440b34067857e 0x1c2b3857104d6))) (q (q (w 0x106c306834d000a 0x1ef2049c0090c42 0x298c30e838f0396 0x2400384710716) (w 0x185c31080670016 0x24e07886250126 0x62c3d781370349 0x181c30881cf15ca)) (q (w 0x11845f2810f0516 0x18340028609158a 0x187423b84bd0c4e 0x2c004806708e2) (w 0x1607886250c42 0x24dc30582b303cd 0x11c430e84bd000a 0xfc21d862100ce)))))) (q (q (q (q (q (w 0x2c07880930c26 0x1832002c0070012 0x147c0f881ed0a26 0x19c238861d08ee) (w 0xe5c00380090016 0x1e07886250c26 0x3c40f881ed0a25 0x185c00386208013)) (q (w 0x1842002c093000a 0xd243b74007808e 0x1dec18a805b004a 0x16e429a81930c2a) (w 0x161430f84450c3a 0x1082005c03f0c22 0x31cc1f48a6f071e 0x147a023c5350c2a))) (q (q (w 0x29bc1c783ad0396 0xb4c07886250c36 0x11dc29a8615008e 0x9407886250c3a) (w 0xc7401f844500b6 0x11e0058a850016 0x11c30f85331509 0xc5c003400b8016)) (q (w 0x15c413d86070b7e 0x137c5ce84dd033e 0x12f430786050c32 0x1e078862508ee) (w 0x1c259854f13d9 0x23c41ac82a90a0e 0x189430786050f7a 0x1cc004400781e2)))) (q (q (q (w 0x43400381cb0a26 0x12f423b8be508c2 0x16cc30f84450c3a 0xfc21d80f10c4a) (w 0x23b448240078c1a 0xa2c01283490e6a 0x186c14488a70c22 0x2f9401f84450c3a)) (q (w 0x187c30a84450c3a 0x185c00385330a6a 0x10ec07886250016 0x65c2214007807e) (w 0x1e00386268017 0x214430387451765 0x14129860b158a 0x19fa002c621000e))) (q (q (w 0x18841c580170012 0x144c33f40078526 0x3c4003807f0026 0x2b7a003c2930c42) (w 0x1c562808d13f2 0x31e430340078c1a 0xfe562800990a2 0x14c43108111036d)) (q (w 0xfc00286230c4e 0x1c309839d0bbe 0x11e0788625071e 0x84c25e84bf061d) (w 0x11c305833d0c0e 0x184c1ce85df007e 0x18343138621000e 0x1e1c780f10c4a))))) (q (q (q (q (w 0x1874308892f0c0d 0x188425e84bf0982 0x1bc4306404781e2 0x18942ef839d004a) (w 0x1d3202dc00701e2 0x1552049c05b071e 0x58207dc26509b2 0x4460fe82010a2e)) (q (w 0x16544df82e309c1 0x9141318a6b0966 0x44428d847f01f6 0x24c309839b0726) (w 0x189c23e86210a62 0x188c30786050c32 0x1c0788625000a 0x18340038231008e))) (q (q (w 0x16c00489928127 0x33404982530c16 0x226c0654007800e 0x1e4004c0490242) (w 0x72c23e851c80b7 0x1c0788625000a 0x1cc5f14007807e 0x189c0238374807f)) (q (w 0x160028623000e 0xa1a003c4d30ab1 0xeac69d404785d2 0x11540258c7e8127) (w 0x3ee07289fc81e3 0x11e14d8b5f008d 0x2baa088cc4d0d29 0x4de28080150012)))) (q (q (q (w 0x15ac3438b6f082d 0x6b43428819043a 0x1fac49b808714a2 0xf3c2258079168e) (w 0x48c02e856504a6 0x4fe0248780827b 0x48c09e84450d12 0x27c209ec63904a6)) (q (w 0x4f4328812702be 0x226209ec63910a2 0x27c432881b1044a 0x6b43f5416190a2) (w 0x27e400a83f30216 0x1f1c22b850111c2 0x64e0468c4a82cf 0x1fac0e3c1c11415))) (q (q (w 0x4400a83f30316 0x1f1c22b89f90f56 0x4f40b081230a02 0x131a09ec3cf0c72) (w 0x11cc23680150a52 0x4f4272813713e2 0x9020b0c127010e 0x279a0b0c161024e)) (q (w 0x13fc1c541cb811a 0x23403e81ed12d6 0x14d40938b2a839f 0x73c320833f0876) (w 0x21441e784e502c2 0xf720e7c079027a 0x1e429a8025067e 0x4f40b081cf0326))))))) (q (q (q (q (q (q (w 0x4f602e8255116a 0x394404842b16ed 0x5864c980cd01ce 0x73e09e81e51702) (w 0x4fc0af844b026d 0x48c4db413f8246 0x59e222816682bf 0x4dc19f807907b9)) (q (w 0x940af81670d12 0x57e1298193027e 0x33407388830f39 0x27c404d8d0d018a) (w 0x57c0e5807902cf 0x57e0e7813d0a6a 0x191404d80e714f5 0x28d20c9c85113e2))) (q (q (w 0x19f407381cb8092 0x57c1f58193027e 0x4f6129813d039e 0x25ec0f78973038d) (w 0x39c215867c827f 0x265c06485c5019a 0x94c03c804903ca 0x1d920afc05d0f36)) (q (w 0x71e03c815f0136 0x71c0af816103c9 0x586145881c82bf 0x2ffa0e3c0ed02f5) (w 0x16c45a41cf81d6 0x259a0e9c05d04aa 0x17140cf826d0ad6 0x33412980ed01d6)))) (q (q (q (w 0x7f4549867c83fb 0x20641e78cb903ca 0x74c066805d02be 0x60c09f41fd84a6) (w 0x74c0fe8686827f 0x32e4451418384a6 0x1e6c0c18bbb079e 0x74c0af805d016e)) (q (w 0x2a0434340b784a6 0x60c5dd868b196e 0x4f4341805d0f36 0x15ac0e982530bce) (w 0x94c0e980b70cfa 0x2dc63c879a816f 0xb2a05bc05d03a6 0x19020afc851079a))) (q (q (w 0x79403489cb0b52 0x2dc428805d0c96 0x20a43274183827a 0x1904145803d0b82) (w 0x32c0af8037011a 0x4f432581e50306 0x7220afc0b710a2 0x2144165865100f2)) (q (w 0x2dc0af818393e2 0x194451781f482bf 0x25c02e881f0c0e 0x74e42880b702be) (w 0x74c20488110c81 0x181c1f7815f012e 0x27c442882cb0a6a 0x9443d9415f816e))))) (q (q (q (q (w 0x139442882cb0c82 0xfac0c941d38306 0x57c42880b70596 0x21440b0864a8327) (w 0x60c0e9833f03ca 0x2dc4f8815f0136 0x64c0b383cf027a 0x57c04d81d306de)) (q (w 0x214405b82cb13e2 0x20fc38140b7879e 0x240a09ec6630be6 0x5860a8815f824a) (w 0x19b20b3c2690d45 0x214412a865100b6 0x60e12986890d46 0x230428a4193836e))) (q (q (w 0x13040c941d38ae6 0x1b2a0fac6510e52 0xc543948a930b36 0x17fc06f857306ca) (w 0x1cc20fec1f50d46 0x65c06f89fb0a96 0x7d439486510d46 0x7d20fec5ff03fa)) (q (w 0x340a0fac1fd0a2a 0xeec39441fd81be 0x80635182ad0ca2 0x80c39781f50b69) (w 0x7d635185ff0402 0x1b44c342018672 0x188c0718a328427 0x1a8c11f82490d12)))) (q (q (q (w 0x86c2ec41f583ea 0xab432881830402 0x7d639881f50d46 0x6dc39184bb0e51) (w 0x1e02100c5730306 0x80410dc013001a 0xe5c1e9420183ea 0x14dc2a986a2844b)) (q (w 0x83c0f442318e62 0x91625f81e68483 0x1faa128c3730605 0x30840fa42638382) (w 0x9960c9857312fe 0x63c156818302cd 0x54416b823904ca 0x64c28a857303ea))) (q (q (w 0x1ca20b3c19312fe 0x18c20c9c6cb097e 0x9960c786a3055a 0x12f436585c30e35) (w 0x59c0a88729097e 0xa7c40d429183ea 0x330c027880b0142 0x7d4100829109ae)) (q (w 0x994344420182ce 0x21d433642658402 0x17fc0c1806900f2 0x994027818b021a) (w 0x25c118418383ea 0x1fcc0a886890282 0x60c351429183ea 0x9940fa82911016)))))) (q (q (q (q (q (w 0x60c2ad8cc28307 0x64c132816703ea 0x59e0fa892702ce 0x7d404b811f0461) (w 0x59c100868904ca 0x4e40978470823f 0x2e7c4748c74825f 0x27e1d883af013e)) (q (w 0xada0b3c1fb0f79 0x306c1d381a10586 0x1e0401b869b026a 0x30dc34884bf030e) (w 0x2fe40a886a10246 0x1faa0c1c1230f02 0x60e0a88183084e 0x11d462788c90d49))) (q (q (w 0x11c423985e90d26 0x340398bcd15ca 0x1fac62281f1002a 0x1a42039c1830246) (w 0x19cc35083bf048a 0x2f631d8183017a 0x282c5ad816f1019 0x11140d68b990272)) (q (w 0x1cc091869b0f26 0x48c03f8ae880e7 0x1cc05e80730306 0x112c43140738c76) (w 0x1cc091887700e6 0x321419a40bd8c76 0x2f40a58c1b08c6 0x112c3e381230d36)))) (q (q (q (w 0x1faa05ec63b00e6 0x112c28080bd002a 0x1eaa05ec63b00e6 0x18ec05e80730896) (w 0x19cc3dc81e6817b 0x1cc288800d126e 0x18ec09180bd118a 0x4d44fc881482df)) (q (w 0x205c0b181a50272 0x18ec091816f0316 0x58e0aa81b68273 0x1a845ad84bb035a) (w 0x18ec02e81a10346 0x4e405e80730d3e 0x1ce31d813901ee 0x17f205ec4c107ea))) (q (q (w 0x1d8209cc5ed097e 0x60e300816f9982 0x60c08f89c11399 0xa241bf85f908ee) (w 0xe3c168849b0fae 0x18041d485f7120a 0x180a0c1c5ed0762 0x17ec26181e509da)) (q (w 0x13a415241938bf2 0x1f840c987d7059e 0x17dc48285ed0752 0x64c25d85fc8327) (w 0x12f40c141938bf6 0xb443eb85f90bfa 0x24142f687e10326 0x6da0c1c3a90bee))))) (q (q (q (q (w 0x5bc08f419380be 0x2dc0c9416f8c02 0x5bc60b85f10c06 0x60c26485f7071e) (w 0x5be2fe83b10bf2 0x17f425f8375023d 0xdfc55541938306 0xec42fb819312c6)) (q (w 0x180c0b783a9075e 0x179c21a819c82df 0x5be0b7819384a6 0x296c19085ef0ee5) (w 0xa243c38b18833b 0x1314526843b08d6 0x180c2fe8031058e 0xc40ce85bc8063))) (q (q (w 0x24141d78b3f0bbe 0x10c40c183b10bee 0x180c2fe85e9086a 0x27a018c16f0bf6) (w 0xaa04fcb9f0692 0x23d46508c5510ee 0x17ec63983490586 0x312408f419d8bce)) (q (w 0x27c2f3823f033a 0xec430085f7120a 0x12bc2f484290326 0x5bc2fd86030bfa) (w 0x273204fc0310be2 0x31cc1a482c31262 0x141248c49023e 0x12bc01885f1013e)))) (q (q (q (w 0x17a430185fd0a66 0xec430083a90852 0x60c0b785fb098a 0x24ac13d85e88063) (w 0xc6c0de85050b2a 0x12bc3ee851f0ec2 0xe3c2fa85eb0bc2 0x17ec2fb890505ba)) (q (w 0x180423b816f0306 0x180c01885f90762 0x9542f440318bfa 0x179466a85b6813f) (w 0x1f4004409f813e 0x27c46f81b682df 0xac49785ec8307 0x12f426084bf0bf2))) (q (q (w 0x27c2fe856b0306 0xa4c10d89e88307 0x12fc2fd802b0bda 0x64e2fb84bb0982) (w 0x6764238a6f00bd 0x27c0c18193036d 0xc6018819d0bfa 0x27e2f184c10bf9)) (q (w 0x12f42f6802d0bf1 0x5443b85fd097e 0x10c064809b0026 0x47a016c09f02f6) (w 0x28cc00f409f84b6 0x6da0bdc2df019a 0xb406689f518a6 0x10e416f83cf02f6)))))))) (q (q (q (q (q (q (q (w 0xffc2f8402d819a 0xb616f80cd005a 0x27f20bdcb4f023d 0x2c42fc4183819a) (w 0x173c65986c08163 0x64e2c386450df6 0x19aa060c0c10279 0x8209ec5fd00d6)) (q (w 0x8617e85d70072 0x32a0cec4910601 0x315c37a41a38b4e 0x7d627e811e837b) (w 0x7ee19d843b09ce 0x1caa010c0210d91 0xbf40f281b7097a 0x206a100c5c30e3a))) (q (q (w 0x14d439942318142 0x225c3798201048b 0x30dc00b804d0462 0x8c602688ae8403) (w 0x8d4608804d1159 0x8061008231154a 0x1a82118c4bf0e55 0x956353869f1892)) (q (w 0x96e2fd85330c05 0x99636785330d8d 0xa2c5f985330e2d 0xb42f4427b84ca) (w 0xa6660787208523 0xa214dc7670d41 0xa609581a903e6 0x47a095c9430d91)))) (q (q (q (w 0x9740db41f3901a 0xaa61a4811e854b 0x47a0d6c1ad023d 0x13dc08f41af835e) (w 0xace27c811e855b 0x47a15bc4fb023d 0x139428742bf888a 0xb5e272844a858f)) (q (w 0x47a16ec4f3023d 0xd1c08f42df868a 0xc3e272835085c7 0x11220d8c1b1023d) (w 0x25a408f431789ca 0xcbe4ad811e8637 0x47a1a2c9cd023d 0x2aac08f4347926e))) (q (q (w 0xd363ab811e8693 0x47a1a8c959023d 0x13945754357955a 0xd762728af686b3) (w 0x47a1b0c385023d 0xd9c08f437392c6 0x18e272806286cf 0x2ba21bfc4e50b39)) (q (w 0x29e408f438589ca 0xe6e58d811e8727 0x47a1d3caf1023d 0x2bfc08f43ad97c2) (w 0xed6611811e875f 0x47a1dfc4e51839 0x30bc08f43cd931e 0xf4e4d5811e879f))))) (q (q (q (q (w 0x47a1eecb49023d 0x23dc08f43e192ae 0x7fe0ff811e87df 0x1f9a201ca67023d) (w 0x13944bf440989ca 0x106660b811e882f 0x339a210c4e51915 0x1394176442789ca)) (q (w 0xc36272830c85db 0xc8a215c4e512b9 0x1c408f432389ca 0x101e203811e80e3) (w 0x47a10cc4e50431 0x139443e4431927e 0x11063c9811e8873 0x47a126c24d023d))) (q (q (w 0x13940da41c98392 0xb2627282c8836b 0x15ca221c4e50a29 0x1394423444589ca) (w 0x112e47e811e8893 0x47a230c7ff023d 0x13941f344638e8a 0x246048811e87cf)) (q (w 0x47a23ec4e51099 0x37408f4295852a 0x45e08b811e81bb 0x4da23fc4e517c5) (w 0x139401f413789ca 0x74e27281d2807f 0x47a049c093023d 0x139405344919942)))) (q (q (q (w 0x47e232811e814f 0x1a1a232c76d0b8d 0xbd434b44938dbe 0x1be44498cc685eb) (w 0x6dc1d081708937 0xe8424d44af91fe 0x5bc45a80cd095e 0x32421a838f024a)) (q (w 0x5c20e804900f6 0x5c20e8435106a 0x3245c780a109b6 0x2d2a21ac04900f6) (w 0x1e042748495053a 0x28445a88ff086a 0x5be0b78049171e 0x6da14ec3a50e09))) (q (q (w 0x2dc0db43a58e7a 0x1540114435898a 0x11c415d812f0112 0x2b74064818b0032) (w 0x1ec02481250542 0xac05b86428047 0xdac30640558caa 0x19da044c69f0d22)) (q (w 0xaee343867d1596 0x320a1b5c831036d 0x384658449b857e 0x2b2216cd05085a) (w 0x66c30844af81a2 0x1bbc43382c08967 0xb9606f82e48583 0xa441728bf50d2d)))))) (q (q (q (q (q (w 0x130e23d81b685cb 0x1892262c53d0ee9 0x24b2263c5db01aa 0xf9a269c443022e) (w 0x110c05083db0b12 0x133401b834707fa 0x12431d800f001a 0x23ec01e85c70642)) (q (w 0x1742ab81b487b7 0x123c18c43fd8142 0xff406e869f0e92 0x96401b805d09a6) (w 0x171c19080490c76 0x1740db88fb007a 0x23ec024863b099a 0x20fc2f4431987b6))) (q (q (w 0x42a1edc6a50cb2 0x12fc34343fd977a 0x2fac06b8364891f 0x1a1a06bc7050bba) (w 0xb5a269c6770f1e 0x1e0416b44d782a2 0x1a1c4ed862089b3 0x137e41e85ce89b7)) (q (w 0x17cc33183710b9d 0x10fa1b8c65f0d2e 0x79226bc5c309ae 0x95435244e19596) (w 0x160c31c80a689cb 0x4da0b0c16109ae 0x1240b0812309b2 0x217c08e8a86826f)))) (q (q (q (w 0xac03c8c470196 0x15405082cb0c92 0x23bc353411d826e 0x2dc38a41379032) (w 0x51434042cb8dd2 0x40c5208a8704a6 0xb2e16581070212 0x12f438744d7836e)) (q (w 0x139e00d81b689b3 0x13ce37485350e29 0x2a5227ac2cb036e 0x26d438343b38766) (w 0x136622a845709b2 0xfec5cf44f589ea 0x1b0c53e870a87f7 0x115438784bf0976))) (q (q (w 0x2fc62f44f7850a 0x1c3c53e86c3075e 0x15ac25287130056 0xf3438587f70cca) (w 0x321c0418533076a 0x13d43fd84d909ae 0x115c142845b08aa 0x41c084810308b2)) (q (w 0x1a440044d78596 0x232c087803703be 0x1994015831d18be 0x1b0c1d787f7034e) (w 0xed423083cd094a 0x1154643808314fa 0x116422b828508b6 0xb2c08381090206))))) (q (q (q (q (w 0x13cc38784d70df2 0x1c2c29987148107 0xef45ad40838106 0xa1608381090206) (w 0xed60fc83970849 0xc321dec07f08fd 0xa143fd430d80fe 0x41c62f84bd0d02)) (q (w 0x166438781090206 0x41e2d9870a8207 0x20c16584f7036d 0x12944a9802a8213) (w 0x1be4165845908aa 0x1ba4081870f09ae 0x20c16581070212 0x1bea041c7150e1e))) (q (q (w 0xb8c1434103858a 0x13c417482d712da 0x20c0068473112e 0x4264638268820f) (w 0x1a5a142cccb0e65 0x206433942c5890e 0x33bc0db4137826e 0xa0c1af80b28597)) (q (w 0x1bbc25e86ea8167 0xdde1bb84aa86bf 0xdae17e81e506d5 0x10dc3e583df1539) (w 0xf36027807b061e 0x12840a881b30759 0x634467881b052e 0x13c0098015183e)))) (q (q (q (w 0xf3417183310ad6 0x204a1d6c0830fc2 0x30c18982db013e 0xca419884530166) (w 0xbf40f283ad06c6 0x20c3f082e30fa2 0x1a441584370026 0x1f8416f80250676)) (q (w 0x20c420540b38106 0x30e17182fd03ca 0x215c0678bd707b5 0x1d1c0db805f156a) (w 0x545868373000a 0x15ac0618a3b0096 0x940598437116a 0xcc419682df05c6))) (q (q (w 0xeb401587e108be 0x2ce04182fd03ca 0x28c403d80a1061d 0xc3a061c4370166) (w 0xdac025807b0856 0xeb405980c3082e 0x191a059c07909e2 0x286201ac03514a6)) (q (w 0x19fc37f40c387b2 0xbf40f280130096 0x1e4331869703ee 0x2c4216fc0b30be6) (w 0x540258013020e 0x1a9c5eb86028653 0x28ac34f432d8ce2 0xd8e47186690bf6))))))) (q (q (q (q (q (q (w 0xcb41b184ed0e41 0x794171877904b2 0x20c18a84b505fa 0x12d417e81e5014e) (w 0x2e41158162865b 0xd441d80f500ca 0x307c5b48059052e 0xac07e818d0f96)) (q (w 0xbf40f28311065a 0x12c00980c30166 0xf7c19484b5002a 0xd603c807b05b6) (w 0x16614182cf0695 0xb5418883151299 0x12c00a8059006a 0x1b416f807b004a))) (q (q (w 0xb6a01ac015119a 0x41c239830f057e 0xba4189807b0026 0x6da02cc04b002a) (w 0x28c417289990066 0xbf40f28bb50a56 0x12c01a80cd0166 0xbe4036807b002a)) (q (w 0x1ec012833b00d2 0xb944cc801e8067 0x2cc16d80330cbe 0x31a00fc06d006a) (w 0xba402c801f07be 0x33402580150626 0x105c0db401f806a 0xa0c169835c8067)))) (q (q (q (w 0x1661038a10806b 0x1f82059c083050d 0x20c3a140c38106 0x41e041834881fb) (w 0x2bb2085c0830215 0x20c1b941638106 0x18e0418062840f 0x224a115c08313d1)) (q (w 0x20c3e242878106 0xb6e04188b8859f 0x30ca16fc083074d 0x20c1f742e98106) (w 0xc3e041841885f3 0x1d52188c083080d 0x20c50543298106 0xd2604188a0865b))) (q (q (w 0x24321aec0831271 0x20c26743638106 0xdce0418be886d7 0xff209fc083027d) (w 0x94c16540838106 0xba444742cb8cfa 0x1aea082c1050412 0xe9e13a827112ee)) (q (w 0xeb61398275121d 0xf36513801f18f5 0xf321ecc5330d75 0x14c41d643db82c6) (w 0x9d429e88aa875b 0xeb435d43ef84e6 0x9bc15c43ad8d72 0xf2431e42b984e6))))) (q (q (q (q (w 0x1ae21e4c27504de 0x15ac35743fd97ca 0x9d41388976880f 0x1ada205c6bb0d6e) (w 0xa9212ec25d0eea 0x14c435d42a58982 0x97631e825d0833 0x284431815b0195)) (q (w 0xafc35d85350d5a 0x1ad412e83c90d66 0xa9431e425d8816 0x97612e82a58d6e) (w 0x1cea1e4c9770d69 0x1aea205c27104de 0x19d415284538a6e 0xafc618425d84ba))) (q (q (w 0xf341b3835c854b 0x1341154367857e 0xa1c12e44558436 0xbf40f283d688af) (w 0x1acc25e841487af 0x21ac3c044158d6e 0x19d420a853f0d6a 0x9d413786ad07ae)) (q (w 0x13c35b86b3097a 0x1a420243d784ba 0x97422b86ab1016 0x9bc00e83fc880b) (w 0x2840db86b704ea 0x1acc25e83d7080a 0xf5e17e81e50d6e 0x2f9439d84070d71)))) (q (q (q (w 0x1aa413a827104de 0xf5e35b86b307ae 0x19d21fec56b07f9 0x101612e849b08a6) (w 0x106420283d90d69 0xafc21f43d987ae 0x12fc354825d080b 0x1adc25d86b507ae)) (q (w 0x23fc1ec81b707de 0xfbc2c7867487df 0x12ec25f86b50d52 0xf5c47f86b7036e) (w 0x183a12ec3d904ba 0x26604b809915fa 0x69c04b82610d75 0xc6c0fa83e30cea))) (q (q (w 0x97432d82bf0d1e 0x118c69780b283eb 0xafc093809f1592 0xb8c130c25d0cb6) (w 0xfdc13041f583ea 0xe9c35a41f583ea 0xf220fac6b703ea 0x15ac35d80f3057e)) (q (w 0x9d413881f50d6e 0x1ada0fac25d0cb6 0x1acc13a826f07fa 0x102c12641f583ea) (w 0x7d4357825d0cb6 0x974273865a84c3 0x18f420286b48637 0xc6e18d84c10976)))))) (q (q (q (q (q (w 0x6c18d85b90d65 0x19d4129840b0d52 0x1abc12e865b04c2 0x1aba0fac6b703ea) (w 0x1e3c12642618816 0x2dc35b825d0cb6 0x1aec0fa86ad0a6a 0x9e41378002816f)) (q (w 0x9dc000862d0d62 0x73a000c1f50d5a 0x41ce85eb09aa 0x9cc13882b90d5e) (w 0x19d42a1825d0cb6 0x60fa86ad016e 0x1aac00081430d71 0x6354825d0cb6))) (q (q (w 0x1eca001c04b0d51 0x196c139827109aa 0x2dc33a854304ba 0xc00081f50d5a) (w 0xe35b82610003 0x19d40fa80990d59 0x9c41848003016e 0x2dc33a854304e6)) (q (w 0x12fc3c381f50d5a 0x9c413786b70002 0x18f426086b68003 0xe6463c85ea8007) (w 0x196c34782570c7a 0x33543558bdb04ba 0x9bc0f282570c7a 0x97432d868f04e6)))) (q (q (q (w 0x6dc20c80008133 0xa04cc6af0132 0x26412e865b0546 0x26425e86b68007) (w 0x2dc00186b2816f 0x9d404c855d12ea 0xeb42b5800104e6 0x148c08540018002)) (q (w 0x21fa04cc1050007 0x2de15f835705e6 0x107413f834b020d 0xafc2b5846b040e) (w 0x5c5fb4105813e 0x73e15f84b901fe 0xafc08288a903e6 0x16ec08341f38ad6))) (q (q (w 0x28fa0fac1050ad6 0xafc0fa8283053e 0xa0c1c94105820a 0x7d40f98105093e) (w 0x7ce5d2846c820b 0xbf424580890d4d 0x6160d081848113 0xe120fac7a10d0d)) (q (w 0xe3c56e407780ee 0x32c0a086da84af 0xac087855d036a 0x105c22283171906) (w 0x19c412b871f0ac2 0x110c050807b0a62 0x82c14e4257882e 0x23a425b810b0006))))) (q (q (q (q (w 0x27e4059885f05a6 0x16bc4f0838b0686 0x105c298844500fe 0x284221838f04ae) (w 0x110a001c4170886 0xba2105c4170142 0x21a44fd4257829e 0x7b412b86a7056a)) (q (w 0x111429881f100fe 0xca212ec4170416 0x7b412b825d0236 0x111422181f100fe) (w 0x104c353411b882e 0x33408d803d019a 0x14c403e87b3018a 0x5ac0d2411b8416))) (q (q (w 0x16043c48187042e 0x54456a807f0242 0x1584105811b0056 0x105a08dc417088a) (w 0x105c050811b036a 0x7f4353420b8886 0xf43828cd30bba 0x32c214844902c6)) (q (w 0x29403d80fd0716 0x54401580a10f2e 0x105c29884430ac2 0x110a052c20b088a) (w 0x128a07ec4170f2e 0x111403d8abf062e 0x29605280fd05ee 0x46c338842f0d4d)))) (q (q (q (w 0x105c2b081510056 0x110c0318705088a 0x2941dc84490a62 0x602031c20b19a2) (w 0x28403d80cb006e 0x54401581410aba 0x111420b84430ac2 0x14c408d86710416)) (q (w 0x3f605089d6814b 0x1ec0c0c03d0195 0x1c7c15088c283fb 0xc052810d021e) (w 0x105c2b081510056 0x1a9c0fc820b088a 0x334c298811b0ce2 0xf45f5400380c6))) (q (q (w 0x1b3c161855d0602 0x32c222800305aa 0x14c422184170142 0x1a9c43785dc8007) (w 0x314001870501da 0xac05081410aba 0x14c420b820b02a2 0xdc2b08443088a)) (q (w 0x105c050807b0196 0x19c00c40038886 0x2da4552810a80c7 0x3272052c1510312) (w 0x1cf40b4411b81ca 0xe843f4872c82d3 0x137a0c4c24b135e 0x6244a68867064e))))))))) (q (q (q (q (q (q (q (q (w 0x82e4d0824a8313 0x227210bcbf30ad1 0x1a8433585d701c2 0x85406b42578e56) (w 0x1a9a06bc6270836 0x2d8212ec62701a2 0x9743e880cd0136 0x97410b86e284bb)) (q (w 0xffc31342178e66 0x97635380cd01a2 0x2ad42b58999042d 0x1a9c06880db0c4e) (w 0x13a43e88443020a 0x37c353421784ba 0x13a210bc2170e0a 0x149c103425d820a))) (q (q (w 0x2afc1508295069a 0x9860bb84ca840f 0xee000803b0add 0x7d612981f519f5) (w 0x9be0128cb711ad 0x23fc12981cb0cad 0x8720e5c05d0f4e 0x7bc138c0870382)) (q (w 0x94c64b84e084e7 0x120c13ac2530d0e 0x94c33e88ff0cae 0x7b213bc1cb019a) (w 0x195c13b807d011a 0x1e9c09088ff04a6 0x94c47f865700ba 0x17409087a684ef)))) (q (q (q (w 0x9e612988ff0cae 0x9e403c827303d9 0x23fc129865704ee 0x794699868a84e7) (w 0x3b42e2868300ba 0x195c13981f50396 0x9cc2b588ff04a6 0x94c1f8865684e7)) (q (w 0x9de02e87a711fe 0x48c13b82bf136d 0x195c139805d0f4e 0x9cc1ac88ff04a6) (w 0x9de47f82530cae 0x1e444782710fd5 0x94c32b82730246 0x9dc02e87a711fe))) (q (q (w 0x454528888e84e3 0x1743d388ff0cae 0xafa139c25304e2 0x9cc44783f306b2) (w 0x1743d38271022a 0x9ce47f82530cae 0x72c066827511a1 0x120c10681ed00fa)) (q (w 0x23fc32b8271022a 0x72e129805d0f4e 0x1a4037807d04dd 0x195c138811503da) (w 0x94c02e87a711fe 0x72c5b582530d06 0x200402ec27104e6 0x214403c8bf900aa))))) (q (q (q (q (w 0x1720e5c0790f12 0x154004c0790012 0x94e02e80a110a2 0x9be0e5808d0049) (w 0x792138ca6903c9 0xbf420442739052 0x9d6428826f03ca 0x2b2c139899b0c89)) (q (w 0x9ce066885103ca 0x8343298c430ca9 0x16dc0f8814f150e 0x1740e481cb010e) (w 0x9de137885104a6 0x10f413884390c85 0x72c04682fd0c9a 0x214403c81c90282))) (q (q (w 0x794129805d0012 0x214403c864b04ee 0xb5c0f942718012 0x72c08e8149029e) (w 0x17442880790392 0x217c13841f384a6 0x94c0e5805d03e6 0xdc13981f483e7)) (q (w 0xe7413a8801018a 0x10c4543820d0ca6 0x192c14580870b6e 0x217c0f2826f10a2) (w 0x94c0f9823703c6 0x1e1a043c1cb00ba 0x5cc25380cb0586 0x8dc11a81e3010e)))) (q (q (q (w 0x1740f981cb0aca 0x2144325828b04a6 0x152043c1e504de 0x2340f282fd0872) (w 0x10c442882530396 0x21c0f9825300ba 0x23611b805c810f 0x524065835b1869)) (q (w 0x2340f18087023a 0x94c0f9843110a2 0x21e004805d0396 0x1544b881650691) (w 0x21c0f08009011a 0x17442881cb04a6 0x1d6c004c8ff116a 0x17600481b680ab))) (q (q (w 0x7402e40878dae 0x52600483d4811b 0x11f20b2c5870ed1 0x2427641738012) (w 0x76e00481da8397 0xd1c47a82a913a1 0x1fe66888d900fe 0x81c00982a1013d)) (q (w 0x125458888e683c3 0x78415089d1001a 0x8b40db41e38012 0x6de00481e113a2) (w 0x6dc364804b059d 0x115439e41b783c6 0x241d241e38e8e 0x1a844c1826683cb)))))) (q (q (q (q (q (w 0x7d600484c283e7 0x172116c3bf0e55 0x12d402e41d383a6 0x94e0fb866e846b) (w 0x26ba137c13d0581 0x274402e427190ce 0x9d600484d084e7 0x7ca13bc0091025)) (q (w 0x240be41f38012 0x9ae004826a82fb 0x772134c00904d1 0x2413341dd8012) (w 0x77e00481de84cf 0x1fe213cc00906e9 0x241bd42958002 0xae004802a853b))) (q (q (w 0x1d22151c009107d 0x40c842b58012 0x64600484248003 0xf0a15cc0090655) (w 0x2431542c18012 0xba60048aa2859f 0x2292179c00907d9 0x243c742f78012)) (q (w 0xc6e004893c8613 0x29a060c0090181 0x243ba40a78012 0xcae00483b48653) (w 0xca1a1c00909a5 0x2408440338012 0xd2600484c48213 0xbe2004c00902d1)))) (q (q (q (w 0x124407e416980f6 0x3f44e8823481fb 0x81c0f1805c86af 0xd5a0f1c0fd13a2) (w 0x78e0f180fd036e 0x6dc13b821b1035 0x3f44e88015001a 0x126c2c1400d83c6)) (q (w 0x3f413941b78e7a 0x21620f1c00d036e 0xac26680fd13a2 0x3600686c903c6) (w 0x1dfa07ec4bf0389 0x12f424b41c5897a 0x9de17e85a283c7 0xd5e3358d450cb1))) (q (q (w 0x1721adc2a907c5 0xeec39643759992 0x1e41a381210056 0x87c0f886a70d1a) (w 0x1e40e4436186c2 0x180c5be870486f7 0x34406c844b00f2 0xd841bd809b0c4e)) (q (w 0x300c5e040d18d4e 0x180c03580d98dc6 0x27cc01543618dc6 0xd84371841106f7) (w 0x14417e80d6870b 0x234142405181c6 0x24a412584c90836 0xe14659802b00a2))))) (q (q (q (q (w 0x146371831f06c2 0xb0c400899d12f1 0x232c17f802b006e 0xc7c06883170822) (w 0x1b8c14584c908ba 0x62a06bc0510ce2 0xdc090818d027e 0x1a420888cb0056)) (q (w 0x14433886e3063e 0xa1406b808c827f 0x4fc06c8bc100de 0x1b8c26480510ce2) (w 0x12fc39640518836 0x36641b805c81af 0x17209fc73d0635 0x4d4085428593fe))) (q (q (w 0x2b945b3818b03da 0x1243c081ed0242 0x77a18dc0790242 0x8a4348431f80d2) (w 0x1a8425d84bf0702 0x20420d80df019a 0x130406f86a08103 0x1722040c0810056)) (q (w 0x3342eb84bf1476 0xd860668a3a8453 0x106c04082290521 0x3344f988228453) (w 0x8a407080cd1476 0x8a6040841b0522 0x106c04083390521 0xafc1ee42298452)))) (q (q (q (w 0x86425f822c870b 0x8b6147866a8433 0x2b2c0dd82af0259 0x1bba096c26904d6) (w 0x1b3a0ddc6bf097e 0x2d1a147c72d097e 0x87c019426384c6 0x7340e082b2843f)) (q (w 0x736497802a8383 0xabe2eb80cf0c41 0x1721c9ccdb00b9 0x13a402e439d8006) (w 0x47e08f805c874b 0x21621d3c17100b9 0x1334427875f085a 0x1ec53183070af6))) (q (q (w 0xf406689f30056 0xe321d6c04b0022 0x1bea164c38b0592 0x38634e85d301c2) (w 0x1ec06683ad0191 0x1a9406d85da8717 0xec423a81d90a3e 0x3c32f84710062)) (q (w 0xe3c1c589df007a 0xf603d82a115ba 0xb2401e8a2306b1 0xf6150807b019a) (w 0xc43788319055d 0x324062865f0136 0xe2c03d80cd13fa 0x19cc140869e8543))))))) (q (q (q (q (q (q (w 0xabe12c803711f6 0x17142e482810ba9 0xac12c82af01b6 0x197c01b80490062) (w 0x3344fe88950192 0xa86150838b00f6 0xf601e807b040e 0xac025858d0739)) (q (w 0x1832157c03d0092 0x33e05785c7019e 0x1ec06682af0191 0x176c3da87bc855f) (w 0x45c06d88eb0ba6 0xa4c2b5838f0542 0xc401e80c9001e 0x60c32f807b055e))) (q (q (w 0xd12018c0cd0716 0xc3c1d883a9088e 0x197c01883e10552 0xe2c01e82af0306) (w 0x21dc015403180f6 0x63409a832c807b 0x7dc0ee41178316 0xe0419c83328307)) (q (w 0xa8620d81dd8d3e 0x13e027801f0191 0x76a157ca1100b9 0x52c01542c980d6) (w 0xcb60a487048297 0x7ea08cc1190055 0x43c2bf81df034e 0x8ee11d87ce83f7)))) (q (q (q (w 0x19aa0dcc1b90055 0x29401543338776 0x1a7429a8054814b 0xd1634a86910d4e) (w 0xe821c0c28b0ad1 0x126c01542f785ee 0xb3e11f82ce8717 0x341a196c32d0dc9)) (q (w 0x97c014438d9596 0x97e19586ee8053 0xfac11f800704d1 0xe86663805c800f) (w 0x92a081c10300b9 0xa40e14325864a 0xea619e80299492 0x2d1a1d6c6790575))) (q (q (w 0x52434643b1822e 0x1824612866a876b 0x67c23243c38cba 0x1b321e4c26904ce) (w 0xec21eaca930fa6 0x2d92131c12304c6 0xafc2c8407780ee 0x1b0418486fe8763)) (q (w 0xf660cf826a87af 0xaa06bc0d700b9 0xf34012431b8636 0x1f340c8867c87bb) (w 0xfbe184869087db 0x4b618e812d09c5 0x3ca131c2630055 0x15a42f440f3857e))))) (q (q (q (q (w 0x4b625f812c87e3 0xfe101803f0bd9 0x1b341cb80770049 0x1dc01f819080ef) (w 0xfe36686c90246 0x4b203bcd0b0e55 0xca434341238476 0x64613a8670825b)) (q (w 0x9211dca5f0055 0x35c36743f3858a 0x73c07f8c0081af 0xb4c093809f17ee) (w 0x3ce07982bf1552 0x1a8207fc2e30709 0xf5439541cf87de 0xaa416643d58fa6))) (q (q (w 0xfbe0a0893a859b 0x1b3a1feca1300b9 0x11fc01543ff867a 0xef61de802a880f) (w 0x172028c0510bb9 0x2594015440999e6 0x84425884dc8817 0x10461fa805c8423)) (q (w 0x1ef2149c44f0525 0xf84479838f03e2 0x345c5f843e18552 0x1842048c0910fa6) (w 0x14dc39944138992 0xed433d44158d16 0xbe0178676876b 0xf9220cc3ff0d91)))) (q (q (q (w 0x545d243e595b2 0x106e0938441013e 0x11741e683ab008d 0x8c611886cc808f) (w 0xeae36084bf0dfd 0x19da1e5c3cb0d99 0xf1c16f441d891e 0xbc4149803485bf)) (q (w 0xc5441d896d03d6 0x10ac2cd8041001e 0xac41884c10dfe 0x1e9415082ca806b) (w 0x7ae57d83128083 0xc9203ac39f00e9 0x59c34542938746 0x59e34186870bce))) (q (q (w 0xaea150c1490ce1 0x8c01542bb970a 0xb2e21383d68047 0xafc0ad88630191) (w 0x11e1bf804685e3 0xaa192c8f90055 0x30e402e437f880a 0xe8e209861c873f)) (q (w 0x1f2a0dec1bd0c05 0x32dc0b343c78146 0x19dc53685c482cf 0x45401543d78d1a) (w 0x5360a6802a822b 0xaa0a8c1510055 0x13401541218242 0x496092802a809b)))))) (q (q (q (q (q (w 0xaa024c0490055 0x62c0154187830e 0x54e0bb81528317 0x1d1a0c6c18d0055) (w 0x10c015440582ee 0x6860d0802a8087 0xaa209c1771061 0x5dc4f74425919e)) (q (w 0x10b60bb8aee8853 0xaa217ca730055 0x5dc5544431933e 0xa1e143802a887f) (w 0xaa227cb4b0055 0x2b9401544539642 0x115e5cd802a88ab 0xaa22cca170055))) (q (q (w 0x202c015445b956e 0x11864bd802a88bf 0xaa19ac3350055 0x30240154465961e) (w 0x11b6603802a88d7 0x3002238cbab0055 0x5dc618447582ee 0x10ae0bb842a88fb)) (q (w 0x290a188c3110055 0xa34015447f82ee 0x3de07b802a851b 0xaa241cad50055) (w 0x1fcc015448f944a 0x12563e5802a8923 0xaa1fcc3f90055 0x249c0154145828a)))) (q (q (q (w 0x14e029802a892f 0xaa1c3c3870055 0x2e6401544338866 0xf161e2802a8937) (w 0xaa24fcc830055 0x16c01544a58b96 0x12ae60f802a80b7 0xaa10dc21b0055)) (q (w 0x5dc0c941c7838e 0x806100802a8327 0x422041c0830055 0x57c015410982ee) (w 0x5be0b7802a82bf 0xaa0b0c1610055 0xedc0154185830a 0x6de0db802a876f))) (q (q (w 0xaa08bc1170055 0x13c01544b1937a 0xa960bb82a4809f 0xaa01ac1770069) (w 0xfc015417783d6 0xae1e3802a807f 0x11f20f5c0310049 0xdec5ca43c78b62)) (q (w 0xe641ee44b7819a 0x324c3a743dd871e 0x32400b80e301ca 0x9ac0c783350316) (w 0x3961fc85c4802f 0xfe651e80a3092d 0x9d225dc19b0c49 0x52434a44c38dbe))))) (q (q (q (q (w 0x13261dd88d8898b 0x338c0408a3b0059 0x66c313402d819a 0x2741b9408183f2) (w 0x206413a44cb809a 0xdcc1f78176899f 0x66c310417785aa 0xfbe075837a8337)) (q (w 0xada1f8cd1507e1 0x6cc5e880bb06da 0xb0c32384a1049e 0xc4c3d78401052e) (w 0xcd4012818d08aa 0x1ec009801506c6 0x3494027835f012e 0x75c07384cb15fa))) (q (q (w 0x13e202873d009a 0x15b402e83f5099e 0x11c41ec817e8177 0x920bfc40d0fa2) (w 0x5fc4d28381061e 0x105c46c83ef11be 0x5fe20681f90fa2 0x5fc20686d511b1)) (q (w 0x2ee2b680bb110a 0x5fe2658471015d 0x3342b6837b03ca 0x138a0c6c4110176) (w 0x63c475850917f6 0xcd40b387af062a 0x28ec027801509e2 0x15b4026802b0192)))) (q (q (q (w 0x7e405d8031019a 0xae0c681e50822 0x237c0bf83811349 0x22143e8840d06f6) (w 0x7ac066856d0056 0x1143d8402b8176 0x13e130802a808b 0x78a0b3c3c70fa1)) (q (w 0x43c23b8167195a 0x1014027888511b2 0xae01580bb03d6 0xae01584150812) (w 0x7dc15e404f811a 0x12f4003871e8177 0x59e02480c6800f 0x5da0bfc0e306f5))) (q (q (w 0xfe41384177809a 0x5dc1af8007050e 0xfd439e889f047e 0x740278ce319c2) (w 0xac00e82610056 0x5de26286a6800f 0x524377418d880a 0x15ac00341e3867a)) (q (w 0x10c4c640078056 0x3341bd865f05ca 0xfd4016873c849f 0xac2b58007009e) (w 0xae6728376800f 0x189a016c31517a9 0xcfc0de8a3d13b6 0x51a027c7050dea)))))))) (q (q (q (q (q (q (q (w 0xaa0a3c60d147a 0xbec1f58147047e 0x13c346402b867e 0x6f616a823a809f) (w 0x1b9412fc25f0de5 0xade0e68006850f 0xaec1d682f301c9 0x1a1c339868b07da)) (q (w 0x39620e867d005e 0x63c0cf80f71679 0x1f3434380e504d6 0x8c00340e58ce6) (w 0x1a843ec869081ef 0x3920cfc6a50d2e 0x1c0eb82b7043e 0xeac3b482308577))) (q (q (w 0x2741db85870576 0xcac0cd42bd856e 0xaec1d5823103f2 0x14f4012819f057a) (w 0x1c15b81d701ca 0xeac02180168337 0xcac0b2823103f2 0x67c15d83ab0462)) (q (w 0xadc072853d004a 0x136a00bc1d7000e 0xaec1d582310656 0x66c143833f002e) (w 0x39429e8025033e 0x3dc0eb8007056e 0x1740e6841c802f 0x1a42072c417000e)))) (q (q (q (w 0x1a8410f84bf039a 0x66e0fc84b282cb 0x8c40cd84bf0985 0x17b20cdc1cd040a) (w 0x30ea143c3cb0a5a 0xa1c25f85fd027a 0x8c40dd833f06f6 0x87c0eb80e7039a)) (q (w 0x12ec0e18080850f 0xbec3994081850e 0x1bcc1188a3d0a26 0x66c040887b03f2) (w 0x3940d48165043e 0x3dc0128017000e 0x8a41d5401783ae 0x39610f80e48103))) (q (q (w 0xdec10c85ad0271 0x1c0e680e50462 0x5e00b81eb019a 0x39631380d50bb9) (w 0x1a2c33986d50d0d 0xca43504165802e 0x66e0b280170a7a 0x79a10cc25904ad)) (q (w 0x7e429e826b02f2 0x5e60cd8165002e 0x66c0bc87530e55 0x5960b2853d002e) (w 0x5a0bcc2291955 0x10ec23e412d825a 0xefc42284eb0dde 0x6a410f84c108f6))))) (q (q (q (q (w 0x7ac00b8417025a 0xd24395412d82ca 0x5e00b812d0d16 0xd92096c04b0855) (w 0x8a434b40018002 0x40424483ae82cb 0x7fc1a581b304fe 0xafc23d847d070a)) (q (w 0x2c4c201419b83c2 0x8a615f81b88367 0xbd428182a5033d 0x7e4264805c833f) (w 0x7840128397033e 0x75c11482f50336 0x1a920cfc007002e 0x8a40cf868b00ee))) (q (q (w 0x9a203bc007002e 0x236c56440018002 0xf7c16988630166 0x41407f8107087e) (w 0x1c15f822900ee 0x26d203bc01703ae 0x42a033c2bf00ce 0x25404788530262)) (q (w 0x1102047c1d700da 0x37c148808f1006 0x19e03381eb019a 0x1dc206816500b9) (w 0x1c141a986fe811f 0xb7c0fc80670cfa 0x8a404780770062 0x172033c007002e)))) (q (q (q (w 0x8a40cd8067082a 0x19e00b81d7000e 0xd441c287bf16a9 0xf7c518408f857e) (w 0x41407f8107087e 0x1dc066822900ce 0x1c0eb8017057e 0x2162033c08d002f)) (q (w 0x92c1b84077803a 0x3fe09b8222812b 0x4e405d83990415 0x50400e80ff02fe) (w 0x6a41d5828d004a 0x1c00b80ef083a 0x12e423a8067049e 0x10b414641079816))) (q (q (w 0x1c08382d30842 0xf6c0fa80f6820f 0x4c60038017003a 0x54e16a8153094d) (w 0x57a0b2c1bd000d 0x4e40bf80ff0282 0x10743fe81a90176 0x1c00b801d02ca)) (q (w 0x54c23d40ff804a 0x4c407fc06701fe 0x79c1a141318972 0x3fa0cdc017003a) (w 0x57c00340ff81ee 0x3fe08380ff093a 0x3fc0a9847b0335 0x19cc240867682a7)))))) (q (q (q (q (q (w 0xbd4277822d0352 0x2c0c01885ab0676 0x54c25682ed1072 0x7400381d701fe) (w 0x4c4083843b002e 0x19ec1f583d081ff 0x5c00e867d0d1a 0x1a5c0158694820f)) (q (w 0x302c0a0804f11aa 0x41c0d48017003a 0xae07f81d7004a 0x1c01584a102bd) (w 0x5c1ed823b0586 0x10741da402b800e 0x4c60b18adc820f 0xbec09c817f0009))) (q (q (w 0x4c401281538176 0xa3c3fe81bb0352 0x1c00b810700ce 0x19f2015c02b01fe) (w 0x4dc1134131881e 0x2f240298a3d012e 0xa5c09a82c70a5e 0x119c234818b034a)) (q (w 0x7417784a30282 0x11c1928425085e 0xb44141804d06d6 0x10bc07f80170262) (w 0x15ea029c0070056 0x10bc029865f147a 0xa437a402b8056 0x1ff40bb40298dce)))) (q (q (q (w 0x1740a9828e80a7 0x8c01280530052 0x1c24581070352 0x172014c017003a) (w 0xac01480818102 0xa607f8017003a 0xae34384c100cd 0x2083c7530e59)) (q (w 0x2f7c1c881c3072a 0x11a000c3eb047e 0x1bbc00080250096 0x18cc38686a10e5a) (w 0xbd4015805d0982 0x600b801d000e 0x74000817900b9 0xa40fa8001802e))) (q (q (w 0xa607f8017003a 0x3dc01282fb028d 0x1a5c35386950352 0x11e0b281d70ce6) (w 0x53409881a10921 0x124207fc1650052 0x3dc012804f16c6 0x5340b2804701fe)) (q (w 0xd410f40478052 0x1c02380010056 0xd40fa8022806b 0x8e0038017003a) (w 0x1bdc38283a90dfd 0x142c3837c808f 0x17409c817f0672 0x35c01180250176))))) (q (q (q (q (w 0xd0c0e7848b008e 0x7d400b801d006a 0x8e01a8017003a 0xd6011812d049d) (w 0x5c00e81f5049d 0x57a01ac0350046 0x40148007029a 0x740404001806a)) (q (w 0x15ac0008023002e 0x13040a44001802e 0x3bc35386a10d2a 0x78c0834023857e) (w 0x23c07186208053 0xd2c57c81a705f6 0x9c41c281ff003e 0xa4260872d0dde))) (q (q (w 0x78417a802b0046 0xafc00e80ef06fe 0x40eb8007002e 0x8c20e80668047) (w 0x8fc557849a8053 0xa40e7805d051e 0x1c00b82bf003a 0x8c0fa80230002)) (q (w 0x5c2b58017003a 0x41788006802f 0x172000c017019a 0x3c41ae40078826) (w 0x5e1ed83cd0506 0x3f401c83210339 0x284411a4023832a 0xae50880068053)))) (q (q (q (w 0xaba014c0010051 0x49401e40358002 0x401a8583009a 0x6000802b0052) (w 0xa62ea80d50c3d 0xae2ee80db0c05 0xd6066837b11d5 0x101a01ec1250f15)) (q (w 0x11e00088b500f2 0xd5a027c0011169 0x12451a40678002 0x23e18d804e8103) (w 0x23e047840b009d 0x1e40c089970145 0x1a9434b8c810b8e 0x982051c6a10d3a))) (q (q (w 0x6e047804f0036 0xd64027408f8762 0x23e027808f0036 0x26e414f804b00c5) (w 0x13c2c880791282 0x19c200dc01b011e 0x13a031c657067a 0x1c4200dc01b0286)) (q (w 0x1ec115408f826e 0x2f402e40bb8096 0x4350865913fe 0x174191838c817b) (w 0x35e02783bd0036 0x157439e84bf007d 0x13c05e801b01ae 0x33a41ac81e4807f))))))) (q (q (q (q (w 0xfe00d804f007e 0x19c403380fb0785 0xa3a033c01b0002 0x23420e873d059e) (w 0x13c01f80bd0036 0x7402a8718817b 0xfc05e801b0d92 0x6c165804f06b2)) (q (w 0xfc23d8284807f 0xfc3a980558036 0x2b2c28b89d2817b 0x14f4683802f0776) (w 0x1540cb80bd19da 0xfa017c01b007e 0x7402ac01b03ea 0x265c2e3402f805e))) (q (q (w 0x15205ec3890332 0x7d2017c02f19d2 0xbc21380558036 0x55c22d402f807e) (w 0x2201fc917043a 0x12413140098036 0x7bc0d6811681af 0x48403c804908c2)) (q (w 0x3c6017804f01b7 0x196207bc07901ad 0x28a031c00100c6 0x1f434e86a507c2) (w 0xaa417388f28147 0x15407840fb80fa 0x9c18e800a81fb 0x3f400d8c7d19ba)))) (q (q (q (w 0xbc03180a301f6 0x121a004c00901e2 0x1f8a005c01b1342 0x1b1423b83390b0e) (w 0x3292013c6cd083e 0x92c1cb8bb50672 0x6ac18e828b0606 0x11ec0058027063a)) (q (w 0x24012801b01e2 0x2400e80fc8013 0x2e31a81228013 0x265c12c87990501) (w 0xb3434a80278112 0x196403e82070d3e 0x6c00086730d22 0x6c1ff867680c7))) (q (q (w 0x201c524840e8113 0x23c08d896f0072 0x1f416682070112 0x3c4031819700ce) (w 0x18e01780090036 0x19e00d89a107e6 0x106c34f80bd0d4d 0x1a4400480f1005e)) (q (w 0x6c4d080010cb2 0x9c339406780ce 0x432c801b0d22 0x19743f68aca804f) (w 0x226031801b0002 0x2962047c01b07f9 0x11ec017808f057e 0x8f8036))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(1,14429413491),(2,1277980),(3,15704473647),(4,8486511182485090213920),(5,41208502038290110326389178118305087520),(6,118210050277488),(11,136904701567183),(13,1695930),(14,16711630971),(15,14161666199),(16,69520835334979470712504367),(17,34156213169738085487206417),(18,1753174),(19,837728360670429231),(20,8633778867209891225633),(21,684626316519546913),(22,941305654609141792),(23,123157785501728),(24,1761313),(25,12483190894),(26,648579923354959905),(29,14351922699557398528015),(30,127558852665390),(31,614088988509018132473950879790),(32,4746638500611199891082053782085646),(33,9731956782),(34,123708950888593),(35,12483190830),(36,1171502),(38,13892706350),(39,1523894),(40,64682844570178874350624800),(41,14631419968),(42,12483248175),(44,15704957051),(45,12550856750),(46,999534),(47,119856968982552),(49,8265109721203929260064),(51,8264979076681487089696),(56,995415378846400626),(57,127005874454574),(58,1349344826034601193997547428851485544981037128),(59,136901680807983),(63,118209781915760),(64,12282232878),(65,1049437680767713326),(66,1035941171509780551),(67,1053965472737640544),(68,74961665795221624544043040),(70,16711630958),(71,614088083216610476347923750944),(72,4442347867549799481390939362680864),(73,136903627808882),(74,554652149333101593920182542368),(76,136901748514988),(79,1058472919313989746),(82,1058448727105191982),(83,15704416366),(84,648561781346000934),(85,797172871863730201),(86,1053962169773678616),(87,702645114417717281),(88,1035941174194331672),(89,14228750536),(90,37783433386475137605541914),(91,8671010161069934469234),(93,1761487),(95,36574175471421786570547247),(96,614087780985137541250898649135),(97,123709286916303),(103,702645114417455129),(104,102816619135090),(105,54408008319310178454085665),(107,127005875159086),(108,128656685875247),(109,12281856046),(110,129202213765184),(112,1035951069262037025),(114,702640715029028897),(119,129207784661199),(120,123157784936480),(121,74962071826273575250616434),(123,15503646766),(124,15704481843),(129,1053968771675275360),(130,1058472921126355058),(132,648554084496171040),(133,12081004712),(136,65891069363975806918328352),(137,4169256924873861890073),(138,100616656707630),(140,1121523314097201198),(142,1040434329803448366),(143,124808395178098),(146,15503515694),(148,544988886527975456),(149,927820695592099855),(151,127006882013353),(157,117661637238967),(158,819738702582046743),(159,126458468614330),(161,16711803063),(162,120409074098222),(164,8389509211),(165,102815948431406),(168,129205167022126),(170,15704932475),(172,10738679961),(173,15503999127),(174,981868287690743863),(175,15503540270),(176,1040434330474537006),(179,10738679854),(180,120410952908914),(182,15101255825),(183,14429937710),(184,126458870587488),(185,14630674542),(186,1058470168789909645),(187,14630633536),(188,123152751779873),(189,1017933926738837618),(190,495422350444281870),(192,10335994001),(193,292764214899187734),(194,779216205164716078),(195,96768433111086),(196,4543799557758242408916787619618848),(198,126458467450927),(200,6715173355708886777888),(201,69521499697006893943414831),(204,4612194984014454841361),(209,118211594109078),(215,102816485367922),(216,102816619585650),(217,71032915316054894205812850),(218,842273197286178931),(219,927844335226839086),(220,136354945843246),(223,1053962171786944566),(224,115461137539186),(226,37783433386487233576230954),(227,123705394077742),(228,842273745968218226),(229,8389509227),(230,136354945687598),(233,945869731536986222),(234,1117019716348993686),(236,136351656902713),(237,30790016974870),(238,128657893703713),(239,30239925518358),(240,129208120172658),(242,15436726394),(245,704545),(249,1116992770662694944),(250,13825425455),(253,31133049962387730183086102),(254,14429667473),(255,1017933376915914866),(256,9150517408498549981230),(258,15101288605),(264,36876406957861638050168909),(265,13892796569),(266,119857237205085),(267,558513977450307609),(268,9150404794864473219119),(269,129205166858286),(274,4612231007314452684829),(282,15705358458),(288,1121496924475826326),(289,48384350765126),(290,136347697217627),(291,123709756661965),(293,53332220182560),(294,102816619053134),(296,33248743951704575952740366),(297,292764215503167505),(298,1053908840976220220),(300,9664077871),(301,128653062004760),(302,1040455223611449458),(303,5030577360438559262907063400325152),(304,15436038191),(306,128656685883470),(307,35738154893344),(309,35737886392352),(311,554663031953045562695300808791),(313,14630649966),(314,544971293066715168),(315,67705159069679698469011470),(316,8389550190),(317,8634112167668318134343),(318,12282109985),(328,123155503128600),(329,544997683828957216),(330,1747451636638908488),(331,12148154512),(332,1117021365884239977),(333,1035894441325936704),(334,7718420571),(336,100062940848182),(337,544983387358937113),(339,45943756446828684319776800),(340,120410953375858),(341,819738700904136727),(342,134155586650226),(343,15704997998),(344,15101190297),(345,134154512908402),(346,355810761995796494),(348,9150404799259365212192),(351,129208120270962),(352,69823804902845401920643094),(354,9150593914710593634336),(356,391843957598208025),(363,15705333875),(364,4169401057656271274009),(365,986402131404865678),(366,124808731189362),(368,495447091603677254),(369,120410819158130),(370,123155772538913),(371,833228057832972320),(372,508942496047562769),(373,47834259308566),(376,129208119722098),(379,37783470198896840988360736),(380,986406526230118514),(383,495439944778072134),(384,495439944778072078),(386,495439394686681102),(387,1008919575892967457),(388,8188207183),(390,981902930159788147),(391,1058469622188793970),(392,6936818037214422122542),(395,15436898419),(396,102813934690368),(397,15772082222),(399,83016819294246),(406,123159932944480),(407,1017933926604423282),(409,6714907607596005711904),(410,11812397102),(411,15100747918),(412,1253521),(416,100616052613262),(418,126458468614208),(419,842273746773524594),(422,1058473471284658290),(423,4464621029226292305958),(428,127006076756083),(429,990912328974418034),(432,13892788257),(434,53332488618016),(435,1058472920455176306),(436,1053962173465026702),(440,8264961083726608728111),(441,1058466322848104590),(442,126457662636154),(444,8264533202174220697625),(445,10738671662),(448,4464575984433388511257),(449,8486322008206566809616),(451,120410415300654),(453,1058472918575366190),(457,128658297176186),(461,1121520564580032626),(462,14429347950),(463,128655343616110),(464,1035951073422950496),(465,1035941174462767132),(466,15705260142),(467,126458870480992),(471,129208187412594),(473,123709488251033),(477,508942495779250208),(480,126458467934310),(482,1053962173465051182),(484,74960116079530312219459616),(487,846779546565165170),(489,1121511768487010418),(490,9150512855415664599072),(491,62266542547529298380390458),(492,508942495779127313),(494,1040445319886348313),(498,1058470171944501402),(499,986405979695562867),(503,15100747822),(504,569517103203367481152431980599),(509,1013430326775996573),(514,15435948079),(521,15704383535),(523,12483256435),(524,7600409874877357875232),(529,1035927977369919527),(532,103915862712367),(536,8375664079362954739758),(537,1058455326389551150),(538,563017030812000335),(540,8634062632476034154611),(545,14630740083),(546,15704481907),(547,15705358563),(548,83571139043352),(549,102816619290738),(550,995357646566055968),(551,1053962173465280558),(552,1261601),(553,11812552750),(555,93469830946862),(556,8670987648019868377134),(559,113809789468718),(560,12349530158),(561,109413957820530),(562,114363102445614),(565,114363102060590),(566,123705125642286),(567,4169401060405050613785),(572,1121523315976560841),(573,13825335343),(575,1053945129088532527),(577,1058449279075696686),(583,1058448728715903022),(584,113811266027566),(585,102265051283517),(586,113810192154670),(587,10336018478),(588,4442229025608296464807049447227434),(591,129207784398894),(594,8670811982342277775406),(596,508960090381090833),(597,113811265994798),(599,70730203912486711772586013),(600,10738647086),(602,15705358447),(603,702640713216933921),(611,9150287701274698194977),(626,1117021358166376508),(628,15705260155),(632,13960339607),(641,981838050986819616),(644,562985691509096496),(652,4464404830053214715921),(668,517972787932512298),(669,4612194960922563051549),(678,126457662529600),(680,62266395009596707683442735),(687,8265069186610876760111),(689,37783101309056311812956207),(692,544983388365709337),(699,927827290380312637),(701,123155772473377),(702,15704973435),(707,123159127916625),(709,15503851727),(710,126457662529583),(713,128657893843040),(719,644071377401937999),(720,128655075270710),(723,118211594076303),(788,6309281904905026920462),(815,123155504037921),(819,569507427775132106981965742102),(873,127008761258153),(874,4464621008333423632416),(886,114905475416096),(904,508942496047685664),(926,15436726383),(937,67077793128495),(942,62266395009596707683442736),(943,118210050629785),(948,544988887064903712),(949,1053962173397557326),(958,13355974798),(966,702597279756181536),(968,123707608768662),(971,120960977551547),(975,8043744274976428793936),(980,4464575989931483717654),(996,48934106431513),(1001,544988887400505376),(1005,1053944577050763280),(1015,1117015859333111863),(1016,1117015865104793657),(1024,120409073827982),(1040,113257147269167),(1046,1008921229120831632),(1050,123159933321309),(1051,128656685785135),(1056,127007553347726),(1057,66194370657973198062354454),(1060,36876406957861637647237162),(1066,65894353100606904679915537),(1067,8486484158688973414439),(1068,8188182575),(1073,15503999119),(1074,4169459592354651783182),(1075,1008923974476628057),(1078,1117021357562339383),(1081,563016481592983602),(1084,1008892086827352125),(1088,15704481825),(1091,1058470169796755610),(1093,13355925646),(1094,963836847220981792),(1095,12349530278),(1098,13892845718),(1102,544971292731113504),(1112,1916992),(1113,508963937799643153),(1114,1490998),(1115,508963937799495697),(1117,1008926170815332384),(1125,463918595744325646),(1134,13892903066),(1138,8265123215509063073824),(1141,684626315714240545),(1145,968389380955103382),(1157,100617260548239),(1161,569489294552019764384471973930),(1165,8188182592),(1166,563016481593163832),(1168,136355146326136),(1169,1053968764360220736),(1170,123709890445454),(1178,1053962170042114076),(1186,4169428079254035619857),(1190,8043465016612877893664),(1194,1117019165250486383),(1214,15704481904),(1216,436897547735916576),(1219,13892796566),(1220,8264573726324194410528),(1221,510086307918688286936800813088),(1224,123159933050976),(1232,113256207884352),(1245,128657491189872),(1252,114363102470286),(1256,14630740080),(1288,15704998011),(1289,1053955574985613390),(1297,14698373280),(1304,1310874),(1305,12550668445),(1309,13892845721),(1317,1117021365079072888),(1326,1053968771272630374),(1328,128655343722619),(1351,1053968769125146726),(1362,102816485294234),(1368,972895730301067417),(1370,119856432111632),(1372,10738679953),(1381,508960090113040416),(1390,15503917271),(1395,10738679823),(1422,3579064714900315496473),(1470,123705327009934),(1473,436896997308571670),(1478,1053962723422486682),(1491,128658296397871),(1496,136355079921832),(1498,1117015867252736089),(1515,292764215570333721),(1522,544997684231815238),(1529,1035941172315086919),(1532,12349530255),(1533,1117019159747502185),(1537,963853891463290969),(1543,9150639029324163661929),(1555,8043708236831480209423),(1568,129207784317098),(1572,4612231017211802509372),(1612,12349530272),(1613,15503655095),(1620,8043483056850581823504),(1623,128652525133840),(1630,614087780320883600220469518383),(1634,128658296504431),(1638,1053968767111782428),(1639,1053968771272532058),(1640,8255332464),(1641,136347697217651),(1645,128658297176175),(1647,4464621029225755172881),(1649,126458870489184),(1653,1117015867252408409),(1663,100615649960081),(1665,4464404825654161514513),(1668,119859250684016),(1670,100615851294873),(1674,1035945575864393792),(1680,15100993681),(1689,4464621029225755320337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xc7401287690d15 0x240318089011e 0x1da400540a381e2 0x9422e831d032e) (w 0x18c0338089011e 0x2605180f10012 0x152005c2bf03a9 0x260788009003a)) (q (w 0x24335802f01b5 0xec14a40558002 0xb840308355060a 0x1ea41ea82430586) (w 0x9467580850122 0x174094807f1a12 0x1b2438686330e32 0x11ec01780010cd6))) (q (q (w 0x24395801b00aa 0x4005866a8077 0xec00d847b073e 0x1e4004802f00aa) (w 0x2600080090cd6 0x154004801d03e9 0x262433e40098036 0x1a5c37f80f1032e)) (q (w 0x34cc2e240098012 0x6c34586770d06 0xc3c0e0803e8017 0x1f41d988f30b4e) (w 0x7600088b50552 0x2f92017c07908d9 0x1a7c26e82ff091a 0xbc2e383210636)))) (q (q (q (w 0x1a743528d1508ee 0x7400d873d0d22 0x1a1423b83d6803b 0xc6c017801b0d16) (w 0x22ca01dc009009e 0x15043ed8a13181e 0x1cf401d801b00ba 0xc6c017801d0036)) (q (w 0x760048047009e 0x1cf400e8a8f00b9 0x76027831b0036 0x74335831b073d) (w 0x15ac00d873d0002 0x39c040401d8012 0xee00d813e805f 0x22dc2e3401d803a))) (q (q (w 0x1a7435284771a42 0xfe00d86a10d22 0x1062023c00b0d0d 0xfc69080470036) (w 0x156004801d009e 0x8f42df803910c9 0x1cf402e87110442 0x11c02a801d0036)) (q (w 0x13c6908205007e 0x422023c009003a 0x348410280470926 0x13c00e8009007e) (w 0xec00d873d011a 0x7407b804e803b 0x11e00d81f50077 0x7400480f30209))))) (q (q (q (q (w 0x13c02384171422 0x171401186848013 0x11ec03b8008803b 0x1a7a004c01b0076) (w 0x6643534023804e 0x6c34885c70d3e 0x6c00e8676804f 0x8e0118694803b)) (q (w 0x4004827d1169 0x161c2cf83408077 0x6c183865f01c2 0x2445a81eb019a) (w 0x22d2023c03b0002 0x20201fc001007e 0x2400088b5019a 0x16f466f85ec809f))) (q (q (w 0x177202ac2030bf2 0x14245fd86cf116e 0x7c4005c01b0016 0x22d4066834117f2) (w 0x15465e40618002 0x6c0f580610016 0xfc01d82590012 0x72005c047009e)) (q (w 0x96404f80230082 0xdc1ac81270022 0x1bc1a0809d01ae 0x15ec32f84bf1a1a) (w 0x22d4066801b060e 0xec00580010012 0x2bc03780d6803b 0xaba011c073005e)))) (q (q (q (w 0xd640938011013e 0x6c23d80cd0682 0x22d4005801d0046 0x4601d80090002) (w 0x8c00d847b0065 0x445a800b003a 0x412017c03b0012 0x33c0138033840a)) (q (w 0x172013c0090bd2 0x2bc015803314c2 0x11ec008802f004e 0x2c01d801d0046) (w 0x400488b50036 0x7c4284872c8017 0x1bc1a0800f03da 0xec01a88eb04b2))) (q (q (w 0x22d434386a1019a 0x2e00580010012 0x9f432f820f1931 0x15ac00088b5019a) (w 0x17a2000c0090016 0x32a004c0af019e 0x2e42180690092 0x1c7a008c2a10cc1)) (q (w 0xc5c24f401b80a2 0x1d4125401d8002 0x8441858315058a 0xa4c23b82c30512) (w 0x1a7449189130536 0x1a9434c86a10d2e 0xbf425a84450d3e 0x1c740e287328047)))))) (q (q (q (q (q (w 0xa64436891c804f 0xae33487250e4e 0x952013c0270e55 0x2017cc490322) (w 0x10f438f4033836a 0xee0d78000806b 0x201fc14f0001 0x284000404182a2)) (q (w 0x13e1178000808f 0x2028c09b0001 0x8dc00040558466 0x18e0d8800080c3) (w 0x2033c14b0001 0x10c40004073868e 0x1de443800080eb 0x203ec39b0001))) (q (q (w 0xf3c000407f88b2 0x2261e980008103 0x2046c3110001 0x1d7c000408f9466) (w 0x26e23f80008123 0x204ec4830001 0x1e5c00040a1891e 0x2be51180008147)) (q (w 0x205ec24d0001 0x72400040cf828a 0x36e225800081af 0x2078c4630001) (w 0x127c00040f38866 0x3ee252800081ef 0x202dc05b0001 0x86c00040fd8276)))) (q (q (q (w 0x41e552800081ff 0x2084c2010001 0x5bc000411787f6 0x4860b080008237) (w 0x208ec11d0001 0xc6400041238f22 0x4b61c580008253 0x204cc0990001)) (q (w 0x200400040b7816e 0x29605280008263 0x2068c0d10001 0x6dc000400d801a) (w 0x14cc0fc86a68003 0x83408a888e826b 0x2660338098822b 0x1b3a09bc5390e49))) (q (q (w 0x17200dc7050036 0xda425541398afa 0x9d4335413b809a 0x13a40f2402f805e) (w 0x51618b807e827f 0xca0a3ccdb02e5 0x1c720a5c0470082 0xcc0a087d3026e)) (q (w 0x7c16183e307d2 0x94026845f05b6 0x10e408d814b008e 0x40c08d814b008e) (w 0x10e209bc14b088a 0x52c09b80cd092a 0x124209bc11b008e 0xc5c02081451882))))) (q (q (q (q (w 0x8c14e825e8297 0x5040128443096a 0x4dc0a588b5078a 0x227434b40238236) (w 0x63c45a80230e06 0x8e09b814b0276 0x4dc011814b027d 0x1343be844e8047)) (q (w 0x52c06681470277 0x8e09b8023028f 0x2ed209bc0490149 0x2c023811b092e) (w 0x2e023811b004a 0x2c2c981370205 0x59a005c047026e 0x11c0058103819a))) (q (q (w 0x2c08d879e8017 0x10407f88950212 0x1340798465062a 0x21e413686968213) (w 0x22d408487ef0e0a 0x4dc229818f00a2 0x8941d141098082 0xdd402e854d12aa)) (q (w 0x53e12286f2829b 0x9aa0a6c14d0fa6 0x20d40a686970fe2 0x144229818f0212) (w 0x46c0128041026e 0x13c0ff41098016 0x5422f8447029b 0x4241e2844f0236)))) (q (q (q (w 0xe4c011c0230016 0x215465441518212 0x14419c837b0fa6 0xa2c2b480ad092e) (w 0x6fc3b58a5d1496 0x2c08d802502a2 0x2c04381090046 0x8e084802319b6)) (q (w 0x2c09b8495027d 0x4ea043c023019a 0x3fc09f410981fe 0x12dc02180c90212) (w 0x334005808700a2 0x42406440878046 0x14d41d08109809a 0x33404386e50e0a))) (q (q (w 0x2e02d800b0046 0xf8c1f486ed08d5 0x8e023845f003e 0x96a043c047026d) (w 0x1a402e827b1706 0x336c02484970262 0x46c0128023010e 0x2ac2f94023808e)) (q (w 0x117c1c38497066a 0x8c33183a1008e 0x113a011c02302e2 0x13422f80a5002a) (w 0x21c09b813e810f 0xc5447240ab8046 0x13409bc0f308ca 0x331405a8ccc8277))))))) (q (q (q (q (q (q (w 0x46c012805d199e 0x111c1e2804f03fe 0x25c011811b0276 0x13a204bc0ab00a2) (w 0x8c0268097026e 0x1fa04bc0ab00a2 0x25c0118145023e 0xba203fc0970726)) (q (w 0x2d655a801b0492 0x2d419c8bd700bd 0x114c0bb8005031e 0x13a44e880110082) (w 0x14404b807f0aba 0x16011811b0156 0x160028ce3074d 0x334011c04702cd))) (q (q (w 0x40c002407f800a 0x4c0c280d2812f 0x7fc027845706f6 0x32407f844700fa) (w 0x33408d84b70086 0x2c002807f028e 0x772009c09700a2 0x12c407f8535086a)) (q (w 0x4c37287050d82 0x14066807f0212 0x3dc0a18392800b 0x114a009c3170886) (w 0x4c040810b02d6 0x45423080990412 0x160058005019e 0xd2005c02f09c9)))) (q (q (q (w 0x1540d3849910e6 0xac013800b0472 0x2724059400b888a 0xb8c1f140138186) (w 0x134009402787ee 0x4e0028027048e 0x3ec07b82dd022d 0x274007818702d6)) (q (w 0x1402080a50142 0x9e12d805c801f 0x21b2015c5330d4d 0x7c1f1402f826a) (w 0x11c026845f124a 0xcec25a800a806b 0xd40198b8d0282 0x2e0028047003a))) (q (q (w 0x2c221814b0469 0x9ec2b4825a8017 0x8c075805d1242 0x4c0078cdb116a) (w 0x46c0128005008e 0x10dc232400f8016 0xf12009c04d01e6 0x21c0098447029a)) (q (w 0x2c08d80050212 0x2f5c058400b801e 0x2f5c1a240138a9a 0x2df4009805d00be) (w 0x114c02480ff031e 0x3c0028041116a 0x2c1c940138016 0xfbc056401d8026))))) (q (q (q (q (w 0x29743b581bf0702 0x94002801d1496 0x4c005800f0236 0x3e1f886a48017) (w 0x12c2009c1030015 0x4241c9801d81fe 0x2c0668013008e 0xd625789348047)) (q (w 0x11c00e84e90045 0x15ac00580cd0026 0x5741ec4005800a 0x12005c6ef0b9a) (w 0x4e400240138636 0x1a7a002c013096a 0x402e40139092 0x6402b8296803b))) (q (q (w 0x1342558841003e 0x6600e8125053e 0x32c03a8015025d 0x19c08580490372) (w 0x56002815f000a 0x4a011c01f08bd 0x408181f30792 0xacc156843b0046)) (q (w 0x8e40e88141038e 0x23408380590ada 0x404090812d0076 0x57a000c005002a) (w 0x56002801380ce 0x13c0aa81cd0039 0x4090812d02be 0xc043604001800a)))) (q (q (q (w 0x196415581de8083 0x14009811c8087 0x464024888a8027 0x19c00280010216) (w 0x164011801c809b 0x4b4000804d0112 0x140af80050026 0x20c01e801c8047)) (q (w 0x11c09684e9002a 0x8c02480050026 0x5400c8088802b 0x4c023812d09d2) (w 0x16c00280010046 0xbaa002c2610003 0xe74012401383f6 0x662bb8266802b))) (q (q (w 0x5ca00ec58d04f1 0xdc0be402388f6 0x5ca024c141007b 0x14c4184404d808e) (w 0xa9a02ac6910d4e 0x9ba02ac05504f2 0x56c250805507ce 0x22d40c083390066)) (q (w 0x29c00a836f0002 0xe3c1dc8094802b 0x2a02ac00115ba 0xf9c02983710312) (w 0x32c036815b0942 0x15401280330092 0x161c0008259116a 0x2c72005c0a7002a)))))) (q (q (q (q (q (w 0x1c145f986711806 0x17401285310892 0x56005833903fa 0x2c1ce801d0035) (w 0x2e0268001002a 0x334435382e71935 0x1a8200ac0010a62 0x5402e401d8252)) (q (w 0x33fc60140158016 0x1c1400d831d1302 0x14c466880030d9e 0x134005801500ba) (w 0xb5c25080328017 0x2374025831308e6 0x7c0e94015853e 0x134005801f930e))) (q (q (w 0x854016858a8017 0xb602380510dde 0x101437f8143002a 0x400584c108f6) (w 0x5e402684510017 0xae2005c0010016 0x1ec4464049832e 0x268435281290196)) (q (w 0x32a029c6a10d2e 0x65c024806d007a 0x504005800100a6 0x7f410c403d8066) (w 0xf437f800b0002 0x14e09e88428093 0xce412c812b0569 0x1240128ceb00a6)))) (q (q (q (w 0x50401e86c90dfe 0x5cc00580010066 0x1af200fc04d003e 0xc0412586cd072e) (w 0xc1f382c30082 0x32c01b89870886 0x6042c3805d00f2 0x7c0058079130e)) (q (w 0xc3407e4003809a 0x5405d80fc8017 0x11ec20286ff005a 0xe00080030982) (w 0xc066804d1461 0xe000800302f2 0x8a009c28b0025 0x15ac0014015808e))) (q (q (w 0x8e0768ab8803f 0x112433882530bb9 0x17429886a70a62 0x133400c8820805b) (w 0x451880e7005a 0x7c0ec80030046 0x31c21b84f08033 0xc00c804b130e)) (q (w 0x1a9c68185dc8033 0x7d42988cd30892 0x15ac03c89870046 0x6600080030032) (w 0xc00c80eb02b1 0x2514350401988a2 0x94348869d0b8e 0x6400a8000805b))))) (q (q (q (q (w 0xce0f8878c802b 0x1a8201ec2b91235 0xf601e84c10572 0x10619884f10089) (w 0x2402384430079 0x2c020825900a2 0x6402380030002 0xc158801f002a)) (q (w 0x4c2fc4003802a 0x32004c00103ee 0x1d74360400b8776 0x5600181e08027) (w 0xd6a00cc04702d1 0xc400fc047089a 0xc00686a70222 0xc7a01ec0310d22))) (q (q (w 0x11c0bd82f9034e 0x11601e86968083 0x1142024c3790bd1 0x122026c2e500a2) (w 0x114012804d1342 0x1262b580458d2e 0x1a74087816d0151 0xc0008019020a)) (q (w 0x3740ad813080a7 0x940078105057e 0x1964348800300a6 0x3e4588049008a) (w 0x2a2024c3e90145 0x242c064810d01da 0x1a44000807900e6 0x3c022800300c6)))) (q (q (q (w 0x18401b8628801f 0x2642022c0010196 0x20d402e805f08de 0x2e2029c47b00a2) (w 0xfc21480f502ea 0xec03280770302 0x3140d1804505ba 0x340cb809308f6)) (q (w 0x640388001001e 0x403d80530006 0xc00c800d001e 0x3c00681970026) (w 0x42a009c0030002 0xb4c01f80b30da6 0xf9403b807d065e 0xa4201dc003057e))) (q (q (w 0x44c333404581be 0x241dd40538732 0x9400080530bca 0x17cc08986628013) (w 0x3c228800900a7 0x15603480470002 0x17f402bc4230305 0x403480550cd6)) (q (w 0x9445654055801e 0x11ec012831d0012 0x40298001019a 0x3140668131006e) (w 0x4f402b4009808e 0x154004866b0bfa 0x26012800f0002 0xec00485510d81)))))))) (q (q (q (q (q (q (w 0x4c0078001008e 0x42c24283ae8013 0x6cc15f807d007e 0xc744a64037857e) (w 0x11ec196800f008a 0x423d82730002 0x4c01280090abe 0xc400540098002)) (q (w 0x764000800f0006 0x13c0d940138012 0x56c09880cb03fe 0xfe00182bf10c6) (w 0x13e04285690e55 0x41dd866b0bfa 0x401f80c1008a 0x9400481d9001e))) (q (q (w 0xc00f40098026 0xc41dd40138062 0x11ec0fb8010803f 0x158c2fd40118002) (w 0x4c00f80110c06 0x14c001800d0002 0xc00680310002 0xc44c5800f0012)) (q (w 0x40078003001a 0x4e16c80268023 0x1d4a00fc5930ea5 0x4e00f801304ca) (w 0x4c23d897d00b9 0x3c23d8009009a 0x2600880250002 0x22008c0471085)))) (q (q (q (w 0x44c02f40138ad6 0x96415c402793a2 0x11c0118001001e 0x2011c0090026) (w 0x76400780030016 0xeec02740318026 0xeec2fe40458002 0xc40128001008a)) (q (w 0x3c0018023020a 0x8e00981d90012 0x1bca018c0cd015d 0xf0429a86bf0702) (w 0x163402e81eb042e 0x2fc2fc40458002 0x1142f686010bfa 0xc4082800103d6))) (q (q (w 0x4c00480030046 0xb2412d4009916a 0x36407c883700ba 0x24012801303b2) (w 0x168406c40238002 0x2c00080090046 0x4228800f0006 0x2e00981d9008e)) (q (w 0x1744dd81130159 0x3c0008333106e 0x4c0ec800b0012 0x23c01a805c8027) (w 0x40048837001e 0x2600980cd0016 0x35c0f480510065 0x2400180630002))))) (q (q (q (q (w 0x2e0048079001e 0xc03c80db0191 0x26004800b019a 0x1d4a005c2bf01dd) (w 0x219c00f83dd04b6 0x96c3a985fc801f 0x7e08980008027 0x140a011c0dd06e5)) (q (w 0x1f2434b82ab0022 0xce17e80bd0bd2 0x1d4a01ac8671175 0x2c01a801f00be) (w 0xd2005c0030002 0x1ac1dd86ff0022 0x3c009800103ee 0x942b580330016))) (q (q (w 0x2f445a8001002e 0x2e001800905fa 0x94155829f0581 0x2f445a82bf06ce) (w 0x17a4001800905fa 0x72c34f400f8d4a 0x3e00586a7001e 0xd3404f81331761)) (q (w 0x46001858b053e 0x3c00083bb12f9 0x2f400581d90022 0x174001800905fa) (w 0x400580110826 0x11c011400b8012 0x3e000818d0006 0x4e023804b06e5)))) (q (q (q (w 0x2f445a80270001 0x24009800305fa 0x2c000840500ba 0x5e0058009001e) (w 0x26c01281a70085 0x196400080470082 0xc00482fd017a 0x8e0c68000803f)) (q (w 0x1a74011810f003d 0x417e80bd0cb2 0x240058017088e 0x44c4be401f8006) (w 0x2f402e85a104b6 0xc0008ba705fa 0x240058017003e 0x134018825c8017))) (q (q (w 0x104c02e80030016 0x134000856b0022 0x13200bc0090016 0xa8a00fc00b0ad6) (w 0x4c0a7805f10ae 0x2f445a81eb0002 0x24005800305fa 0x2c440801f002e)) (q (w 0x2400b80048013 0x2600182f0800b 0x25f2005c39705ed 0x248200bc9210daa) (w 0xac34f401f805e 0x9e023803a8047 0x38c015c8350951 0x274400480e9156a)))))) (q (q (q (q (q (w 0xbe00280271322 0x9dc1b282c30091 0x84a018c3270072 0xd62748033808e) (w 0x164c2ae8031195d 0x99419c803989d2 0x14000897d006a 0x5401f402f805e)) (q (w 0x146465740118022 0x76c03480c501d2 0x8c490801f008e 0x5540d385a109d2) (w 0x14000802f0022 0x162c41680b6802b 0x2401b80e908f2 0x1400182bf004e))) (q (q (w 0x8e19c8004803f 0x1a013c0e3011d 0x1e00a8001003e 0x44209801510b1) (w 0x12003c001000e 0xce42bd40118066 0x1400380cd011e 0x560138004800f)) (q (w 0x1a5c007803d0059 0x3e00380230002 0x6441a83650659 0xc20280050122) (w 0x16fa00cc001000e 0x1401386110062 0x1afa00fc0010a76 0x7c3758c271196)))) (q (q (q (w 0x9400d81930292 0x3c00084050032 0x6600380230b0e 0x6400680210049) (w 0x1c01180030b0e 0xac55a400d8002 0x8c00a87531322 0x34009800f0002)) (q (w 0x1014006801304e6 0xe92006c0070002 0x40068007080a 0x99401c897c801f) (w 0x8c007801104c2 0x360038001001a 0x161c465805115cd 0x8c070857b060e))) (q (q (w 0x3406681eb06c2 0x53a003c007000a 0xcda006cab50a32 0x3ac004400f803a) (w 0x15ac0034009800a 0x1407580ae8023 0x3445a4013800e 0x3c13080230026)) (q (w 0x240088001000a 0x5c2d0400d800e 0x44006800101b2 0x28ec0028007001e) (w 0x36002800701d6 0xe0c2e4834f0ba5 0x251430840118bae 0x7ac06a86210c3a))))) (q (q (q (w 0x72c01440118022 0x7d2009c20501ca 0x24011801304ba 0x423d800d0006) (w 0x260028007001e 0x460f58011098d 0x15ac008806d0245 0x8c0048005001e)) (q (w 0x28ec0008007001a 0x1e002800701d6 0x1b94379800b0da1 0x3441a2814900ba) (w 0xd042bd808b1562 0x3c419c812716fa 0x11c02881f101b6 0x7a412082fd099a))) (w 0x1bc05e807301ae 0xc000800700c6 0xa 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h59 h67 h79 h95 h96 h120 h126 h128 h143
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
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
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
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
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z14 1),Z1412,Z2368,Z3938⟩,⟨Z565,(R u98 Z1737 98),Z2671,Z4058⟩,⟨(R u82 Z907 82),(R Z1982 u167 167),Z2966,Z4138⟩,⟨(R Z1155 u151 151),Z2200,Z3500,(R Z1155 u151 151)⟩⟩,⟨⟨Z185,Z1456,(R (R Z2456 u64 64) u176 176),(R Z3957 u120 120)⟩,⟨(R u79 Z660 79),(R u67 Z1792 67),Z2745,(R (R Z4075 u96 96) u120 120)⟩,⟨(R u67 Z960 67),Z2021,(R u128 Z3108 128),(R Z4158 u120 120)⟩,⟨Z1211,Z2236,Z3732,Z1211⟩⟩,⟨⟨(R u67 Z333 67),Z1507,Z2512,Z4023⟩,⟨(R u79 Z755 79),Z1850,(R u63 Z2815 63),Z4105⟩,⟨Z1023,Z2077,(R u63 Z3139 63),Z1023⟩,⟨(R u82 Z1316 82),Z2266,Z3900,(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1618,(R (R Z2616 u59 59) u179 179),Z4040⟩,⟨Z797,(R u34 Z1910 34),(R (R Z2883 u64 64) u184 184),Z4122⟩,⟨(R u18 Z1087 18),(R u98 Z2151 98),(R u63 Z3240 63),(R u18 Z1087 18)⟩,⟨Z1369,(R (R Z2323 u111 111) u125 125),Z3920,Z1369⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1424,(R Z2379 u126 126),Z3944⟩,⟨Z609,Z1746,(R Z2699 u120 120),Z4062⟩,⟨(R u82 Z914 82),Z1988,Z2989,Z4143⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3582,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1473 u157 157),(R u128 Z2473 128),Z3981⟩,⟨Z701,(R u34 Z1801 34),(R Z2751 u125 125),Z4079⟩,⟨Z970,Z2039,(R u128 Z3115 128),(R Z4162 u120 120)⟩,⟨Z1248,Z2250,Z3773,Z1248⟩⟩,⟨⟨(R u79 (R u67 Z343 67) 79),Z1516,(R (R Z2538 u81 81) u97 97),Z4027⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1874,(R u63 Z2823 63),(R Z4110 u120 120)⟩,⟨Z1048,Z2102,Z3186,Z1048⟩,⟨(R u82 Z1325 82),Z2271,Z3906,(R u82 Z1325 82)⟩⟩,⟨⟨Z512,(R (R Z1630 u64 64) u160 160),Z2636,Z4045⟩,⟨(R u79 Z808 79),(R u98 Z1932 98),(R (R Z2933 u59 59) u185 185),Z4126⟩,⟨(R u82 Z1109 82),(R u98 Z2160 98),(R (R (R u63 (R Z3247 u59 59) 63) u64 64) u191 191),(R u82 Z1109 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2329,(R Z3925 u96 96),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1436,(R u63 Z2388 63),Z3949⟩,⟨Z614,Z1778,Z2710,(R Z4067 u96 96)⟩,⟨(R Z938 u3 3),(R (R Z2009 u111 111) u119 119),(R Z3017 u126 126),Z4148⟩,⟨Z1184,Z2224,Z3635,Z1184⟩⟩,⟨⟨Z288,(R (R Z1495 u95 95) u125 125),(R u128 Z2478 128),Z4007⟩,⟨Z718,(R u98 Z1826 98),Z2756,Z4087⟩,⟨(R u82 Z998 82),Z2046,(R u63 Z3125 63),(R Z4166 u126 126)⟩,⟨Z1274,Z2255,Z3820,Z1274⟩⟩,⟨⟨Z353,(R (R Z1552 u96 96) u126 126),(R u34 (R u18 Z2560 18) 34),Z4031⟩,⟨Z789,Z1881,Z2860,Z4114⟩,⟨Z1064,(R (R Z2116 u73 73) u97 97),Z3197,Z1064⟩,⟨(R u82 Z1332 82),(R Z2297 u173 173),Z3911,(R u82 Z1332 82)⟩⟩,⟨⟨(R u79 Z545 79),(R u34 (R u1 Z1666 1) 34),(R (R Z2645 u119 119) u123 123),(R Z4049 u126 126)⟩,⟨Z818,(R u98 Z1942 98),Z2946,Z4130⟩,⟨(R u82 Z1119 82),Z2175,Z3318,(R u82 Z1119 82)⟩,⟨Z1394,Z2341,Z3930,Z1394⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R Z1443 u96 96),(R u63 Z2399 63),Z3953⟩,⟨Z628,(R u67 Z1782 67),(R Z2726 u181 181),(R Z4071 u96 96)⟩,⟨Z950,Z2016,(R (R (R Z3092 u59 59) u64 64) u188 188),(R Z4154 u120 120)⟩,⟨Z1192,Z2230,Z3661,Z1192⟩⟩,⟨⟨Z310,Z1500,(R Z2483 u111 111),Z4018⟩,⟨Z722,(R u98 Z1837 98),(R (R Z2805 u120 120) u126 126),Z4099⟩,⟨(R u82 Z1009 82),(R Z2063 u120 120),(R u63 Z3135 63),(R u82 Z1009 82)⟩,⟨(R u18 Z1290 18),Z2259,Z3866,(R u18 Z1290 18)⟩⟩,⟨⟨Z399,(R u63 Z1566 63),(R u98 (R u82 Z2586 82) 98),(R Z4035 u96 96)⟩,⟨Z793,(R (R Z1901 u69 69) u97 97),Z2872,Z4118⟩,⟨(R (R Z1075 u69 69) u81 81),(R u34 Z2131 34),(R (R Z3201 u64 64) u190 190),(R (R Z1075 u69 69) u81 81)⟩,⟨(R (R Z1363 u59 59) u155 155),Z2307,Z3915,(R (R Z1363 u59 59) u155 155)⟩⟩,⟨⟨(R u79 (R u67 Z555 67) 79),(R u34 Z1715 34),Z2653,Z4054⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1949 98),(R (R Z2961 u123 123) u125 125),Z4134⟩,⟨Z1136,(R (R Z2193 u59 59) u171 171),Z3491,Z1136⟩,⟨Z1401,Z2357,Z3934,Z1401⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1413,Z2370,(R Z3939 u126 126)⟩,⟨Z594,(R u98 Z1739 98),Z2681,Z4059⟩,⟨(R u82 Z909 82),(R Z1983 u167 167),Z2971,Z4139⟩,⟨Z1156,Z2205,Z3517,Z1156⟩⟩,⟨⟨(R Z193 u66 66),(R Z1469 u157 157),(R (R Z2458 u64 64) u176 176),Z3958⟩,⟨(R (R Z669 u69 69) u73 73),(R Z1793 u97 97),(R (R Z2747 u119 119) u125 125),(R Z4076 u96 96)⟩,⟨Z961,Z2025,(R u128 Z3110 128),Z4159⟩,⟨Z1214,Z2240,Z3756,Z1214⟩⟩,⟨⟨(R u79 Z334 79),Z1510,Z2513,Z4024⟩,⟨(R u79 Z761 79),Z1852,(R u63 Z2817 63),Z4107⟩,⟨Z1038,Z2091,(R u63 Z3140 63),Z1038⟩,⟨(R u82 Z1319 82),Z2267,Z3901,(R u82 Z1319 82)⟩⟩,⟨⟨Z498,Z1620,(R (R Z2619 u59 59) u179 179),Z4041⟩,⟨(R u79 Z804 79),(R u34 Z1916 34),(R (R Z2884 u64 64) u184 184),(R Z4123 u126 126)⟩,⟨(R u82 Z1103 82),(R u98 Z2152 98),(R u63 Z3244 63),(R u82 Z1103 82)⟩,⟨Z1370,(R (R Z2325 u111 111) u125 125),Z3922,Z1370⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1428,(R Z2380 u126 126),Z3945⟩,⟨Z610,Z1763,Z2700,Z4063⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2005 u111 111) u119 119),Z2994,Z4144⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3613,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z212 1),Z1478,(R u128 Z2475 128),Z3985⟩,⟨Z704,(R u34 Z1810 34),(R (R Z2752 u119 119) u125 125),Z4081⟩,⟨(R u18 Z981 18),Z2041,(R u128 Z3116 128),(R Z4163 u120 120)⟩,⟨Z1262,Z2252,Z3774,Z1262⟩⟩,⟨⟨(R u79 (R u67 Z344 67) 79),Z1532,(R (R Z2539 u81 81) u97 97),Z4028⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1875,(R u63 Z2824 63),Z4111⟩,⟨Z1051,(R (R Z2112 u73 73) u97 97),Z3187,Z1051⟩,⟨(R u82 Z1328 82),Z2273,Z3907,(R u82 Z1328 82)⟩⟩,⟨⟨Z522,(R (R Z1631 u64 64) u160 160),(R (R Z2641 u119 119) u123 123),(R Z4046 u120 120)⟩,⟨(R u79 Z810 79),(R u98 Z1936 98),(R (R Z2934 u59 59) u185 185),Z4127⟩,⟨(R u82 Z1113 82),(R u98 Z2161 98),(R u128 (R u127 Z3296 127) 128),(R u82 Z1113 82)⟩,⟨(R Z1391 u123 123),Z2332,Z3926,(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1440,(R u63 Z2390 63),Z3950⟩,⟨Z615,(R u67 Z1779 67),(R Z2721 u181 181),(R Z4068 u96 96)⟩,⟨(R Z940 u3 3),(R (R Z2010 u111 111) u119 119),Z3071,Z4150⟩,⟨Z1187,Z2226,Z3639,Z1187⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1496 u95 95) u125 125),Z2479,(R Z4009 u120 120)⟩,⟨Z719,(R u98 Z1827 98),Z2767,Z4091⟩,⟨(R u82 Z1000 82),Z2052,(R u63 Z3126 63),(R Z4167 u126 126)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2256,Z3848,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z395,(R u63 Z1557 63),(R u34 (R u18 Z2561 18) 34),Z4032⟩,⟨Z790,Z1886,Z2863,Z4115⟩,⟨(R (R Z1070 u69 69) u81 81),(R u34 Z2119 34),(R (R Z3198 u64 64) u190 190),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u82 Z1334 82),(R Z2299 u173 173),Z3912,(R u82 Z1334 82)⟩⟩,⟨⟨(R u67 Z546 67),(R u34 (R u1 Z1668 1) 34),(R (R Z2646 u119 119) u123 123),(R Z4050 u96 96)⟩,⟨Z821,(R u98 Z1943 98),Z2958,Z4131⟩,⟨(R u82 Z1120 82),Z2179,Z3328,(R u82 Z1120 82)⟩,⟨Z1395,Z2343,Z3931,Z1395⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R Z1445 u96 96),Z2435,Z3954⟩,⟨(R u79 Z647 79),Z1789,Z2732,(R Z4072 u96 96)⟩,⟨(R u67 Z951 67),Z2017,(R (R (R Z3093 u59 59) u64 64) u188 188),Z4155⟩,⟨Z1197,Z2231,Z3663,Z1197⟩⟩,⟨⟨Z316,Z1502,Z2488,(R Z4019 u96 96)⟩,⟨Z723,(R u98 Z1839 98),(R u63 Z2808 63),(R Z4101 u126 126)⟩,⟨(R u82 Z1010 82),Z2064,(R u63 Z3136 63),(R u82 Z1010 82)⟩,⟨(R u18 Z1299 18),Z2261,Z3868,(R u18 Z1299 18)⟩⟩,⟨⟨Z400,(R u63 Z1568 63),(R u98 (R u82 Z2587 82) 98),Z4036⟩,⟨Z794,(R (R Z1903 u69 69) u97 97),Z2875,Z4119⟩,⟨Z1076,(R u34 Z2134 34),(R (R Z3203 u64 64) u190 190),Z1076⟩,⟨(R (R Z1364 u59 59) u155 155),Z2309,Z3916,(R (R Z1364 u59 59) u155 155)⟩⟩,⟨⟨(R u79 (R u67 Z556 67) 79),(R u34 (R Z1729 u2 2) 34),Z2654,Z4055⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1950 98),(R Z2963 u125 125),Z4135⟩,⟨(R Z1151 u151 151),(R (R Z2195 u59 59) u171 171),Z3495,(R Z1151 u151 151)⟩,⟨Z1404,Z2359,Z3935,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z1418,(R Z2376 u126 126),Z3941⟩,⟨Z598,(R u98 Z1740 98),Z2682,Z4060⟩,⟨(R u82 Z910 82),(R Z1984 u167 167),Z2977,(R Z4140 u126 126)⟩,⟨(R Z1176 u95 95),(R (R Z2217 u111 111) u123 123),Z3521,(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1470 u157 157),(R (R Z2459 u64 64) u176 176),Z3959⟩,⟨Z671,Z1799,(R (R Z2748 u119 119) u125 125),(R Z4077 u96 96)⟩,⟨(R u67 Z962 67),Z2028,Z3113,Z4160⟩,⟨(R (R Z1234 u96 96) u120 120),Z2242,Z3765,(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z335 79),Z1513,Z2525,Z4025⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1860,(R u63 Z2820 63),Z4108⟩,⟨Z1044,Z2093,Z3183,Z1044⟩,⟨(R u82 Z1322 82),Z2269,Z3902,(R u82 Z1322 82)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z1628 u64 64) u160 160),(R (R Z2620 u59 59) u179 179),Z4043⟩,⟨(R u79 Z805 79),(R u34 Z1917 34),Z2912,Z4124⟩,⟨(R u82 Z1107 82),(R u98 Z2154 98),(R u63 Z3245 63),(R u82 Z1107 82)⟩,⟨(R Z1388 u95 95),(R (R Z2326 u111 111) u125 125),Z3923,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1429,(R Z2381 u126 126),(R Z3946 u96 96)⟩,⟨Z611,(R Z1768 u3 3),Z2706,(R Z4064 u126 126)⟩,⟨Z917,(R Z2006 u111 111),Z2995,(R Z4145 u120 120)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3632,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z213 1),Z1479,Z2476,Z3989⟩,⟨Z707,(R u34 Z1811 34),Z2753,Z4083⟩,⟨(R u18 Z985 18),Z2042,Z3117,(R (R Z4164 u120 120) u126 126)⟩,⟨Z1265,Z2253,Z3794,Z1265⟩⟩,⟨⟨(R u67 Z345 67),Z1534,(R u34 (R u18 Z2551 18) 34),Z4029⟩,⟨Z777,Z1877,(R u63 Z2826 63),Z4112⟩,⟨Z1053,(R (R Z2114 u73 73) u97 97),Z3194,Z1053⟩,⟨(R u82 Z1329 82),Z2275,Z3908,(R u82 Z1329 82)⟩⟩,⟨⟨(R u79 (R u67 Z543 67) 79),(R (R Z1632 u64 64) u160 160),(R (R Z2642 u119 119) u123 123),Z4047⟩,⟨(R u79 Z812 79),(R u98 Z1937 98),(R (R Z2935 u59 59) u185 185),Z4128⟩,⟨(R u82 Z1114 82),(R u98 Z2163 98),(R u128 (R (R (R Z3316 u96 96) u120 120) u126 126) 128),(R u82 Z1114 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2333,Z3928,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R Z1441 u96 96),(R u63 Z2394 63),Z3951⟩,⟨Z616,Z1780,(R Z2722 u181 181),(R Z4069 u96 96)⟩,⟨Z948,Z2011,Z3086,(R Z4152 u126 126)⟩,⟨Z1190,Z2228,Z3641,Z1190⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1497 u95 95) u125 125),(R u128 Z2480 128),Z4013⟩,⟨Z720,(R u98 Z1828 98),Z2768,Z4093⟩,⟨(R u82 Z1007 82),Z2055,(R u63 Z3127 63),(R u82 Z1007 82)⟩,⟨(R (R Z1285 u73 73) u81 81),Z2257,Z3849,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z396,(R u63 Z1560 63),(R u98 (R u82 Z2577 82) 98),(R Z4033 u126 126)⟩,⟨Z791,Z1892,Z2869,Z4116⟩,⟨(R (R Z1072 u69 69) u81 81),(R u34 Z2122 34),(R (R Z3199 u64 64) u190 190),(R (R Z1072 u69 69) u81 81)⟩,⟨Z1337,(R Z2300 u173 173),Z3913,Z1337⟩⟩,⟨⟨(R u67 Z547 67),(R u34 (R u1 Z1669 1) 34),Z2647,Z4051⟩,⟨(R Z829 u96 96),(R u98 Z1944 98),(R (R Z2959 u123 123) u125 125),(R Z4132 u126 126)⟩,⟨(R u82 Z1121 82),Z2183,Z3488,(R u82 Z1121 82)⟩,⟨Z1399,Z2345,Z3932,Z1399⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R Z1446 u96 96),Z2446,Z3955⟩,⟨(R u79 Z648 79),(R u67 Z1790 67),Z2733,(R Z4073 u96 96)⟩,⟨Z952,Z2019,(R (R (R Z3094 u59 59) u64 64) u188 188),Z4156⟩,⟨Z1200,Z2233,Z3665,Z1200⟩⟩,⟨⟨(R u79 (R u67 Z331 67) 79),Z1503,Z2499,Z4020⟩,⟨(R u79 Z751 79),(R u98 Z1840 98),(R u63 Z2811 63),Z4103⟩,⟨(R u82 Z1011 82),Z2065,(R u63 Z3137 63),(R u82 Z1011 82)⟩,⟨(R u18 Z1303 18),Z2262,Z3895,(R u18 Z1303 18)⟩⟩,⟨⟨Z401,(R u63 Z1571 63),Z2594,Z4038⟩,⟨Z795,Z1905,(R (R Z2880 u64 64) u184 184),(R Z4120 u120 120)⟩,⟨(R u18 Z1077 18),(R u98 Z2145 98),(R u63 Z3238 63),(R u18 Z1077 18)⟩,⟨(R (R Z1366 u59 59) u155 155),Z2311,(R Z3917 u126 126),(R (R Z1366 u59 59) u155 155)⟩⟩,⟨⟨(R u79 Z557 79),(R u98 Z1735 98),Z2664,Z4056⟩,⟨(R u18 (R Z900 u2 2) 18),Z1958,(R (R Z2964 u123 123) u125 125),Z4136⟩,⟨(R Z1153 u151 151),(R (R Z2196 u59 59) u171 171),Z3496,(R Z1153 u151 151)⟩,⟨Z1407,Z2362,(R Z3936 u120 120),Z1407⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1423,(R Z2378 u126 126),Z3943⟩,⟨Z608,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2696 u120 120),(R Z4061 u120 120)⟩,⟨(R u82 Z912 82),Z1985,Z2978,Z4142⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2218 u111 111),Z3525,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1471 u157 157),(R (R Z2460 u64 64) u176 176),(R Z3960 u126 126)⟩,⟨Z698,(R u34 Z1800 34),(R (R Z2750 u119 119) u125 125),(R (R Z4078 u96 96) u126 126)⟩,⟨(R u67 Z963 67),Z2031,(R u128 Z3114 128),(R Z4161 u126 126)⟩,⟨Z1235,Z2245,Z3769,Z1235⟩⟩,⟨⟨Z336,Z1515,(R (R Z2537 u81 81) u97 97),Z4026⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1866,(R u63 Z2821 63),Z4109⟩,⟨Z1046,Z2096,Z3185,Z1046⟩,⟨(R u82 Z1323 82),Z2270,(R Z3903 u96 96),(R u82 Z1323 82)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z1629 u64 64) u160 160),Z2623,Z4044⟩,⟨(R u79 Z807 79),(R u34 Z1922 34),Z2932,Z4125⟩,⟨(R u82 Z1108 82),(R u98 Z2157 98),(R u63 Z3246 63),(R u82 Z1108 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3924,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1430,(R u63 Z2385 63),Z3947⟩,⟨Z613,Z1777,Z2709,(R Z4065 u96 96)⟩,⟨Z935,(R (R Z2008 u111 111) u119 119),(R Z3016 u126 126),(R Z4146 u120 120)⟩,⟨Z1182,Z2223,Z3633,Z1182⟩⟩,⟨⟨Z287,Z1490,(R u128 Z2477 128),Z3995⟩,⟨Z713,(R u34 Z1813 34),Z2755,Z4085⟩,⟨(R u82 Z997 82),Z2044,(R Z3121 u123 123),Z4165⟩,⟨Z1268,Z2254,Z3800,Z1268⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1548 u96 96) u126 126),(R u34 (R u18 Z2557 18) 34),(R Z4030 u120 120)⟩,⟨Z788,Z1880,Z2829,(R Z4113 u126 126)⟩,⟨Z1058,(R (R Z2115 u73 73) u97 97),Z3195,Z1058⟩,⟨(R u82 Z1331 82),Z2276,Z3909,(R u82 Z1331 82)⟩⟩,⟨⟨(R u79 Z544 79),(R u34 (R u1 Z1663 1) 34),(R Z2644 u123 123),Z4048⟩,⟨Z816,(R u98 Z1938 98),(R (R Z2938 u59 59) u185 185),(R Z4129 u120 120)⟩,⟨(R u82 Z1115 82),Z2170,Z3317,(R u82 Z1115 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2339,Z3929,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R Z1442 u96 96),(R u63 Z2396 63),Z3952⟩,⟨Z618,(R u67 Z1781 67),(R Z2724 u181 181),(R Z4070 u96 96)⟩,⟨(R u67 Z949 67),Z2014,Z3091,Z4153⟩,⟨Z1191,Z2229,Z3644,Z1191⟩⟩,⟨⟨Z300,(R (R Z1499 u95 95) u125 125),(R u128 Z2481 128),Z4017⟩,⟨Z721,(R u98 Z1836 98),Z2789,(R Z4095 u120 120)⟩,⟨(R u82 Z1008 82),(R Z2060 u120 120),(R u63 Z3128 63),(R u82 Z1008 82)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2258,Z3854,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z398,(R u63 Z1562 63),(R u98 (R u82 Z2583 82) 98),Z4034⟩,⟨Z792,(R (R Z1900 u69 69) u97 97),Z2871,Z4117⟩,⟨(R (R Z1074 u69 69) u81 81),(R u34 Z2128 34),(R (R Z3200 u64 64) u190 190),(R (R Z1074 u69 69) u81 81)⟩,⟨Z1341,(R Z2302 u173 173),(R Z3914 u120 120),Z1341⟩⟩,⟨⟨Z548,(R u34 Z1714 34),Z2652,Z4053⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1948 98),(R (R Z2960 u123 123) u125 125),Z4133⟩,⟨Z1129,(R (R Z2191 u59 59) u171 171),Z3489,Z1129⟩,⟨Z1400,Z2356,Z3933,Z1400⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z1447,Z2450,Z3956⟩,⟨Z654,(R u67 Z1791 67),Z2736,(R Z4074 u96 96)⟩,⟨(R u67 Z953 67),Z2020,(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z4157 u126 126)⟩,⟨Z1202,Z2235,Z3670,Z1202⟩⟩,⟨⟨(R u67 Z332 67),Z1504,Z2511,Z4022⟩,⟨(R u79 Z752 79),(R u98 Z1841 98),(R u63 Z2814 63),Z4104⟩,⟨(R u82 Z1012 82),Z2076,(R u63 Z3138 63),(R u82 Z1012 82)⟩,⟨(R u18 Z1306 18),Z2265,Z3896,(R u18 Z1306 18)⟩⟩,⟨⟨Z404,Z1617,(R (R Z2615 u59 59) u179 179),Z4039⟩,⟨Z796,(R u34 Z1906 34),(R (R Z2881 u64 64) u184 184),Z4121⟩,⟨(R u18 Z1081 18),(R u98 Z2148 98),(R u63 Z3239 63),(R u18 Z1081 18)⟩,⟨(R (R Z1367 u59 59) u155 155),Z2320,Z3918,(R (R Z1367 u59 59) u155 155)⟩⟩,⟨⟨(R u67 Z558 67),(R u98 Z1736 98),Z2665,Z4057⟩,⟨(R u82 Z906 82),(R Z1979 u167 167),Z2965,(R Z4137 u120 120)⟩,⟨(R Z1154 u151 151),Z2198,Z3498,(R Z1154 u151 151)⟩,⟨Z1411,Z2364,Z3937,Z1411⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
