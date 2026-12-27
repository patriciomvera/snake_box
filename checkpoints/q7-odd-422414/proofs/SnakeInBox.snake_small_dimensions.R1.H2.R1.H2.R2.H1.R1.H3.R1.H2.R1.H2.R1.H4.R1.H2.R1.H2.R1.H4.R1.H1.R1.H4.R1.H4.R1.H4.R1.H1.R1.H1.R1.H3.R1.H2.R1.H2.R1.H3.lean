import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2568496 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1548469) (lf 12986944727638820388896) (lf 128655746220096)) (node (lf 12013707411) (lf 175926223011888) (lf 1135037413930401964) (lf 12013707411)) (node (lf 8117414155484147122316) (lf 62128917192721) (lf 3260675) (lf 8117414155484147122316)) (node (lf 1053937981860438154) (lf 123709622509721) (lf 3506545) (lf 1053937981860438154))) (node (node (lf 84122371432583) (lf 1581237) (lf 15638225095) (lf 84122371432583)) (node (lf 1237015) (lf 13490512007) (lf 1085498367919390896) (lf 1237015)) (node (lf 123705863938193) (lf 133605092925651) (lf 3522863) (lf 123705863938193)) (node (lf 26941189349391) (lf 122610379350227) (lf 1179664) (lf 26941189349391))) (node (node (lf 13624369291) (lf 102816283967642) (lf 1908937) (lf 13624369291)) (node (lf 84122774184073) (lf 8560262142083443769480) (lf 16980549875) (lf 84122774184073)) (node (lf 11342766215) (lf 14295916693) (lf 3359055) (lf 11342766215)) (node (lf 62126769446953) (lf 68725987057693) (lf 102265050841116) (lf 62126769446953))) (node (node (lf 95667176464522) (lf 103916399599773) (lf 1941613) (lf 95667176464522)) (node (lf 120409073868939) (lf 15906513101) (lf 16376463576) (lf 120409073868939)) (node (lf 1908905) (lf 122609976533143) (lf 3514795) (lf 1908905)) (node (lf 1466419) (lf 139103053717661) (lf 1982578) (lf 1466419)))) (node (node (node (lf 9799024774) (lf 3691405351) (lf 123710025113761) (lf 128657222615126)) (node (lf 14161207443) (lf 12953559201) (lf 16175194287) (lf 14161207443)) (node (lf 35736342732825) (lf 132506252353737) (lf 3514795) (lf 35736342732825)) (node (lf 11879686315) (lf 15101272277) (lf 3252619) (lf 11879686315))) (node (node (lf 110511187435657) (lf 1384601) (lf 16040878247) (lf 110511187435657)) (node (lf 100615582834823) (lf 5973352521) (lf 7852679219) (lf 100615582834823)) (node (lf 1008894837687255184) (lf 133605361377491) (lf 3522875) (lf 1008894837687255184)) (node (lf 97318524510375) (lf 122610245066907) (lf 128652524994576) (lf 97318524510375))) (node (node (lf 95117487743115) (lf 68723570860085) (lf 1630362445917470794) (lf 95117487743115)) (node (lf 1269787) (lf 120410282221707) (lf 139104664576181) (lf 1269787)) (node (lf 12282290311) (lf 14832803989) (lf 3162451) (lf 12282290311)) (node (lf 132503030849709) (lf 139103322218715) (lf 128653330300956) (lf 132503030849709))) (node (node (lf 88520417992845) (lf 106115557073053) (lf 139104396091627) (lf 88520417992845)) (node (lf 981886983751221386) (lf 15906480269) (lf 1711436585662906428) (lf 981886983751221386)) (node (lf 10994520702001000833034) (lf 972895731106496662) (lf 3211625) (lf 10994520702001000833034)) (node (lf 133603213615283) (lf 9298167940976811344028) (lf 102266795671606) (lf 133603213615283)))) (node (node (node (lf 13355786375) (lf 12282290327) (lf 1013431976714698912) (lf 131956025983066)) (node (lf 7748434236364146507923) (lf 178126521466952) (lf 1657386792527921232) (lf 7748434236364146507923)) (node (lf 53330676293661) (lf 1080987069898653896) (lf 3522841) (lf 53330676293661)) (node (lf 12685025453) (lf 123709622395033) (lf 3375485) (lf 12685025453))) (node (node (lf 2885902347) (lf 1414163272303001642) (lf 127558517047462) (lf 2885902347)) (node (lf 118209782145159) (lf 14564270279) (lf 134706483585203) (lf 118209782145159)) (node (lf 160532187676712) (lf 981902380739747986) (lf 3440961) (lf 160532187676712)) (node (lf 1071953480082833550) (lf 999920078253801626) (lf 1245208) (lf 1071953480082833550))) (node (node (lf 1171471) (lf 68723839311917) (lf 131407546245291) (lf 1171471)) (node (lf 50031738707987) (lf 128656552321162) (lf 1135041812513849524) (lf 50031738707987)) (node (lf 7046766601) (lf 5839151175) (lf 3473755) (lf 7046766601)) (node (lf 132504104607917) (lf 139103053766861) (lf 1490998) (lf 132504104607917))) (node (node (lf 6493974569610265067656) (lf 139100905906333) (lf 139104127639725) (lf 6493974569610265067656)) (node (lf 121508719763613) (lf 183623811121166) (lf 139104127525053) (lf 121508719763613)) (node (lf 102815948431499) (lf 53332287348761) (lf 3457387) (lf 102815948431499)) (node (lf 133603213598867) (lf 15101321431) (lf 138550679928886) (lf 133603213598867)))) (node (node (node (lf 11208417415) (lf 1581239) (lf 23757471843) (lf 138553498501216)) (node (lf 99516339658901) (lf 14228750536) (lf 132507057856689) (lf 99516339658901)) (node (lf 53330676293649) (lf 1728595) (lf 3359023) (lf 53330676293649)) (node (lf 15906349229) (lf 1558296054712647754) (lf 3539325) (lf 15906349229))) (node (node (lf 10403045515) (lf 103916399648923) (lf 197919140020264) (lf 10403045515)) (node (lf 963870386017198214) (lf 15638077641) (lf 134156727763122) (lf 963870386017198214)) (node (lf 12081004712) (lf 7852433491) (lf 3547567) (lf 12081004712)) (node (lf 35737416622097) (lf 68725987057755) (lf 128653061865496) (lf 35737416622097))) (node (node (lf 3154239495) (lf 106115557187741) (lf 1071986469458690218) (lf 3154239495)) (node (lf 102814874558603) (lf 14832738507) (lf 16443580633) (lf 102814874558603)) (node (lf 1450153) (lf 122610110881991) (lf 3375457) (lf 1450153)) (node (lf 132503030800529) (lf 123709890928797) (lf 1785946) (lf 132503030800529))) (node (node (lf 7674638256168252833928) (lf 9298023808194401632412) (lf 132507057627309) (lf 7674638256168252833928)) (node (lf 6936696433977169445004) (lf 7583965261) (lf 139104060407996) (lf 6936696433977169445004)) (node (lf 129205167055019) (lf 14564384981) (lf 3375473) (lf 129205167055019)) (node (lf 1482931) (lf 1585320401323098192) (lf 131953878499386) (lf 1482931))))) (node (node (node (node (lf 1138823) (lf 1482901) (lf 123710025212121) (lf 131954281152576)) (node (lf 14161191059) (lf 175926223011872) (lf 1135039063399170220) (lf 14161191059)) (node (lf 8117414157133615890572) (lf 132506252353741) (lf 3326211) (lf 8117414157133615890572)) (node (lf 1053944578930204810) (lf 14564384969) (lf 3539313) (lf 1053944578930204810))) (node (node (lf 110510650499207) (lf 1482905) (lf 15638225063) (lf 110510650499207)) (node (lf 30238247673863) (lf 14430036103) (lf 1085498367650955440) (lf 30238247673863)) (node (lf 123705863905425) (lf 118211795902611) (lf 3522871) (lf 123705863905425)) (node (lf 1360113478899417126) (lf 121510733439179) (lf 95667175669776) (lf 1360113478899417126))) (node (node (lf 13624500363) (lf 1548349) (lf 1908905) (lf 13624500363)) (node (lf 10268893333) (lf 1663051) (lf 16443662549) (lf 10268893333)) (node (lf 100617059360903) (lf 14832836821) (lf 3408207) (lf 100617059360903)) (node (lf 62126769446929) (lf 68725718556701) (lf 105563585773596) (lf 62126769446929))) (node (node (lf 95667176464518) (lf 139100906021037) (lf 68727060930667) (lf 95667176464518)) (node (lf 981870491076804746) (lf 14027432077) (lf 2072701) (lf 981870491076804746)) (node (lf 15637749897) (lf 999917878962176198) (lf 3539297) (lf 15637749897)) (node (lf 102816619602099) (lf 139103053652125) (lf 2064508) (lf 102816619602099)))) (node (node (node (lf 9597689991) (lf 1396146124410372118) (lf 123709890961569) (lf 138552827412566)) (node (lf 12013756563) (lf 12953460897) (lf 1958123) (lf 12013756563)) (node (lf 53328528777241) (lf 123709085524113) (lf 3547567) (lf 53328528777241)) (node (lf 12684992683) (lf 123709622493337) (lf 3449251) (lf 12684992683))) (node (node (lf 900812294115631238) (lf 864791196094234776) (lf 15235342503) (lf 900812294115631238)) (node (lf 118207768879239) (lf 7047094345) (lf 7718199347) (lf 118207768879239)) (node (lf 1008911880453062808) (lf 120410953375891) (lf 3350935) (lf 1008911880453062808)) (node (lf 96218744414351) (lf 999920078253867210) (lf 131951059927056) (lf 96218744414351))) (node (node (lf 95118293082253) (lf 68723570860077) (lf 1630362445917274154) (lf 95118293082253)) (node (lf 50029725442067) (lf 129207314768011) (lf 134706483601589) (lf 50029725442067)) (node (lf 819750800968704134) (lf 16443416725) (lf 3277139) (lf 819750800968704134)) (node (lf 106114751783057) (lf 123709890977949) (lf 131951865233436) (lf 106114751783057))) (node (node (lf 114908697059469) (lf 139101174472877) (lf 132507057873101) (lf 114908697059469)) (node (lf 1286173) (lf 8707854109071898132620) (lf 1711436585126035516) (lf 1286173)) (node (lf 102816082665643) (lf 999917878962077846) (lf 3342697) (lf 102816082665643)) (node (lf 102816619585683) (lf 9298167940976811278492) (lf 119858981978166) (lf 102816619585683)))) (node (node (node (lf 10134610055) (lf 100617260679318) (lf 1013431976446263456) (lf 138553095848026)) (node (lf 29139004497941) (lf 1679561) (lf 1657386792527921200) (lf 29139004497941)) (node (lf 35736342700049) (lf 1080978823225868432) (lf 3244315) (lf 35736342700049)) (node (lf 11879686285) (lf 14564270233) (lf 3391869) (lf 11879686285))) (node (node (lf 10403029131) (lf 1414163272303001626) (lf 130857454583974) (lf 10403029131)) (node (lf 819738705199775878) (lf 15638012103) (lf 133605898215603) (lf 819738705199775878)) (node (lf 1417385) (lf 1089988771796639890) (lf 3473729) (lf 1417385)) (node (lf 1071952929991475342) (lf 999919527894007962) (lf 100065759117336) (lf 1071952929991475342))) (node (node (lf 1140973575) (lf 68723839311901) (lf 130307900137643) (lf 1140973575)) (node (lf 10404224881745549475850) (lf 128657491845258) (lf 942167) (lf 10404224881745549475850)) (node (lf 11879653543) (lf 122610110882003) (lf 3490139) (lf 11879653543)) (node (lf 132503030833297) (lf 121510733389981) (lf 1523770) (lf 132503030833297))) (node (node (lf 7674566190327676371080) (lf 7084401006900703232156) (lf 130307900154029) (lf 7674566190327676371080)) (node (lf 121506572181645) (lf 183623408467982) (lf 139104597410012) (lf 121506572181645)) (node (lf 129205167038635) (lf 53332287332377) (lf 3506539) (lf 129205167038635)) (node (lf 837769598330101906) (lf 14967070935) (lf 105565599039546) (lf 837769598330101906)))) (node (node (node (lf 13355901063) (lf 12282306713) (lf 16309379299) (lf 131957099724906)) (node (lf 117108525703317) (lf 1630279) (lf 132506789224625) (lf 117108525703317)) (node (lf 88521223381137) (lf 50033618231379) (lf 3408175) (lf 88521223381137)) (node (lf 15906218125) (lf 1558296054712647706) (lf 3383707) (lf 15906218125))) (node (node (lf 11476787339) (lf 103366643826858) (lf 1974505) (lf 11476787339)) (node (lf 1253401) (lf 14027399305) (lf 133605831098546) (lf 1253401)) (node (lf 1368103) (lf 14564368595) (lf 3178821) (lf 1368103)) (node (lf 62126769446959) (lf 53332555816989) (lf 131951596797976) (lf 62126769446959))) (node (node (lf 96216999387275) (lf 139101174472891) (lf 1071986469458493610) (lf 96216999387275)) (node (lf 120407060603019) (lf 15906480331) (lf 2007273) (lf 120407060603019)) (node (lf 11879653513) (lf 122609976631495) (lf 3408225) (lf 11879653513)) (node (lf 8855301943827497320616) (lf 139103322218701) (lf 1835104) (lf 8855301943827497320616))) (node (node (lf 3422773267) (lf 9298023808193998979228) (lf 139104127393965) (lf 3422773267)) (node (lf 8117288054694580748428) (lf 7584096337) (lf 1958111) (lf 8117288054694580748428)) (node (lf 129204361715851) (lf 119311441764505) (lf 3408241) (lf 129204361715851)) (node (lf 12685058227) (lf 1585320401323098144) (lf 138550948364346) (lf 12685058227))))) (node (node (node (node (lf 1204359) (lf 2007221) (lf 123710025212113) (lf 138551351017536)) (node (lf 10403111059) (lf 1441187618913386528) (lf 16175194347) (lf 10403111059)) (node (lf 1318945) (lf 123709085556881) (lf 3350935) (lf 1318945)) (node (lf 1417261) (lf 119311441666201) (lf 3309941) (lf 1417261))) (node (node (lf 110511187370119) (lf 1581225) (lf 15637995687) (lf 110511187370119)) (node (lf 47832447000599) (lf 117661167575174) (lf 1990771) (lf 47832447000599)) (node (lf 123708011454617) (lf 133605361361107) (lf 3359035) (lf 123708011454617)) (node (lf 1360113478899417102) (lf 121510733439131) (lf 105562780467216) (lf 1360113478899417102))) (node (node (lf 7453250302387237781643) (lf 35738222026781) (lf 16175145161) (lf 7453250302387237781643)) (node (lf 10805780631) (lf 7181393995) (lf 16443662517) (lf 10805780631)) (node (lf 12282355879) (lf 16443449557) (lf 3457359) (lf 12282355879)) (node (lf 106114751783085) (lf 123709890978005) (lf 119857237147676) (lf 106114751783085))) (node (node (lf 95667109314694) (lf 139100906021021) (lf 62129722712141) (lf 95667109314694)) (node (lf 981886983818403986) (lf 15906611405) (lf 1711436585663037532) (lf 981886983818403986)) (node (lf 1400875) (lf 8191327264458147414166) (lf 3309923) (lf 1400875)) (node (lf 133602945179827) (lf 9298167940976811344076) (lf 105564793733166) (lf 133602945179827)))) (node (node (node (lf 10134560903) (lf 12282388647) (lf 1013431976714764496) (lf 123159932829786)) (node (lf 14161240211) (lf 106115489988768) (lf 16040943791) (lf 14161240211)) (node (lf 35736342732817) (lf 132505178546321) (lf 3383707) (lf 35736342732817)) (node (lf 11611234445) (lf 14564368537) (lf 3187075) (lf 11611234445))) (node (node (lf 900812294652502150) (lf 1531963) (lf 130857454813382) (lf 900812294652502150)) (node (lf 118209782161559) (lf 7047159881) (lf 134706483716307) (lf 118209782161559)) (node (lf 1008911880453062800) (lf 133605092909203) (lf 3375425) (lf 1008911880453062800)) (node (lf 1071953480082866342) (lf 8191345281055680184474) (lf 138548129792016) (lf 1071953480082866342))) (node (node (lf 112710479126669) (lf 68723570860061) (lf 1630361895557480490) (lf 112710479126669)) (node (lf 50029725442059) (lf 128657491853515) (lf 16980549845) (lf 50029725442059)) (node (lf 7046766631) (lf 1761367) (lf 3359067) (lf 7046766631)) (node (lf 132503030849681) (lf 139103053766869) (lf 138548935098396) (lf 132503030849681))) (node (node (lf 114909770817679) (lf 139101174472861) (lf 132507057873069) (lf 114909770817679)) (node (lf 121506840682651) (lf 183623811153990) (lf 139104664527069) (lf 121506840682651)) (node (lf 96218878664843) (lf 999917328870719638) (lf 3359083) (lf 96218878664843)) (node (lf 133603213631667) (lf 9298154428528259072156) (lf 123157516910646) (lf 133603213631667)))) (node (node (node (lf 11208351879) (lf 12282405017) (lf 1013430876934635680) (lf 128657893703776)) (node (lf 86321931657363) (lf 1745097) (lf 1657386792527724592) (lf 86321931657363)) (node (lf 53328528744465) (lf 1080987069898653840) (lf 3326245) (lf 53328528744465)) (node (lf 15906250925) (lf 1794139) (lf 3416479) (lf 15906250925))) (node (node (lf 11476770955) (lf 1414163272302936090) (lf 130857051930790) (lf 11476770955)) (node (lf 963853893275631750) (lf 13490512009) (lf 134156727894226) (lf 963853893275631750)) (node (lf 1482921) (lf 1089990970819895442) (lf 3506497) (lf 1482921)) (node (lf 1450033) (lf 1810525) (lf 102264782405656) (lf 1450033))) (node (node (lf 3154255887) (lf 68723570810909) (lf 131407411962027) (lf 3154255887)) (node (lf 102814874558611) (lf 1679437) (lf 942135) (lf 102814874558611)) (node (lf 1384615) (lf 119311441748167) (lf 3539291) (lf 1384615)) (node (lf 106114751733905) (lf 139103053766813) (lf 1572928) (lf 106114751733905))) (node (node (lf 7674638247921714299016) (lf 9298023808194401697964) (lf 139104396091597) (lf 7674638247921714299016)) (node (lf 121508719730837) (lf 1712209) (lf 139104597409980) (lf 121508719730837)) (node (lf 129204227498123) (lf 53332287234073) (lf 3539307) (lf 129204227498123)) (node (lf 1089971177462849682) (lf 123160269373654) (lf 123157785346106) (lf 1089971177462849682)))) (node (node (node (lf 13356032135) (lf 1499305) (lf 16242262243) (lf 138554169589866)) (node (lf 954862087250813074) (lf 14430052551) (lf 1085498367919587536) (lf 954862087250813074)) (node (lf 123705863938201) (lf 12470512451469814947858) (lf 3457327) (lf 123705863938201)) (node (lf 8707709976289488486540) (lf 1558296054712582170) (lf 83572547584016) (lf 8707709976289488486540))) (node (node (lf 13624270987) (lf 103366643826842) (lf 16175145161) (lf 13624270987)) (node (lf 10330573015638421454868) (lf 15638143177) (lf 2007157) (lf 10330573015638421454868)) (node (lf 11745435815) (lf 14832804051) (lf 3195205) (lf 11745435815)) (node (lf 62125695688721) (lf 68725718605853) (lf 1277980) (lf 62125695688721))) (node (node (lf 96216999387271) (lf 103916399665309) (lf 1062978719843958954) (lf 96216999387271)) (node (lf 120409073885339) (lf 13758980237) (lf 2007257) (lf 120409073885339)) (node (lf 15637815465) (lf 122609976631447) (lf 3473761) (lf 15637815465)) (node (lf 8855301943827497320592) (lf 123709890863261) (lf 1917034) (lf 8855301943827497320592))) (node (node (lf 5570256915) (lf 1581121) (lf 1135039063399415980) (lf 5570256915)) (node (lf 8117414157133615939732) (lf 6510223377) (lf 1949918) (lf 8117414157133615939732)) (node (lf 129205167022219) (lf 123709622509769) (lf 3457393) (lf 129205167022219)) (node (lf 12148170901) (lf 1585320401323032608) (lf 119859653066816) (lf 12148170901))))) (node (node (node (node (lf 1204363) (lf 1499191) (lf 123710025179345) (lf 119861129461846)) (node (lf 12013723795) (lf 175926222913568) (lf 1974511) (lf 12013723795)) (node (lf 18143888220177) (lf 132505178579089) (lf 3482023) (lf 18143888220177)) (node (lf 4094042157) (lf 14564384921) (lf 3342709) (lf 4094042157))) (node (node (lf 92919001391241) (lf 1581209) (lf 16040878279) (lf 92919001391241)) (node (lf 118207768879251) (lf 1646665) (lf 7852679251) (lf 118207768879251)) (node (lf 123708011454609) (lf 133604958691475) (lf 3506491) (lf 123708011454609)) (node (lf 1360113478899384334) (lf 122610245066955) (lf 123154966773776) (lf 1360113478899384334))) (node (node (lf 86321394720907) (lf 68723839311931) (lf 16175145129) (lf 86321394720907)) (node (lf 7969714099905612644488) (lf 129207314784459) (lf 139104664576213) (lf 7969714099905612644488)) (node (lf 11745419399) (lf 16443482325) (lf 3490127) (lf 11745419399)) (node (lf 97318524526737) (lf 123709890977997) (lf 123155772080156) (lf 97318524526737))) (node (node (lf 1187857) (lf 139101174472885) (lf 68726792478797) (lf 1187857)) (node (lf 981886983818403978) (lf 14832738445) (lf 1711436585663037500) (lf 981886983818403978)) (node (lf 58827831894059) (lf 999917878962176150) (lf 3342691) (lf 58827831894059)) (node (lf 102816485367955) (lf 8265136760400524181660) (lf 131953073193006) (lf 102816485367955)))) (node (node (node (lf 11208302727) (lf 12282388631) (lf 1013431976714764448) (lf 128657491050586)) (node (lf 14161436819) (lf 696393) (lf 1958063) (lf 14161436819)) (node (lf 53328528777233) (lf 132506252353681) (lf 3424537) (lf 53328528777233)) (node (lf 15906218155) (lf 15101272265) (lf 3219847) (lf 15906218155))) (node (node (lf 1812062219) (lf 33539064422427) (lf 130857454813350) (lf 1812062219)) (node (lf 118209782145171) (lf 14027399367) (lf 134706483716275) (lf 118209782145171)) (node (lf 1008911880453030032) (lf 133605361344659) (lf 3408193) (lf 1008911880453030032)) (node (lf 1071953480082866318) (lf 999920078253867162) (lf 85772107743256) (lf 1071953480082866318))) (node (node (lf 112711552966797) (lf 68723839311925) (lf 131407546245323) (lf 112711552966797)) (node (lf 50031738724379) (lf 119860459298954) (lf 16980549813) (lf 50031738724379)) (node (lf 7046832169) (lf 5973401683) (lf 3391835) (lf 7046832169)) (node (lf 106114751766673) (lf 121510733455517) (lf 1425454) (lf 106114751766673))) (node (node (lf 114908697043081) (lf 139100905971869) (lf 139104127639757) (lf 114908697043081)) (node (lf 121508719730843) (lf 183623811153934) (lf 139104664395965) (lf 121508719730843)) (node (lf 129204361732267) (lf 1777753) (lf 3391851) (lf 129204361732267)) (node (lf 133602945163411) (lf 15101321435) (lf 128655075131446) (lf 133602945163411)))) (node (node (node (lf 13355835527) (lf 1499317) (lf 1859683) (lf 131956428636256)) (node (lf 117108257235091) (lf 1745101) (lf 1657386792259289136) (lf 117108257235091)) (node (lf 53330676293657) (lf 1080987069898621072) (lf 3326251) (lf 53330676293657)) (node (lf 12684992653) (lf 51133398278171) (lf 3473789) (lf 12684992653))) (node (node (lf 13624254603) (lf 103916399648939) (lf 1908841) (lf 13624254603)) (node (lf 963870386017198226) (lf 14564335817) (lf 134156727894194) (lf 963870386017198226)) (node (lf 1482925) (lf 5973385299) (lf 3522881) (lf 1482925)) (node (lf 62125695688745) (lf 53332555817037) (lf 119856968712216) (lf 62125695688745))) (node (node (lf 3154239499) (lf 106115557187757) (lf 1071986469458690250) (lf 3154239499)) (node (lf 120407060603027) (lf 14027432139) (lf 712759) (lf 120407060603027)) (node (lf 15637749927) (lf 119311441748119) (lf 3318163) (lf 15637749927)) (node (lf 132504104607913) (lf 139103322218709) (lf 1753174) (lf 132504104607913))) (node (node (lf 7674638256168252850316) (lf 9298023808194401697948) (lf 139104396091565) (lf 7674638256168252850316)) (node (lf 121508719730829) (lf 6510223437) (lf 139104597278908) (lf 121508719730829)) (node (lf 102816082649227) (lf 123709622509781) (lf 3285391) (lf 102816082649227)) (node (lf 1089973376486105234) (lf 1843297) (lf 128655343566906) (lf 1089973376486105234)))) (node (node (node (lf 7305658333200028598407) (lf 1499289) (lf 16040927459) (lf 138554572243056)) (node (lf 954862087519248530) (lf 118210990497927) (lf 1085498367919587504) (lf 954862087519248530)) (node (lf 106113677893777) (lf 120410953392339) (lf 3506479) (lf 106113677893777)) (node (lf 1433647) (lf 1558295504352788506) (lf 85771570872336) (lf 1433647))) (node (node (lf 11476885643) (lf 103366643761306) (lf 16175145129) (lf 11476885643)) (node (lf 10330573015638421454856) (lf 15638012041) (lf 1675403390463148084) (lf 10330573015638421454856)) (node (lf 12282306727) (lf 16443416787) (lf 3293509) (lf 12282306727)) (node (lf 62126769446957) (lf 68725987057741) (lf 100066027552796) (lf 62126769446957))) (node (node (lf 79174434898054) (lf 139100906021045) (lf 1071985919098699946) (lf 79174434898054)) (node (lf 120409073868947) (lf 14832771277) (lf 1908953) (lf 120409073868947)) (node (lf 1384585) (lf 118211661586583) (lf 3490145) (lf 1384585)) (node (lf 8855301943827497287824) (lf 139103322218653) (lf 1966192) (lf 8855301943827497287824))) (node (node (lf 10403094675) (lf 35738221944865) (lf 1080994218401956012) (lf 10403094675)) (node (lf 8117414157133615939724) (lf 7583965201) (lf 3227907) (lf 8117414157133615939724)) (node (lf 837765199746654346) (lf 15101272279) (lf 3482023) (lf 837765199746654346)) (node (lf 16443154611) (lf 1585320401054597152) (lf 123158187999296) (lf 16443154611))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1792310c32906c5 0x16922f2c1bd0386 0x168e2f285a30376 0xa622f2c2fb05d9) (w 0x166c2964623856e 0x14de28585368c4b 0x106c2164627850e 0x18ae1c282988c53)) (q (w 0x1492316c59b0a31 0x189428c45258b36 0x18be19483aa8a33 0x15e2318c2d70c45) (w 0xbac14c46338b36 0x18de0bc81b28c6b 0x15e231cc165047d 0x6ec143463b8c5a))) (q (q (w 0x18fe055836a8c7b 0x174c320c1670349 0x7c400446438b9e 0x191e12382808c8b) (w 0x7ca324c1c9093d 0x63c27a464b83f2 0x1494296464d8316 0x104419d86308c9f)) (q (w 0xfbc1d883af081e 0x10ec0a2842e8c63 0x130425c4651890e 0x181412c85fa8ca7) (w 0x9b413285f28cab 0x16542ad426d8caa 0x195e1fe86558b26 0x14d432cc5610abd)))) (q (q (q (w 0x151232ec3fd0cb7 0x15842a345458afe 0x14ba28fc51f0a8f 0x153232fc5930b2a) (w 0x198e2ac86618b36 0x14262a985090a4d 0xa62293c6610b21 0xa321ebc3db07ae)) (q (w 0xdec3154665832a 0x199e0a281ac8c57 0x1472334c65b0509 0x69e29981a70a0e) (w 0x396073800701c9 0x1744073c4d70bad 0x148628585208a3b 0x17c2335c1c50519))) (q (q (w 0x51410945f189ae 0x19be1e882988cdb 0x14522c9c5950b25 0x8ea098c1310a0a) (w 0x17b2282c23d007e 0x130425b451589ae 0x19c620d84588bdb 0x1564339c59b0a81)) (q (w 0x153e2ca854e8ceb 0x173233bc4c109c1 0x27a33cc247048a 0xc8c1b3467b83fa) (w 0x128a1bdc37b0cfb 0x15f233fc2b7057a 0xef430646818a0e 0x116a341c5c70c32))))) (q (q (q (q (w 0x120a342c18b0332 0x166c2b6468785c2 0x69e0d382868b37 0x1a2601a803b00e1) (w 0x1202345c6330ad9 0x1a36251849f05c2 0x18942b6468f82c2 0x189632f82828adb)) (q (w 0xb02348c59b0b21 0x1a2c225469382c2 0x7e4100823c8d2b 0x1a6629682828d2f) (w 0x14660d285190509 0x60a2bdc5930af5 0x165428d469b8312 0x165632782348a37))) (q (q (w 0x1642285c50b0a51 0x10422f45298a4a 0xf422f464f807e 0x18cc2a0469d8076) (w 0x15f428385328a83 0x15f623484f28a0f 0x8fa319c3cd0cdd 0x15fc2b8466f874a)) (q (w 0x62c0c881ae8d3f 0x1a8e0b3844a8d43 0x692352c43d0939 0x146c2b7463b8c76) (w 0x14ec2c685488a37 0x152612d84f68a77 0x15be2f381b90b55 0x15ba2c6c19f0376)))) (q (q (q (w 0x118c275456f8b46 0x1a9e19483b28bcf 0xa62354c4630929 0x9342e146ab878e) (w 0x1abe1a182988d5b 0x1ac61bb837d0531 0x1342359c38f0531 0x1aaa35ac4e1040a)) (q (w 0x4cc0ee46b7878a 0x7e411541dd83be 0x1a1c0cc866483bf 0x1a1e100828c8ccb) (w 0x1436286859109d5 0x1ae61b3833d081d 0x84a184c3090531 0xb7c20746bb83da))) (q (q (w 0x7b412046bd8826 0x1b0612b823e8d7f 0xfaa361c66907f5 0x16021f4c3e9052e) (w 0xca41b343eb8ac2 0x18fe315863e8b03 0x1382362c3470969 0x122c338416182c2)) (q (w 0xecc16c83ae8ce3 0x1b260f684ba8d8f 0x1b2e09383050821 0x13ca366c37f06cd) (w 0x10416846cf8332 0xa0a368c3af0756 0x48418946d384a6 0xa5c14a840d081e)))))) (q (q (q (q (q (w 0x1b5e17284808dab 0x14361cc850d0a99 0x128a2a6c4630891 0x1b6e27d86d98876) (w 0xc22359c3890d65 0x65436b43038606 0x1542184c4a3093a 0x11341cc85710afe)) (q (w 0x11e414c4571858a 0xb22bfc67f093e 0x2e03c80770016 0x157a36bc3b90739) (w 0x7b425b43eb87d6 0x1b7617d84948abf 0x124236fc2fb07f9 0x11c02246e185f6))) (q (q (w 0x1b9626184b48dc7 0xa0c373c65f09d5 0x1912374c247022e 0x1c0bf46eb82fa) (w 0x158c29b86d28ddb 0x148e29c85228ddf 0x6e1b1801b06cd 0x8ca378c6ef07f5)) (q (w 0xfac1fc46f3849a 0xdfc20646f58922 0x1be624584fc8def 0x1bee2218155085d) (w 0x4fe221813f085d 0x1bf626281e5096d 0x7415246ff8272 0x1c0e2168701885e)))) (q (q (q (w 0x13ca382c43b09c1 0x8403947078982 0x14fe29f82908e13 0x19d6177867507f9) (w 0x154a29dc53b0521 0x10c16745538ac2 0x13a22b0c45908ae 0x10ec24e45298a52)) (q (w 0x19ee040867a8e17 0x15ba353c3f30d4d 0xfc437b427d84fa 0xdee053837a8adf) (w 0x236ac3d90da9 0x13fc00045038a06 0x6280800089ff 0x143a148c53d0521))) (q (q (w 0x14e428845018b16 0xa462c782908a1f 0x227fc58909fd 0x155c29f40018aee) (w 0x145e29585168a23 0x7ca281c52b0a05 0x153c2a1452b8292 0x14f606786f28a73)) (q (w 0x60229fc20f0c95 0x62c0c04557807e 0x2342bbc241047a 0x8bc2254589800e) (w 0xa142838494845f 0x163e19e86c48b17 0x1b1625b833f0975 0x13f2379c48709f9))))) (q (q (q (q (w 0x1202213c363084e 0x120624e84a3032a 0x1bde27b819908fd 0x33c27585270739) (w 0x1c12386c24d077a 0x9a4146470f8986 0x1c4e10684348e23 0xcc2373c6e70509)) (q (w 0x10ec18447158112 0x1c5e04783308613 0x159a38cc4170975 0x1042281c4190a06) (w 0x1c6e1ee83050242 0x1c760f083190971 0x1c6238fc2ff0929 0x1c3238cc1e10632))) (q (q (w 0x1b9a390c463058a 0x12742518461036a 0xb5c1d546e78876 0xf1c1f7856f0652) (w 0x1c961c4870e8e47 0xe6a393c5370505 0xb1428647298a4e 0x1ca4274450d88c6)) (q (w 0x120a394c24d019e 0x22395c45f031e 0xef4394472d802a 0x1cbe2c984e68e53) (w 0x1cc60e882570519 0x14f2399c4630921 0xef425584a70a52 0x133437b84f2894f)))) (q (q (q (w 0xb0c06483b08a53 0xa1c28384968def 0x3fc03f809c8e6b 0x5c1b647378206) (w 0x14ee29d831c8e73 0xf861f083e30531 0x139239dc1170505 0x118c272473d8b26)) (q (w 0xa6c18c83628e7f 0xcd22f2c5e50732 0x1d061b583630112 0xa74243843d0859) (w 0x1d1614e842c8e87 0x1d1e25082b9093d 0x115a314c48b0c51 0x1d2e24587498836))) (q (q (w 0x1d3626383210969 0x4e23a7c0ad06d5 0x4c42b5475184de 0x1d4e14e83628ad7) (w 0x1d56274865507f5 0x1d5e21a82b3085d 0x8f23acc25b047d 0x1582277c4b909de)) (q (w 0x1d6e20d874905b2 0x8fa3aec2a306d5 0x1c198475f81b2 0x23c2c44761859e) (w 0xa5415787408b13 0xa5414e87408ec7 0x23416883b08ecb 0xcce3688333000e))))))) (q (q (q (q (q (q (w 0x1d9e1e983cf0531 0xbd41fe87270ac5 0xa7c1b546e78dce 0xff432a84ea8e4f) (w 0x52a32ac3c1049a 0x11d42794769803a 0x10bc3b4842c8ed7 0x84c0fc81f68ed3)) (q (w 0xc26243830883ef 0x1db614e838306d5 0xa62222c4450531 0x1d123b7c38306f2) (w 0xac438147458882 0xe3414c4771885a 0xd1c35a43938726 0x1dce21d87050d6b))) (q (q (w 0x188e1a182df0c45 0x13e23bac1590271 0xa0a3bbc4710d0a 0x91c1424779848e) (w 0x554108814a8ef7 0x8461b584310032 0x98c27c477d853a 0x22c0fa477f88e2)) (q (w 0x1e0611d81f5847e 0x10b23c1c3ef0df1 0x87409c4785886e 0x127a3c4c2170f0f) (w 0x11a4242844702b2 0xb5c16c856e88d3 0x1e36284839a8f17 0x4e23c7c3f10df1)))) (q (q (q (w 0x13e23c8c26f04e2 0x85c09c479388f6 0x1e5e331839c8f2b 0x13a23ccc6610731) (w 0x5cc11d46258c4a 0x1bec3b4479b83da 0x1e7e19784ba8f3b 0x1e8615882bd0c51)) (q (w 0x1b9a3d1c44109c1 0x19842f247a5848e 0xb6c1d545e58ce6 0xf4438343ab85ca) (w 0x1e9e32c857287a3 0xca41f983ab0edd 0x1ea60f6823c8757 0x12e2399c2fb0e65))) (q (q (w 0xf423d5c4c503d2 0x13d21d5c76f0756 0x1c5c25b43d188ee 0x122c3a24717896a) (w 0xc05947ad8836 0x1ec626087a28f5f 0x1e723d9c18f02fd 0x14a414c47b5843e)) (q (w 0x25e04b80908a53 0x4c23dbc29507cd 0x12fa0dfc1bf0382 0x1b920e0c5110b0a) (w 0x7c412045858642 0x1eee1f584968f73 0x8d23dec6450479 0x133c27b45098a12))))) (q (q (q (q (w 0x10441c783d68f7f 0x151c2b947c18826 0xa64172849c8a8f 0x1f1600c80b28f87) (w 0xffa3e3c19509e9 0x33c1cd47bb8f76 0x6404480088f93 0x1f361c0836a8f97)) (q (w 0x1b0a378c3c10de1 0xbc23e7c2530782 0x1dea3e8c52d0ce6 0x117a32ec3b90cba) (w 0xb141ce47d38836 0x1f5e28386a88fab 0x1f661ee83d90531 0x12d23c2c4170f09))) (q (q (w 0x6c21a2c3450676 0x106c1a247db80ba 0x108c24d81b08fbb 0x1f860e481ae8fbf) (w 0x1aaa3f1c33b0661 0x1a6c0d946ab8686 0xcec38a469b8362 0x1c56162844c8677)) (q (w 0x1f961fd86630731 0x117c22c82db059d 0x1c460e787108fcf 0x40a3f4c1f10479) (w 0x2a03fc0ff00fe 0x58e03c8163057e 0xafe3a4841b0e55 0x1cae0f484c5096d)))) (q (q (q (w 0x8ea3a4c13d0359 0x13823f5c23f0116 0x1f2c1b546b58d6a 0x59c31d47cb86c6) (w 0xd0c1d7463b8d52 0x165414247ed8532 0x6440fd827a8b2b 0x12d40ff81f28fdf)) (q (w 0xca425d47f18976 0x12d40ff84ba8fe7 0x7cc25d47f58652 0x1fb23fac3290fea) (w 0x1f5c3bd47ed8d8e 0x63c24f477b8386 0x10d40ab814a8faf 0x1ecc22b47f7885a))) (q (q (w 0x146c22547b388be 0x1fe615e84328a37 0x10023fdc29d0531 0xf9a200c6a907d6) (w 0x1ff627b84f505ca 0x1ffe15e82b306d5 0x10d2400c1990905 0x1fb2401c015002e)) (q (w 0x1fb61b68367053a 0x7ca402c4c10abd 0xb640fd845d046e 0x11be23784f309ea) (w 0x13d41d1823708b9 0x13c4337445d89e6 0x117c27d83b08cdf 0x113c1d384fc900f)))))) (q (q (q (q (q (w 0x13dc11c8806889f 0xe8427b42398cde 0x8e4228823709fa 0x1c5c325845d089e) (w 0x12d4047846f0ede 0x8e61a284c1096e 0x4e4238826309e9 0x8e40b0864b03f2)) (q (w 0x130425b84b5011e 0x116416d845e8473 0x114602a85a085b7 0x1dc222ec2ff0b4d) (w 0x1be4245835309be 0x56433f446f896a 0x121423684588b4f 0x17ac26b860688db))) (q (q (w 0x8fc02082ce890b 0x11640cc845f0bd7 0x5cc16d8299064a 0x192c0b081f90272) (w 0x12d423784b7011e 0xc15287f68c0f 0x113c38b466f859e 0xca42f5444f896a)) (q (w 0x6643038295089e 0x5cc16d845f08b2 0x5840fc81390c96 0x12dc25a808f08de) (w 0x11be17d82ee889f 0x113a2f5c1110b79 0x200411f46078916 0xbba33fc2db08b2)))) (q (q (q (w 0x1cb229cc39d0a72 0x1cb60d781ad0072 0x5ac3b8c23f0fd6 0xbba403c1391003) (w 0x150616286a90a82 0x8f2404c4890359 0x19d2405c2410316 0xa9233ac2fd058a)) (q (w 0x106c21a480d8eae 0x204620d842e901f 0x1d22409c2010475 0xcf4198474982b2) (w 0xecc36382d0902b 0x9601280c685a3 0xece0d9816f0d35 0x1732409c1f91025))) (q (q (w 0xffa2e6c3b90776 0xc0c251481785f6 0x206e18b86349033 0xbb240ec67305dd) (w 0xb1417742ed858a 0x50e0a18212903f 0x884410c2250271 0x209624687e69047)) (q (w 0x17342e283c10c25 0x103c35e83ec8b9b 0x20a626084f4904f 0x11fa233c46709c9) (w 0x5e4412447f85ca 0x18de2468636904b 0x20ae149829507d9 0x12e22e6c5cd0d05))))) (q (q (q (q (w 0x1772341c7e9011a 0x11fc27b482d88c6 0xe9440a447f89ea 0xfbc1f88330874b) (w 0x20c61f885da905f 0x20ce1b3801b0165 0x20d6182830b0531 0x20de00980190361)) (q (w 0x63c09c483989f6 0xf5c31983e69077 0x20f61a383e105be 0x6640ca848d1001) (w 0xec606d83b0907f 0xc5618a8293062d 0x13ec0c781950359 0x135c10f85d0862f))) (q (q (w 0xec0c148418bae 0x55409987490362 0x76409c418382b2 0xa4063484383a6) (w 0x11dc0e88746908b 0x4642ea81550272 0x212626985e0908f 0x69a425c52d050d)) (q (w 0x1f320d3c13b08a2 0x121c35247cd87e2 0x69c2ea46a588ee 0x6d40e481d10b9e) (w 0x121c2198747108e 0xae4157830d0b42 0x69e23b81370d4a 0x1d1e27a883d09f1)))) (q (q (q (w 0x10ec41ec487093d 0x11dc3a38191108f 0x1e36067878c8e8f 0x11dc0c884870941) (w 0x114433a484d8e8e 0x175422d810d0bba 0x7440c485a10b9e 0xb6425088430392)) (q (w 0x176c2ec85bd090e 0xf5c31983e10532 0x13d427c83b5068e 0x11dc09b8747109a) (w 0x69c18185da8ceb 0x69e33a82950d4a 0x178433ac4d50ba1 0x584260821d0d4b))) (q (q (w 0x56424384a28e8f 0x210e3a38623088e 0x11d410e876f0a39 0x1d1c42184dd09e6) (w 0x133c382484d8272 0x39a3a3c7470272 0x174423a884f8ede 0x133c10084f5042e)) (q (w 0x2144421813890a3 0x135c2e847478e8e 0x133c10084f69087 0x17623a3c747109a) (w 0xc3414c484d858a 0x214e13784f690a3 0x17623f1c76f0fc5 0x110c21748558772)))))))) (q (q (q (q (q (q (q (w 0x66408085bc90af 0x1184241870d0336 0x1419848598bc6 0xcb4004485b854a) (w 0xb1c42d485d8546 0xb2c004485b8532 0x4e2197c761065e 0x117c0c787618df6)) (q (w 0xa4c150832f0e96 0x1314261841b0916 0x1d2c221883a90bf 0xa6442d870305b6) (w 0x106c245885d10be 0x5fa3a5c4c50986 0x10bc00e813d0dd6 0x106c24581390886))) (q (q (w 0x740f7800890bf 0x5bc26d842f0ed2 0xa6416d885f0266 0x12ec26284c30916) (w 0x7bc421485f8836 0xa7415085d70012 0x106c3a584bb10be 0x12dc0f288428e97)) (q (w 0xa5c167485f8836 0x1be43d9885b074e 0x106c25a848b0766 0xe9c0f68606874f) (w 0x1c0c221885f0272 0x241508803003a 0x12dc42e808f0bae 0x106c245874b096a)))) (q (q (q (w 0x11c432686708543 0x12dc0f2813f0272 0x106c24584c10472 0xd6c22082a4874f) (w 0x12d43f186f909c2 0xb2c16d80070006 0xa840ba848b08be 0x8343ab474b8836)) (q (w 0x1d2c26187e38532 0x4fc09c817505b6 0x106c24582a103ca 0x1e7441f8138827f) (w 0xb6c14c84410df6 0x13140f986eb08b2 0xc20d848b0986 0x113c09f82a1000e))) (q (q (w 0x4fe20d848b027e 0xb6c14c829d065d 0xa84001848b08be 0x106c09f86c50976) (w 0xcbc0ba8760865f 0xa8409f84b7098a 0x111209fc41b0916 0x1bfc3fb42a188d6)) (q (w 0x55c001817b02ea 0x18a420d848b086a 0x51c004417b827e 0x12d425b817f011e) (w 0x10d409b84c50e56 0x122c0bd813f0836 0x4fc26d8628865f 0x11ae2958008889f))))) (q (q (q (q (w 0x113c25b452b811e 0x4e40b9817b0a56 0x122c21a8157065e 0x113e09f86290836) (w 0x11ac00281ef0fed 0xed427c446b886a 0x11ac22784ba8a57 0xcbc09c816f02e6)) (q (w 0x122c21a815702f6 0x5ee09f86290836 0x4dc0a2883f03e5 0xa642c2851c865f) (w 0xb6c09f86290882 0x113e20d848b02f6 0x174c235804110b1 0xd042ec844f03da))) (q (q (w 0x1b1425a832f064a 0x110414c84c30b1e 0x10d43148483026e 0xb0c16d8459027e) (w 0x106c245817b08be 0x104080432f874e 0x19bc0a38009006e 0xc942ec870d0b7a)) (q (w 0x7f425a85d30642 0x132c0f281e903f6 0xa8409c858f0d8a 0x178c197843d08da) (w 0x18a421a8157074e 0x117c16182db027e 0x106c0bd845908c2 0x110414c41fd8916)))) (q (q (q (w 0x23c25a84c30543 0x5ec16d813f0c52 0x7f60fe841b0916 0xb6c0fe86c50541) (w 0x106c09f862902f6 0x104074413f8916 0x9dc09b827882f7 0xa5414b831283fb)) (q (w 0x6c401d81ac84ef 0xcbe0e8813884f3 0x88409c43a783ae 0x113e09f85e0887b) (w 0x13f2235c13d0271 0xa442b444cb891e 0xaa0a6c14d0872 0x4642ed4291856a))) (q (q (w 0x75409c41198b42 0xf2c31842b5839e 0x18c635884128ad3 0xcea337c37d0d55) (w 0xfcc310433b86ae 0x1aae243870a8c43 0x50a08cc1190ba9 0xadc3b141438162)) (q (w 0x1bfe24387de8dd7 0x1a3a385c1110f9d 0x121c373474b8266 0x18400180628dcf) (w 0x2dc00280b880c3 0x2de0f8868280c7 0x129a05cc48b057d 0x122c3ad42bf849a)))))) (q (q (q (q (q (w 0x1a0e0098738894f 0x1c06314841b0e01 0x179a39cc2d7059d 0x1cb23adc55b0b26) (w 0x49c2d04761807e 0xbec17f87638bb6 0x1f3e16285dc8f3b 0x116422b804302fd)) (q (w 0x10e62b5843882ff 0x120a2b5c34b0139 0x10d23efc45905b6 0x214071480d901a) (w 0x2166042823c907f 0x13f22abc5570479 0x78c09c485b87e6 0x134619f84d083c7))) (q (q (w 0x1fac11f804101c5 0x1d6e3ad86de90bb 0x15ee2f3857b0d51 0x90411f826103c5) (w 0x217e0f6823a83c7 0xd9c1b682b10d5d 0x218613181388d5f 0x218e24782a30865)) (q (w 0x1a82432c659102d 0x219e11d82410072 0x117a434c25f10c1 0x123434e486b891a) (w 0x65422c46378c6e 0x6f42d0469d8fbe 0x21be042800890db 0x1772438c4d30bad)))) (q (q (q (w 0x21d62f08873827e 0x13da43bc5890971 0x146c32046cf8d9e 0xb14306451b82ce) (w 0x88423b813890f3 0x96c27a487b844a 0x136c0e8883c90fb 0x21ec411826b09ea)) (q (w 0x43c085859c89eb 0x167606785bc821f 0xbba41ec81f0bdd 0x1fb228fc1a50a3e) (w 0x18823f6c3f30652 0x188215ec2b3057a 0xa1215bc2af056e 0xba4241487b8376))) (q (q (w 0x16342d186028907 0x168e0ac81da8b1b 0x1dc039815b03b5 0x72e0e5828c82b7) (w 0xd9a43fc1ed0971 0x11540c04881810e 0x73c1464455891e 0x1426284839c9107)) (q (w 0x3fa18bc145062d 0x14dc39d4885876a 0x222617d86a8910f 0x1c0e21682af0e05) (w 0x222629986811111 0xa12433c17710cd 0x1bdc22642859112 0x8d6292859b046a))))) (q (q (q (q (w 0x1a3237bc13d10ad 0x12fa42bc847031e 0x1b1419844bf8b0e 0x1c9418145878976) (w 0xe4c38782989113 0xc3636d8307061a 0x14aa1c9c08f0c95 0x196424a83fd08c2)) (q (w 0xa1c29985350d02 0x192e26084f68a57 0x20d236dc3ef075d 0xe2e20784110716) (w 0x99c410c26b1041 0x223613581389117 0x14940d182090461 0x14b432342098c5a))) (q (q (w 0x1aca104c2470412 0x1046208841307ba 0x8e223ac4750531 0x99c44642398836) (w 0x223e04781f2911b 0x1282448c2c50a11 0x65422d41cd839a 0x6ec14248938312)) (q (w 0x11e42224285848e 0x2142222c4a10946 0x11162228307860e 0x1b7a118c1670461) (w 0x51440444a38772 0x147a404c1c902de 0xed436f4851858a 0x225e3138582912b)))) (q (q (q (w 0x103a351c2c50d45 0xc2c1eb48998d66 0xe2e091838a9137 0x9ea3afc1770ebd) (w 0x9ee11e82410316 0x22760cc818f047d 0x181a239c47308b5 0x11ca44fc4b10966)) (q (w 0xbec2d5447382e6 0x110c21948a185fa 0x16ce26b85b29147 0x22960b581c7035d) (w 0x124a052c0a50b61 0x63c0fa48a78a0e 0x155c11d41f5826e 0x6e402a85188aaf))) (q (q (w 0x1b760dd86dc9153 0xfae36e83eb0dbd 0x19ea455c1bb0ba9 0x21542f148ad8696) (w 0x22be01c80e290ab 0x196e36f865b0c79 0x177417d81bb0af5 0x1784373813f0bbe)) (q (w 0x17442de825309aa 0x69c3a348b18bc6 0x22d60dd85df1167 0x3fa45bc171047d) (w 0x1407148b98096 0x98445b48bb8006 0x22fe0ff8138917b 0x2306001800501d1))))))) (q (q (q (q (q (q (w 0x22e2461c04d01f5 0x1fc0bd48b984e2 0x26c07d417b85d6 0x11c03948c5879e) (w 0x232622083e0918f 0x3fa465c4fb0df5 0x144c069417b82f6 0x182a069c07d09fe)) (q (w 0x13ec3f344ff8be2 0x10ec39985de8a27 0x12b43da45f1886e 0xa8c1b485f109c2) (w 0x16f406a80d90012 0x14dc34082870222 0x32436b85550aa2 0xfcc2ec82c509f6))) (q (q (w 0xe1c2e884d50bc2 0x118c34a86dc8c17 0x5940c488470bbe 0x10ca34ac23f113a) (w 0x15440a586810be2 0x182c36b80ab06c2 0x88c09c86950192 0x176416284fb0452)) (q (w 0x182e2e985e307e6 0x11041f583e10bd5 0x138423083b50bbe 0x192c111813907a2) (w 0xe1c11484c11052 0x177430584d50bc2 0x135422743d18ba2 0x87c2e883d10c17)))) (q (q (q (w 0x8ea1e8c5cf1082 0x127c346818f03ea 0x1c3c22241f589f6 0x10ec1c3868d03ea) (w 0x177c30581b509f6 0x17440dc85a10376 0x21042e9821f116a 0x4e20fac5cf07a2)) (q (w 0x22c21e8c26104ba 0x16f408883bb10d2 0x174c2ec822907a2 0x7d42e7851d07e6) (w 0x65c07d41f5843e 0x62c0bf468d84ea 0x12da0bfc4fb08b2 0x12da1c9c4b50726))) (q (q (w 0xfaa34ac4b5111e 0x125a3dac3b508c2 0x10dc17d844d0d16 0x1a5427085df082e) (w 0x130445a82230e0a 0x177c18685a08fcf 0x8240da81bb0372 0x59c16287e70bc6)) (q (w 0x13541c385dd0bc2 0x176411685d10c16 0x7d4420821f07e6 0x7d62ea85db0b9e) (w 0x4e2186c199093d 0x1f542ee47e78312 0x7d611381f4913b 0x99e09b826708fd))))) (q (q (q (q (w 0x12da436c86d0bbd 0x1aa2458c4c503f6 0x17c42f148b58b06 0x18ec2ef48cd8bba) (w 0x1742467c5d30bc6 0x95c441460b8c16 0x16ec08b86029107 0x234e08b85b091a3)) (q (w 0x23562d8810b0b79 0x167a46bc2190ba9 0x43e08785af022a 0x4562d081150b61) (w 0x167e2dd810b0b95 0x3e407f83490139 0x16be37c85dc8693 0x1c422ddc0130d75))) (q (q (w 0xbf440e45cb823e 0x1f1c23f47118ab2 0x4cc0eb868e8f8f 0x1a3e2ce823283af) (w 0x15ca40ec2fb0bbd 0xc0435448d990ca 0x22462ce88908603 0xa3232ac4630ca9)) (q (w 0xb2186c1d1061a 0x236e03880770576 0x1632241c19b0905 0x122c3e9458d833e) (w 0x22f606c88bc8fa7 0x2162380c48b0e01 0x7c443b4859810e 0x74e0e9844490ef)))) (q (q (q (w 0x1e92088c1110de1 0xbf41774445890e 0x1e960c481808de3 0x175a46ec4630c29) (w 0xbfc31d48df9092 0x1f7e0cc87de8c77 0x238627e848f0b9d 0x238e24681790ee1)) (q (w 0x19aa472c3b907f5 0x1c743e4466b84d2 0x1f2629286610466 0x233a0dec1bd0c75) (w 0x177443685a105fe 0x1ac435c463b88a2 0x177a35cc305106a 0x1d4c14c463b8c76))) (q (q (w 0x190e32185dc8ea7 0x16c42de81070b41 0x1b7c33187d4820f 0x1762467c0cf0776) (w 0xbfc42848e78b3a 0x177c2d0886d0bb2 0x5ac09c485188a2 0x6bc0c688da91d3)) (q (w 0x234e46985d491d7 0x16d20d1c8ab0345 0x14d22dac5f3022e 0xee42f3486590ca) (w 0x59412185189157 0x18f2476c241047a 0x1d4407e48ef8a0e 0x9c01483e11172)))))) (q (q (q (q (q (w 0xc8425c4751812a 0x17ae2f585d491e3 0x22479c3d5075d 0x7bc3cf48f581aa) (w 0x4b609680c68f3f 0x12ea47bc2d9059d 0xf9247cc08b011a 0x56447448fb8b1e)) (q (w 0x23c247ec1b10366 0xd0406344c7898e 0x124e0dd849291ff 0x6f2052c0a50bad) (w 0xa7c1b241bd80aa 0x1c7e0e1871e86cb 0x1882480c2530bcd 0x77c25b46218ff6))) (q (q (w 0xdfc38741df82c2 0xa0628382808ff7 0x27e0638203013d 0x147a481c2d90599) (w 0xdaa482c2c502ce 0x1812483c0170026 0x170c2fe86010e42 0x1c842ef45c38c06)) (q (w 0x1c862ec85dd0b7a 0x1f5208ac1150bb5 0x1f642e149098cc2 0x33c12685088b87) (w 0x45c2dc490b858a 0x15428f45b98c02 0xb1411787d48a3f 0x1bca117c59b0cc2)))) (q (q (q (w 0x163c1f6490d87e2 0xfb6253841b05ca 0x1fee3fd83030611 0x1774448c1671121) (w 0xa541f2490f848e 0x1c641cc49118526 0xb140b38231089a 0x1c662cd86610a4a)) (q (w 0xbf402a871107f9 0x244e26287048e23 0xc2416f870f07c9 0x23ea48bc90d122b) (w 0x23ee253841b05ca 0x4e248bc90d122e 0x243c47046878d0e 0x246614d82ec921f))) (q (q (w 0xc642c883630ce6 0x246e17d850d0bce 0x7ca48ec30b0825 0x1e3c47d491f865a) (w 0xf7415084e08f1f 0x243c2e142a187b2 0x245c1da882b07da 0x123c10845c387e2)) (q (w 0x110414e84ad085a 0x20ae15087d90ea6 0xfc42e183d907ba 0x53c15684388b87) (w 0x15e435483f90e66 0x118c11782fb0ab2 0x92c30186010bfe 0x177a0a7c2470492))))) (q (q (q (q (w 0xa6c3c242499236 0x1a0417684490e66 0x16442cb86730b36 0xb142f3846305f6) (w 0x92427d85df0497 0x23ec0a785db0bba 0x53e48b83b50b86 0x1f52124c0870a7d)) (q (w 0x842156c5e70a4e 0x846220829d095a 0x149e48b83ed0e41 0x1f6415082110ea5) (w 0x132c29383d907ba 0xb9c0b1421187e2 0x108425a416385be 0x47c31d42a189c2))) (q (q (w 0x149e11684cb0b9e 0x118c351868b0be1 0x13842ef85db0bba 0x73c113800a8a7f) (w 0x165e116863b0272 0x13141f282df05ce 0x173c293853f068e 0x24441f482250996)) (q (w 0x170e3e783988a4f 0xff418c85590cc2 0x176c41b88a106d2 0x9e40d8811500be) (w 0x108421181c50b96 0x89c1c985cf0272 0x864270853f0442 0x14fe27d8225045a)))) (q (q (q (w 0x139431dc82d0bbd 0x22841fe855b0b26 0x1a2e082811f0bb6 0x4e433585970b9d) (w 0xf9416f82e70d16 0x14fc25e8347098a 0xfa448888fb0a4e 0x245c1da82250422)) (q (w 0x88448f414f829e 0x84610c84b5096e 0xd1c293c2a106c5 0x176229fc3f1067a) (w 0x241c384414f829e 0x53e0a785e28b2f 0x237430b468b86fe 0x1c8616f83088e13))) (q (q (w 0x17743a9c4630d45 0xbec1fc85590b36 0x1c8426585cf0bbe 0xd0c1f2836f076a) (w 0x53c34585d90bb6 0x1e1434588fa8f0b 0x12e40fc81388d17 0xb142a64785844a)) (q (w 0x18ec117824a8f9f 0xbec1fc85590bba 0x17642ed84fb0bbe 0xed41b786230612) (w 0x23ec0a7868b0806 0x178c0a7868b0806 0xc2c0918412829f 0x8be14f863e8247))))))))) (q (q (q (q (q (q (q (q (w 0x1422184c5b90c29 0x21e40b380cf048a 0x176a2dcc6150b8e 0x29c06345eb8bd6) (w 0x1d341f3463f812a 0x1a2e253841b05ca 0x1c9a3dbc2930f6d 0xabc31447278162)) (q (w 0x17fc2dc88e0905b 0x11041eb45b98c1a 0x177a41bc4c109c2 0x17642de85dd119e) (w 0x130427085b90876 0x17ac0a78837076a 0x1384464814f106e 0x1cd22dcc14f0982))) (q (q (w 0x23762ff861708ba 0x1a622dcc6f90b71 0x171c2ce82450f92 0x1a662f5860d0bfe) (w 0x23ee1ae82490ca5 0x64432681ad03e9 0x1ff410082730456 0x108c2108369067a)) (q (w 0xe4e1f884fb0726 0x17f2487c2a106d1 0x14dc33082830b86 0x22841fe85630ab2) (w 0x90c139819102c6 0xc6419e83e70ffa 0x85c10f812b121e 0xed421d86990726)))) (q (q (q (w 0x23ec260816109c2 0x23241f885eb045a 0x16e40a784c109c2 0x23241f8868a82c7) (w 0x130427085b902c6 0x59c2b84163829e 0xdac00c87f684e7 0x122c20d829d0eae)) (q (w 0x16e6093891c8727 0xda20e5c11f0395 0xa6419e836311f6 0x20a417284410842) (w 0x13840b08211111a 0x53c11681630982 0x8461be83d682c7 0x78425c83530995))) (q (q (w 0x59c28585cf0466 0x33c3ea85090aaa 0xdfc30a85c710f2 0x1c642ac45098982) (w 0xfe417d88d08aab 0x1c741cd45c787f6 0x158c285859d0d1e 0x171a285c5590cc2)) (q (w 0xe1c1b7850b0d56 0x14241f382e505be 0x13041a187fd0486 0xed40a7816306fe) (w 0x172406787c88b8f 0x167a2aac5590aaa 0x15541fd83f905f6 0x132c1a9878487f3))))) (q (q (q (q (w 0x13d413583f90b9e 0xdbc1da85090b8e 0xd0c3fe8243070e 0x58c1bf814f0982) (w 0xfec443856287f3 0x90c1b783b50bfa 0x53c26083430ffa 0xe1c2db85c50216)) (q (w 0x58c1bf83f90c1a 0x13d413388208217 0xdfc1a187fd0216 0xf840a784c102c6) (w 0x42e0b18383029e 0x58c0a7837f0d15 0x58c1c183e10216 0x4242de410b829e))) (q (q (w 0xfa2084c5d50b62 0xbfc28f414f8ff6 0x180430185a5058a 0x12f429341638b1a) (w 0x164c2e184e90632 0x1b4c296852f0cc2 0x178c2ea85bd04a6 0xdfc08283f1076a)) (q (w 0x197c43d43f987d2 0x94c48085cf0a13 0x17f430786110996 0xed41fc86130b8a) (w 0x4140a783e907e2 0x147e1bf853e87f3 0x214441981650f71 0x170c3ea83190192)))) (q (q (q (w 0x15143ce82ee8a7f 0x177c162853f0aa2 0x174c10c85dd08a2 0xfc426585cf0bb2) (w 0xfe4092812706fe 0xed40a7851f104e 0xfa41bf83f10216 0xb14388412587da)) (q (w 0xfa60f488e8829f 0x1d2a1f6c8811065 0x1d7c3de43f9890e 0x14fe055875c8a3f) (w 0x1f54017805301a5 0x19cc33082ef0732 0xb1417e83fd0ab2 0x8f2017c5dd0b42))) (q (q (w 0x1f6a029c23f07d2 0x53c2d240d3828e 0x19142bb414f8c02 0x52405886ba85df) (w 0x1ea401f88f48163 0x1c841f243e990be 0x151648689150686 0x147e3af88f50a3d)) (q (w 0x20aa2aac2fb0c35 0xfc41ec83dd06fe 0x1b7c13f86a887bb 0x15cc2cd86590af2) (w 0x24242bc427f85f6 0x6fc0b486a90062 0x112c20c85670a2e 0x944127827f0a9a)))))) (q (q (q (q (q (w 0xb14125846305f6 0x17ec2f985f90bea 0xc6247819f0bee 0x185c3e786910bcd) (w 0x6ca0b4c6190c2a 0x10cc009844311d2 0x123c151814706d2 0x5dc0488008837f)) (q (w 0x10cc257874906c2 0x4e409e844302c2 0x147c07780f504c2 0x3d624787ab037e) (w 0x185430d83090dbd 0x198411185590ae2 0x5940b5839b0272 0x105c11e823b0192))) (q (q (w 0x12cc256816107a2 0xf741da80f50632 0x46401788dc81eb 0x5ac0ce81c7036a) (w 0x218c21b84430272 0x5de075851f028e 0x6fe247813d1145 0x6fc09c826102ed)) (q (w 0xd6417282e70f56 0x132c07a876f06a6 0xed425283dd0062 0xa8c0a3843481eb) (w 0x123c37b4147891e 0x51c28f82610272 0xed401880f50e56 0xf742a2810b094a)))) (q (q (q (w 0x9fc2bd4031824a 0x173c3e781bb05f6 0x17ec2f985f90bea 0x15b431e40f58bee) (w 0x17fc30b87cf02ef 0x186a127c6190c2a 0x94638a86010c7a 0x158c2ac85370b36)) (q (w 0x594082824f07f6 0x2406c823f0692 0x1fa213fc36f082e 0x23d228bc27f01aa) (w 0xb142aa456781b2 0xfaa178c2f305e2 0x145c2e745558c76 0xe1c3d583dd076a))) (q (q (w 0x93a28bc76f05ce 0x3b40398119005e 0x177a2b6c0eb076a 0x167e2f185dd0f9e) (w 0x93c1fd85590b36 0x173c2b68349020a 0xa8c341836d001a 0x188c1738517000a)) (q (w 0x109c1b783870ede 0xc420b80f50f56 0x42c2a2812507ba 0x159c11e424f876a) (w 0x46401785da884f 0x3ac1da80ed00e6 0x58409b822a8a2f 0x3428b823c8adb))))) (q (q (q (q (w 0xfea2d2c75d120e 0x1862184c6150612 0x234c1fd45b78e12 0xc2416284490b6e) (w 0x1544330869f0ab2 0xe1c11e80c90736 0xb9c21385a506de 0xcf425983e505be)) (q (w 0x105c07a824f0632 0x151409283dd0062 0x243a127c3b50216 0x12cc257803504fe) (w 0x8fc00480b303d2 0xfa42b387e9047a 0x10cc221822a806b 0x13ec3d583690032))) (q (q (w 0x105c07a80b10546 0x9fe1da81f50216 0x12cc256856d0aad 0x3d405881f504fe) (w 0x9fe1da810b082e 0x32411f816504a1 0x14dc330859b113a 0x234c1fd85630ab2)) (q (w 0xd413f836f0bb6 0x3d412781f50b9e 0x4941ee8031082e 0xd61da810b0a8a) (w 0x20cc1f680070aed 0x16342288518849f 0xec2b8815b0c02 0xf9412082df02ca)))) (q (q (q (w 0xcb419e84b30012 0x42c07a824f0632 0x105c0b488d30b9e 0x23b40a74251876a) (w 0x8a4128427f88a2 0x234c2c6827e84a3 0x5a42bb82410d12 0x58425785a302be)) (q (w 0x1e242e7825103ea 0xed4085841701ea 0x1c543aa861c84a3 0x90425c8165097a) (w 0x9fe1fd85590b36 0xdb4028829b05e1 0x191411b80b3008a 0x19cc121827f03e2))) (q (q (w 0x186a13fc3fb0ab2 0x1f94162860110f6 0x158c29b827f0632 0x90c20b88d307f6) (w 0x181443d861e84ff 0xd640aa843285e3 0xe1c0b4827f09f6 0x90c481825106de)) (q (w 0x110c07880f701de 0x97409c87890b9e 0x105c07a803504c2 0x42c2a2812507ba) (w 0xba128c031076a 0x1a0c311815b0232 0x15dc0b484b30036 0xa8c0a0843309f6))))))) (q (q (q (q (q (q (w 0x4e422182510006 0x97407b826101e2 0x3d401a824301de 0x3ac08583b5082e) (w 0xc409283dd0a8a 0x7d41c385e4806b 0x1aa41f585790b6a 0xb140dd82fb08c6)) (q (w 0x17cc2fc85f50b9e 0x179a07ac5f70bf6 0x2c41f440f78a12 0x94625881de82d3) (w 0x4e413fc2291066 0x8f411f864502e2 0x3d439585670fd2 0x8f2184c3b507ba))) (q (q (w 0x2ac006851704a2 0xc2400d875d120e 0xf7407a82e705be 0xf7407a8169076a) (w 0x19a40a74251876a 0x8a4127414f87fa 0x185c09c850d0632 0x16b2127c6190c2a)) (q (w 0x56c2d585a91236 0xc260b2803b1152 0x9fe003827f0481 0x56c0b181190611) (w 0x4e413f81650076 0x173c395824f05de 0x1cac3c382610486 0x110c218415b84c2)))) (q (q (q (w 0xc15181390f96 0x3bc13080f102b6 0x1cac17382df04a2 0x3be1da83dd01ea) (w 0xbba078c8bd0271 0x145c2bb415b8ace 0x6400783690962 0x2c4401843503be)) (q (w 0x56c1da80f50546 0x13ec0fa88cb01e2 0x1cac17382df01de 0x3e1da83dd01ea) (w 0x196c21889190c01 0x177c17d81a30276 0x158c2ac85210ce6 0x4e422185db07f6))) (q (q (w 0xd240b28171020a 0x56c2b38007047e 0xe1c1b785cf0e56 0xfec331889c81df) (w 0xdbc06485db11a6 0x4ec466843082b7 0x58c31c81a282c7 0x157429086810bbe)) (q (w 0x4142ed83fb0ac6 0xa8c2e7815b0692 0xf741da80ef000a 0xe1c1b7872b05ce) (w 0x21ec2f3860081df 0x14dc2c982f10bbe 0x234c1fd85630ab6 0xe1c1b785cf0bb6))))) (q (q (q (q (w 0x3d400780ef0486 0xc401a858f07ca 0x49408583b507ba 0xba007c5d90a8a) (w 0x3ac1da8105023e 0xad408a802e8063 0x176c018828d0442 0x89c12c80eb076a)) (q (w 0x3c2ec83dd0ba6 0x3e3c781250216 0x8aa017c1170cb5 0xcf41a387ab02c2) (w 0xd610888368063 0x174a075c76f0f45 0x1e841c940ef8216 0x42e280853081eb))) (q (q (w 0xf6c26580f50531 0x106c345874d07e2 0x4342d040f5801e 0x21342ee410d8b7a) (w 0x4961888074822f 0x17f2018c3430061 0x43c45086c3029e 0x57c03c85db0b1a)) (q (w 0x13040b0836f0b46 0x21a4087c12b0b9e 0x98c16f82e70d56 0x1ff41f3824309e2) (w 0x130407783b50062 0x4ae265800f006a 0x149c19e88610ff9 0x4ac1c381610446)))) (q (q (q (w 0x3c26080ef006a 0xd640df810e806b 0xb9c09c86ab02c2 0x13c412f826305be) (w 0xc43fe83e70486 0xc61f884c1076a 0x5ac41481950ee1 0x7d40b0813904c6)) (q (w 0xfc401883870446 0x1304077803509f6 0x1ffa018c0f5001e 0xfc41eb88bb0166) (w 0x243c45d80b2806b 0x1fac01a87fd067a 0x884113883b0eb2 0xb943b784e102c2))) (q (q (w 0x3bc018825b10fa 0x3aa018c00f0982 0xc41f083e30982 0xfc42f4031801e) (w 0x98c3c440358f52 0xcb40588009006a 0xc407784c110fe 0x130425a400f801e)) (q (w 0x50c05780088063 0x6bc2e7403f8426 0x1c1a059c05100aa 0x2942e840eb88ea) (w 0x3be2618160814b 0x17642ee88910ba5 0x5e442e886a81eb 0x4ae12984e8821f)))))) (q (q (q (q (q (w 0x13420a1c16b0339 0x3ea0a7c705040a 0x814115415b808e 0x77e1bf840e82c7) (w 0x19f2108c1bb0e69 0xd3c29d40af815e 0x14b431e424f866e 0xbdc1db83fc84a3)) (q (w 0x984025814284b3 0x9fe267847e8287 0x78a15ac4890fc1 0x1c05a41e381ba) (w 0x42c05e40b58006 0x121c36c410b8c7a 0xbbe355819505cf 0xbc6063862300f1))) (q (q (w 0x21ea184c0070ec1 0x6ec313433784a6 0xd3e02f86a0868f 0x9021b6c05b1149) (w 0xb42042c1eb010a 0x9ea0f5c0df0112 0x43a120c7ab09de 0x43e1f788250ebe)) (q (w 0x9ee0c8819700f1 0xad60e487d70569 0x8040b0818b0271 0xe6e40987808727) (w 0x1072199c3c90665 0x19dc24386fb08d2 0xb5c2b043b7888e 0x72440043dd88ae)))) (q (q (q (w 0x22c423543e38912 0x43c01e86370d42 0x13ec20d87d30a26 0x6b2087c17907de) (w 0x3ea1f3c49b0846 0x233c2ee43ed812a 0x174c2ed85df0bb2 0x135c2f744278b7a)) (q (w 0x7143b844478c12 0x1382224c16b04ae 0xea4198416382c6 0x8f425d86c5011a) (w 0x48a11ec1e91162 0x20a41cd41238722 0xe720c4c189032a 0x4dc13f43918776))) (q (q (w 0xc060e1830084ff 0x7a402983a50971 0x103a029c0b7026a 0x5643f340b78d6e) (w 0xdc41ff4135851a 0x33e067839083d3 0x1b721c8c41b0a25 0x1624168439b8a0e)) (q (w 0x40206fc00701be 0xe6c43d439d8682 0xe9608d88448737 0x14421d4c6d50621) (w 0x22c45743ff85f2 0x11a601e87388117 0x176a235c0d501f1 0x1ccc2f1447591a6))))) (q (q (q (q (w 0x1aa2244c5dd0bbe 0x48444c449b8376 0x602258c7d90e36 0x1e4a03ac075031a) (w 0x3da0c0c3db04c6 0xcfc19a43db84a6 0x187c0dd8604867f 0x133e42a85da8967)) (q (w 0x17ac08c80d902b5 0x117430b44d1820a 0x133c2aa445d9142 0x177c2ed85d50bc6) (w 0xc02488da89d3 0x13be1f888de8093 0x13c627d885b001d 0x1802238c47109f1))) (q (q (w 0x124425981bb08c6 0x4fc31d4491892e 0x2124297859309d6 0xc0c24e44b3877a) (w 0x10ec2ed84610712 0x1b9c2758705090e 0x4ac12984bd0966 0xef429785930baa)) (q (w 0x127436985d4893b 0x14dc31e85de893b 0x217c0b287148967 0x7b41a68587082e) (w 0x21243d480d5072a 0x211c25985750bba 0x5ac41d87e70b9e 0x4dc130879b10be)))) (q (q (q (w 0x20fa1cac8490266 0x12ce247866d10ce 0x175424e83950b79 0x1c3c1c6822a872b) (w 0x4cc09b848703a6 0x13ae44482ee871b 0xe5626b83950ba1 0x14060aa86970271)) (q (w 0xe54283c7891085 0xc40183b2872b 0x14260a2848f101a 0x1f1a1cac3950ba5) (w 0x542dd45118982 0x2140c588588a2f 0x1afc0c585008a33 0x146422a86c88a03))) (q (q (w 0x21600380850112 0x7b410985010f51 0x115421488f888ab 0x2160f680850426) (w 0x17aa109c4fb0665 0x4342ea433391e6 0x14061f9862e821b 0x11b228cc48b1021)) (q (w 0x121c0eb452782e6 0x34e24780d283af 0x8ba247c3bd1215 0x1c0f5422f8526) (w 0x126099804883d7 0x622298c3f10c61 0x121c1f341898322 0x14ee1f886b887cf)))))))) (q (q (q (q (q (q (q (w 0x23aa1d4c2950751 0xa5c1d445458266 0x15160e385448753 0x132a125c3b90495) (w 0x219431e43b987de 0x13dc17288288aa3 0x110c22088690532 0x21a427b45558982)) (q (w 0x15b625683628aaf 0x221228dc51b0ba5 0x16261cf83990192 0xb321dcc3b90b9d) (w 0x92425c42cd85ae 0xa8626182a08493 0x11842e781cd0b41 0x1c3407a82f505fa))) (q (q (w 0x1674162824d0a72 0x17742f185bd0ba6 0x3d62e685d90bb6 0x177c38384770e8d) (w 0x17520e6c5db0dbe 0x142c2e985490e76 0xeec260864b0486 0x7342b185370b7a)) (q (w 0x17642ed85bd0776 0x1b7c37385de839b 0x8642ea82530dde 0x13c40e685e30776) (w 0xfc42ed85bd11aa 0x9362d883f30bb2 0x1b7c25e87050bbd 0x142e12986ef0c4a)))) (q (q (q (w 0x177c17a83a705cd 0x175411086df07fa 0x7342f183bb0a16 0x176c2de88d509e2) (w 0x16c41f985d907e2 0x93c25e84668a17 0x170c2f880cb09c2 0x164c30585dd113a)) (q (w 0x15742ad86610d02 0xdbc1ba850b0ab2 0x7342f183bb094a 0x176c2de88d509e2) (w 0x16c41f985d907e2 0xe9c24f4467849a 0x4ac230863b0baa 0x28c105412b89ca))) (q (q (w 0x152c21980010276 0x12e418e835903c2 0x4ac25e833909c2 0x33418c85d30f56) (w 0x17c42e180cf0196 0x1a042c982c50faa 0x156c2ee85230cc2 0x182c2b185590aba)) (q (w 0x9342e8846711ca 0x23541dd81cd0bc6 0x16c42ec85db0b7a 0xfcc27d84a5069a) (w 0x8fa000c4f107e2 0x28e27d85130c9e 0x3a407280330205 0x32e34680fc8067))))) (q (q (q (q (w 0x33625a84d906d1 0x13ec3fb84490455 0x33e0f688cb0272 0x136c3b4844902c5) (w 0x33c1ac835b096a 0x7b427d88cb0272 0xae015812c819f 0xd8407888ad06da)) (q (w 0x7d421682270c8a 0xe1c27d874507e2 0x12d426d88cb0272 0x19ec01540e5819e) (w 0x191422480f106da 0xe1c09c80e506ba 0x161427d88cb0e8a 0xae1f880cf03ea))) (q (q (w 0x10dc21d864b0911 0xc642678798819f 0x33c066864b0af2 0x4fc4398261058a) (w 0x4e42ed85d90002 0x10b421a81410032 0xac0a382a303ea 0x13c41f883f309f6)) (q (w 0xd6c26d842c8033 0x64015c4bb096e 0x19742ea401989f6 0x33e2ec85d30bc6) (w 0x2015c4fb0055 0x3c61f880e583ea 0xd6c196871303e5 0x4ae27d80190056)))) (q (q (q (w 0x13ec096c4db085d 0x336066842c827f 0xac25a820d027d 0x4ac018413f8256) (w 0x33627d80cc8283 0x6720a3c2690001 0x1a602f81ab00d2 0x6340b1c1010001)) (q (w 0x13c427d8069035e 0x1a40cd816280d3 0x8ac0e28147051a 0x109a034c14b09e2) (w 0x46c1a741478bd6 0x51c02780cb0202 0xfcc27d8069044e 0x13e0a584f107e2))) (q (q (w 0x1922034c16f0721 0x1094034804f08f2 0x4b41f984fb0296 0x1d1409c8299019a) (w 0x20404381411196 0x1fc4002800711f2 0xac09584b5027e 0x662c284fb0032)) (q (w 0xae2ed822511a5 0x13ec17482dd08ad 0x20632780e8809f 0x3a2066c2c10c69) (w 0x5b40d940398072 0x13ec15a412b8d36 0x4ae27d812a827f 0x4520a0c03d05a5)))))) (q (q (q (q (q (w 0x3fc2f5414783ea 0x4bc081414b820a 0x1e5c1fe409d813a 0x22d20b1c2c5099e) (w 0x184c30885fd0c4e 0x6d42ee811902c6 0x4e40e385db1142 0x200422483e30836)) (q (w 0x4e41f883f309f6 0x13c400c84af0aae 0x620b6c23f0192 0x58c43941ab8836) (w 0x4542ed88a10bb2 0x13a42e5800082c7 0x6be1f983f102c6 0x6bc082888311a5))) (q (q (w 0x176c1f983f102c6 0x7442bf416387e2 0x1c1421d83790456 0x7d42e781ab02c6) (w 0x13ec11f80c902da 0x155c0f6813907e2 0x58e2788019095e 0x177c38a87a70dbd)) (q (w 0xfcc2ec8873099e 0x220c08a416d87e2 0xfc40b6810511a6 0x1f9c0fa88470bb6) (w 0x58c0b2816b031e 0x155c09c841707e2 0x58e2788019095e 0xc54175862b09c1)))) (q (q (q (w 0x54211800906da 0x7d435081ad0282 0x7b40f884fb0456 0x6640cb87ef046e) (w 0x13c4257855707e6 0x4e40b1825704c2 0x1fbc423801907e2 0x13c425785570332)) (q (w 0x4e40b1825704c2 0x58e00c841b0032 0xfc40b6c1f50455 0xda41c38000835f) (w 0x64419681ad0856 0x219c11d8009107e 0x22ec27d81af02d6 0x4e40b1880b07e6))) (q (q (w 0x5ac0b641af8032 0xfc40d782610476 0x12e20b5c13902c6 0x206a0b6c4dd06a6) (w 0x38c19084410b96 0xfc443b84b909c2 0x13ec224880b09e2 0x63c1f9850505a6)) (q (w 0x5b412b823b031a 0x10cc42c87c4835f 0x20d9c4fb06d2 0x136c0d982a30ace) (w 0x211c0b681af095a 0x7d411d818f0fce 0x13ec0b5844904ae 0x4e40b1880b07e2))))) (q (q (q (q (w 0x8ea0b5c0190356 0x39209ac257026a 0x5ac05885670966 0x58c1f9880b07e2) (w 0x89c00040e58272 0x1c540b280b282c7 0x1564339859b0de2 0x168416282fd07fa)) (q (w 0x2ce2ec8873099e 0x13ec0b182690396 0x71420b83f107e6 0xfc42ed80190272) (w 0x5b60b3871482d7 0x96406882a9049d 0x2274472827307fa 0x154c32c85e3099e))) (q (q (w 0x17742ed816d0ae6 0x105c2ec84a50ba6 0xfcc0b585cf0836 0x346072801907e2) (w 0x4142e5866b028d 0x4e41f880d102c6 0x344135864a81a3 0x1c1a068c13909e2)) (q (w 0x4e40a3c64b0332 0x2074067416389e2 0x7240e381190bb6 0x2cc2ed40cf836a) (w 0x3fc18480088167 0x5ae08d804b00fe 0x34c0b5838d084d 0x6be06784170166)))) (q (q (q (w 0x4642f580d302d5 0x33c27884fb035e 0x39406881f502c6 0xfcc1f880190272) (w 0x30c39680ca82d7 0x12b41b480a7018a 0x13c427d838709c2 0x7d406880e50032)) (q (w 0x6b4211842b07e2 0x33c0b5818b03fa 0x4e41f984fb02c6 0x7d406880e50032) (w 0x30e00c841b07e2 0x13ec05980cf0271 0x2ca062c115082e 0x23c20b1c115082e))) (q (q (w 0x40c0f9809d0696 0x6440ee80f500fe 0x114420d81630326 0xfcc27d80c50b9e) (w 0x39400c813909e2 0xfc406880c3025e 0x175437485b0813b 0x176c2f184cf0ba6)) (q (w 0x3941f88461018b 0x4be1f980c301a2 0x62c004806d00fd 0x108c1f386ff04f2) (w 0x3d424f84a10096 0x312036c1c701a6 0x1b4062c5e30c76 0x13c41f884fb025e))))))) (q (q (q (q (q (q (w 0x106c06180d101ca 0xfcc00c809d0272 0x108c09f80c480db 0x13ec03680510362) (w 0x39406180d107e2 0x27409c81c70836 0x177a036c01907e6 0x17542d8802f071a)) (q (w 0x1b42e785db099e 0x30c09c83f3013a 0x13c40a383f101a2 0x5b4439402f8272) (w 0x51a036c5d90ba6 0x11142ef409d89e2 0x175443982470496 0x176c2f184cf0ba6))) (q (q (w 0x274061c4750bb2 0x2761f883f309f6 0x62c02e814b0165 0x9e40d68009031a) (w 0x7bc01c84f3019e 0x514336812b095e 0xfcc27d841b062e 0xfc40fa841709e2)) (q (w 0x344017809d015a 0xbe00c813901ca 0x3ba02ec62b0c7d 0x5dc036409d86f2) (w 0xfc423a84170bbe 0x1b62ea83f30032 0x13ec03681830b9d 0x7d2036c1ab005e)))) (q (q (q (w 0xfc427d806d0306 0x2036c1ab005e 0x9b2059c02f0452 0x17f430086030496) (w 0xbac17a87d10506 0x2cc28f804d0486 0xa6414d822d09e2 0x8a423a809d053a)) (q (w 0xfcc0a0805107e2 0xd64099867708fa 0x56413c805f037e 0x218c03684fb11fa) (w 0x6ac017813d0886 0x1c542a382f280bf 0x17c306861510f2 0x1d2447e816500a2))) (q (q (w 0x13ec09e81bf0536 0xbc20b83f107e6 0x6603680190356 0x427482650a55) (w 0x176c2ea82fb0376 0x177c1f983f108ea 0x7d42e7806d0356 0xfe200cc3f10032)) (q (w 0x169c075405f82b2 0x13c427d809d076e 0x6402f802f0032 0xba00cc02f0356) (w 0x152200cc019044a 0x92c2f1402f8982 0x17642ed88730bbe 0x8141ae84b880bf))))) (q (q (q (q (w 0x1b600c81e50cda 0x24204ec2210031 0x88c00c4091814e 0x170412985fa8167) (w 0x2cc00040c58cf2 0x33e26488528003 0x62019c03301f9 0x111402f40d183f2)) (q (w 0x178c27d85d3048e 0x182c2ee405f899e 0x1eac20b83190ae2 0x97411d81650e56) (w 0x17642ea84cf00be 0x27441883f107e6 0x13c400c8001019e 0x2cc23a400181a2))) (q (q (w 0x61f8809d0002 0x64000820102d1 0xfc41f984fb0186 0x80427b82150432) (w 0x13c400c8001040a 0x6403680f08033 0x20ec22f40018002 0x1c9c004401988ae)) (q (w 0xd0c31187c280bf 0x106c37d801880db 0x131437e8606813b 0xd9a061c0190167) (w 0x15a200dc01b10de 0xc2c25840cf81ba 0x25423540d18822 0x20d418783a881a7)))) (q (q (q (w 0x39638d85310d62 0xf1c1e2837d0c41 0x1b4a075c00f0d6e 0x3be2ea85bd0212) (w 0xc6c2b283ff05d9 0x1f3c1cc841906a2 0x3bc1e585d9058a 0x14dc33986610b36)) (q (w 0x12f439f85990b22 0x110433b84e10bc6 0xed425282a7043e 0x902077c21910e6) (w 0x174c18c80c903da 0x94c386850d055a 0x178c2de82c508c6 0x1adc1eb87d90bb2))) (q (q (w 0x32610c85d5076a 0x21cc064838f01dd 0x177c07585d70a3a 0x85c27587868193) (w 0x1b43b940eb8192 0x16ba036c43b090e 0xa0c29785930bce 0x237c1f8821f0212)) (q (w 0xed4075806d0bbe 0x16f410c85d504a6 0x1b61eb85e30fb2 0x1b435b800f0a39) (w 0x31a036c06d0d4a 0x100c3d840eb8406 0x582077c4ef07ae 0x80409c40f18982)))))) (q (q (q (q (q (w 0x874325814701eb 0xfc407788df0a3a 0x4ae01e82ea81df 0xfc4097c21d0a39) (w 0x4fe1408494827b 0x28e11d84af0145 0x1b3c19f86cd11bd 0x63c11d820f0fd6)) (q (w 0x506077826309f2 0x84c29486b300bd 0x133427e814101c2 0x1dfc367818101de) (w 0x63c11f87eb08ee 0x125202fc26309f2 0x1ac43b241418376 0x60407788df07ae))) (q (q (w 0x38a02fc05f0792 0x63c27c83df0792 0x217c01a87a9010a 0x3bc131805f09fa) (w 0x65c0c6885e80bf 0x58e353800e81c7 0xb9a0b4c0010de5 0x3d20b5c84705c2)) (q (w 0x13f2078c64b01e2 0x75c197416d8002 0x6060b3820882ef 0x1ada0c1c48b101d) (w 0x51c078418b8246 0x121426b883c81e3 0x19cc0d2816508b6 0x6362c185790a42)))) (q (q (q (w 0x65e3ee87a10531 0x177203ac7a500e9 0x6ec3dd41a58a36 0x23404484548357) (w 0x2260f686c90b0e 0xfc40d7c53b0825 0x43408281ae8367 0x17ac084838107e2)) (q (w 0x2b40d9810c835f 0x4242f58381020a 0x48c05b41b38432 0x1f7c22c40b787de) (w 0x177c3bd85d48247 0x135c0b485d6837f 0x17820b4c4d50bc2 0x15440f416d82da))) (q (q (w 0x15bc22e405585fe 0x15b43a141c985ea 0x42408299055e 0x19dc14c87ad090e) (w 0x5ac3b7870f0e0a 0xdfc20941cb8876 0x187c0e185ac839b 0xd8a0e1c779050e)) (q (w 0x43b782990542 0x7760f2858683a3 0x238a072c12101c9 0x5e424681230d3a) (w 0x103c36586b282f3 0x79621d885683c3 0x20ca0f8c83701e1 0x60c2f041f5866a))))) (q (q (w 0xf3c3b786208307 0x1fcc2f041fd87a6 0x8942e5843c8413 0x83e260864c8417) (w 0x84e46f840b03e1 0x96c10c81890519 0x624109802e8313 0xb4092402f91be)) (q (w 0xa2c3db88bb0116 0x4a4414847b0336 0x4cc27a864b01da 0x8ec0c4802f0d82) (w 0x96c46f8227041e 0x5b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16309280983),(5,515043509127709532471063355532),(7,133605495619799),(12,8781708649256550039720),(13,8191327264458147061898),(18,65289410570967669760229511),(21,123156644954145),(22,9335034403676497600685),(23,9335065928873889194157),(24,139104530219218),(25,544759510679549847462585991314),(26,1094478076094898315),(28,981886983751221391),(31,7932924208295196278922),(36,53199119357152700186869899),(39,1058470172212961421),(41,604188189569231917139658973359),(42,12322934006825852723217),(46,64987289796530653948436616),(47,1139534413333717165),(48,11678122127),(49,117659959230615),(52,73450914515725941269176458),(54,15101305032),(58,579418808948415062281202778248),(63,8117414157133615882380),(64,71939757254718454420955282),(66,1094506113641406611),(68,8966135553199758074039),(72,64987511238522682488291475),(75,64383048328715367900954771),(78,1094505567106973876),(79,534854175943384603354314457224),(81,606664070164352060642712576170),(82,117659959230487),(87,8191327264458348617875),(88,1094492919501873287),(89,133606435209397),(90,117657945956491),(91,8302021240245686837393),(92,9298253519816232632522),(97,8966189605741940785320),(98,1135009371148263485),(100,133606770745565),(101,5111711971772808855189187672096916),(102,39216931939441972540383522010923368584),(103,1013430325232271517),(104,1013431972687749265),(105,56826413324833400894414988),(111,8634076146022420430995),(113,1094477526070567053),(114,1013431976378736785),(115,1753143),(117,7969808679346279465096),(119,16980386015),(120,139104530170072),(122,12684984488),(123,309519165923766780676683456544),(131,85772108693537),(132,105563586494497),(133,279801047644815880327637680148),(134,105563586428961),(135,8966176089445299085487),(136,563003285641371677),(138,123155504037921),(139,15705260107),(140,123158188392481),(145,76171182144862937689858218),(149,71334740861516985543000203),(150,134706148163750),(151,1753257),(152,224853617901608),(154,7121285484550198501536),(158,15101321385),(159,4169450593402942357552),(160,13577312604387119996975),(161,71333523232276441975726225),(163,139104530170029),(165,67707963330606158870315041),(166,472924145463132199),(167,1135040163179331795),(173,66496823744058005491163275),(176,16376332457),(177,1094496219915960474),(180,1974327),(181,16174915760),(182,15973671026),(187,9298244509315624239281),(188,9298240006267967332527),(189,39216688545572550453213186462837874828),(191,71335294344913888814252206),(192,37782879758955350617096239),(193,129205905178738),(196,1139516821147590816),(197,8302034753797307441297),(198,4114811477158856673878565751784622931933782030),(203,133606435135692),(209,11142698173774585741350),(210,70729023122680671581364238),(211,16980517037),(213,279805884528870633537433624608),(215,968379483471134753),(217,118209782186017),(222,4612194984013112664081),(223,594269251908491981723906867217),(224,4317051569790144544820),(225,96723363809126563359186976),(228,1080984871277559889),(229,133606837772464),(230,1013431976379154592),(232,1094492921045549256),(233,1085498366308491409),(235,1135039612953567401),(238,73450582451812417874075794),(239,1013431976714756256),(240,8302034753245806854289),(241,8080516178031825715357),(242,9298244511517398925483),(244,12986944724889504055321),(245,8634076146022420242579),(248,139104530211032),(250,4908892835355574082264902902415506),(251,8929061901822569136274),(254,1094496220184502429),(260,1017933926738837618),(261,12953297041),(263,139104529785003),(264,4169432579004432769056),(279,999917328266371207),(280,11585037196439035723823),(282,8377184878184582828580199610146858),(284,139104530292918),(286,8966135555948537143477),(292,1099011913835561111),(295,4206258514807447158802),(296,1855545173246074912),(307,9335151511563211907253),(315,131955691233424),(316,1071953480082833547),(317,7674696810111240904840),(318,1080959577744744497),(319,1139542662825083061),(322,309519165923789298674753200160),(328,896308694488260742),(336,1094493471002738887),(347,1094495120404390089),(350,1094502817254269129),(351,4612203982417885093917),(358,128657491894475),(360,8634076146023963771018),(365,1071985919098724522),(371,16174940336),(374,1504261105521393734),(375,16174940333),(376,4482848325663525781442146834940040),(384,111225787599529899735916561),(385,132506252378321),(387,132505379938449),(390,8892402627795620307104),(395,1067475719515660461),(407,1085473625149415592),(409,626465367915641610839782539297),(411,96718677764131256539545629),(413,119861331779735),(415,1103514964244193426),(418,133605831155925),(419,1950120765420855328),(420,465519862336850895076083253388),(434,67103352950441143818174599),(445,999917329071677587),(453,1013431976714248337),(457,134154915651755),(458,7084112724291507142688),(461,34156139337718097458356256),(462,66498779342142890883367052),(466,65289410557456870878118033),(469,1139544311086129367),(472,8191345281055142944907),(473,71937949244090909535092874),(476,15101288494),(488,103916399558813),(491,139103322218696),(493,309519165923766780675810918429),(494,8781713157805590659281),(496,139103053611165),(500,8965964399369407144070),(501,34156139337732941200875552),(502,66496823744058005826723980),(512,2535581007247682056356713288040480),(540,472917546782523432),(542,12953419944),(547,128657223237738),(551,1925234),(552,9664061455),(554,1094477526070411414),(564,119860794843279),(566,1085496717980573866),(567,1504264404458881038),(568,1139539913106489517),(569,8781708637711678005421),(570,123158188458017),(575,9335151511563211866284),(577,138554573168781),(578,119861130215514),(583,4612167953619255377949),(584,7464550728467797665528642026471471),(585,13577312604388730609711),(589,111225787599529898595065903),(590,7084112724291506929693),(593,12987070839973862924320),(595,1094504467595501786),(607,1837532977048485940),(611,1139544310817661106),(613,1818799),(615,138553499271261),(616,67707963330605608711839777),(629,133606837854381),(631,16242188511),(634,16980517057),(639,138552827887740),(640,1094495670428688586),(641,513464784553852934),(643,1409111),(644,8338892193903838355629),(646,37783101309053563839332412),(647,3547417),(648,9335147007963584495793),(649,8670987650769452613770),(650,123157516910679),(651,1094477526070321287),(652,133606435258534),(654,1753270),(658,3383611),(659,1085496717980688557),(660,9335133493865228107976),(667,3547457),(670,11585118278274758623261),(671,999917878961709191),(672,37783101309053013345042446),(674,589312355587743259894876323974),(678,13356005721448725102666),(679,3416411),(680,4169401058205087686688),(682,1139544312025612475),(687,1099011914909311159),(688,8781713157805590659276),(693,1103480874954039442),(695,123709823836368),(699,8633918497494601515146),(701,37783101309053563100954672),(702,1139544862318485724),(704,8966117539351138853014),(707,8966135553199758000274),(708,856711332602670283501880361034),(709,34156139261156903793066016),(710,1080969473349263407),(711,133605831188693),(713,3416445),(714,19647258443765338347929626),(715,4503229787095079488876090271826055),(717,3383659),(719,13356577748428912345179),(729,100065759387672),(732,8302034751047320739985),(741,106114483200145),(755,14020088508102268911676),(757,123158188490785),(758,139104530219186),(771,1099011915513610422),(784,8966104026902922166476),(788,133606435258566),(789,119311441690777),(790,3383599),(793,139103053766856),(797,131957099831405),(799,65289927079803932852248712),(800,11142315338119512449038),(801,11142887365099632590862),(802,1094477525801844870),(803,1441220604597854256),(805,139104530170044),(806,139104596893867),(807,1071985919098314891),(808,132506319249583),(809,139104530088114),(810,309519165923789306921090285597),(811,1715924790516776992),(812,3514721),(816,3383643),(818,9298240007366338158752),(819,1071957328440713386),(821,869290946961080477),(822,100617260753046),(823,1013431426891849943),(824,133606502391978),(825,3383631),(826,1491059),(827,139104530268376),(831,623994324130717185555184304282),(832,3481969),(834,1071985917487980717),(835,869291496649851040),(836,6494024117452704669832),(841,7969930299079226892424),(842,9003105606937009897652),(846,76171182144862937689759914),(849,13355929156955450859567),(851,1094495120404332698),(852,13577366650333239574576),(854,7084252354570109820987),(855,8191349782456284315798),(856,123709622509772),(858,1135040162575392984),(859,123709890977992),(861,1094477526070509718),(862,1013431976446238880),(864,869297544030929050),(866,133605831123122),(867,999919527894032538),(869,8302034753246612430993),(872,8634076146574324023500),(875,12765709902292852490266),(877,1013430877135978650),(878,13577312604388260847663),(879,1585329197751697440),(880,1657386792527921249),(881,61057026490673648194666635),(882,133605831123154),(885,8929224050653896777929),(886,837765199746654355),(889,1974494),(890,34156139369260889183813712),(892,1925342),(893,15973761193),(894,133605830877365),(896,1094503917638303944),(897,1071984269831356625),(898,16376537304),(899,139104530301148),(901,4612122915974116933661),(902,4612172457219889520669),(906,1630361895557619754),(907,9003105606939157643476),(911,1657386792527601681),(913,1094498419207758029),(914,133606837854421),(915,8191327264457543311495),(916,4612208486017445355549),(919,1878069771875745852),(920,1085473625619144864),(922,4169432579004432777248),(923,544757697290793403921059741836),(924,119860794843274),(926,1878069771875745884),(927,14020088509751939129436),(928,73148203422957272563351750),(935,8191327264457341984921),(936,626446022704158281875865084041),(937,109412398870107955571154991),(939,130857051955366),(941,37783101309056312685330464),(945,106113677393936),(946,8929224050653963935945),(947,121510733349021),(948,8781695138456325701800),(949,1139544862318362829),(950,122060220735638),(951,14564384972),(954,12081045676),(955,9335124487215729164461),(956,1441220604597854240),(958,70126036465887687812391086),(961,15772426459),(963,12282396844),(964,1499308),(965,123709488210123),(966,11621863147636018077725),(968,139100905865373),(970,12282331304),(975,1094498968963309715),(983,819738705199775883),(985,71939757254709658328088714),(986,71637008782007446792429600),(991,139102986404021),(992,1139534415682732192),(998,1013428126947156118),(1001,133606435012778),(1004,123709890822301),(1009,8781668109163456553139),(1014,1094495120403939478),(1016,8966135548799832473746),(1018,73450582456316567458594962),(1019,8781668101465398689926),(1020,1071976021816295590),(1025,130857051480199),(1026,1139544311555645623),(1027,71938023085114248863801512),(1028,1085496715094909101),(1034,995415378779332754),(1035,1585329197751664672),(1036,8892402627797768110256),(1038,16106922065),(1039,1504261105521393678),(1041,1581228),(1044,139104530301116),(1046,1094503917638262985),(1047,1013432525933666450),(1048,14967038048),(1049,67103352950441142543122578),(1050,123709286916241),(1052,1004399485672153223),(1056,1753241),(1059,16175169712),(1060,1982551),(1061,226503757791264),(1063,14564294711),(1066,138553095626845),(1071,1094478076094898346),(1078,131951059410991),(1080,1753203),(1082,933994),(1085,11806425149670160719904),(1087,1099011913835569335),(1089,869297544030847121),(1092,133606837854417),(1093,16980123837),(1095,950361788171845811),(1097,1071985917487882413),(1098,1585388572453380128),(1099,202864257794080),(1101,1139534415615631505),(1102,1558374120105402394),(1103,1094503916228755635),(1107,1445717610041507888),(1109,114852565058373787260248124),(1113,2072817),(1115,846779545893945483),(1116,76472675437228434505547921),(1119,134702188298408),(1120,119859250946183),(1121,66498483964537087903039633),(1122,66196547657538609962229900),(1123,62870046285209169762017416),(1130,85772108308513),(1131,1499200),(1132,1634868793652740128),(1133,435805674616520401644369838214),(1135,1982678),(1136,1818670),(1138,12987070831177367224352),(1139,119857236893723),(1143,1661890389269143584),(1147,121510666264714),(1148,133605830647955),(1150,8781492451183856763022),(1151,65289853522512868277403784),(1154,32342123342433154566053902),(1155,999917878961627271),(1161,133606837780661)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568496,get4 s2568496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16f404981510871 0x177c05e80bf0dc2 0x158c2ae850f0d02 0x13841b783fb0b66) (w 0xf343198555054e 0x11841da8185005a 0x130407680a51052 0x41436084f50c96)) (q (w 0x237c113820f0312 0x145410c85d704b6 0xb610c85d7005e 0x864260823908fd) (w 0x237c27a802d04b6 0x111c0b385e8805b 0x1b6a017c5d709ae 0x123c2df408b8792))) (q (q (w 0x12ec2f040a58bd2 0x2fe28885e0817b 0x49c3e0889b03c1 0x132413340ed81de) (w 0x4a620d869c824b 0x54600782bd0d6d 0x17820c2c4a70bc1 0x87c08441898ca6)) (q (w 0x2dc007838a8337 0x41442083f10702 0x2de2f58109021a 0x83e17789130271) (w 0x175c2ec849d0bc5 0xfbc00080b70b7a 0x10fc09c421381de 0x106c000823d0a4e)))) (q (q (q (w 0x23541058114842b 0xbc052422387ee 0x135c223848509fe 0x27627d809c805f) (w 0x2961f884fb0e05 0x17542f186470ba5 0x8de1f8851c8453 0xbc2e74239843e)) (q (w 0x1a541c98423035a 0x73c2e58883051a 0x102427d85d70456 0x4e427080ef0472) (w 0x101c1f783f102c2 0x8ee27d8666805f 0x177c31d81bb027d 0x8ec2e785d50bc6))) (q (q (w 0x3bc12181910726 0x4fe10c840705ea 0x12442c185370451 0x173c2ef821901de) (w 0x23040248545036a 0x1fc07f803901d2 0xbd41f784fb027e 0xc3c11c8409080a)) (q (w 0x12c20384e1086e 0x40a024c2190426 0x124130887f0682 0xbc10c82130096) (w 0x101426181610272 0xbe41a84070812 0x130c0b0812911b5 0xdc14c80030086))))) (q (q (q (q (w 0xbc04e873908d2 0x13ec187830b060a 0x101c20480ef07de 0x5d4074402f8472) (w 0x12603f819d01fe 0x1fe017872504ed 0xfbc03f841b0e2d 0xa34109409d87e2)) (q (w 0x11cc44986850092 0x13ec17082d705c6 0x126204840507de 0x3a613082570425) (w 0x28e1f781730146 0x124181882d0625 0x55428c40498986 0x27426d80490272))) (q (q (w 0x4f409c4049805e 0x222413b8736813b 0x1014109822b01c6 0x4cc01782390812) (w 0x1382071c09d01d2 0x29620380a5095e 0x10dc2ef818d092d 0x173c052866508a2)) (q (w 0xa342eb81b5038a 0x38c10c8731026a 0xfc427d809d01d2 0xbc20482f501de) (w 0x2761f78049059a 0x6fa052c219046d 0x178c2d085d30226 0xc0c2ee85b10baa)))) (q (q (q (w 0x8e417a80a500fe 0x2740778049005e 0x7c004402f89de 0x11c035806f011a) (w 0x40c07e84230842 0x101410984b70972 0x7e411088490812 0x18c2eb82010406)) (q (w 0x138411c83f1042e 0x7e203802f040a 0xb8c08182131091 0x88420484050626) (w 0xfc42eb82010406 0xbc10284e10572 0x814382801f080e 0x1cda00fc407005e))) (q (q (w 0x16c2017c1930322 0x1b8a024c5a10226 0x19c42f0405b80b6 0x1ae20d80b280c7) (w 0x1782037c3290bc1 0x12e42f0407f896a 0x29620d85e0813b 0x1072059c6450bc1)) (q (w 0x129419a40e3894a 0x40e26085e081d3 0x1782089c3210bc1 0xc9c2f04129864a) (w 0x4d619685e08267 0x178209ec1ed0bc1 0x7bc2f0413f8986 0x58635385e082ab)))))) (q (q (q (q (q (w 0x17820b9c7070bc1 0x1c8c2f041758d76 0x64e2528740831b 0x17820cec7250bc1) (w 0x163c2f041bf8c52 0x7b636285e0838b 0x17820f7c4a50ec9 0x129437542038756)) (q (w 0x8ae38b85e08453 0x178211bc3450bc1 0x12940fb42398fea 0x8f640285e083ef) (w 0x178211fc6070bc1 0x129435a40b98172 0x92e2f685e08483 0x1782126c7010bc1))) (q (q (w 0x217c2f042578abe 0x96e41485e084b3 0x1782133c7f10bc1 0x1fb42f04269856e) (w 0x9ce32585e084db 0x178213bc6fd0bc1 0x1f4c2f042818b0e 0xa8e3cf85e08517)) (q (w 0x1782153c4c70bc1 0x3c2f042a991f2 0x2c605885e0801f 0x1782156c5010bc1) (w 0xfa42f04035806a 0xade31085e0856b 0x53a15cc89f0bc1 0xc42f0414f894a)))) (q (q (q (w 0xaf633b85e08063 0x1782087c10f0bc1 0x13ac2f0405380a6 0xb762aa85e085a7) (w 0x1782174c4550bc1 0x145c2f04085810a 0xc26252833e85e7 0x1782150c2a10bc1)) (q (w 0x3242f0430b8dca 0x51e0a385e08193 0x1782034c0690bc1 0x42f0416382c6) (w 0x30e06185e08003 0x17820eec1dd0bc1 0x7442f04197832e 0x92612485e083a3))) (q (q (w 0x1782078c0f10bc1 0x72c2f0430f8b02 0x22604485e08397 0x7d20f8c1f10bc1) (w 0x7f42f041f5894a 0x49609285e083fb 0x17820a8c1510bc1 0x2dc2f0420f841e)) (q (w 0x85610a85e0816f 0x1782109c2130bc1 0x1ac2f040a38146 0x62e0c5838a80d7) (w 0x14f2168c06f05a1 0x64413a43138f1a 0xc56397852e84eb 0x103a18dc3cb001d))))) (q (q (q (q (w 0x5e43b4431d8702 0xc8607784ca82f3 0x176a158c2b10ff1 0x22c199432591aa) (w 0x20e04180bc8117 0x2f643d81bb114d 0x824154808704d9 0x36c00440878472)) (q (w 0x1ab4302420981ae 0x10407d4239818a 0x46c0ad4327806e 0x8e406285f28237) (w 0x41419385ea818b 0x8e61d1881482b7 0x50a193c0e9001d 0x8840bb4143838e))) (q (q (w 0x7c27e4177908e 0xc0e0ce8302838f 0x40c078876b0edd 0x10a40b64329801e) (w 0x7242a0416d82ea 0x22fc05181f28393 0xb64206828103fe 0x136414c82d70f16)) (q (w 0x8fc22080c3027e 0x6fc0ab80a50916 0x28e0c18149000a 0x1fda061c0ef0df1) (w 0x28c24580a50996 0xa020ffc00103e7 0x8fe05282670572 0x1c034806b0271)))) (q (q (q (w 0x7fc0f9810f047e 0x55c052848b0fee 0x1a60518183037e 0x55415480830201) (w 0x114c004804f02fe 0x1ecc28982cf11ee 0xe72027c0010112 0x15aa035c82f0472)) (q (w 0x20e07f8101023a 0x1fc04184410fb1 0x10c236812300d6 0x77400c8139006e) (w 0x84c02780070c9e 0x294245800101de 0x86405181bf02ae 0x1be40c18069028a))) (q (q (w 0x122c16d87e2806f 0x13b42064043814a 0x83c0bc404f81de 0x10c133804f0df6) (w 0x8ac00382810662 0xabc159829d059e 0x65c14580630532 0xdc052848b05b6)) (q (w 0x13f408082128087 0x95c24182190102 0x48c09982b90682 0x674185813f03e2) (w 0x122c16d819700c6 0x29402181c503da 0x8ac26d824c8087 0xa4c027c0a50ade))))))) (q (q (q (q (q (q (w 0x122c1ee8561030a 0xa5c2b04063814a 0x18e052848b00c6 0x126410a81b10f65) (w 0x9340018803003a 0x122c2068001054a 0xa5c05c8295006e 0x10c03184530186)) (q (w 0x71c0528237038a 0xb84027401d8916 0x74031829905ca 0xa0404486ec809f) (w 0x54c0d488bf0ed2 0xa7405c88190456 0x122c14987570566 0x114c0618037014a))) (q (q (w 0x740218063031e 0x6440ed401d809e 0xfc407240378016 0x13e00083f48087) (w 0x96412e82610f0d 0x1a6191809680c7 0x1ae1f2833d0d5d 0x4ba024c0490ba9)) (q (w 0x437c407f8002 0x2061e882b48003 0xe0408e815f0c7d 0x294020867e8107) (w 0x1060be848b0516 0xb4204bc3ef0315 0x29c35740a387e6 0x21604284fc8173)))) (q (q (q (w 0xc3a061c1350121 0xc9c40a40e587e6 0xbe09b802e8203 0x16f2087c48703c9) (w 0x4762ea85e3066e 0x70a091c06f075d 0x4be38a85750a6e 0x4be09783950bf5)) (q (w 0x6d439a82ff0b41 0x17640978165035a 0x1842ee88d70bbe 0x1f6420a81050242) (w 0x10dc21d84df0882 0x7c27d84170866 0xfc42eb80ef07de 0x540fb8213002e))) (q (q (w 0x18610c80050026 0x12c090827b0691 0x13ec0308434825f 0xfbc00e8015002e) (w 0x14009801503ee 0x45c31d81a48027 0x8c01b8348802b 0x14090812f0096)) (q (w 0x114400a4017826e 0xb4c00b827d0bc6 0x230400f80ef003a 0x1fc10c8213043e) (w 0xfbc1f885d709a6 0x4c00183b30b9e 0x1fc0a4879509f6 0x17541f885d709a6))))) (q (q (q (q (w 0xfc443840138432 0x177408b844c802b 0x414143852d0b36 0x274029833b082a) (w 0x23f40da8201040a 0x235c00f84fb1072 0x5d400e82f3027a 0xfbc04484170292)) (q (w 0x4c031816507e2 0x5e10c80150426 0x1242ec83950bad 0x34054801700ea) (w 0xbcc109801d00c6 0x52400a85e302ea 0xfbc07780030432 0x4c11683f1003e))) (q (q (w 0x4e05282668007 0x561da84f9099d 0xff417a82ef1039 0x4e40c88195002a) (w 0xa1c29a8659042e 0x6d410c85d50bb6 0x86414385d4802f 0x14dc33a81b5006f)) (q (w 0xfc41f9804f0ac6 0x76400b867480a7 0xff417e881d0b42 0x176c1f9804f00a6) (w 0xdc33a401787e2 0x5201bc5630a6e 0x1dd2029c191032a 0x1efc3ba406184de)))) (q (q (q (w 0xeec2de805300c2 0x133c1da85db0bb2 0x5e1f883f3002e 0xfc402782170ce9) (w 0x87433a405387e6 0xfc402780530272 0x9c42de405387e6 0x1b7c23083bb002a)) (q (w 0x14d43408659092a 0xa1c2ed85d90a66 0x14c0d385df103a 0x561f885db07e6) (w 0x14e2ea82190ce9 0xfc41f9804f002a 0x14e029804e802b 0x5bc32680e30259))) (q (q (w 0x51410e82170272 0x173c27d86750476 0x14c02785df0376 0xfcc1f88017002a) (w 0x7e401f40159166 0x5c27d814504f2 0x20240718650807f 0x14c01f813880a7)) (q (w 0xfc41f9804f043a 0x12f432b84e4807f 0xb9c382846105ea 0x1e540e98379108e) (w 0x173c0dc85a1043a 0x215400b84fb007e 0x178c1f885db07e6 0xfe10c85d5002a)))))) (q (q (q (q (q (w 0x91c10b88070ba5 0x14dc141821d0486 0x6ec36f85cf0ac6 0x8642ea803f0bbe) (w 0xfcc42a801709f6 0x542f183f10bb6 0x5ac3b78704807f 0x13c01f867480a7)) (q (w 0x14ba01fc3f107e6 0xa1c25e84610e7a 0x19d446b8053108e 0xfcc42a8017009e) (w 0x542f183f10bb6 0xdc36f4017807e 0x215401f80170bbe 0xfcc02785db002a))) (q (q (w 0x84075401587e2 0x87c33a40178156 0xfc41f9804f006f 0xfc41118474807f) (w 0x5601f8831002a 0x1a1a01fc4d50635 0x10c01581050b96 0x73c0ea843c8057)) (q (w 0x1b4365402b8056 0x13e00a837d0d62 0x13c20785b900d9 0xc94082804f802a) (w 0xfc2e8402b8056 0xac08a81070432 0x54015811503be 0x8a418d402b820a)))) (q (q (q (w 0x89c015403f8fb2 0x27c47f83668057 0x5a42e84053802a 0xe14055802480c3) (w 0x18e17f8904804b 0x11d42f5822f0ecd 0x104a03ac02b002a 0x41400a80750cde)) (q (w 0x10e021804880eb 0x10541c080898212 0x1d6015810500ea 0x1d404ec38708e9) (w 0xa7c349409f8056 0x13402582990272 0x3ae48380728153 0x5c063809b0152))) (q (q (w 0x4640558021013e 0x5403a84750bd6 0x165a03ac02b020a 0x1f6204fc105002a) (w 0x27c08c8415045e 0x27e0158105002a 0x10543ec802301d5 0x5404f84750092)) (q (w 0x54204fc02b020a 0xa7c01182c103ea 0x10541ec87d90e4e 0x41400a84750092) (w 0x8e03a80050056 0x10543ec80f30049 0x31c04d80a8804b 0x9408c8021002e))))) (q (q (q (q (w 0x41404f80230156 0x8402940178056 0x5c084810d0156 0xe1c002802b020a) (w 0x4240218474802f 0x103a00bc02b002e 0x46408683810fb2 0xac08280150092)) (q (w 0xdaa011c0170576 0x8423a883506ee 0x54008800d0046 0x122006c0170056) (w 0x222008c10901a2 0x4041b240178056 0x26c20783cb0fb2 0x2ac0638005002a))) (q (q (w 0x3408280170702 0x5c055838100a6 0x160068005020a 0xac00a853f08e9) (w 0x1423a8387000a 0x35c1d640058056 0x22006c0150656 0x1400a800d0762)) (q (w 0x1db2006c02b0bd6 0x58c26a85d1015a 0x54004876701b6 0xac2f58475000a) (w 0x18ac1d24017801a 0x5c05380950ece 0x17ac23a800d07a6 0x178a006c02b0232)))) (q (q (q (w 0x5419580d70116 0x1c200bc02b0bd6 0xa6409c802902b2 0xb2404c809b1172) (w 0x11c0ad80db007a 0x5c2f1800907aa 0x17ac23a8005020a 0x5e006802b0232)) (q (w 0x46c07f809904e9 0xe8c1b14021808e 0x1cc03882af0042 0x231431582990052) (w 0x54023803d0592 0x4642f58475020a 0x172011c4e30056 0x961e987670052))) (q (q (w 0x9407e81fb0195 0x2404a832b0122 0x11d400281050046 0x138c01581190bd6) (w 0x17ac00680170412 0xc72006c0050056 0x3400a83cb020a 0x5e006802b0086)) (q (w 0xac08480970219 0x103a006c00d002e 0x543588017807e 0x960dd81808047) (w 0xfe05b81b30ce9 0x5406840438056 0x10e0218053820a 0xe040068105002d)))))))) (q (q (q (q (q (q (q (w 0x10c00a8049021a 0x133c1cc40178056 0xbb416285430a9e 0xb8c1f680e88087) (w 0x22038c29705be 0x1ac057809b0236 0x41400a80710532 0x2b408c85eb000a)) (q (w 0xc42035c02b08ea 0x2340748297029e 0x10c2ee800100d6 0x342ec82f509c6) (w 0xc6400b82af0536 0x15f4188406b86aa 0x1d60748309052e 0x22631f808d0ea1))) (q (q (w 0x162203ac0750001 0xb142a1854f0f22 0x11c03a85dd05da 0x178c1f080890012) (w 0xc641aa821b00d6 0x4642f582f5020a 0x1414d800d0bb2 0xac00b8475055e)) (q (w 0x1ac1c3836680d7 0x5c23a8015015a 0xac04e406b8056 0xd7c26a801280eb) (w 0x11d403585d1014e 0x3a2009c0170056 0xc4414b8071011a 0x4c1b38001029e)))) (q (q (q (w 0x17ac23a8105002a 0xac0068075055e 0x1b5c2ed4001802e 0x179c2ef4013858a) (w 0x153c2c98013072e 0xbb4021854302d2 0x178c12380010bba 0x342ec85d305ea)) (q (w 0x1ac2e8829b002e 0x13541c380f08003 0xf84009c02b08ea 0xabc03585d10002) (w 0x601580170bd6 0x10e01580170139 0x1ae00a811306c5 0x1aa038c0150e9d))) (q (q (w 0x1c4030406b89aa 0x21d2030c02b08ea 0x91c2ef84cf0a1a 0x64c08080130bc6) (w 0x1c42e8800d0bb2 0xc642e9806108ea 0xac00b804306c6 0x17440358001002a)) (q (w 0x11d4000804300e2 0xdaa030c02b002e 0x40218061014e 0xac00b8475002a) (w 0x732000c02b0baa 0x2344614017802a 0x2541bd83670532 0x82021c015014e))))) (q (q (q (q (w 0x11c03c80730072 0x19433686748043 0x3e4100827500ee 0x541b3808d011e) (w 0x1c0008005020a 0xe1c0158095014e 0xf8414c804d001e 0x1e00a837b001a)) (q (w 0x10a030c3850749 0x4140308007070e 0x18fa003c095014e 0xe0404187cd0522) (w 0xac08280070232 0x29c0d780a7000a 0x41400b40078056 0xdc00740438002))) (q (q (w 0x64407a4037801a 0xe40398077004e 0x408280fb0066 0x1c0048047001a) (w 0x10c08c85eb000a 0x82019c0370056 0x2b406085d10026 0x240068001020a)) (q (w 0xdc08c8005000e 0xac02185eb0066 0x9c0ac80788027 0x66409580768043) (w 0x843c8813904ea 0x4c1b5829d0532 0x11c00a8001020a 0x46400280070012)))) (q (q (q (w 0xcc04d8099006e 0x4e01580430bd6 0x4e414c819502f5 0x1cc03b80270052) (w 0x26c009814b0072 0x11c01b80330132 0x10c2f581190012 0x34002802b020a)) (q (w 0x1e1c380070002 0x4003801708e9 0x231a000c02b020a 0x240148269007a) (w 0x58436380b90ece 0x5406e806f0246 0x17ac23a8005020a 0x1e000802b0232))) (q (q (w 0x11c006c00f01fd 0x4e000810501b2 0x2cc06a80950185 0x11d400080050012) (w 0x10200bc02b0bd6 0xa2c01e8073060e 0x98412e8139004e 0x11d4082801304ca)) (q (w 0x5f408c8047000e 0x401585eb002e 0x26c00784d08027 0x400384750026) (w 0x4e01585eb002e 0x18ac14c829d0199 0x41403c82eb02ba 0x4e401384d10136)))))) (q (q (q (q (q (w 0x3c0a5826104ba 0x5c02380d9000e 0x46423a80010bd6 0x22ac2ff40218056) (w 0x15042a181bb0b26 0x11f401082f5103e 0x4c2ee85d90bbe 0x90c028805b0b9e)) (q (w 0x52c13285e304c2 0x3640038045001e 0x408c8017008e 0x1e2010c02b0bd6) (w 0x9c010830703b2 0x98412e809b0272 0x414007814b09a2 0x406c800708ea))) (q (q (w 0x4642f58017008e 0x97407c40218056 0x15ec2f140298132 0x52c1218265099e) (w 0x76417a85df001e 0x9c3448073036a 0x1c0b8803b0272 0x11c01480130bba)) (q (w 0x17ac00b80d90232 0x414000802b08ea 0x9c16680728067 0x4e4130800c806f) (w 0xcc010803d006e 0x36402380130052 0x40828007002e 0xac08c85eb08ea)))) (q (q (q (w 0x2406c88b6800f 0x414025826101a6 0x17ac23a8001000a 0x19d2006c02b0232) (w 0xa409c80070436 0xac23a85eb01b2 0x1e00681050002 0x4e4013815905e1)) (q (w 0x29c04a802901f6 0x414003800901aa 0x17ac23a8001000a 0x1e006802b0232) (w 0xa6409c81e700d1 0x29c04a83a5004e 0x24315805d01aa 0x340038047009a))) (q (q (w 0x41423a85eb0232 0x1600080050056 0x41400a80bb0021 0x12003c02b000a) (w 0x36015803f00a6 0x104c35e80cf0045 0x3408680150702 0x400280070b62)) (q (w 0xada000c02b020a 0x163b781d1052a 0x175a003c0150bad 0x176c00a85b106e2) (w 0xaf42208632801b 0x134c003401181e2 0xc0408212800f 0x1c7c2d040038432))))) (q (q (q (q (w 0x14cc20a86810242 0x177c31d87790192 0x84c00f820f003a 0x3bc2f182190baa) (w 0x14742e983ef00fe 0x34003836f002a 0xe03f80028027 0xc00bc0150a39)) (q (w 0xe003800d0026 0x12409c81d30191 0x1fc27d8219042e 0x10540368295000e) (w 0xdbc00f8003020a 0xe00a851d001a 0x62410682b10021 0x1e540a383a10c66))) (q (q (w 0x1472006c4fb043a 0x173a009c015042e 0x167c3a984170a12 0x91c141852d0b36) (w 0x175c28e8395045a 0xb4c2ef85e30baa 0xfd407780130272 0x5422788750bb2)) (q (w 0x6aa009c00700fe 0x43c0f14021886e 0xa1c3bc81b50ba6 0x4442b185bd0a6e) (w 0xc17782f503d2 0x8742eb83ef0bb6 0x50a001c5e3002a 0x173c2de85d3062e)))) (q (q (q (w 0x126c12982470b42 0x14dc34082830602 0x177c0f485630aba 0x342f18003103a) (w 0x21d41f785db0f12 0x147422780150bae 0x1c00a80130baa 0x5428385d68007)) (q (w 0xe24017800a801b 0x3240258415071e 0x12400f800d05de 0xc08284750212) (w 0x5a001c00700fe 0xa32001c0030432 0x16c2003c26b017e 0x5442040038006))) (q (q (w 0x2e37980038006 0x362e780030995 0xff2009c0030df1 0x13f200ac2f7077e) (w 0xc5414140178006 0x6ec44b849a803f 0xc1c1877c8047 0x461018010804f)) (q (w 0x1d5c14c81290541 0x65c00481490306 0x9dc00c82c70596 0x122c052821d0546) (w 0x40c10187048033 0x92425e801e8053 0x7e123806f01ca 0x49c20785b90d6d))))))) (q (q (q (q (q (q (w 0x12a4189402b8006 0x12017c729077a 0x1ada002c06f031a 0xc01581e1071e) (w 0xce00080e68057 0x5dc31d40378ba2 0x10f201cc5e308c2 0xee112843b061a)) (q (w 0x4c26a80071045 0xf60de88e0800f 0x19542de820b0b42 0x174c2ef881d0bc6) (w 0x4c00385dd0006 0x121c01d40078bb6 0x1e10c85d1000e 0xc6125888f0061))) (q (q (w 0x51c12d82e5109d 0x107c15e88230512 0x864092803109fa 0xc26a8013000e) (w 0x177c40e86548063 0x178c01e85de8077 0x12fa01ec0030b42 0x47c01e403f851e)) (q (w 0x174c2f1803b0b7a 0x4c2ee80070062 0xc20640078bb6 0xee00181ee8063) (w 0x8d201ec0031065 0xc36840418006 0x11600181ea8087 0x6a023c00301bd)))) (q (q (q (w 0xc068401b8006 0x13600180848097 0x1a001c0030245 0xcbc0e5405189ea) (w 0x135c26a85d70442 0x4c003805103ae 0x21b42288642800f 0x19ac2e740518b9e)) (q (w 0x16e0cf864280a7 0x11a02ec19f0aed 0xc842e74047833e 0x9e0cf802680c3) (w 0x175a028c19f00a1 0xcc00340658002 0x42003c2190ba2 0x24142ec851d09aa))) (q (q (w 0x174c10c845110da 0x168417f80130bba 0x3b400380610bbe 0x6f41dc4061800e) (w 0x208a015c02b0b42 0x12c2d081bd00a6 0x176408b870d0b7a 0x18ec2ef85dd0056)) (q (w 0x6f4006402b8bc6 0x177c2f1802b0ec6 0x4c1fb85d30bba 0x10f2015c00700c2) (w 0x13d40eb84d505a6 0x1e00380130056 0x1742015c2bf005d 0x12a003c219000e))))) (q (q (q (q (w 0x22540b9402f8242 0xe6c29a84610cb2 0x1ed412d405390f6 0x177c029824304e6) (w 0x1c029c5d50bb6 0x186019800d09aa 0x1532034c0070ba9 0x7c161836f11b2)) (q (w 0x133c04382ad082e 0x21d431d875b076a 0x135400985e3048e 0x175c2e9806900c2) (w 0x176c2ef820709ae 0x942f1401f8066 0x7c403485df0bba 0x135426b85d706fe))) (q (q (w 0x4c006801f0ba6 0x960148328803f 0x1c2a00fc169003d 0x7c2e8402986de) (w 0x9e22080268067 0xdcc1ba814d0421 0x14a416a855100c3 0x82035c2fb0c66)) (q (w 0xa6c232843100c2 0x1ac2ec82ed0d46 0x166c2d881a30276 0x87c013862d0ce6) (w 0xa142f188711096 0xbec00681670376 0x1a42ef85db0bba 0x1c07180330ba6)))) (q (q (q (w 0x14c2f140218026 0x177c2ed85dd050a 0x8400685d30baa 0x4e2010c0070026) (w 0x178c16182170eee 0x16f4036802b073e 0x198411984ab0bb2 0xcc43d852d0a4a)) (q (w 0x11c409c402b91ce 0x90c062821707ae 0x1e0c01d85d30056 0x1c1bf821d0916) (w 0x1a401784d30bae 0xc7c021402b8066 0x1adc2b78835060a 0x59c2ee403b8042))) (q (q (w 0x16f2021c1bb0b2a 0x174c4738043048a 0xac07180270076 0x175c006802f00d2) (w 0x1772013c02109a6 0x94431686410026 0x163422880690ba6 0x9e0068007004e)) (q (w 0xc200cc0190039 0x3242f186a905ea 0x21ec29986810bba 0x7c406280690376) (w 0xcc0138019000e 0x31200ec021001a 0xae003824304e6 0x1654020807b0a05)))))) (q (q (q (q (q (w 0x15c02c81670462 0x14942e9805b0bba 0x6ec43d852d0c5a 0xe3c35b802b00d2) (w 0xcc00c802f003a 0xee0138021001a 0x1a4128862d00a1 0xcc01380190076)) (q (w 0xaa01dc00d0042 0xae00380c507ae 0xac2e988e70085 0x1a4017801d071e) (w 0x8401980190076 0x177200ec00d004e 0x174c2ec85a100c6 0x1a40dd801d08a2))) (q (q (w 0xcc01380190076 0x662ef8021001a 0x66a00ec4d300c9 0x87c02440218096) (w 0x7c00c85d1000e 0x1c10f8474804f 0x8400f80190ba2 0x17440828007004e)) (q (w 0x1e005801f0032 0x97c0034019845a 0x860708006803f 0x1a013c0dd000d) (w 0x98c003402b827a 0xee0ba80068067 0x1a020c23d000d 0xd400340438162)))) (q (q (q (w 0x12e02e8006806b 0x1a022c045000d 0x641ca4047808e 0x14616e80068033) (w 0x1a02bc2e9000d 0xb4003405980be 0x16e0b68006805b 0x122003c04d000d)) (q (w 0x13a017c109005e 0x12603385db0ec6 0x45c02a846f0b42 0x1362ee800d0bb2) (w 0x13e0dd82530b15 0xbd421b82410add 0x1561bf849b0926 0x85c27c80330271))) (q (q (w 0x1b7c36e83b508c2 0x8642ea85630b06 0x8642ea800d068e 0xce33a821d0bbe) (w 0x207401980230bc5 0x175400985dd0bb6 0x342ef86750432 0x4e400f827e8047)) (q (w 0x23bc02a401f80b2 0x7c2f1846310e2 0x175400985dd043a 0x19d400685df0432) (w 0x7600e800b0046 0x42011c3c107b5 0x1143d74011803a 0x14a019c26d0146))))) (q (q (q (q (w 0x9600e800d004a 0x18ec2ef88ef0db9 0xa42de4045801a 0xcc01080270036) (w 0x1f4127401b80de 0x239444e839906ea 0x6c2ec84cf022e 0x14d43308659002a)) (q (w 0x72c0da82870a5a 0x7401285e3008a 0x17542ed84750026 0x50200ac51d0b62) (w 0xc0c31d85df11de 0x3c2f1803105ea 0x14741bf800503e2 0x175401b800d003a))) (q (q (w 0x5600980150037 0x16c028835709c1 0xa9c02081890206 0x14a012c01d0056) (w 0x11d400e800d0016 0x176c00580448053 0x11d401485d50bc6 0x90c2c540298026)) (q (w 0x242b7803505ea 0x1c0028043001e 0x942f184630376 0x7400585df0bba) (w 0x542ea800d0002 0x12a000c0290026 0xac0068057016a 0x24c0854025803a)))) (q (q (q (w 0x139c05081c106de 0x164c01d83c30062 0x2f417a82ab05f2 0x13c297814901ee) (w 0x16f408e800904a6 0x642ec80270042 0x7c2f1863b0192 0x177400685df043a)) (q (w 0xbc005801d000e 0x4c00a80250052 0x42eb85b10baa 0x112c0d086a88003) (w 0x9cc008800e800f 0x4016888b003a 0x4c401f873e8013 0x9540db85930872))) (q (q (w 0x1d6c200855b030e 0xdbc1e088170dea 0x1bc013803d0b7a 0x410c80470066) (w 0x178c2ee801d001a 0x4617d80130012 0x166c34080070099 0x128c2ac855d0ce6)) (q (w 0x400885d9022e 0x242f185dd001a 0x86428e82fb0026 0x21b40e440078002) (w 0x12400785d908a2 0x121c2ef800d000a 0x14742ed801d002e 0x178c01c85df000e))))))))) (q (q (w 0x4c00482190bba 0xdc0008017090e 0xa000c0010432 0xe013801d03fa) (w 0x1600e80530019 0x16f4001885507d5 0x178c31d80230a3a 0x175400685df000a)) (q (w 0x2c00985dd0bb6 0x1610f80008007 0xe00280370006 0x1400180130035) (w 0xc11380008007 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h39 h59 h79 h92 h95 h115 h124 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2568496 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u92 (R u82 Z1325 82) 92),(R Z2461 u64 64),Z4074⟩,⟨(R u65 Z440 65),(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z2804 u114 114),(R u65 Z440 65)⟩,⟨Z722,Z2031,Z3323,Z722⟩,⟨(R Z1072 u81 81),Z2256,Z3831,(R Z1072 u81 81)⟩⟩,⟨⟨Z172,(R u124 (R u92 Z1433 92) 124),(R u115 Z2623 115),Z172⟩,⟨Z512,(R u115 Z1782 115),(R Z2909 u128 128),Z512⟩,⟨Z818,Z2093,Z3543,Z818⟩,⟨Z1132,Z2303,(R (R Z3897 u15 15) u79 79),Z1132⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1499 u95 95) u125 125),(R u124 (R u115 Z2681 115) 124),(R u65 Z238 65)⟩,⟨Z593,Z1850,(R u124 Z2992 124),Z593⟩,⟨(R u115 Z953 115),(R u98 Z2152 98),Z3680,(R u115 Z953 115)⟩,⟨Z1200,Z2345,Z3945,Z1200⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1534,Z2753,(R (R Z350 u79 79) u103 103)⟩,⟨Z664,(R u98 Z1943 98),(R (R u124 (R Z3118 u123 123) 124) u128 128),Z664⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2214,Z3763,(R u92 (R u82 Z1011 82) 92)⟩,⟨Z1235,Z2374,(R (R Z3978 u15 15) u79 79),Z1235⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u59 Z1356 59),Z2470,Z4119⟩,⟨(R u65 Z447 65),(R u92 Z1644 92),(R u127 Z2841 127),(R u65 Z447 65)⟩,⟨Z789,Z2054,Z3337,Z789⟩,⟨(R u82 Z1103 82),(R u124 Z2261 124),Z3854,(R u82 Z1103 82)⟩⟩,⟨⟨Z185,(R u124 (R u92 Z1440 92) 124),(R u115 Z2633 115),Z185⟩,⟨Z546,(R u34 Z1810 34),(R u59 Z2916 59),Z546⟩,⟨(R Z825 u79 79),Z2102,Z3596,(R Z825 u79 79)⟩,⟨Z1156,Z2315,Z3913,Z1156⟩⟩,⟨⟨Z276,Z1507,(R (R Z2721 u55 55) u61 61),Z276⟩,⟨Z618,Z1887,Z2998,Z618⟩,⟨(R u115 Z963 115),(R u98 Z2161 98),Z3697,(R u115 Z963 115)⟩,⟨Z1212,Z2358,Z3956,Z1212⟩⟩,⟨⟨Z381,Z1540,Z2781,Z381⟩,⟨(R Z670 u79 79),(R u98 Z1950 98),(R (R Z3200 u61 61) u64 64),(R Z670 u79 79)⟩,⟨(R Z1044 u17 17),(R Z2220 u123 123),Z3794,(R Z1044 u17 17)⟩,⟨Z1268,Z2378,Z4034,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u92 Z1375 92),(R Z2485 u128 128),Z4129⟩,⟨Z455,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2880 u55 55) u64 64),Z455⟩,⟨Z793,(R Z2058 u103 103),Z3439,Z793⟩,⟨(R u82 Z1113 82),Z2267,Z3873,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1469 u31 31) u61 61),(R (R u115 Z2644 115) u123 123),(R u1 Z211 1)⟩,⟨Z558,(R u98 Z1827 98),Z2948,Z558⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2112 u97 97),Z3616,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1180 u95 95),(R Z2326 u125 125),(R (R Z3919 u15 15) u79 79),(R Z1180 u95 95)⟩⟩,⟨⟨Z300,Z1515,Z2730,Z300⟩,⟨Z637,(R (R Z1901 u97 97) u103 103),(R Z3016 u114 114),Z637⟩,⟨(R u18 Z986 18),(R u59 Z2184 59),Z3738,(R u18 Z986 18)⟩,⟨Z1223,Z2363,(R (R Z3964 u15 15) u79 79),Z1223⟩⟩,⟨⟨Z400,Z1546,Z2788,Z400⟩,⟨Z713,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3223,Z713⟩,⟨Z1057,Z2230,Z3806,Z1057⟩,⟨Z1280,(R u127 Z2414 127),Z4049,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u124 (R u92 Z1427 92) 124),(R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51),Z4140⟩,⟨Z497,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2898,Z497⟩,⟨Z797,Z2064,Z3536,Z797⟩,⟨(R u82 Z1120 82),(R (R Z2297 u47 47) u61 61),Z3879,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1479,(R (R (R Z2671 u50 50) u51 51) u60 60),(R u65 Z231 65)⟩,⟨(R Z563 u79 79),(R u98 Z1837 98),(R (R Z2961 u123 123) u125 125),(R Z563 u79 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2125 34),Z3620,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1190,Z2332,Z3935,Z1190⟩⟩,⟨⟨(R u39 Z319 39),Z1529,(R Z2748 u125 125),(R u39 Z319 39)⟩,⟨Z652,(R u98 Z1936 98),(R u124 Z3111 124),Z652⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2201,Z3758,(R u92 (R u82 Z1007 82) 92)⟩,⟨Z1227,Z2368,(R (R Z3971 u15 15) u79 79),Z1227⟩⟩,⟨⟨Z405,Z1550,Z2795,Z405⟩,⟨Z718,(R u39 Z2014 39),(R (R Z3227 u125 125) u128 128),Z718⟩,⟨Z1064,(R u124 Z2252 124),Z3826,Z1064⟩,⟨(R u92 (R u82 Z1316 82) 92),(R (R Z2456 u47 47) u64 64),Z4061,(R u92 (R u82 Z1316 82) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u92 (R u82 Z1328 82) 92),Z2462,Z4075⟩,⟨(R u65 Z441 65),(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z2805 u114 114),(R u65 Z441 65)⟩,⟨Z723,Z2051,Z3327,Z723⟩,⟨(R Z1074 u81 81),(R u124 Z2257 124),Z3832,(R Z1074 u81 81)⟩⟩,⟨⟨Z174,(R u124 (R u92 Z1436 92) 124),(R u115 Z2624 115),Z174⟩,⟨Z520,(R u115 Z1792 115),(R Z2910 u128 128),Z520⟩,⟨Z821,Z2094,Z3579,Z821⟩,⟨(R (R Z1151 u31 31) u55 55),Z2307,Z3900,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),Z1500,(R u124 (R u115 Z2682 115) 124),(R u65 Z239 65)⟩,⟨(R u92 Z594 92),Z1852,(R u124 Z2994 124),(R u92 Z594 92)⟩,⟨Z960,(R u98 Z2154 98),Z3682,Z960⟩,⟨Z1202,Z2348,Z3946,Z1202⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1535,Z2755,(R (R Z351 u79 79) u103 103)⟩,⟨(R Z666 u79 79),(R u98 Z1944 98),Z3177,(R Z666 u79 79)⟩,⟨(R u82 Z1012 82),(R Z2217 u123 123),Z3764,(R u82 Z1012 82)⟩,⟨Z1262,Z2375,(R (R Z3980 u15 15) u79 79),Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1362 u28 28) u31 31),Z2474,Z4123⟩,⟨(R u65 Z449 65),(R u92 Z1649 92),(R u127 (R u115 Z2843 115) 127),(R u65 Z449 65)⟩,⟨Z790,Z2055,Z3339,Z790⟩,⟨(R u82 Z1107 82),Z2262,Z3861,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u92 Z1441 92),(R u115 Z2636 115),(R Z190 u66 66)⟩,⟨Z547,(R u34 Z1811 34),(R u59 Z2928 59),Z547⟩,⟨(R Z826 u79 79),Z2103,Z3613,(R Z826 u79 79)⟩,⟨Z1167,(R Z2323 u125 125),Z3914,Z1167⟩⟩,⟨⟨Z287,Z1509,(R (R Z2724 u55 55) u61 61),Z287⟩,⟨Z625,Z1898,Z3001,Z625⟩,⟨(R Z964 u81 81),(R u98 Z2163 98),Z3703,(R Z964 u81 81)⟩,⟨Z1216,Z2359,Z3957,Z1216⟩⟩,⟨⟨Z383,Z1541,Z2782,Z383⟩,⟨Z671,Z1955,(R (R Z3201 u61 61) u64 64),Z671⟩,⟨Z1051,(R Z2221 u123 123),Z3800,Z1051⟩,⟨Z1273,Z2379,Z4040,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1393 u95 95) u123 123),(R Z2486 u128 128),Z4132⟩,⟨Z471,(R u98 Z1735 98),(R (R Z2881 u55 55) u64 64),Z471⟩,⟨Z794,(R Z2060 u103 103),Z3445,Z794⟩,⟨(R u82 Z1114 82),(R u124 Z2269 124),Z3874,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1470 u31 31) u61 61),(R (R u115 Z2645 115) u123 123),(R u65 Z225 65)⟩,⟨(R Z559 u79 79),(R u98 Z1828 98),Z2958,(R Z559 u79 79)⟩,⟨(R u82 Z906 82),(R Z2114 u97 97),Z3617,(R u82 Z906 82)⟩,⟨(R Z1181 u95 95),(R Z2328 u125 125),Z3923,(R Z1181 u95 95)⟩⟩,⟨⟨(R u39 Z307 39),Z1516,Z2736,(R u39 Z307 39)⟩,⟨(R Z639 u15 15),(R (R Z1904 u97 97) u103 103),(R u63 (R u59 Z3030 59) 63),(R Z639 u15 15)⟩,⟨(R u82 Z997 82),Z2197,Z3739,(R u82 Z997 82)⟩,⟨Z1224,Z2364,(R (R Z3965 u15 15) u79 79),Z1224⟩⟩,⟨⟨Z401,Z1547,Z2789,Z401⟩,⟨Z715,(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z3224 u125 125) u128 128),Z715⟩,⟨Z1058,Z2236,Z3808,Z1058⟩,⟨(R Z1282 u81 81),(R u127 Z2420 127),Z4050,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u92 Z1428 92),(R u115 Z2525 115),Z4158⟩,⟨Z498,Z1746,Z2904,Z498⟩,⟨Z814,Z2065,Z3538,Z814⟩,⟨(R u82 Z1121 82),(R (R Z2299 u47 47) u61 61),Z3881,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1495 u95 95) u125 125),(R u124 (R u115 Z2678 115) 124),(R u65 Z232 65)⟩,⟨Z565,(R u98 Z1838 98),(R (R Z2964 u123 123) u125 125),Z565⟩,⟨Z917,(R u98 Z2145 98),Z3632,Z917⟩,⟨Z1191,Z2333,Z3936,Z1191⟩⟩,⟨⟨Z329,Z1530,(R Z2750 u125 125),Z329⟩,⟨Z653,(R u98 Z1937 98),(R u124 (R u92 Z3112 92) 124),Z653⟩,⟨(R u82 Z1008 82),Z2207,Z3759,(R u82 Z1008 82)⟩,⟨Z1230,Z2369,(R (R Z3972 u15 15) u79 79),Z1230⟩⟩,⟨⟨(R u1 Z423 1),Z1552,Z2799,(R u1 Z423 1)⟩,⟨Z719,(R u39 Z2019 39),(R u127 Z3260 127),Z719⟩,⟨Z1065,Z2253,Z3827,Z1065⟩,⟨(R u82 Z1319 82),(R (R Z2458 u47 47) u64 64),Z4064,(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u92 (R u82 Z1329 82) 92),Z2463,Z4078⟩,⟨(R u65 Z443 65),(R (R Z1630 u31 31) u64 64),(R u127 Z2834 127),(R u65 Z443 65)⟩,⟨Z777,Z2052,Z3328,Z777⟩,⟨Z1076,Z2258,Z3848,Z1076⟩⟩,⟨⟨Z176,(R u124 (R u92 Z1438 92) 124),(R u115 Z2630 115),Z176⟩,⟨Z522,(R (R Z1794 u97 97) u103 103),Z2912,Z522⟩,⟨Z822,Z2096,Z3589,Z822⟩,⟨(R (R Z1153 u31 31) u55 55),Z2309,Z3903,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z244,Z1503,(R u124 Z2690 124),Z244⟩,⟨(R u92 Z597 92),(R u39 Z1866 39),(R u124 Z2995 124),(R u92 Z597 92)⟩,⟨(R u115 Z961 115),(R u98 Z2157 98),Z3684,(R u115 Z961 115)⟩,⟨Z1210,Z2356,Z3951,Z1210⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1536,Z2756,(R (R Z352 u79 79) u103 103)⟩,⟨(R Z667 u79 79),(R u98 Z1948 98),(R (R Z3198 u61 61) u64 64),(R Z667 u79 79)⟩,⟨Z1023,Z2218,Z3773,Z1023⟩,⟨Z1265,Z2376,Z4019,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u92 Z1369 92),(R Z2482 u128 128),Z4124⟩,⟨(R u65 Z450 65),(R (R Z1656 u95 95) u128 128),(R u127 Z2847 127),(R u65 Z450 65)⟩,⟨Z791,Z2056,Z3341,Z791⟩,⟨(R u82 Z1108 82),(R u124 Z2265 124),Z3866,(R u82 Z1108 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1447,(R (R u115 Z2641 115) u123 123),(R Z191 u66 66)⟩,⟨Z548,(R u34 Z1813 34),Z2946,Z548⟩,⟨(R Z827 u79 79),Z2106,Z3614,(R Z827 u79 79)⟩,⟨(R Z1177 u95 95),Z2324,Z3917,(R Z1177 u95 95)⟩⟩,⟨⟨Z288,Z1510,(R (R Z2726 u55 55) u61 61),Z288⟩,⟨Z627,(R (R Z1899 u97 97) u103 103),(R u124 Z3003 124),Z627⟩,⟨(R u18 Z974 18),Z2170,Z3733,(R u18 Z974 18)⟩,⟨Z1218,Z2361,Z3960,Z1218⟩⟩,⟨⟨Z388,Z1542,Z2783,Z388⟩,⟨Z701,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3220,Z701⟩,⟨Z1052,(R Z2222 u123 123),Z3801,Z1052⟩,⟨Z1274,Z2380,Z4041,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u92 Z1423 92),(R Z2487 u128 128),Z4136⟩,⟨Z486,(R u98 Z1736 98),(R (R Z2883 u55 55) u64 64),Z486⟩,⟨Z795,(R Z2061 u103 103),Z3496,Z795⟩,⟨(R u82 Z1115 82),Z2276,Z3875,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1471 u31 31) u61 61),(R (R u115 Z2646 115) u123 123),(R u65 Z226 65)⟩,⟨(R Z560 u79 79),(R u98 Z1829 98),(R (R Z2959 u123 123) u125 125),(R Z560 u79 79)⟩,⟨(R u82 Z907 82),(R Z2115 u97 97),Z3618,(R u82 Z907 82)⟩,⟨Z1182,Z2329,Z3924,Z1182⟩⟩,⟨⟨(R u39 Z310 39),Z1519,Z2739,(R u39 Z310 39)⟩,⟨Z650,Z1905,(R u63 (R u59 Z3031 59) 63),Z650⟩,⟨(R u92 (R u82 Z998 82) 92),Z2198,Z3741,(R u92 (R u82 Z998 82) 92)⟩,⟨Z1225,Z2365,(R (R Z3966 u15 15) u79 79),Z1225⟩⟩,⟨⟨Z402,Z1548,Z2793,Z402⟩,⟨Z716,Z2011,(R (R Z3225 u125 125) u128 128),Z716⟩,⟨Z1059,Z2241,Z3809,Z1059⟩,⟨(R Z1285 u81 81),(R (R Z2430 u79 79) u103 103),Z4056,(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u124 (R u92 Z1429 92) 124),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4161⟩,⟨(R Z509 u66 66),(R u115 Z1780 115),(R Z2906 u128 128),(R Z509 u66 66)⟩,⟨Z816,(R Z2088 u33 33),Z3540,Z816⟩,⟨Z1126,(R (R Z2300 u47 47) u61 61),Z3895,Z1126⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1496 u95 95) u125 125),(R u115 Z2679 115),(R u65 Z233 65)⟩,⟨(R Z588 u28 28),(R u98 Z1839 98),Z2965,(R Z588 u28 28)⟩,⟨(R u115 Z950 115),(R u98 Z2148 98),Z3633,(R u115 Z950 115)⟩,⟨Z1192,Z2339,(R (R Z3940 u15 15) u79 79),Z1192⟩⟩,⟨⟨Z332,Z1532,(R Z2751 u125 125),Z332⟩,⟨Z654,(R u98 Z1938 98),(R u124 (R u92 Z3113 92) 124),Z654⟩,⟨(R u82 Z1009 82),Z2209,Z3761,(R u82 Z1009 82)⟩,⟨Z1232,Z2370,(R (R Z3976 u15 15) u79 79),Z1232⟩⟩,⟨⟨(R u1 Z424 1),Z1606,(R Z2801 u114 114),(R u1 Z424 1)⟩,⟨Z720,(R u39 Z2020 39),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z720⟩,⟨Z1069,Z2254,Z3829,Z1069⟩,⟨(R u82 Z1322 82),(R (R Z2459 u47 47) u64 64),Z4069,(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1341,Z2466,Z4114⟩,⟨(R u65 Z446 65),(R (R (R Z1631 u28 28) u31 31) u64 64),(R u127 (R u115 Z2837 115) 127),(R u65 Z446 65)⟩,⟨Z788,Z2053,Z3335,Z788⟩,⟨(R u18 Z1087 18),(R u124 Z2259 124),Z3849,(R u18 Z1087 18)⟩⟩,⟨⟨Z184,(R u124 (R u92 Z1439 92) 124),(R u115 Z2632 115),Z184⟩,⟨Z542,Z1799,(R u59 Z2915 59),Z542⟩,⟨Z823,Z2100,Z3595,Z823⟩,⟨(R (R Z1154 u31 31) u55 55),Z2313,Z3909,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z275,Z1504,(R u124 Z2691 124),Z275⟩,⟨Z613,Z1886,Z2997,Z613⟩,⟨(R u115 Z962 115),(R u98 Z2160 98),Z3686,(R u115 Z962 115)⟩,⟨Z1211,Z2357,Z3952,Z1211⟩⟩,⟨⟨Z353,Z1539,Z2761,Z353⟩,⟨(R Z668 u79 79),(R u98 Z1949 98),(R (R Z3199 u61 61) u64 64),(R Z668 u79 79)⟩,⟨Z1038,(R Z2219 u123 123),Z3774,Z1038⟩,⟨Z1267,Z2377,Z4030,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u92 Z1370 92),(R Z2484 u128 128),Z4128⟩,⟨(R u65 Z452 65),(R u34 Z1720 34),(R u127 (R u115 Z2850 115) 127),(R u65 Z452 65)⟩,⟨Z792,Z2057,Z3434,Z792⟩,⟨(R u82 Z1109 82),(R u124 Z2266 124),Z3868,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1455,(R (R u115 Z2642 115) u123 123),(R u1 Z205 1)⟩,⟨Z554,(R u98 Z1826 98),Z2947,Z554⟩,⟨(R Z828 u79 79),Z2109,Z3615,(R Z828 u79 79)⟩,⟨(R Z1179 u95 95),(R Z2325 u125 125),Z3918,(R Z1179 u95 95)⟩⟩,⟨⟨Z293,Z1513,Z2729,Z293⟩,⟨Z628,(R (R Z1900 u97 97) u103 103),(R u124 Z3004 124),Z628⟩,⟨(R u18 Z983 18),(R u59 Z2173 59),Z3735,(R u18 Z983 18)⟩,⟨Z1222,Z2362,(R (R Z3963 u15 15) u79 79),Z1222⟩⟩,⟨⟨Z392,Z1545,Z2787,Z392⟩,⟨Z707,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3222,Z707⟩,⟨Z1053,Z2223,Z3803,Z1053⟩,⟨Z1277,(R u127 Z2411 127),Z4045,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u124 (R u92 Z1424 92) 124),Z2488,Z4137⟩,⟨Z489,(R u98 Z1739 98),(R (R Z2884 u55 55) u64 64),Z489⟩,⟨Z796,(R Z2062 u103 103),Z3525,Z796⟩,⟨(R u82 Z1119 82),Z2283,Z3877,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1478,Z2647,(R u65 Z227 65)⟩,⟨(R Z561 u79 79),(R u98 Z1836 98),(R (R Z2960 u123 123) u125 125),(R Z561 u79 79)⟩,⟨(R u82 Z910 82),(R u34 Z2119 34),Z3619,(R u82 Z910 82)⟩,⟨Z1189,Z2331,Z3930,Z1189⟩⟩,⟨⟨(R u39 Z316 39),Z1528,(R Z2747 u125 125),(R u39 Z316 39)⟩,⟨Z651,(R u98 Z1932 98),(R u63 (R u59 Z3037 59) 63),Z651⟩,⟨(R u82 Z1000 82),Z2200,Z3756,(R u82 Z1000 82)⟩,⟨Z1226,Z2367,(R (R Z3970 u15 15) u79 79),Z1226⟩⟩,⟨⟨Z403,Z1549,Z2794,Z403⟩,⟨Z717,(R u39 Z2013 39),(R (R Z3226 u125 125) u128 128),Z717⟩,⟨Z1063,Z2250,Z3823,Z1063⟩,⟨(R Z1286 u81 81),Z2435,Z4060,(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨Z139,(R u124 (R u92 Z1430 92) 124),(R u115 Z2621 115),Z4164⟩,⟨(R Z510 u66 66),Z1781,(R Z2907 u128 128),(R Z510 u66 66)⟩,⟨Z817,Z2091,Z3542,Z817⟩,⟨Z1129,(R (R Z2302 u47 47) u61 61),Z3896,Z1129⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1497 u95 95) u125 125),(R u115 Z2680 115),(R u65 Z237 65)⟩,⟨(R Z590 u28 28),(R u98 Z1841 98),(R (R Z2989 u50 50) u60 60),(R Z590 u28 28)⟩,⟨(R u115 Z952 115),(R u98 Z2151 98),Z3639,(R u115 Z952 115)⟩,⟨Z1197,Z2343,Z3944,Z1197⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1533,(R Z2752 u125 125),(R (R Z348 u79 79) u103 103)⟩,⟨Z663,(R u98 Z1942 98),(R u124 (R u92 Z3117 92) 124),Z663⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2211,Z3762,(R u92 (R u82 Z1010 82) 92)⟩,⟨Z1233,Z2371,(R (R Z3977 u15 15) u79 79),Z1233⟩⟩,⟨⟨(R u65 Z437 65),Z1620,(R Z2802 u114 114),(R u65 Z437 65)⟩,⟨Z721,(R u39 Z2021 39),Z3321,Z721⟩,⟨(R Z1070 u81 81),(R u124 Z2255 124),Z3830,(R Z1070 u81 81)⟩,⟨(R u82 Z1323 82),(R (R Z2460 u47 47) u64 64),Z4070,(R u82 Z1323 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
