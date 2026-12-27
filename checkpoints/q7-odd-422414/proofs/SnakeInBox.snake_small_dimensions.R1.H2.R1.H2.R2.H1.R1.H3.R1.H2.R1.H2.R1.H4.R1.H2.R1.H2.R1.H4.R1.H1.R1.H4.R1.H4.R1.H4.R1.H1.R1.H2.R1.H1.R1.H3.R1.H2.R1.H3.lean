import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2569788 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3244411) (lf 90119) (lf 90119)) (lf 35736342732825) (lf 103916399599773) (lf 66528037642343)) (node (node (lf 1155085) (lf 131951999451166) (lf 1155085) (lf 1155085)) (lf 1384489) (lf 5436416009) (lf 7718330419)) (node (node (lf 7748434236364146507923) (lf 16241279043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362477585) (lf 1728595) (lf 3326217)) (node (lf 87421711769739) (lf 1396146124410372118) (lf 136904298930391) (lf 3162439))) (node (node (node (lf 4764803079) (lf 15369109520) (lf 4764803079) (lf 4764803079)) (lf 88521223381137) (lf 1499295) (lf 136904835670185)) (node (node (lf 2080514063) (lf 15436374118) (lf 2080514063) (lf 2080514063)) (lf 15637749897) (lf 7181262859) (lf 16712114419)) (node (node (lf 47830836371463) (lf 136354475212896) (lf 47830836371463) (lf 47830836371463)) (lf 1080969475564863656) (lf 6241820755) (lf 3178789)) (node (lf 15944730714125) (lf 66524816023577) (lf 14161633435) (lf 3473751))) (node (node (node (lf 7305658333200028598407) (lf 10201374744) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 811043) (lf 869298094524989600) (lf 129758144315562)) (node (node (lf 82209907429036952849072136) (lf 126456051843126) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1417261) (lf 15906480331) (lf 136905641238745)) (node (node (lf 118209782210711) (lf 133056611369066) (lf 118209782210711) (lf 118209782210711)) (lf 133603213598867) (lf 1540279456911474758) (lf 3506479)) (node (lf 846764701413228684) (lf 136901614182553) (lf 15101198496) (lf 3342691))) (node (node (node (lf 1812062219) (lf 128653330300956) (lf 1812062219) (lf 1812062219)) (lf 1876149) (lf 6912811079) (lf 1657386792527921232)) (node (node (lf 1812127763) (lf 12885450816) (lf 1812127763) (lf 1812127763)) (lf 15906250925) (lf 7583965201) (lf 1933500)) (node (lf 119309428007061) (lf 12148170901) (lf 53332287348809) (lf 3244349)) (node (lf 10805829775) (lf 103916399583387) (lf 1892455) (lf 3482023)))) (node (node (node (node (lf 9518817198302440800262) (lf 3416479) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53330676293661) (lf 12953559221) (lf 108807456308923179341512744)) (node (node (lf 95117487743115) (lf 12215148598) (lf 95117487743115) (lf 95117487743115)) (lf 3288670217) (lf 14027399367) (lf 134706483585203)) (node (node (lf 117108525703317) (lf 15369683030) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446957) (lf 14430150867) (lf 3391763)) (node (lf 102814874558603) (lf 12282290327) (lf 136903762043033) (lf 3342667))) (node (node (node (lf 2617434119) (lf 133050571571216) (lf 2617434119) (lf 2617434119)) (lf 123705863938193) (lf 35737953509409) (lf 9150666052578913616040)) (node (node (lf 122891) (lf 16107462768) (lf 122891) (lf 122891)) (lf 7181017131) (lf 15772246155) (lf 16443662517)) (node (node (lf 87421443301523) (lf 15705350250) (lf 87421443301523) (lf 87421443301523)) (lf 1466419) (lf 6241820693) (lf 3309861)) (node (lf 51131384569883) (lf 136901614297269) (lf 14094516378) (lf 3244381))) (node (node (node (lf 92918464454791) (lf 131951596797976) (lf 92918464454791) (lf 92918464454791)) (lf 1859747) (lf 811075) (lf 16175177963)) (node (node (lf 97316510998665) (lf 136351656640566) (lf 97316510998665) (lf 97316510998665)) (lf 7315234859) (lf 15906480269) (lf 136905574121656)) (node (node (lf 7896026205551422750854) (lf 136355683172466) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1482805) (lf 119311441748167) (lf 3309875)) (node (lf 18144022454295) (lf 1531963) (lf 133606435250403) (lf 3506535))) (node (node (node (lf 5033385995) (lf 10603487262) (lf 5033385995) (lf 5033385995)) (lf 56628540153895) (lf 127008023060679) (lf 132507057856689)) (node (node (lf 5570256915) (lf 15369502784) (lf 5570256915) (lf 5570256915)) (lf 8707709976289488486540) (lf 62128917192721) (lf 3187075)) (node (lf 7969822190145161576596) (lf 16443187381) (lf 66526426882073) (lf 3408193)) (node (lf 1318945) (lf 846779546229620890) (lf 1612345848116068390) (lf 3309941)))) (node (node (node (node (lf 1204363) (lf 86871082516496) (lf 1204363) (lf 1204363)) (lf 53330676293649) (lf 12685058205) (lf 132506789404873)) (node (node (lf 112711552966797) (lf 12886237248) (lf 112711552966797) (lf 112711552966797)) (lf 11879653543) (lf 14564335817) (lf 134156727763122)) (node (node (lf 17044108140563) (lf 133055269191766) (lf 17044108140563) (lf 17044108140563)) (lf 106114751766673) (lf 14295916691) (lf 3522841)) (node (lf 10671579283) (lf 66524279136309) (lf 136904298930377) (lf 3490127))) (node (node (node (lf 11208302727) (lf 10200834072) (lf 11208302727) (lf 11208302727)) (lf 123708011454617) (lf 1441187618644951072) (lf 7181459531)) (node (node (lf 253967) (lf 16644333688) (lf 253967) (lf 253967)) (lf 90068884532266470469812234) (lf 6241755211) (lf 16443416757)) (node (node (lf 100615985504407) (lf 16242221170) (lf 100615985504407) (lf 100615985504407)) (lf 63225878470707) (lf 14295916693) (lf 3326247)) (node (lf 103914654638235) (lf 136901614297257) (lf 1567303803253391388) (lf 3473761))) (node (node (node (lf 110512261111943) (lf 10940022812) (lf 110512261111943) (lf 110512261111943)) (lf 1384611) (lf 1745097) (lf 15906726061)) (node (node (lf 7674566190327676371080) (lf 123157785346106) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7315365933) (lf 183623811121166) (lf 942187)) (node (lf 84628054252200188107210772) (lf 4094107701) (lf 972895731106496662) (lf 3408183)) (node (lf 10551681742394114621454) (lf 3959840811) (lf 827491) (lf 3342697))) (node (node (node (lf 11476770955) (lf 105563719991326) (lf 11476770955) (lf 11476770955)) (lf 88859811120682653817520134) (lf 117661167575174) (lf 132506990739632)) (node (node (lf 10403094675) (lf 133053792796736) (lf 10403094675) (lf 10403094675)) (lf 166029477330958) (lf 132506252353737) (lf 3326211)) (node (lf 1269787) (lf 9002857885867424759956) (lf 66526963769417) (lf 3522881)) (node (lf 53328528793629) (lf 35738222026781) (lf 127008828350631) (lf 3424633)))) (node (node (node (node (lf 1105927) (lf 105562780467216) (lf 1105927) (lf 1105927)) (lf 88521357598865) (lf 1581239) (lf 128108608430249)) (node (node (lf 1171471) (lf 14362632278) (lf 1171471) (lf 1171471)) (lf 12416589993) (lf 15638012041) (lf 66528306159701)) (node (node (lf 30238650327059) (lf 126458870415456) (lf 30238650327059) (lf 30238650327059)) (lf 132504104607913) (lf 16309182611) (lf 3440927)) (node (lf 12550627475) (lf 66524279136297) (lf 9150593986187843240136) (lf 3293523))) (node (node (node (lf 13355835527) (lf 105563317338136) (lf 13355835527) (lf 13355835527)) (lf 8265006124671624773776) (lf 12953526449) (lf 130307900137643)) (node (node (lf 86871016292486) (lf 117659958689846) (lf 86871016292486) (lf 86871016292486)) (lf 129205167022219) (lf 7315628109) (lf 1693419988130267224)) (node (node (lf 118209782161559) (lf 131956831289446) (lf 118209782161559) (lf 118209782161559)) (lf 102816485367955) (lf 1098997070630109332) (lf 3359023)) (node (lf 103914386137229) (lf 136901614280857) (lf 1585320401323032608) (lf 3162467))) (node (node (node (lf 110512261243017) (lf 117658213859356) (lf 110512261243017) (lf 110512261243017)) (lf 1482921) (lf 1876181) (lf 15906480301)) (node (node (lf 7674638256168252833928) (lf 128655343566906) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11611234445) (lf 7583965261) (lf 16443613373)) (node (lf 119307817394327) (lf 7852171285) (lf 118211594469526) (lf 3522871)) (node (lf 1288046537603203086) (lf 12685107379) (lf 1876195) (lf 3285391))) (node (node (node (lf 13624270987) (lf 10604027934) (lf 13624270987) (lf 13624270987)) (lf 819747502366670982) (lf 5973286983) (lf 1990771)) (node (node (lf 14161207443) (lf 827459) (lf 14161207443) (lf 14161207443)) (lf 3288702993) (lf 1080987069898653896) (lf 3514795)) (node (lf 32437673615379) (lf 30239992635415) (lf 123709622509781) (lf 3227973)) (node (lf 35736342749201) (lf 106115557187741) (lf 1044962122311188646) (lf 3539321))))) (node (node (node (node (node (lf 155659) (lf 3277179) (lf 155659) (lf 155659)) (lf 53328528777241) (lf 12685107373) (lf 66527500754985)) (node (node (lf 15944059559947) (lf 133051511095326) (lf 15944059559947) (lf 15944059559947)) (lf 3288670247) (lf 7047159881) (lf 7718199347)) (node (node (lf 86321931657363) (lf 16643981379) (lf 86321931657363) (lf 86321931657363)) (lf 7583834161) (lf 47834460741651) (lf 3457297)) (node (lf 10671595675) (lf 12416639155) (lf 123709622509721) (lf 3342663))) (node (node (node (lf 1543626759) (lf 126453501706256) (lf 1543626759) (lf 1543626759)) (lf 106113677893785) (lf 105565600006302) (lf 9150666052579048063176)) (node (node (lf 139279) (lf 15704342563) (lf 139279) (lf 139279)) (lf 8560118009301034123400) (lf 12175328511995280900106) (lf 136905641320661)) (node (node (lf 47832447049751) (lf 15435874405) (lf 47832447049751) (lf 47832447049751)) (lf 1080961228892078224) (lf 7852433491) (lf 3195173)) (node (lf 33537051025429) (lf 94298575369917379513745432) (lf 1720522) (lf 3490135))) (node (node (node (lf 13745036271623) (lf 15369175064) (lf 13745036271623) (lf 13745036271623)) (lf 1368227) (lf 581699) (lf 129207784521898)) (node (node (lf 82209907429036952849055752) (lf 128655075131446) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3288703019) (lf 13758980237) (lf 136905641238713)) (node (node (lf 118209782145159) (lf 136355146301546) (lf 118209782145159) (lf 118209782145159)) (lf 6863008549520194945170) (lf 1540279456911474710) (lf 3522863)) (node (lf 846763051944411276) (lf 7084382990303170461848) (lf 123709555343520) (lf 3359079))) (node (node (node (lf 2885804043) (lf 131951865233436) (lf 2885804043) (lf 2885804043)) (lf 1026919682631073954) (lf 6912925767) (lf 1657386792527921200)) (node (node (lf 3422740499) (lf 117660629778496) (lf 3422740499) (lf 3422740499)) (lf 12684992653) (lf 53331750395921) (lf 16376496316)) (node (lf 119309428007049) (lf 16443154611) (lf 66526963769431) (lf 3277117)) (node (lf 10671579287) (lf 12550824107) (lf 57731273252903) (lf 3506545)))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (lf 35736342700049) (lf 106115557073053) (lf 108807751456828358694338600)) (node (node (lf 95118293082253) (lf 12482723875) (lf 95118293082253) (lf 95118293082253)) (lf 7046832169) (lf 14564270279) (lf 133605898215603)) (node (node (lf 954862087250813074) (lf 126458199326806) (lf 954862087250813074) (lf 954862087250813074)) (lf 35737416572945) (lf 133605092925651) (lf 3162391)) (node (lf 10537361547) (lf 828762948696850582) (lf 136904298930389) (lf 3359055))) (node (node (node (lf 4764917767) (lf 136349106503696) (lf 4764917767) (lf 4764917767)) (lf 123708011454621) (lf 1441187618913452080) (lf 1925227)) (node (node (lf 2080497671) (lf 16241279011) (lf 2080497671) (lf 2080497671)) (lf 3959775243) (lf 128656552321162) (lf 16712114389)) (node (node (lf 100615582834835) (lf 16107044965) (lf 100615582834835) (lf 100615582834835)) (lf 32439284441139) (lf 7852433429) (lf 3326245)) (node (lf 51131384569877) (lf 106115288719513) (lf 14094516378) (lf 3318163))) (node (node (node (lf 110510650499207) (lf 133051108442136) (lf 110510650499207) (lf 110510650499207)) (lf 434211) (lf 696397) (lf 132507057873101)) (node (node (lf 97317584773261) (lf 105565599039546) (lf 97317584773261) (lf 97317584773261)) (lf 4094042157) (lf 5436399631) (lf 136905573990584)) (node (lf 1253401) (lf 3825639475) (lf 119311441748119) (lf 3326259)) (node (lf 18144022454287) (lf 4094124083) (lf 1053968771944571042) (lf 3539303))) (node (node (node (lf 5033517067) (lf 10940039198) (lf 5033517067) (lf 5033517067)) (lf 3691307015) (lf 118210990497927) (lf 132507057660081)) (node (node (lf 5570453523) (lf 126456722931776) (lf 5570453523) (lf 5570453523)) (lf 3288653839) (lf 132506252353741) (lf 3227907)) (node (lf 7969822186296669536392) (lf 12685058197) (lf 66526963769429) (lf 3440961)) (node (lf 18144022470681) (lf 1548349) (lf 1612345298024710182) (lf 3342709)))) (node (node (node (node (lf 1335435) (lf 10939924496) (lf 1335435) (lf 1335435)) (lf 88521357631641) (lf 12684992669) (lf 132506789404841)) (node (node (lf 918820095555379338) (lf 548899) (lf 918820095555379338) (lf 918820095555379338)) (lf 12416524455) (lf 15638077641) (lf 1099011914909499570)) (node (node (lf 30238650343447) (lf 136353804124246) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607917) (lf 16309215443) (lf 3244315)) (node (lf 102815008776331) (lf 35737953558569) (lf 123709622395033) (lf 3539279))) (node (node (node (lf 13355786375) (lf 10939990040) (lf 13355786375) (lf 13355786375)) (lf 123708011454609) (lf 12953559225) (lf 7181262891)) (node (node (lf 87420906365067) (lf 102266795671606) (lf 87420906365067) (lf 87420906365067)) (lf 102815948431499) (lf 7315497035) (lf 9150688575524852891828)) (node (node (lf 118208171548823) (lf 16643981413) (lf 118208171548823) (lf 118208171548823)) (lf 63225610002451) (lf 16443449557) (lf 3162411)) (node (lf 86322065875085) (lf 136901614297241) (lf 1843297) (lf 3490145))) (node (node (node (lf 92919001391241) (lf 100066027552796) (lf 92919001391241) (lf 92919001391241)) (lf 1417379) (lf 1876169) (lf 130307900154029)) (node (node (lf 7674638247921714299016) (lf 12483076154) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 90673421238059478307651596) (lf 183623408467982) (lf 942139)) (node (lf 84628054252200188107210760) (lf 7852204085) (lf 118761685926038) (lf 3424567)) (node (lf 1288047087694594070) (lf 3959840795) (lf 860261) (lf 3244397))) (node (node (node (lf 13624254603) (lf 10603749406) (lf 13624254603) (lf 13624254603)) (lf 127005875314855) (lf 126457260597382) (lf 132506990543024)) (node (node (lf 14161191059) (lf 136352327729216) (lf 14161191059) (lf 14161191059)) (lf 166029074677774) (lf 123709085524113) (lf 3350935)) (node (lf 17044376608787) (lf 1499191) (lf 53332287234073) (lf 3547567)) (node (lf 18144022437905) (lf 35738221977629) (lf 127558852821190) (lf 3449251)))) (node (node (node (node (lf 1006706695) (lf 9664225296) (lf 1006706695) (lf 1006706695)) (lf 123705863954585) (lf 1581215) (lf 136905372803273)) (node (node (lf 17043571204103) (lf 15033172003) (lf 17043571204103) (lf 17043571204103)) (lf 11879653513) (lf 8560262142083443769480) (lf 66528306159669)) (node (node (lf 47830836371475) (lf 128657893703776) (lf 47830836371475) (lf 47830836371475)) (lf 132503030800529) (lf 1089988771796639890) (lf 3473695)) (node (lf 12550627467) (lf 66524279136281) (lf 8265118743802991411352) (lf 3342675))) (node (node (node (lf 11208417415) (lf 10201096216) (lf 11208417415) (lf 11208417415)) (lf 319523) (lf 12953460897) (lf 129207851638955)) (node (node (lf 1187857) (lf 123157516910646) (lf 1187857) (lf 1187857)) (lf 837764100167843978) (lf 6241755149) (lf 1693419988130267192)) (node (node (lf 118208171532435) (lf 133056342933606) (lf 118208171532435) (lf 118208171532435)) (lf 133603213615283) (lf 1761367) (lf 3408175)) (node (lf 6936696433977169445004) (lf 106115288604825) (lf 1585320401054597152) (lf 3228003))) (node (node (node (lf 900812294115631238) (lf 123155772080156) (lf 900812294115631238) (lf 900812294115631238)) (lf 1876137) (lf 125358554317000) (lf 8855504637150434525356)) (node (node (lf 1204243) (lf 131953878499386) (lf 1204243) (lf 1204243)) (lf 15906218155) (lf 6510223433) (lf 1999084)) (node (lf 101715094462601) (lf 93091568025198314593337364) (lf 1777753) (lf 3211577)) (node (lf 88521357615247) (lf 12685107371) (lf 1908965) (lf 3375473))) (node (node (node (lf 11476885643) (lf 15369224222) (lf 11476885643) (lf 11476885643)) (lf 1035927981128999074) (lf 7047028807) (lf 7852679267)) (node (node (lf 12013756563) (lf 15435874371) (lf 12013756563) (lf 12013756563)) (lf 7583703085) (lf 1008921229187940496) (lf 3547567)) (node (lf 32437673615371) (lf 1396146674501828646) (lf 136903762043093) (lf 3260741)) (node (lf 53328528793617) (lf 12953559227) (lf 127558852591782) (lf 3162491))))) (node (node (node (node (node (lf 548875) (lf 3309947) (lf 548875) (lf 548875)) (lf 35736342732817) (lf 12685107357) (lf 66528037642313)) (node (node (lf 24740957921293) (lf 136350046027806) (lf 24740957921293) (lf 24740957921293)) (lf 3825541159) (lf 5973286921) (lf 63228563054643)) (node (node (lf 117108257235091) (lf 123159664394326) (lf 117108257235091) (lf 117108257235091)) (lf 7583703057) (lf 12470512451469814947906) (lf 3490065)) (node (lf 102814874558611) (lf 12416639143) (lf 136903762043081) (lf 3162443))) (node (node (node (lf 2617368583) (lf 128652524994576) (lf 2617368583) (lf 2617368583)) (lf 123705863938201) (lf 1581121) (lf 8855486620552901755048)) (node (node (lf 2080497675) (lf 15704809578) (lf 2080497675) (lf 2080497675)) (lf 1400875) (lf 15772262603) (lf 136905641320629)) (node (node (lf 47832446984199) (lf 15436914790) (lf 47832446984199) (lf 47832446984199)) (lf 1080969475564863632) (lf 6241853525) (lf 3227941)) (node (lf 33537051025421) (lf 94300641405253634983526424) (lf 1720474) (lf 3539287))) (node (node (node (lf 9740205152083657170950) (lf 126454038577176) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1400995) (lf 614467) (lf 1941613)) (node (node (lf 97316511015053) (lf 131953610063926) (lf 97316511015053) (lf 97316511015053)) (lf 4094009387) (lf 15906513101) (lf 136905641107641)) (node (node (lf 6715326495144419672198) (lf 133057014022256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8929043885775664726162) (lf 1540279456911376406) (lf 3162419)) (node (lf 846764701413179532) (lf 9150449853405433594024) (lf 1859683) (lf 3424615))) (node (node (node (lf 5033287691) (lf 133051376877596) (lf 5033287691) (lf 5033287691)) (lf 1368103) (lf 6912794631) (lf 1657386792527724592)) (node (node (lf 5570224147) (lf 123158187999296) (lf 5570224147) (lf 5570224147)) (lf 15906349229) (lf 62128917192777) (lf 16376496316)) (node (lf 6789122479188201341064) (lf 12685090997) (lf 53332287348761) (lf 3350935)) (node (lf 10671579279) (lf 12550824091) (lf 1612345848116297798) (lf 3539313)))) (node (node (node (node (lf 1204359) (lf 83572547584016) (lf 1204359) (lf 1204359)) (lf 53328528744465) (lf 12953559213) (lf 108807751488355205353373736)) (node (node (lf 112710479126669) (lf 12483584058) (lf 112710479126669) (lf 112710479126669)) (lf 3825541129) (lf 15638012103) (lf 134156727894226)) (node (node (lf 954862087519248530) (lf 128657222615126) (lf 954862087519248530) (lf 954862087519248530)) (lf 62126769446953) (lf 118211795902611) (lf 3293463)) (node (lf 12550643867) (lf 1515577) (lf 123709622493337) (lf 3440975))) (node (node (node (lf 9597689991) (lf 85772107743256) (lf 9597689991) (lf 9597689991)) (lf 106113677861009) (lf 1441187618913452064) (lf 7315742795)) (node (node (lf 2080497671) (lf 16241680498) (lf 2080497671) (lf 2080497671)) (lf 7181131819) (lf 1679437) (lf 16712114357)) (node (node (lf 118207768879251) (lf 16108003440) (lf 118207768879251) (lf 118207768879251)) (lf 63225610018867) (lf 14564368595) (lf 3162407)) (node (lf 85835946946058649289785356) (lf 136902151184567) (lf 53332555767837) (lf 3375457))) (node (node (node (lf 92919001325703) (lf 136349643374616) (lf 92919001325703) (lf 92919001325703)) (lf 368681) (lf 11953940565911115726914) (lf 132507057873069)) (node (node (lf 114910844559497) (lf 12482797626) (lf 114910844559497) (lf 114910844559497)) (lf 7315267629) (lf 183623811153990) (lf 136904768684216)) (node (lf 48930482233367) (lf 4094074931) (lf 118211661586583) (lf 3424565)) (node (lf 18144022421519) (lf 4094124075) (lf 1089997568963535010) (lf 3211625))) (node (node (node (lf 9597722763) (lf 100066161770526) (lf 9597722763) (lf 9597722763)) (lf 6912663591) (lf 127007083520135) (lf 132506789224625)) (node (node (lf 82814444134824463330082835) (lf 128655746220096) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 166029477363750) (lf 123709085556881) (lf 3285391)) (node (lf 7969822190145161576584) (lf 16443220149) (lf 53332287332377) (lf 3473729)) (node (lf 18144022470673) (lf 35738222026805) (lf 128108608643271) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 100065222246416) (lf 1335443) (lf 1335443)) (lf 88521357631633) (lf 7084401006900703232156) (lf 136904835915977)) (node (node (lf 918828891648401546) (lf 1335363) (lf 918828891648401546) (lf 918828891648401546)) (lf 11342766217) (lf 14027399305) (lf 133605831098546)) (node (node (lf 47830836387863) (lf 15033213024) (lf 47830836387863) (lf 47830836387863)) (lf 132503030833297) (lf 14430134419) (lf 3391773)) (node (lf 10671579275) (lf 35737953558553) (lf 136904298930329) (lf 3162451))) (node (node (node (lf 10134610055) (lf 100065759117336) (lf 10134610055) (lf 10134610055)) (lf 7084274890716363292816) (lf 12953559217) (lf 130307900334283)) (node (node (lf 87420906365063) (lf 105565330604086) (lf 87420906365063) (lf 87420906365063)) (lf 129205167038635) (lf 6241787981) (lf 2039929)) (node (node (lf 100615582834823) (lf 16644874360) (lf 100615582834823) (lf 100615582834823)) (lf 92487031319405306755432466) (lf 14564368533) (lf 3309867)) (node (lf 103914386186389) (lf 106115288703129) (lf 1585320401323098192) (lf 3514795))) (node (node (node (lf 110511187435657) (lf 102265050841116) (lf 110511187435657) (lf 110511187435657)) (lf 1482915) (lf 1745101) (lf 16175177933)) (node (node (lf 7674638256168252850316) (lf 15369453626) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686315) (lf 1712209) (lf 876603)) (node (lf 84122774184073) (lf 4094074901) (lf 972895731106496662) (lf 3473719)) (node (lf 1288047087694594062) (lf 3959775259) (lf 893029) (lf 3309933))) (node (node (node (lf 10403045515) (lf 117658348077086) (lf 10403045515) (lf 10403045515)) (lf 127004935774343) (lf 1646665) (lf 132506722107568)) (node (node (lf 10403111059) (lf 14362001475) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 132505178546321) (lf 3449251)) (node (lf 17044376608779) (lf 31339772796951) (lf 66526963769369) (lf 3178821)) (node (lf 35736342749209) (lf 35738221912093) (lf 127558852821158) (lf 3473785)))) (node (node (node (node (lf 1543577607) (lf 117657408552976) (lf 1543577607) (lf 1543577607)) (lf 123705863954577) (lf 1532087) (lf 136905372803241)) (node (node (lf 1140973575) (lf 15033720928) (lf 1140973575) (lf 1140973575)) (lf 15637815465) (lf 1663051) (lf 66528305913909)) (node (node (lf 47832446984211) (lf 131956428636256) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607889) (lf 1744981) (lf 3490079)) (node (lf 6862900449933387776138) (lf 66524816023605) (lf 9150562459341049888920) (lf 3359063))) (node (node (node (lf 13355901063) (lf 117657945423896) (lf 13355901063) (lf 13355901063)) (lf 352291) (lf 106115557171377) (lf 129758144512202)) (node (node (lf 44532435656719) (lf 12214640694) (lf 44532435656719) (lf 44532435656719)) (lf 1053936882281627786) (lf 7315496973) (lf 1693419988130136120)) (node (node (lf 118209782145171) (lf 136354877866086) (lf 118209782145171) (lf 118209782145171)) (lf 133603213631667) (lf 48934106488855) (lf 3440943)) (node (lf 720662262378037388) (lf 136902151184553) (lf 15101264080) (lf 3260771))) (node (node (node (lf 1138699) (lf 15369207836) (lf 1138699) (lf 1138699)) (lf 1482925) (lf 1630279) (lf 1974385)) (node (node (lf 1812111379) (lf 133053390143546) (lf 1812111379) (lf 1812111379)) (lf 12685025453) (lf 7584096337) (lf 16376496316)) (node (lf 101715094446217) (lf 12416622771) (lf 53332287348821) (lf 3391803)) (node (lf 10805829787) (lf 12685107355) (lf 1941733) (lf 3441009))) (node (node (node (lf 13624369291) (lf 126454441230366) (lf 13624369291) (lf 13624369291)) (lf 1035920284480454790) (lf 4899528713) (lf 7852679219)) (node (node (lf 14161240211) (lf 15704342595) (lf 14161240211) (lf 14161240211)) (lf 4362477609) (lf 1080978823225868432) (lf 3178761)) (node (lf 10404224881745549475850) (lf 1396146674501828630) (lf 119311441764505) (lf 3293509)) (node (lf 53330676293663) (lf 103916399665309) (lf 127008761233574) (lf 3187075))))) (node (node (node (node (node (lf 548883) (lf 3342715) (lf 548883) (lf 548883)) (lf 53328528777233) (lf 106115557138589) (lf 66528037642281)) (node (node (lf 86321394720907) (lf 12214255651) (lf 86321394720907) (lf 86321394720907)) (lf 3825606697) (lf 7047028745) (lf 134706483716307)) (node (node (lf 99516339658901) (lf 14362124374) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605713) (lf 12470512450370236071954) (lf 3522833)) (node (lf 10537361555) (lf 12282388647) (lf 119311441666201) (lf 3244363))) (node (node (node (lf 4764852231) (lf 131951059927056) (lf 4764852231) (lf 4764852231)) (lf 106113677893777) (lf 35738222010417) (lf 9150634525732254580904)) (node (node (lf 2080497675) (lf 16107044899) (lf 2080497675) (lf 2080497675)) (lf 3959791659) (lf 13758980235) (lf 16443662549)) (node (node (lf 84023517438318590189256710) (lf 15704342629) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1080969475564830864) (lf 7852499029) (lf 3260709)) (node (lf 51129237069837) (lf 101717107974297) (lf 1654938) (lf 3277145))) (node (node (node (lf 84122371432583) (lf 128653061865496) (lf 84122371432583) (lf 84122371432583)) (lf 1466531) (lf 680003) (lf 13429720636300764741676)) (node (node (lf 114908697059469) (lf 133053121708086) (lf 114908697059469) (lf 114908697059469)) (lf 3020251149) (lf 14027432077) (lf 136905574121688)) (node (node (lf 7896026202252887867526) (lf 136355548954736) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8929061901273685835922) (lf 1540278906820018198) (lf 3277107)) (node (lf 1302559) (lf 9150449853405299277976) (lf 106994141370980030466244642) (lf 3457383))) (node (node (node (lf 2885902347) (lf 136349911810076) (lf 2885902347) (lf 2885902347)) (lf 3691323431) (lf 98531217821732469624815622) (lf 1657386792259289136)) (node (node (lf 3422773267) (lf 12885729344) (lf 3422773267) (lf 3422773267)) (lf 15906218125) (lf 53331750363153) (lf 3162371)) (node (lf 7969714099905612644488) (lf 12416622741) (lf 66526426882121) (lf 3375425)) (node (lf 720663361889681550) (lf 12550758555) (lf 1612345848116297766) (lf 3277173)))) (node (node (node (node (lf 1335431) (lf 85771570872336) (lf 1335431) (lf 1335431)) (lf 53330676293657) (lf 12953559197) (lf 136905372803303)) (node (node (lf 112711552868493) (lf 12885426211) (lf 112711552868493) (lf 112711552868493)) (lf 7046897705) (lf 13490512009) (lf 134156727894194)) (node (node (lf 1237015) (lf 131955757547606) (lf 1237015) (lf 1237015)) (lf 62126769446929) (lf 16309199059) (lf 3424537)) (node (lf 102815008776339) (lf 35737953558581) (lf 136903762026649) (lf 3457359))) (node (node (node (lf 10134560903) (lf 86871619387416) (lf 10134560903) (lf 10134560903)) (lf 123705863905425) (lf 1441187618913386528) (lf 7315742763)) (node (node (lf 122887) (lf 16643981347) (lf 122887) (lf 122887)) (lf 7181000715) (lf 5436448843) (lf 136905641074869)) (node (node (lf 87421443301511) (lf 16241279077) (lf 87421443301511) (lf 87421443301511)) (lf 32439284424723) (lf 16443416787) (lf 3211559)) (node (lf 88521223397525) (lf 101717107875993) (lf 53332555702301) (lf 3440993))) (node (node (node (lf 110511187370119) (lf 86871887822876) (lf 110511187370119) (lf 110511187370119)) (lf 10773348927599370633250) (lf 1679561) (lf 15906726093)) (node (node (lf 6493974569610265067656) (lf 117660227125306) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094009357) (lf 183623811153934) (lf 1121530463204868280)) (node (lf 48929945329673) (lf 7852171315) (lf 118761685926086) (lf 3359031)) (node (lf 17044242358287) (lf 4094124059) (lf 1089999767986790562) (lf 3309929))) (node (node (node (lf 10403029131) (lf 102265185058846) (lf 10403029131) (lf 10403029131)) (lf 56628540137479) (lf 127008023044231) (lf 132506990739664)) (node (node (lf 10134659219) (lf 131954281152576) (lf 10134659219) (lf 10134659219)) (lf 166029477363726) (lf 132505178579089) (lf 3293443)) (node (lf 7969822190145161560200) (lf 16443154581) (lf 66526426865689) (lf 3506497)) (node (lf 35736342749213) (lf 35738222026797) (lf 128108608643239) (lf 3375481)))) (node (node (node (node (lf 89070240874630) (lf 102264245534736) (lf 89070240874630) (lf 89070240874630)) (lf 123705863954589) (lf 1581243) (lf 136904835915945)) (node (node (lf 918828892453707914) (lf 14362001443) (lf 918828892453707914) (lf 918828892453707914)) (lf 15637749927) (lf 15638143177) (lf 2007157)) (node (node (lf 47832447000599) (lf 15369764960) (lf 47832447000599) (lf 47832447000599)) (lf 106114751733905) (lf 133605092909203) (lf 3359007)) (node (lf 12550660251) (lf 66524816023607) (lf 136903761928345) (lf 3277139))) (node (node (node (lf 11208351879) (lf 102264782405656) (lf 11208351879) (lf 11208351879)) (lf 8265006124671624773784) (lf 12953559201) (lf 130307900334251)) (node (node (lf 79174434898054) (lf 12214362166) (lf 79174434898054) (lf 79174434898054)) (lf 129204227498123) (lf 7315529805) (lf 66527500640313)) (node (node (lf 118207768879239) (lf 128658296356966) (lf 118207768879239) (lf 118207768879239)) (lf 133602945179827) (lf 16443416725) (lf 3375405)) (node (lf 103914386186381) (lf 136902151184565) (lf 1585320401323098144) (lf 3539297))) (node (node (node (lf 110512261177481) (lf 105563585773596) (lf 110512261177481) (lf 110512261177481)) (lf 1417385) (lf 1876173) (lf 16175177901)) (node (node (lf 7674638256168252850312) (lf 126456320278586) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12684992683) (lf 6510223437) (lf 207815348928570)) (node (lf 101715094462613) (lf 7852236853) (lf 118761685827734) (lf 3506487)) (node (lf 1288047087694561294) (lf 11584825526706189451290) (lf 958565) (lf 3342701))) (node (node (node (lf 11476787339) (lf 123155906297886) (lf 11476787339) (lf 11476787339)) (lf 127005875298439) (lf 5436416071) (lf 1085497268139327664)) (node (node (lf 12013723795) (lf 15033172035) (lf 12013723795) (lf 12013723795)) (lf 4362477613) (lf 132506252353681) (lf 3482023)) (node (lf 32437673631771) (lf 31339772698647) (lf 103972048106303450790821912) (lf 3195205)) (node (lf 53328528793625) (lf 11658617006051033448476) (lf 1044962122311188646) (lf 3506553)))) (node (node (node (node (lf 2617319431) (lf 123154966773776) (lf 2617319431) (lf 2617319431)) (lf 123708011454623) (lf 1532063) (lf 132506789159081)) (node (node (lf 2080514063) (lf 15435874339) (lf 2080514063) (lf 2080514063)) (lf 15637881001) (lf 5167996939) (lf 13724904574675183108148)) (node (node (lf 30238650327047) (lf 133055940280416) (lf 30238650327047) (lf 30238650327047)) (lf 864788446778294416) (lf 5973385299) (lf 3522847)) (node (lf 1286173) (lf 66524816023593) (lf 9150593986187708924056) (lf 3424599))) (node (node (node (lf 13356032135) (lf 123155503644696) (lf 13356032135) (lf 13356032135)) (lf 417827) (lf 106115557171361) (lf 129758144512170)) (node (node (lf 82209907429036952849072140) (lf 15369420854) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1053944578863022218) (lf 14027432139) (lf 1693419987324829752)) (node (node (lf 118208171532423) (lf 131957099724906) (lf 118208171532423) (lf 118208171532423)) (lf 133602945163411) (lf 47834326425623) (lf 3457327)) (node (lf 846764701413228692) (lf 136902151184537) (lf 15101264032) (lf 3309923))) (node (node (node (lf 1812045835) (lf 126454307012636) (lf 1812045835) (lf 1812045835)) (lf 1876141) (lf 5839069255) (lf 62129454063665)) (node (node (lf 3422724115) (lf 136351925076026) (lf 3422724115) (lf 3422724115)) (lf 11879686285) (lf 6510223377) (lf 1999036)) (node (lf 119307280490633) (lf 12685058227) (lf 66526426882133) (lf 3522875)) (node (lf 10805829783) (lf 103916399648923) (lf 2007269) (lf 3457393))) (node (node (node (lf 13624500363) (lf 128653464518686) (lf 13624500363) (lf 13624500363)) (lf 1035927981061849222) (lf 7047094345) (lf 64329148424243)) (node (node (lf 14161436819) (lf 16107044931) (lf 14161436819) (lf 14161436819)) (lf 7583703081) (lf 8855446076609772716176) (lf 3293449)) (node (lf 87421711769747) (lf 1396146674501730326) (lf 123709622509769) (lf 3342661)) (node (lf 18143888220177) (lf 12685107381) (lf 1908841) (lf 3219847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x191a4a5c5130a9d 0xc0c40c494d8baa 0x1374266494f860a 0x254e248845a92a3) (w 0x1f0a4aac09f05dd 0x202c38b47c39016 0x74c4abc7670e2f 0x256e3f9873c92b3)) (q (w 0x1804490495d8f8a 0x202c3b3495f9232 0x1dc637d877092c3 0x258e3e287f30e31) (w 0x1c7421886f90edd 0x259e3f987f092cb 0x25ae35d89698ed6 0x1fcc3ee496d8862))) (q (q (w 0x12442cf496f8fe2 0x25ce2e485f292e3 0x1ce24bac58708b5 0x1c5c3f749779016) (w 0x1fcc3d7497983ae 0x25f62dd897b8fe2 0x7f42dd497f8d7a 0x260e30086b89303)) (q (w 0x75c4c2c7170f59 0x262640587ee930f 0x1fc637a87f10d79 0x1fba4c5c80b0f59) (w 0x1bdc3e3498d8f86 0x1ce64b08738931f 0x18a24c4c9890e9d 0x12fc4a94991852e)))) (q (q (q (w 0x264e40587da92a7 0x1f4a38fc6fb0e3d 0x191c39287d38fda 0x191c3e98778932b) (w 0x1ed43824647889a 0xbb23e9c7e30e0b 0x1a1c31e499784da 0x266e4bb87da9333)) (q (w 0x1c6a4cec3030861 0x218a4cfc73f0fc2 0x4dc2ab49a187e2 0x7f40fc881e9347) (w 0x16ec35b8666934b 0x1d9c3d687db0862 0x91c1a08016934f 0x1d163fe87449353))) (q (q (w 0x198a4d5c39706f5 0x155a4d6c2ff0c0e 0x7524d7c4890922 0x26ce17989b1933e) (w 0x75a4dac3cd079e 0xd0a4dbc1f70226 0xb6c36e49b986ba 0x192433749bb85ae)) (q (w 0x17042968952937b 0x26fe2d385a50b7e 0x1a424e0c5890d99 0x255c0eb49c38d42) (w 0x101446549c5885e 0x186c36349c7881e 0x272e44c80169393 0x1eca4e6c3af02c9))))) (q (q (q (q (w 0x27463b789cf8f6a 0x170a3c7c7e10f1d 0x1ed43c849d389e2 0x1d4a4eac7410f23) (w 0x26142dc49d78dea 0x61c0c5801693b3 0x1d76404875c93b7 0x276e0c6888d13b5)) (q (w 0x5a448c891002d 0x223400b489d913a 0x1134379877e911b 0x15f44ba49dd8e56) (w 0x277e4e8842e92eb 0xbc439fc6f70e7d 0x202c3a749e18eda 0x27964b486bc93c7))) (q (q (w 0xdfc4f3c9e30ecd 0x27ae37c875693d3 0x1b6a4f6c71d06fe 0x254c4f7c5dd0bbe) (w 0x27ce2e085a313e3 0x1c643cfc7f30f3d 0x1e724fbc54513eb 0x27ee3f789f99016)) (q (w 0x1b6a4fec9d70e31 0x27fe22d86b3098a 0x280633386fb0fc9 0x280e38e89eb0701) (w 0x1d0a444c889002d 0x1e7c3c64a058df6 0x22e41cb8912940f 0x158c4644a0991c6)))) (q (q (q (w 0x1eb2505c8bb1172 0x1be438e4a0d93f2 0x1c762c486ca8df3 0x24823cec9610f39) (w 0x258645d88e5072e 0x93c3ad87ff0e45 0xcd43768746941f 0x226413146ed8e4e)) (q (w 0x1dd422648999212 0x17742ef86dc9423 0x93c379872a9427 0x1cae35086ca8de7) (w 0x28562ec85df0d1d 0x93a50bc5150aa5 0x1adc2f44995932a 0x286e350868e9433))) (q (q (w 0x10ba50ec5c90c7d 0x64400b4a1f93c2 0x202e405878a9443 0x27f40e84a238f5a) (w 0x28963e285e883a3 0x1c6a513c6a10d8d 0x28ae2688a298f1e 0x19ca37ac6f51449)) (q (w 0x256c3a94a258caa 0x256e4fb81d68ea7 0x217a516c7f30f19 0x2372517c8d707e2) (w 0x17a2518c86507e2 0x25940eb4a338c02 0xe9650783a4946b 0x283e178899f03ad)))))) (q (q (q (q (q (w 0x28de2be850d0aa5 0x19d213ec24304f9 0x189a51cc291052e 0x28ee33986710926) (w 0x235c43e817710bd 0x176c2ef86c8947b 0x124424b8674947f 0x290e37b87de9483)) (q (w 0x19042e74a458cce 0xb943204a4780fa 0x115427f4a4985ae 0xc042184a4b88a2) (w 0x293e4cd8662949b 0x29460388077019d 0xf122a8c5090aa1 0xc7a529c25704ba))) (q (q (w 0x142422d4a558532 0x296614f849a94af 0x1b9a52dc75305e5 0x243908a5d8ffa) (w 0xaa41578a5f849e 0xabe2ff86ba8553 0x1af234cc6990d79 0x14d40864a618aea)) (q (w 0xbbc39c842e8a6b 0x1ba4373800894c7 0x1ba60c8889c8dcf 0x26261bf89890d7d) (w 0x2132532c3eb0859 0x9ea533c395072e 0x65c2d2427b8486 0x1bee37d875e94d3)))) (q (q (q (w 0x29823afc39b0d79 0x9b42f54a618736 0x9242ec85cc94d7 0x29b637b87548b9b) (w 0x29be03d807d0c85 0x1de03b80790c85 0x1afa538c3970861 0x192431f4a738c02)) (q (w 0x1e2e4c9878a94eb 0x1b6a37bc6f70ed9 0x1bdc3ef49938d2e 0x19943efc4310def) (w 0x29e61f586de94ef 0x192436d4a7b8d2e 0x29fe1cb887094fb 0x16aa527ca4f05dd))) (q (q (w 0x1aca540c1990a2a 0x279c1be4a838a66 0xdf2543c42d150b 0x7461cd811303a2) (w 0x1b7a544c6451325 0x6642d24a8b8d2e 0x1b841b686da951b 0x1f1e53687c6951f)) (q (w 0x33a536c52f0a35 0x19ac32d4a91862e 0x2a5632286e09527 0x18443374a9787d6) (w 0x266e4cd82ee9533 0x1e5254dc26d06f5 0x1e123cac7750ffa 0x17fc2fb47858ffa))))) (q (q (q (q (w 0x2a7635586de8bef 0x2a7e1818301104d 0x16aa550c39b11e5 0x1fcc3e24aa38a26) (w 0x2a9e2458552954b 0x19bc339829d0c4d 0x2aa6299845a8c4f 0x2aae2bc857f08b5)) (q (w 0x1702556c2dd0829 0x122422d4aaf842e 0x2ac62de8557097e 0x116a3a9c75305d9) (w 0x122c22d4ab38b22 0xf1e12b83c6956b 0x1af255bc4211169 0x95c1924ab98ad2))) (q (q (w 0x7742df4325864e 0x2aee14c83c2864f 0x1f6a0efc1df0b7d 0x1f1c1bf4abd93c6) (w 0xa7c31247c78bd2 0x199255fc6c70d96 0x28043a1499b9336 0x20ce41980168e87)) (q (w 0x1dd2500c9d706f9 0x1dd6226800914ba 0x2976195832f14bd 0x116a128c251002d) (w 0x124c22d4ac189e2 0x2b162e2868e9587 0x113c22a859d0b7d 0x27764ee824e958f)))) (q (q (q (w 0x2b262e084910b7d 0x1b6a565c3eb0dc1 0x17642e54acd8a66 0x96c02b845a8b97) (w 0x2b3e245847080af 0x16ea568c9df0b6d 0x1ed43f14ad389d2 0x2b5e289855295ab)) (q (w 0x268a56cc4a50b4d 0x143c2d24adb92ea 0x18842c286c695bb 0x1b1c14f86ca95bf) (w 0x2a9e553855895c3 0x20524f3c9e70861 0x1bb41274ae3813e 0x2b961a7867d0ddb))) (q (q (w 0x2b9e36985131289 0x2ba60e989f50a85 0x2bae07d83df0339 0x1702576c11503a5) (w 0x17ea577c23309da 0x1a32578c4930912 0xb9436d4af38b92 0x1f42554af58dbe)) (q (w 0x75a57bc5a50b46 0x1aca57cc37d13fa 0x10b257dc3630d12 0x8a427e49e593ca) (w 0x115422885bd0b7e 0x2bfe18c867095fb 0x16ea580c60f0ce9 0x2c162a28b03941a))))))) (q (q (q (q (q (q (w 0x116a583cae303ad 0x19d2584c5930b1a 0x1afc585c2f50bfe 0x2aca586c3a10862) (w 0x13ac5604ab38b16 0x26164c285ba9583 0x28426f8b0f83aa 0x2c4e0bb81d29623)) (q (w 0x18042ba897d0d7d 0x20340f6882c92fb 0x2c5e327863c962b 0x19923d9cad50f65) (w 0x13742dc4ad589ba 0x16ec51184cc9633 0x27ae4f587a29637 0x74c58ec9fd06f9))) (q (q (w 0x150c4fa81d6963f 0x2c8e4c281d29643 0x74a592c4dd0cc1 0x2ca60918b2793ee) (w 0x2cae13986130be9 0x9f2596c4db0b75 0x1dfc2264b2f8522 0x2cc602381648eff)) (q (w 0x1e8a3a7c98b0e9d 0x8bc2e147a38f6a 0x262e239854e8f6b 0x154a3acc7730eb1) (w 0x1702599c54f007a 0x2ccc4c54b3583d2 0x2cde1d886cc9317 0x168a59cc5810b79)))) (q (q (q (w 0x118c2a04b3b8982 0x2cfe09181d2967b 0x1fa25a0c4c50b79 0x113434f877d0f56) (w 0x2d1630085e49687 0x185c2fa82930d99 0x2d2613985f4968f 0x1de42264b4b8c2e)) (q (w 0x17d401f84708ef3 0x26442fe4b4d8be6 0x156c2de49918be6 0x2d4630786c6969f) (w 0x168a5a9c6a10db5 0x1df42264b55894a 0x1a5c2e2868c8efb 0x2d66166864696af))) (q (q (w 0x11325adc97b0d71 0xdf23cac5070f2a 0x28b43e24b5d8246 0x28b635386da8f8b) (w 0x116a5afc46312a1 0x183c3374b61894a 0x2d964fd854096c7 0x13425b3c0a103a9)) (q (w 0xe542184b6988ba 0x28451581d496d7 0x172e12485ca9457 0x9fa13cc24304f1) (w 0x177c359427f8486 0x173e12485ce8d67 0xaea1a2c2470689 0x91415e42bb848a))))) (q (q (q (q (w 0xd1e1238346857b 0xafa1a1c2470685 0x177432d42bf848a 0x188e2ed86228cb7) (w 0x18a2312c5db0c49 0x91c4dc46298bb6 0x2a0e2ef8a829373 0x182257dc5df15f5)) (q (w 0x175c34f46098ba6 0x119e22184668d3f 0xac2251c4450945 0x174c30542b1847a) (w 0x18362e9860c8c17 0x141a19ac23f0669 0x111c2824507888e 0x9c611d82708a0b))) (q (q (w 0x28da2e3c2410b8d 0x17745494a37825a 0x28864588a209527 0x291a572c5d715c9) (w 0x8f41544a478492 0x27fe4f789fe8553 0x22377c6ef0011 0x1bac00446f18de2)) (q (w 0x3b638480ec8013 0x93a375c721049d 0x1c9412747098e46 0x1c8e393824e8e43) (w 0xb4a127c729049d 0x1d341ad42d38e6e 0x1c963bb844c86b7 0x1b5a226c77b0899)))) (q (q (q (w 0x200c36b47279002 0x1cde40286d68e53 0x1b5a3a6c8070dad 0x202438a46d78ff6) (w 0x3b640480ec8e2b 0xd6a387c7f30e1d 0x1f84381435b8fe6 0x1c1e3b987068e07)) (q (w 0x1ee2388c7730e21 0x1ff43c047738ffa 0x1c2e3fe870a8eef 0x1cca396c7fd0e59) (w 0x1ff436b47338ffa 0x1c263ff87088daf 0x1eea392c7ff0e49 0x1fb4004477b8fda))) (q (q (w 0x1c863f687208013 0x1ef23bcc7ed0ef1 0x1f6439147818fb2 0x11363ec844c8e47) (w 0x1c3237fc7ab0dfd 0x1eac3cc470d8f56 0x1bbe3d586ee8f33 0x1c023bec7ab0ef9)) (q (w 0x1d9439847018eca 0x1d2e3b2874a8e63 0x5a378c7650de1 0x95400b42438486) (w 0x926124801684ab 0x5a122c245002d 0x94c00b4247848e 0x1d9644a801684a7)))))) (q (q (q (q (q (w 0x5a3d5c86b002d 0x22b400b47b99142 0x1ef645480168f77 0x5a3ecc851002d) (w 0x229400b47e19162 0x5e40980168fdb 0x98a007c00f04c5 0x5413140138026)) (q (w 0x174422485c6802b 0x171e2ec85ce84c7 0x2a4a2e7c52f15f5 0x8fc57245d1898a) (w 0x1fee03d8a468fe7 0x1df23fec1fb1621 0x260a3ffc5670abe 0x9dc1a1480196ca))) (q (q (w 0x201621386ba9007 0x91a403c50f15ed 0x10b2404c013001e 0x21461d0881387e2) (w 0x1d22435c6f70cc9 0x129c2d347498dde 0x1af44fd8542912b 0x1ffe3ff824e9143)) (q (w 0x1a52452c6550c4d 0x752454c68f0a5e 0x22c626988ad9452 0x1b6c36f82e50cb5) (w 0x2a4e3518b50948f 0x1992572c2770485 0x1bc43e04afb9486 0x2d9611485c09623)))) (q (q (q (w 0x5c40e04b6d89da 0x132e265866496df 0x2dc621889690d7d 0x19cc33782f50bfe) (w 0x2dd6270866496e7 0x1384456c8ad099d 0xca45624b778142 0x2de61fd86e0958b)) (q (w 0xc7a5bdc4c10dc1 0x19cc370861305ba 0x27925bec6550cde 0x2dfe370869707d6) (w 0x5c45c0c5010b49 0x2e1625f85a29707 0x15625c3c11515d1 0x162c5494b8988de))) (q (q (w 0x228608b88a09527 0x13325c5c9570859 0x1b7a5c6c6610f16 0x101436f4b8f8a5e) (w 0x2e4e08785569723 0x22825cac1170a85 0x1df43e748a18736 0x4540f98b20972f)) (q (w 0x29ec35e4b218ad2 0x2e6e3f78b99885a 0x2e763d289f90ee2 0x2e7e38487cd0c11) (w 0x16925d0c6ab148d 0x5c42d34ba382e2 0x1b6a5d3c49d174b 0x12742d14ba98d56))))) (q (q (q (q (w 0x199a5d6c5011757 0x1b825d7c4310dee 0xdb43594bb186da 0x2ed601c85589767) (w 0x2ece36d8bb30dc1 0x13543374bb7898a 0x2eee01384669773 0x154a5dec28f0c11)) (q (w 0x103c3704bbf8266 0x2f0e16e86e09783 0xa840b64bc58ce6 0x2f265668bb2978f) (w 0x17ca5e5c20f0859 0x2f3e2348bcd8c22 0x19ba5e8c4690aad 0x19c25e9c48d0912))) (q (q (w 0x13325eac6730926 0x268a5ddc4cf1776 0xc7433a49a388de 0x2f662e4863c97af) (w 0x2f6e35f83530d3d 0x17ea5eec50b0d19 0x1a9c5ee4bdf84e6 0x2f6e5ed86b897bb)) (q (w 0xcdc5f0c6a90d1d 0x186630c85fa97c7 0x2f9625a84b10999 0x133403280230de1) (w 0x141c3cd8be789a2 0x3962a0854501ca 0x169a5f4c4c10955 0x2fb60c58beb8952)))) (q (q (q (w 0x2ef635c8bbd0d79 0x16c25f7c41f0575 0x18f22d8c7790f52 0x15623d4c64b094a) (w 0x2fce2378bf1826e 0x134426680650945 0x2fde26180d097eb 0x2d625c4c1431711)) (q (w 0x180433086670972 0x2fe622e855696b3 0x16da5fdc6f30fa1 0x17ea5fec42d13a2) (w 0x11a43088aa70712 0x300616b82ba97ff 0x2a8a601c05d0dcd 0x4e456b4c058316))) (q (q (w 0x30260cd8bea980f 0x133a605cbe70f11 0x1ec3214c0d893a 0x17d2607c4a90b4e) (w 0x1b82608c5fd091a 0x1fc15e4c1387ba 0x2f5a60bc2db182b 0x266453e4bd78bfe)) (q (w 0x43c2ac4c198c92 0x11bc2ab4c1b88ba 0x2b6c235845a983b 0x30861ef86e0983f) (w 0x74a611cbd30a9d 0x125c4de49d993b2 0x19f41be4c258922 0x19246128c22984f)))))))) (q (q (q (q (q (q (q (w 0x1aa419d868e9847 0x169c07e851a9853 0x11542528b551857 0x30be56085c0985b) (w 0x30c661785790b7d 0x274a619c49d0b4d 0x19545d949d3984a 0x30de25585a6986b)) (q (w 0x2bdc28d801101fa 0x30ee30885cc9873 0x5b40b780ef0219 0x29ee53d842c987b) (w 0x30fe5fa87851421 0x9e2620c31d0ce5 0x195436d403f807e 0x17d401f85f29887))) (q (q (w 0x2d1c3668385007f 0xe343644c458bea 0x16142bd845a988f 0x194c03d82ba9893) (w 0x3072329c63d0c86 0x122c5a64c4b8286 0x163c22d4c4d8be6 0x192c3374c4f8b2e)) (q (w 0x30ae61585a298a3 0x29263288a490dc1 0x1b84629c64f08b5 0x315e1df86cc98ab) (w 0x2bda62cc1870b49 0x183c6224c5b8a5e 0x1ab41d486c898bb 0x2c5e2528b1698bf)))) (q (q (q (w 0x318632884030dc1 0x318e35683ff0dbd 0x31960fb81151609 0x319e56c864f1825) (w 0x17ca634c0a11469 0x104c3704c6b8bfe 0x1b32637c65118db 0x192430e86710532)) (q (w 0x31ce029816c98e3 0x26f263ac4bf1671 0x135433a4c779582 0x31465608c5098f3) (w 0x74a63dc5190d29 0x2cec6244c7d8226 0x33a63fcb530a26 0x195c36e4c818116))) (q (q (w 0x116c32a8b529907 0x16f2643c50f190b 0xa743124c8989aa 0x323616d82ba9917) (w 0x2afe22886ab157d 0x2e52647c52f08b5 0x2e8422d4b958aca 0x2ea65d4845a9743)) (q (w 0x324622d864f1765 0x19246128acd0b31 0x32564fc85409927 0x16da080c1050201) (w 0xc34379497b92f6 0x9a42f343098612 0x48c0eb46038c06 0x326626a89bc992f))))) (q (q (q (q (w 0x198a64dc03704f1 0x169264ec5ff05ea 0x4f42a94c9f81f6 0x1a8c3464ca18a2e) (w 0x3094566845a8d47 0xa6433a4ca38c92 0x113c22a8598994b 0x32a624b8598994f)) (q (w 0x2bfa655c35f0685 0xf7c2d24aff8c26 0x1a9c28786df0d26 0x32b63be87e887bf) (w 0x19843d9c7b30b75 0x32c628885a4995f 0x2642659c51918b1 0x16ea65ac5f3092e))) (q (q (w 0x115461a4b5b96b6 0x32de1e086cc986b 0x131422d4cb98c2e 0x32f634389909977) (w 0x79a65fc3570d75 0x18043334cc182fe 0x331620381ba9987 0x1b7a663c11315f1)) (q (w 0x1aa436e4cc98d52 0x33361de86cc9997 0x195436d86c10cdd 0x33462e4868e999f) (w 0x290c669c4dd0ccd 0x125c14e862899ab 0x42c2c3851a99af 0x130c04a4cd988b6)))) (q (q (q (w 0x33762e4899099b7 0x337e01d80f90485 0x338637587330561 0x230a671c17f1111) (w 0x160c2ab4ce58c82 0x33a61d088c899cf 0x338a675c5c90c85 0xe845fe4ce38302)) (q (w 0x1ce41774bfd8aea 0x5e40bd86f099db 0xbdc17e86ea99df 0x28962778a2499e3) (w 0x33ce17b82fd049d 0x22fc00a80131111 0x14b43464cf5801e 0x33e62e48cf78a66))) (q (q (w 0x168a506ca0d1301 0x256a67dc5a701fa 0x288c267495b822a 0x2f6e6568bda99fb) (w 0x6fa656c8bf19e9 0x2dc267ac405030a 0x17a25b8c3030c02 0x1b824c6c6bf131a)) (q (w 0x260a67fc2dd05c2 0x125c22d4d0192ce 0x172467c8c4d1a07 0xcec352868e9a0b) (w 0x342616e86729a0f 0x342e1da83bb1959 0x1fa61a787e90d3d 0x136426684b30cc1)))))) (q (q (q (q (q (w 0x1f0c3ed87c90f22 0x3436103884e8967 0x343e2a78cdf0aad 0x17f42ff82651311) (w 0x1d0c1784d118be6 0x344e25f84fa8e87 0x91a4f4c9e90861 0xd8c1a140f781ee)) (q (w 0x11ca68ac6950d1a 0x15642a984738916 0x1a5268cc5151a2f 0xd8c34a4d1b8a26) (w 0x297a68ec5130d1a 0xd0c34a4d1f858a 0x27a268ec5131a3a 0xa5c13c49e9872a))) (q (q (w 0x10ba690c5f30bfa 0x1ba2691c3f1040a 0x323431e46e9832a 0x125c2fd4c8d8c86) (w 0x20f409d88329a4b 0x34a6234845a9a4f 0x24d2695c305102d 0x1ccc3754d2d947e)) (q (w 0x34c6198837a9a5f 0xbb25b5c30316d5 0x12342ab47398e72 0x278c1bd4d33892e) (w 0x10fc1e14d358ece 0x10fe3658ae106ca 0x15642a9803908e5 0xdc01c85fc88e7)))) (q (q (q (w 0x34e60c185a69a6f 0x51a69dc4d50cc9 0x297a0a3c00b0022 0x246269ec2a70556) (w 0x2b7422d4d3f84da 0x350e5c785a49a83 0x297a6a2c60f0be9 0x2022041c083010a)) (q (w 0x176c1f1863f0ca2 0x2b8436389b906ba 0xf6436f40858d96 0x1b221f1c6a10d1e) (w 0xd0c4dc82611a06 0x1a3407f808507c6 0x1b6a042c6a10d1e 0x100c36e43e38c9e))) (q (q (w 0xd742ed88090ca2 0x1b2c57086c71372 0x340c67b80849a07 0x1a3c34680ff07c6) (w 0x130432140858d42 0x13845154d038c7e 0x293e1818a4e9457 0x351e05180b11021)) (q (w 0x32ba6a4c4e10ccd 0x34fc45d4caf89ba 0x352e270881e9a7f 0x33f626e8cfd0b75) (w 0x256a6a6c1230a85 0x7ec40c4d4f88c6 0x218a6a8c8e510e2 0x354e46d888102ee))))) (q (q (q (q (w 0x2be26aac1131469 0x13742674d578246 0x24e423184d29ab3 0x1bd637a878c9ab7) (w 0x21c26aec46316be 0x3c3dd4d5f8162 0x22326b0c9310026 0x5446a8013001e)) (q (w 0x3596231887c9ac7 0x21ec00780130f55 0x22426b3c87b002a 0x23a40078013002a) (w 0x25ee4bd86bc9ad3 0x17f26b5cc1108e1 0x118c4714d6d8b92 0x17242fa4d6f91d6))) (q (q (w 0x35ce3e185e69ae3 0x18fa6bac0ff0b49 0x13742dd4d778ca2 0x35ee04780d89af3) (w 0x19d26bec45509f5 0x202c2674d7f9582 0x360e32486709b03 0x36162e084c70389)) (q (w 0x3a6c3c5171a2d 0x16ea6c4c3b7077a 0x1a8436e4d8b89be 0x35c26380969b1b) (w 0x14d40b24d8f819e 0x14d6097804d02da 0x36462a98b330289 0x116a6c9cd350855)))) (q (q (q (w 0x19026cac4ed09e6 0x7c0224d978c9a 0x1bfc1274d99890a 0x2fc06082c71b32) (w 0x1bfe2288d7c858f 0xc0c6bec6010cc5 0x17cc2448a389b33 0x359a6cdc61f0bea)) (q (w 0x59a6cec3150636 0x281c2664d9f80aa 0x2a5c3324da18a82 0x1dc45218da3885e) (w 0x36962dd87b70f62 0x369e14982910881 0x134424280210089 0x8626f80c10b76))) (q (q (w 0x2ec63248bb114f9 0x34226d4c60f0ce1 0x195c3704d098cae 0x36ac16e8bd49b57) (w 0x1b4c4414dad8cae 0x2b0436d86a71b5f 0x195c370840310de 0x1b5443f4db190f6)) (q (w 0x36c46898a491b67 0x36b4370840310de 0x1f40ce4db18cae 0x28dc6dac5a30b4a) (w 0x158c2ba8875105e 0x221433885ff16b6 0x2ea436d852f0d2e 0x13bc43b845b0412))))))) (q (q (q (q (q (q (w 0x213c4388db109ee 0x100c20982dd081a 0x21ec26a8dad0dc2 0xffc36e4a378cae) (w 0x2b042de4dad8d5a 0x273c63c85ba9b63 0x20bc107842d0ede 0xf0414c83eb10e2)) (q (w 0x1b2436f838d077a 0x21fa63cc55b0c3a 0x36de44186490da2 0x1dbc4e78bb90b75) (w 0x10bc17a86709773 0x101442782091772 0x156c6db86e107d6 0x2ee663c86a10c3a))) (q (q (w 0x2ee65dc841710e1 0x21dc55984eb199d 0x220a5dcc87b1772 0x21fc3508c798da2) (w 0x359c5dc8c7115c2 0x1a846d74bb998c6 0x36de5708bb910de 0x1ab46dcc3650dbd)) (q (w 0x36f632486dc9b77 0x1ab46ddcdbb0d95 0x36de6db8d671b7f 0x21bc3608a7d1b65) (w 0x36ca6e0cdb71772 0x16ea6d9c86f137a 0x2b0443b821113be 0x21ec3708acd07d6)))) (q (q (q (w 0x204443884d50ab6 0xbd46ce83190cd6 0x311c216466b9b66 0x83c2dd87b70ee2) (w 0x311e1de86c893bf 0x1b7c1f589df10e2 0x116c41788770d56 0x19c432a8c4f1566)) (q (w 0x13542ad887b0cd6 0x2ee46b38db30922 0x1b22335cdc11b6e 0x19ac35686df06ca) (w 0x13d422d466b9b82 0x2ee60c685a493bf 0x25ca6d9c4110dbd 0x327a6dbc4970916))) (q (q (w 0x1a9c3464dc181fe 0x371622d8dc38a1e 0x37043d5846d094a 0x371e03f85c910f6) (w 0x2d8423685190f55 0x1fc6e386951152 0x1eaa5b0c5c910f6 0xbc26e3c5190952)) (q (w 0x253c26989d593aa 0xd0c06984171a8e 0x1274008807700e6 0x372464f87aa9b93) (w 0x22046b3829104e6 0x1a541b186490ca2 0x30441328dc70d1a 0x1174244846d091e))))) (q (q (q (q (w 0x37142e48b610c7e 0x172443d8b611a06 0x21ec6e18c5296c3 0x314e2e48b6117b2) (w 0xbb46a382f501a5 0x19d44404dc385e6 0x20446a384d109c2 0x2f8c01f4dc781a6)) (q (w 0x1e446e382911ace 0x1dc0388dc30e82 0xa945ec82db08ba 0x12342448b610c86) (w 0x314c6088265091e 0x3ec2d44dc38b92 0x22822d4c5190d2a 0x16a43d548a18ad2))) (q (q (w 0x2d84629846d1b86 0xcdc04245a98b92 0x26ec50e4b618d1e 0xcdc5a58d670ca2) (w 0x172435080850d1e 0x2d2e25486429377 0x314e325861108b5 0xadc6908be31acd)) (q (w 0x17242fe82970016 0xaea15bc5a912e6 0xcec15d4d079a0e 0x359c3548dc38d1e) (w 0x17242fe829705b6 0x371e15b85a912e6 0xbb26e4c41d0575 0x38c19a874519e2)))) (q (q (q (w 0x28143ac837f06f6 0x21c41cb86bb0ff2 0xf2443c8869082e 0x25cc2ff86790576) (w 0x1a5c1a482a504ca 0x370c6e4886d110a 0x17f415b825d1a0e 0x1eaa683c5c90b52)) (q (w 0xcfc69048039006 0x200e2fe8803001a 0x359c15a82b718f6 0x17242fe82971a0e) (w 0x19ca6e1c5a912e6 0x1f6c6a44a37946e 0x204418282ed12ee 0x12643d58d3701a6))) (q (q (w 0x22043148dc30926 0x200c34786a1146e 0x359c16a82d9056a 0xa9415b8dc71a0e) (w 0x17f414b82650bfe 0xade2d489730b92 0x1bcc2b787eb0d3d 0x26b435f86bb05f6)) (q (w 0x278c52187ef0cc6 0x20bc1cd837b0eaa 0x21a4690803b02d6 0x21b42fe826510f2) (w 0xca419b835d06c2 0x12641a486a90d1e 0x22043148cb51ace 0x26ec3248651110a)))))) (q (q (q (q (q (w 0xa5c2ff867910f6 0x19142d489730bfa 0xade2e482b70c7e 0xd7646f8569106d) (w 0x15be46485691069 0x20fa2d4c4930c51 0x2482401c5630ad2 0x200e401884d0aca)) (q (w 0x26ee48285751079 0x17a251bc575105d 0x115427e4cb588c6 0x370e2de8d0788a2) (w 0x26ee40189bb1225 0x371e2a7848d1315 0x2526e4c56311e5 0x714370806f0992))) (q (q (w 0x13dc6a34dcb837e 0xade15b88829b9b 0x1fb263ec1eb18f9 0x24a46c48013002a) (w 0x21ba6c4c3bd076e 0x21da6e7c41d0842 0x26964d288110422 0x36ca6e8ca950cc9)) (q (w 0x1b4c4638dd38d52 0x22cc1888317195a 0x1c0c38d4dd5882e 0x5c404081d5017e) (w 0x137c0fd81bf038a 0x32b26ebc5951176 0x7026ecc3190626 0x75405f81710102)))) (q (q (q (w 0x2b4c3db871f0e0e 0x41c6ec88c509d2 0x2b8c40a81fb1bae 0x10d421d82f51baa) (w 0x22ec2ad841b10da 0x193c3704dd78b2a 0xbbc15688c31bb7 0x5dc0ea871b0e7e)) (q (w 0x214c0588ddd83e2 0x165462788bb1bae 0x21b421a82f5117e 0x375e20b88b30836) (w 0x106c6efc0b110d9 0x37742e088ba9bc3 0x21b421a843b05ea 0x378420b88b30836))) (q (q (w 0x379626e88c49bc7 0x16ec25286410c96 0xbbc15282ad1186 0x1c6c38b873f0f5a) (w 0x130c0e04de78ab6 0x379c0ea81710b4e 0x214c2e088bb03ee 0x10ec17a8de11bc6)) (q (w 0x22cc20d886d086a 0x130e6eb8835082e 0x22fc21a8a9d08b5 0x17ec6a788c09bc3) (w 0x9946f084970916 0x4542ad82f5141e 0x22ec0fb8c491172 0x20d445f84c31566))))) (q (q (q (q (w 0x2c420d886d1bae 0x25a261c41b10da 0x13143704dd780e6 0x378e45f8ab31bc3) (w 0x5c440a81fb161d 0x377442981c11baa 0x10d421d82f5098e 0x105c459841b10da)) (q (w 0x375645d84d50ab6 0x19b438d8a451189 0x7dc36481d70bfe 0x116c41a8533022a) (w 0x135421c8dd5189e 0x378c45d8491117e 0x106c43684c31172 0x21b405882f5086a))) (q (q (w 0x2dbc4294a458836 0x1c7c0588ddd03aa 0x22ec0fb85bb0f6e 0x31242c08835098e) (w 0x130c26a8a450b12 0x10ec17a88bf0ab6 0x22cc20d886d086a 0xab467244c3882e)) (q (w 0x1f9450282ef054a 0x135425f84c50cce 0xc4427f4a458162 0x116c35785bf195a) (w 0x124c33688c5148a 0x21b421d82f5117e 0x1b2c20b88b30836 0x130c366829d0bfe)))) (q (q (q (w 0x70442944ff8872 0x754336c17102ee 0xb7c33387e50e3e 0x205419181fb09d2) (w 0x291646282f515c6 0x1a945b7c6d3118d 0x105c4598cad19cb 0x29161888a449bab)) (q (w 0x106c43684351baa 0x17fc36584171166 0x22ec21c86cd053a 0x10ec26184ff0b86) (w 0x186c357845a9bab 0x1b2c45f8dd51bb2 0x1abe21c84c30d9a 0x214a672cce51bb1))) (q (q (w 0x7540b88177037e 0x10ec1b784350162 0x22cc21c84c30d96 0x375620d886d082e) (w 0x7626eeccd50e35 0x43c0b88de38162 0x20d404681690376 0x37540f881f710a6)) (q (w 0x9741b783231bba 0x1abc2ff843505ea 0x22ec67288c5053a 0x1b3421d84ff0b86) (w 0x22cc21c84c30d96 0x1abe20d886d082e 0x1abc522ca451959 0x13fc2e188bb19ca))))))))) (q (q (q (q (q (q (q (q (w 0x1b2c36685ff053a 0x10d421c843b0986 0x105c459841b10da 0x13fe6ec8a448987) (w 0x12ec24285250efd 0x2b4c2dc802919de 0x2c1c0ea80bf0182 0x1c7c38389cf05e2)) (q (w 0x199c3f287e3140a 0xc5c571881509d2 0x22f444388b709fe 0x12ee6ec88c505ea) (w 0x2fc0ea80810cd9 0x2dba27fc7050df2 0xab432288c3143a 0x1f8c1778665054a))) (q (q (w 0x205427484ff0e82 0xc5c65644ff95c6 0x1804460466d8622 0x231417a84bb09fe) (w 0x26fa25dc66d1bb2 0x13fe45f81d502e2 0x1cbc4a9851d0e49 0x7c32282710c82)) (q (w 0x18143038601097a 0x199c05f80c10cca 0x230c2df85c109aa 0xbbc17882a5055a) (w 0x1c6c52187030e7e 0x22fc25d88bb09fe 0x10ec17a88bd116e 0x231420b88b3086a)))) (q (q (q (w 0x2b8c26188c91bb2 0x19b440a841b10da 0x12fc26286408977 0x17046f08b08897b) (w 0x7cc45d88350b7e 0x10ec45f84bb03f6 0x205420d886d086a 0x2aac2e144bb8cda)) (q (w 0x13fe083816e8987 0x7522e1c0b103ad 0x294378466d8162 0x1b7c3548b6e8d5f) (w 0x12ec20b88b3086a 0x1c966bc88c48977 0x116a397c0b119f9 0x131436f8a458d62))) (q (q (w 0x1b7c2628aa8960f 0x702554c4910dc2 0xee427f4ce58306 0x4bc4444dd5989e) (w 0x10543704dd98252 0x379e264808d1bbb 0x166a6f4c21d0b81 0x17426f5c44f08aa)) (q (w 0x1cc66d45d185c2 0x12ee20c84ba99b7 0x3542685c3ab1a15 0x4c46ec49a5934a) (w 0x202600a88089aa3 0x1fea3f4c67d0fd1 0x177462947fb8bb2 0x116622c8abe98a7))))) (q (q (q (q (w 0x14d255fc56518c9 0x9846ea453584b2 0x2c1e2ee8b0698cb 0x14d2047c08f1bcd) (w 0x83c5fe4535801a 0x137c05184d097fb 0x23546b14dd588c6 0x2ed601a8bb49ac7)) (q (w 0x3766005800d0339 0x1b9a6f3c03d0bf5 0x1f0413144a18942 0x176c2ee86709bdb) (w 0x37c610188569bdf 0x37ce2fa8c110c51 0xaea6fac8951a81 0x37de31f863d00fe))) (q (q (w 0x2f6403f82d50575 0x2740604bd9943a 0x10f436e40438086 0x2fee5fd860a813b) (w 0x22121b6c36d0d91 0x18044a44df98c02 0x105436f4dfb9276 0x4c00a87e09bfb)) (q (w 0x17f26ffc935001e 0x14bc2a94d6b9ad6 0x380e07a81449c03 0x2de2264c4c9012d) (w 0x24c1744e058c92 0x1f4e3e980c08127 0x3c00980150491 0x541214e078bb2)))) (q (q (q (w 0x382e27088289c13 0x12aa3b1c7230ec5 0x15bc45c4e0d897e 0x384630086ba9c1f) (w 0x2cca709c5130d19 0x5cc3784e158a26 0x6342d34e1782ea 0x124c24886cc9c33)) (q (w 0x3876258877c9c37 0x1eaa70fc3051021 0x9cc6b54e2181ea 0x389630085e69c47) (w 0x392713c4630bd5 0x45c4c440e588c6 0x381a4c4c39b0ad2 0x311e3648c47076e))) (q (q (w 0x38a61d483b11c0d 0x38ae03d807f1545 0x349e29d813f1a4d 0x54009800f0fd9) (w 0x3c1224e2d9252 0x1b643384e2f802a 0x2aa433a4e318d92 0xc6430e8e338d9a)) (q (w 0x34b47194e3584b6 0x19543704e338d6a 0x223271bc6ab08b6 0x38dc36f4e398daa) (w 0x1ad46968e330c36 0x1b7433486c89c67 0x25764ae82f08cd3 0xfa334c6691c65)))))) (q (q (q (q (q (w 0x1b447164e378c1e 0x3c6b0824514ea 0x1ab470380150026 0x38d433485df0d42) (w 0x358a334ce330626 0x35841fd8e338da6 0x5470388091436 0x102420686b51a5a)) (q (w 0x1a843644d2d8cd2 0x18365cb860c9c6b 0x38c25cbc4ef08b5 0x19a469683190c3a) (w 0x1b5420b8d628cd3 0xedc32486571c5a 0x3622696c669077a 0x286c6b086d114ea))) (q (q (w 0x381c12382451c63 0x38ee33483b7077a 0xf244dc82bb1c61 0xedc1de8e07075a) (w 0xfec36e4e318cd2 0x177c71888d51c7b 0xef41db8e3b001e 0x360a718cd2d0cd2)) (q (w 0x35843688d89013a 0x176c71e89b91436 0x34b471880130bbe 0xedc1de8e07075a) (w 0x10f4338409d8cd2 0x34b404e80150bb6 0x1b7433483b7077a 0x34b404e80150bbe)))) (q (q (q (w 0x27633483bd076e 0x19a433886c31905 0x34b404e840d0626 0x24e15f8092813b) (w 0xafe36986d111b1 0xeb609181131079 0x227221ec26d0f8d 0x19a60098015001e)) (q (w 0x20dc4378115119d 0x20d408a88b88d87 0x7dc40f47c7875a 0x245c3344d2d83e6) (w 0x5400787b88cd3 0x358248bc9250026 0x9b45074925802a 0x2324136893c9ac3))) (q (q (w 0x38c628985a49b13 0x38ee24484911295 0x38f658c80b1130d 0x118c71fc0b109a5) (w 0x390e091837e9c83 0xbc417680631a3d 0x391e0bb8c7c9c8b 0x1f7e18187df1b31)) (q (w 0x179a724c7390855 0x2b1233dc6bb0cf6 0x1aec4d585e70d2e 0x2b164b389d7154a) (w 0x21da725c2b51aed 0xa941764e4d8162 0x1d9c38b866c9c9f 0x394e181842e9ca3))))) (q (q (q (q (w 0x39561ca81f50859 0x38472bc32f0701 0x333630b8ccc9cb3 0x31a272dc0b1141d) (w 0x1d2c3f54e5d8602 0x177c2ed86c68e97 0x2a7c4a788ee8fd7 0x398614c83209cbf)) (q (w 0x2a161ca8a8516d5 0x1342731c5330b39 0x9741e34e6588c6 0x31063248c40878f) (w 0x399e17382e101a9 0x2f2a734c09f10e9 0xe845e54e6b8ee2 0x39be4b4842a9cdb))) (q (q (w 0xac266accd50ed9 0x39c617682f100c6 0x3042596c5711659 0x12245a64e7384ca) (w 0x941384b4d8be6 0x253273ac2ed05de 0xe443794e778592 0x2c443a4e798732)) (q (w 0x39f6608845a9cf7 0x39fe375872d1ce9 0x1cc43ea8e771ce9 0x15ac25c877f0efa) (w 0x16ec2dc86070c0a 0x290c4e786670cca 0x39ea303c76d0ede 0x415841318262)))) (q (q (q (w 0x1464546473184e2 0x191e25c86468fab 0x30442fe8d3708e1 0x334e3008cd29a6f) (w 0x35a73ac291007d 0x5ec3734e778442 0x3a0e30786c89d03 0x1902742c5950d95)) (q (w 0x192e3258e87894a 0x2db4744cb090b7d 0x241440e88591d17 0x7a40fe81f903de) (w 0x3a360fa883d1212 0x3522747c083017d 0x2a4c5604e91861e 0x216411589be9d27))) (q (q (w 0x3a56484817102ee 0x226274bc11f0dcd 0x360a74cc4110826 0x332444c4e9b8c26) (w 0x37465218dd09d3b 0x1a8436f4e9f8eda 0xabe34b82ae9d43 0x1924751c6d51219)) (q (w 0x33444854ea58dc2 0x193c7444cd18c02 0x2d9a753c6d5121a 0x3a9a754c7670e2e) (w 0xf2c5004ea79212 0x2c22500c1d30e32 0x3a6474e4eab898a 0x16fc55485c09d33))))))) (q (q (q (q (q (q (w 0x3ab636989109d3b 0x1b3e1e0861d0d9d 0xdea757cead119d 0xd8c36f4eb184ca) (w 0x1a5c53e436386be 0x3ad629986de9d67 0x16fc2e0858d1b29 0x3ae65d884149d6f)) (q (w 0x363275dc40d1131 0x1b4c48689110ca2 0xab41314ebd8daa 0x8c01582f30bd6) (w 0x33c43b9870b024e 0xdfc698832b065e 0xdea698c26d06f6 0x179a75fc39904ce))) (q (q (w 0x1f0437582630516 0x29405586f10dce 0x3b0613682ed05e6 0x3b0e179837903b1) (w 0x3a5a740c1791d01 0x98c2f34e978232 0x9ac1338a5c9d8b 0x180a763c2a70556)) (q (w 0xcbc52e86f11bda 0x3b0417b82ec8c07 0x26ac195832f07a2 0x1d9c4bb89e30f86) (w 0x7f421686d50da6 0x3acc5304ded84da 0xbb41818d31121e 0x25dc4f187c312ce)))) (q (q (q (w 0x243413687670ed6 0x241447a8ded0daa 0x3502698c907112e 0x19240c18bd515b2) (w 0xc0c104890f10b2 0x2424215842d05ea 0x278c1e889aa9d83 0x244476087671a62)) (q (w 0x21d436a86d3121a 0x23d44898a091bda 0x238c4828897120e 0x243a698c8b904da) (w 0x2c44d94ded9b06 0x238c482887503fa 0x321c30d8d829367 0x242417a8303121e))) (q (q (w 0x17fc1c68e349d93 0x2a943b385e71d82 0x3b24176873d12ee 0xf4c1e886911366) (w 0x22e413689050652 0x243404285c50d42 0x34c436989110daa 0x2d4a764c8cf11c6)) (q (w 0xc0c4878ecb8c92 0x313c3278b529d9b 0xe341ca872b107a 0x24447648ecd1b26) (w 0x34c436a86d3121a 0x22e4467890904da 0x1c2c0934d3191c6 0xdfc5308cf10046))))) (q (q (q (q (w 0x278c4b382ed05e6 0x3b043b3876b12ee 0x1a3c4d98697038e 0xcac19783d307a2) (w 0x22e444b89070652 0x1b5448685c9120a 0x282436989111216 0x233c4718d311226)) (q (w 0x3b040fe88748e17 0x1c2c4d549b3885a 0x26cc3b389e31172 0x1b5448686d31222) (w 0x24144718a091226 0x30446e2470b919e 0x2c5c38589b384ca 0x1b4c48689110b92))) (q (q (w 0x242c46789090daa 0x195422d470b9a62 0x3b062e480849b8b 0x1b54369890d1222) (w 0x233c698890b0e16 0x34c60548a5c8e17 0x172434782af0be9 0x366455e89aa9d93)) (q (w 0x1d4c4d54abd84da 0x172460882650ea7 0x116c1818abd1216 0x1914324864f121e) (w 0x244436f86e10d4e 0x1b4c1e583cd121a 0x22e448489130daa 0x238c467870b07d6)))) (q (q (q (w 0x1b7c3508910957b 0xfac55e8ecd8da6 0x21d2385c8cf0e16 0x3b3e0e78abd8836) (w 0xbd42ff86011bd9 0x8c01582f10bd2 0x3aee2048eba9bdb 0x2a62768ce971579)) (q (w 0x198c4874ed395e2 0x2f545168b969dab 0x243c40e86490ce6 0xbd448482fb05f2) (w 0x3b5e0528abc972f 0xbfc48786491475 0x2e5c76b8a5d0502 0xbcc176802305ea))) (q (q (w 0x225c484890711ea 0x360a76cc26d0bc2 0x17fc300890f0632 0x98c0158b109db7) (w 0x332a588c5e70bd2 0x243c75d88990c92 0x1a7a76dc6011db6 0x98c2b587810fce)) (q (w 0x1f9e2f386bb0d7e 0x3b6c48783131b05 0x1f9a76dc5ff0c02 0xdfa76ec967154a) (w 0x1f9a76cc26d1db2 0x1d544f1898f0fde 0x244c76e873d1db2 0xcac1368911121a)))))) (q (q (q (q (q (w 0x29740558abc9db3 0xbcc1768ed7172e 0xe6444b890711ea 0x76455e4edd9226) (w 0x1efc23286ef1dae 0x1be42f385e904c6 0x3b7439e8741154a 0xcbc136889711ea)) (q (w 0xf4476c837507a6 0x1b4c48689111db6 0x233c482870b0daa 0x2af276cc8b91226) (w 0xf5c179802719de 0x1a3a76ec89711ea 0x23d458880db0686 0x179c2e28911112e))) (q (q (w 0x1bba76fc8b904da 0xf5476f846501da 0x1e642828edd0556 0xd241ac87bf0f82) (w 0x1f9c13186970ad6 0x179c2f486bb0d7e 0x1cfc4c7875d0fde 0xdec3aa875113c6)) (q (w 0x9b4482889711ea 0x1b4c4888edb1172 0x244c46786d5121a 0xf5a076ced90e16) (w 0x1d6437d83811d9e 0x1f0413185e70f96 0xbcc1768b971cf2 0x24444868897120e)))) (q (q (q (w 0x1c34093434984da 0x98c58887bf02f6 0x179c2f48e590056 0x275c55283d70702) (w 0xd2439d873d0eba 0xe6c136889711ea 0x1d6476883808057 0x1f0413185e70f96)) (q (w 0xaac1538e790dd6 0x3b41c883990056 0x23d41368edb1db2 0x1c2c45c8897120e) (w 0x244436a890d1226 0x243a015c8cf0da6 0xa0417f803f0c22 0x3b5c0118a5c81db))) (q (q (w 0x225c48388f506fe 0x207411680d6824f 0x25cc182848f0912 0x29842ff8609107a) (w 0x49c4f187ef0d76 0x2e5c07686f30fa2 0xbcc176809905ea 0x242c2e48897120e)) (q (w 0x3b623a88b90656 0x5b40b582230219 0x25cc01f848f0776 0xdfc2ff883d021e) (w 0x259c4eb86bb14c2 0x2f8445c80ed0e7a 0x2c5c22d8db70652 0x3b648589090b92))))) (q (q (q (q (w 0xbb45cb80af1a61 0x225c48388f505e6 0x378a093c8b9119e 0xdd409387410df2) (w 0x1a5c28c80ed0732 0xf4434786951152 0x241445c832907a6 0x242c20d88750b92)) (q (w 0x1b4c48886d5121a 0x1baa076c70b119e 0x7641bd8e970722 0x35643c9871f0eb2) (w 0x29d424e890f05fe 0xa9415583d519d6 0x23d417882f3172e 0x17244828897120e))) (q (q (w 0x1b4c48886d5121a 0x191404082d2824f 0x88c5cb86e10382 0x3a0442c86eb081e) (w 0x23d41eb817102ee 0x46469e8897120e 0xe041c8811f0f8e 0x1d744eb8ebf06f6)) (q (w 0x49c39d873d12ee 0x225c48388f501da 0x21d405889131172 0xac485870b0836) (w 0x1b5448686d31222 0x172458b89b3119e 0x2434488802b1216 0x233c48486d50da6)))) (q (q (q (w 0x20630b8c468057 0x3b605580a50ddd 0xef475d8ebd1131 0x1f6c59242d3876e) (w 0x179c5a987c30c8a 0x9b41698e350bfe 0x21476085c51216 0x1b54369890d1222)) (q (w 0x233c015809d121e 0xae38589051172 0xb2c1a4c2a705d9 0x18ac76d8ec486b3) (w 0x1a9c36f43758cf2 0x2af2232c45b07af 0x3a9476a45058232 0xb441ac89770fb6))) (q (q (w 0x1f9a1acc3eb0596 0x278c4c787ef197e 0x1bba379c37b0eaa 0xe0476b85050046) (w 0x1f2c502875905e6 0x39e412787c106ea 0xd6437983910732 0x241c47a826d1db6)) (q (w 0x244448688b9112e 0x110418b8e9886b3 0x21641bd838d18de 0x7ec0f889d7103a) (w 0x49c4da873d03d2 0x24341e583eb120a 0x49e36989110daa 0x49c1328c1108c9)))))))) (q (q (q (q (q (q (q (w 0x106c58b88750162 0x24241ac890b0b92 0xfac38589051172 0x243401583cd0796) (w 0x233c36989110daa 0x49c7508912824f 0xac1f586d31222 0x1924339402b919e)) (q (w 0x243c40e84f7024f 0xd6617a83030602 0x1f0c3018ded06fd 0xaac153897713c6) (w 0xd642158e490ece 0x225c48388f5121a 0x13dc2e0437584da 0xd647378ec888cb))) (q (q (w 0x17243538e7c8a0b 0x1bce27b8b648c07 0x2b0237dc7c710e9 0x1c2e3248127145a) (w 0xc6475d8ccb1131 0x2424324870b0626 0x16fc7558bc88e17 0x14641a1470d8b82)) (q (w 0x994282468d8d1a 0xf441ba8e491216 0xd6436989110652 0x35021bac6d5121a) (w 0x304458b8d05064e 0x994136890b0b92 0x1b5448688b91212 0xac46786d31222)))) (q (q (q (w 0xd641ba8d928a0b 0x1d4a1bac6d5121a 0x14141ba83cb079a 0x22e44898a090846) (w 0x1b5448688e306b2 0x108a1bac02b119e 0x2acc2d385bf03ba 0x2145a9864f0c6a)) (q (w 0x1b54486890906ea 0xac46786d31222 0x14164cf82ee86eb 0x216404f83051c8e) (w 0x8c4115881d107a 0x1a5c668473b8466 0x1d4648886bd0d7e 0x281438f80b11d85))) (q (q (w 0x16fc2ad87510ff2 0x22e419483d10e76 0x1b4c488870b121e 0x3a5448986d5121a) (w 0x1cee467802b06ea 0x207441e809f03a1 0x7460f482330462 0x3ec36f84090685)) (q (w 0x243c35e87510d2e 0x1b4c48883750e16 0xac46786d5121a 0x2c242e48b168e17) (w 0xdf454d87c71216 0x156c38587f90eb2 0x1cec0e889bf0b7e 0x1b5448688b91212))))) (q (q (q (q (w 0x3a5448986d31222 0x746467802b06ea 0x1b6c4a9899913e5 0x3a9c2df85c1145a) (w 0x1b5448689090462 0x2af2385c6d31222 0x22e4489839b03a2 0xac1ba870b107a)) (q (w 0x193c55941d1919e 0x7441698b530e56 0x1b4c486891106ea 0x233c484802b0daa) (w 0x74621088748057 0x2262169c5c91ad5 0x19021bac3a90762 0x277a1d4c2d505c2))) (q (q (w 0xc5444c470b89de 0x7f40e8473b8636 0xda41b286dc8ea3 0x1d763d48ba88ea7) (w 0x322a3ccc12b1395 0x1efe3958e35092e 0xa6444c82dd1b55 0x1aea3a9c6490ea6)) (q (w 0x10b43b589671d66 0x360c2ff86e107d6 0xe3448986490ea6 0x244c669890a8ea7) (w 0x26743b68a430606 0xe344828753121e 0x1f9e1b48db88fa3 0x2872454c29f1691)))) (q (q (q (w 0x37cc32882651c9e 0xac2e488a91132 0x25dc3e887e71d5a 0x243c181899d0ece) (w 0x1d4e467838d0ea6 0x16c425880a3099d 0x16e42dd85710ad6 0x1d9c3b7880b139e)) (q (w 0xfac20a842f033e 0x238c482890711ea 0x26f437087d189aa 0x226418d829d103a) (w 0x19245e182f50c92 0x207418087d08fcf 0x29f4353845b09de 0x28ec5ea82570dc2))) (q (q (w 0x244c48487e7024e 0x1f465d8864911c6 0xaec3f3c2d71b55 0x173453a863d00fe) (w 0x2f8a3e8c6490fa2 0x233c75688a98b92 0xb5c370498f8056 0x287474d88991333)) (q (w 0x263c756864917b2 0x10ba3e8c8cf0fa2 0x199c3f2877114f2 0x263e18186a909ba) (w 0x26ce1f58cd5085d 0x18044718303120a 0x156c098816c9397 0xbbc11084dd1b4a)))))) (q (q (q (q (q (w 0x10bc1f883cd10b2 0xe843b88a05107a 0x19146cc87df0fca 0xc8414d89cb0dc2) (w 0x233c181802b0ea6 0x241448789131216 0x4c63e8832511c6 0x4c609886511785)) (q (w 0x28c2498e771039 0xbbc13280990546 0xfc41e6885905da 0x281441e842f00b2) (w 0x116c3f283a10ee2 0x193c3538d990fbe 0x272c37086df0c8a 0x24444c789091132))) (q (q (w 0x180446783030da6 0x1b823efc8e3120a 0x4c43ef86511366 0x244c482890b0c02) (w 0x1f4448783030ea6 0x1374303413191c6 0x241c47a876712ee 0x1784315802b06e6)) (q (w 0x180e32786028c0f 0x10bc1f586e10dbe 0x242444c82730c0e 0x181e01588a90606) (w 0x181c32889991439 0x4c4756890f1226 0x238c48288cf0fa2 0x243436a88ce8263)))) (q (q (q (w 0x184427a86748c0f 0x233c0988ea28ea7 0x233c7658eac8263 0x1f7e2778ba88fa3) (w 0x1f4646787d11d45 0x17fc331864516a5 0x19445a9498f9c6a 0x1b4c488898f06ea)) (q (w 0x1db4521890f0056 0xc0c46783eb085e 0x4c447187d1121e 0x1f4476688ce8fa3) (w 0x1d444678ea30262 0x4c647189050056 0x31ea3a8c61f08b5 0xf5417747d1867e))) (q (q (w 0x233c1ac80b103aa 0x1d9c4bb87170262 0x7444678ea311c6 0x89474e498f8056) (w 0xfc41d08859107a 0x2424217843107d6 0x20f442888589367 0x16f42e08b090452)) (q (w 0x243c40e8a2509ee 0x26cc17a83030602 0x233c4848913131e 0x1caa428c13111c6) (w 0x2bd432783751566 0xdd648486a116a6 0x2c42678ba703a9 0x30b455985bd09aa))))) (q (q (q (q (w 0x108443a890906ea 0x1c5c4058ea30056 0xdd64288131119e 0x2acc22d8e1b0b79) (w 0xfac1c68a9d1bb6 0xd64484842f0862 0x1d9c303813111c6 0x35f2098c85106ea)) (q (w 0x16fa1acc601100a 0x8bc75b43759566 0x238c74681d0900b 0xbba098c02b0262) (w 0xe5c42941d18146 0x1d263a4833490a3 0x29c24c7c0a1192d 0x261c2dd49b38602))) (q (q (w 0x277e22e85fa9397 0x5f252ecb19128d 0x325a0bec0090e26 0x267c17947138162) (w 0x151a538c1d7133f 0x1d2254dc443088e 0x10c23a4c23f01ce 0x2cfa55ec3930616)) (q (w 0xfda588c123163a 0x27c4e247638ec6 0x2d961c78cf29693 0x5f25cbc46314d5) (w 0x35325ecc0a7015a 0x18843664c4793f2 0x136c5824c7b88b6 0x2d2222fc45f0ac2)))) (q (q (q (w 0x183c4624b498602 0x126402d4c8b9182 0x137c26e882680b7 0x1d3e3a7837c997f) (w 0x33461ca8117150d 0x20d2669c08d08b5 0x20e266aca6719d2 0x277a550ca671542)) (q (w 0x45c4174ce984ca 0x170a698c53b0f8e 0x4c7174d3d822a 0x1ab41dc86ca9b27) (w 0x36e60558e169b4b 0x5aa6f6c3031289 0x1eb2717c0530782 0xfd41274d739ae6))) (q (q (w 0x2674217839f073a 0x19244a14e498606 0x24c44924e4f928e 0x39660518828924b) (w 0x39be18080a314c5 0x39de41583971029 0x1c6a73ec6390579 0x18e45f44afb95f6)) (q (w 0xc0c56a4be980fe 0x3a6626e88ee9d2b 0x24a2751c0a31031 0xc0c6af49298da2) (w 0x3c429b810c9d4b 0x2c644e8899c81e3 0x33ce3be8cf29d4f 0xd4416282850ec5))))))) (q (q (q (q (q (q (w 0x12e431684a29d57 0x3ade74a8d591632 0x3aee2d785ad0efd 0x17a275ec3cd05dd) (w 0x275473245e992ba 0x3ac3f9495d84da 0xfd414283a48fe7 0x10bc21882f107e6)) (q (w 0x1ae21d2c7410ede 0x19c24eac5d70ba6 0x183c3664ebf8522 0x1b9c14686ea9d87) (w 0x3b1604581c0851b 0x5f2764c053019d 0x104c7624ecb80ce 0x3b3e08381649d9b))) (q (q (w 0x3b460838411037d 0x31ca76ac47708cd 0x2d942164c73875e 0x19442098d8c96cb) (w 0x110c22288b09daf 0x296e52d83809db3 0x133a76dc05302c9 0x8444074edd8c66)) (q (w 0x9dc1244edf8412 0x1a943654ee18b96 0x27e40724ee38772 0x9b465a4ee59016) (w 0xe5c2b186be996b 0x1dce3b98cf09dcf 0x219a774c3fd1131 0x543ec485190a2)))) (q (q (q (w 0x358a775c013001e 0x1ef2776c4130822 0x3bbe009800f002a 0x229c49588ff13b9) (w 0x3bc61e2816c93bb 0x31ea779c29502d9 0x1a943644c7b88b2 0x3bde0f888569deb)) (q (w 0x364a77cc6d31195 0x7c442a4efb85aa 0x358c36a8e2c9dfb 0x237436a89409dff) (w 0x1b4448642bf857e 0x10346d54f019222 0x236c70888de9e07 0x10247034f0591ae))) (q (q (w 0x102477f4f07881a 0x1b544a14f09881a 0x1b544374f0b91be 0x7ec4074f0d90fe) (w 0x3b741774f0f83e2 0x1edc3d68a051016 0x387e70f88809e23 0x230a789c60f0b95)) (q (w 0x24fa78ac8b30daa 0x204278bc8db055a 0x21ba686cf0f1a1a 0x34ac46d4f0f8162) (w 0x2c4e0f88b129a57 0x8675d87010041 0x1c0615286451335 0x203a4cdc1ed10b5))))) (q (q (q (q (w 0x354c182881702ee 0x3c6e25482509e33 0x3c760fe81f71071 0x3c7e0fe820f105d) (w 0x20b2790c4111ad1 0x213a791c1f703e2 0x3c8e791882f0406 0x3bba792c64915fd)) (q (w 0x118c49c492d925a 0x31e663c887e9ddf 0x23aa793c57511bd 0x3c9c41b4f298c02) (w 0x7ec106882e9e4f 0x20440fb880c9e57 0x17ec46b4f2b9e56 0x89c18884409e5b))) (q (q (w 0x3cc620389249e5f 0x3c1c799c8091435 0x1a847508af50812 0x33dc310859a9e6b) (w 0x236a79bce350e56 0x3cee49f8f398daa 0x353a79ec6491bed 0x1b5449b4d4f8162)) (q (w 0x102c7974f3f91ae 0x17c62f885589e5f 0x167a7a0c61d0545 0x50c1244f4388aa) (w 0x13042d34f45827a 0x3d261f581be9e8f 0x36024e5c4dd1395 0x3c7044d8189be)))) (q (q (q (w 0x2b9c46d4e098026 0x1564245859e9e97 0x38043594f4d8aa6 0x89c0df4e019506) (w 0x3d4626e88809e9f 0xbba7a9c2e10645 0x31bc4234f559a8e 0xbba7abc8370daa)) (q (w 0x217477549b19362 0x21242b2890e9dd7 0x3d6e0ca8e309eb3 0x3c2264c2e70991) (w 0x4cc69340f186de 0x34c61b98d309a4f 0x3c22776c4051dd9 0x115c6284f0987f6))) (q (q (w 0x28ee6f78a3a98a3 0x191a5fdc5d317f5 0x8fc76346478baa 0x180e2ef86029d8f) (w 0x2d22745c2211d15 0x7e472e4b4983f2 0x387e78c8e1e9cbb 0xb1a5edc9d517b5)) (q (w 0x1a9c52342c7847a 0x3d7626f84ce9e33 0x291216dc2db1b25 0x291613086df186a) (w 0x320a7afc5691019 0x370c3594c838d2e 0x205a6e1c6df1506 0x3d8e4148f618da6)))))) (q (q (q (q (q (w 0x212c7b2c6d3106d 0x211c36a88369ecf 0x3c5c18288249ed3 0x13f42e04f6b855a) (w 0xd744674f6d958e 0x3dc60f9880e9edf 0x218a58acb15105d 0x30aa7b9c88103d6)) (q (w 0x11027bac5c112a6 0x7ac7b84f77880e 0x16346174f71962a 0x27fc2e04f798b7e) (w 0x3dee5e485be93ff 0x39927bec5f311ad 0x2a6c47a4f7f89c2 0x24342b488469537))) (q (q (w 0x35f44b789829f03 0x233c2b188d09f07 0x3e16050895a919f 0x21da680c5631a01) (w 0x266e686881f1336 0x216a7b9cf731091 0x11745c94f8783d6 0x2d54555898a9f13)) (q (w 0x144c2d14f8b8a26 0x212c0f588649f1b 0x13b455585be9f1f 0x3e460bb8a2a89db) (w 0x2c5442781ff1021 0x36bc4374b159ee2 0x358c36989249b5f 0x3e4e36988d69ee3)))) (q (q (q (w 0x3e5646886d3123d 0x25147cbc6d311b5 0x243c2b1891c9f33 0x1b4c46f4f9b928e) (w 0x233a7cfc9491f3b 0x3e547cf85631d5a 0x118c26e8b049d5b 0x246a7d1c8d11f43)) (q (w 0x3e867d186d51f42 0x3e02467c8cf11bd 0x3e8e7b78f0b0daa 0x23447d2c6d51235) (w 0x3ea60fd8ad29f4f 0x11027d5c4dd16b5 0x12a42d14fad862e 0x2a8a7d8c5131f5f))) (q (q (w 0x4f450b4fb38952 0x3ede26e8e649f6b 0x21c27dcc3a116e1 0x20627ddcf1d1e3e) (w 0x3a94179420d841a 0x3ca435f4ea585da 0x1ebc3b88967133a 0x20da794c5bb0f6e)) (q (w 0x16927dec8cb041e 0x10844404fbf8a32 0x75a7e1c1fd1f83 0x137405889a70e2e) (w 0x3f1e4178fc58606 0x3f260878b710742 0x3f167e48fc510f9 0x24c27e4c6450dc5))))) (q (q (q (q (w 0x4e43cc49299252 0x1ce639c842e8f33 0x21c42ba8d5f1395 0x3f1a4e5c10f1072) (w 0x272c7e2810f0aea 0x272e08784190842 0x3cfc2b185b31f41 0x4e409885a70952)) (q (w 0x107420c810f1396 0x1ece3d986669397 0x3e86300830309ba 0x3f1636a8beb11d9) (w 0x232a7e3c6d311e1 0x2fac15f4fc59f8a 0x158c09885530a26 0x1cba7e5cfa10ab6))) (q (q (w 0x3f3e2d38fcd893a 0x154c28986d31275 0x3f3c2ad85630262 0x3f147e588d710fa) (w 0x107420c89cb0842 0x83610688389397 0x3c327e5c6d511d9 0x7f421085a70952)) (q (w 0x107420c89cb1f8a 0x20e409c8a169397 0x156c2b185750262 0x16ac28c88f09f8b) (w 0x357c67e849d0da6 0x224446584211f8a 0x3c840df4fc58832 0x6ea790c0531d9a)))) (q (q (q (w 0xebc00a808b0826 0x40c7908165074e 0x21c409581f110ae 0x7a42108fbb134a) (w 0x106447488911f8a 0x3c864e5841d0b66 0x40c7e2c22102c9 0x9547188f709f9f)) (q (w 0x4c47da825104a6 0x10647d0855b0ac6 0x1b4c7df893a9fa3 0x10747e888d70f72) (w 0x1eaa7e8cf211396 0x32cc6d74fd38842 0x3f4c210884f0842 0x3c847e8820903fa))) (q (q (w 0xe8a4e5c41d1396 0x754076875b0222 0xbec38f824f0e12 0x2c8c3db835305fe) (w 0x16ec5ad8f290f66 0x223c47388e109ba 0x20e217fc8eb0c02 0x158c2ba8131180e)) (q (w 0x65443882ff0ab6 0x5c41b986d311e2 0x154c09842ff9196 0x3eaa1a9c55b0ac6) (w 0x1b4c47886910d2e 0x3ec07a80fd06a6 0x180446582ff1122 0x62c42b42ff91d6)))))))))) (q (q (q (q (q (w 0xbfc210887103e2 0x1d6e77b88708747 0xe8c4488191030e 0x10747d082ff85fe) (w 0x10ba1d1c9cb0832 0x21f45178c079ca2 0x65418181710746 0x106420e82ff0316)) (q (w 0x3ec47b443a39396 0xafa728c1391ece 0x154c28985cd0c86 0x158c2ba81311ca2) (w 0x1f403d83a30ab6 0xe8e20c841d1396 0x64467d8fcd10f9 0x20ca77bcfa10f72))) (q (q (w 0x1eea3ccc0f50f32 0x3f4289888d0da6 0x15d4098879906a6 0xbfc1d18ef70ac6) (w 0xe8e20c841d1396 0x1e66210818b109d 0x10843d58187109d 0xe8c10481fd0f32)) (q (w 0x107420c89cb05fe 0x1b545f5893e85ff 0xe8e17f841d11b6 0x16dc26b85ad19e5) (w 0x23fc4538c071302 0x1c5c3d683f11256 0x345a3ccc0b103aa 0x1e647cd8e511e96)))) (q (q (q (w 0x10b47368b2d073a 0x75438b87670f5a 0x220443183f10162 0xe8c0b881950316) (w 0x236c20c88ef0b66 0x25121d1c41d05fe 0x1ef446d86d31f7e 0x272e31a86e08f33)) (q (w 0x9f412b84150b46 0xfc44f2838d0716 0x1a4443186970d52 0x24fc4a281870d2a) (w 0x3f41a986d50da6 0x1ef43cc80fb01ea 0x236c20c88ef0746 0x23bc7e182ff083a))) (q (q (w 0x1a4213ec41905fe 0x1b4447842ff8a16 0x7f442743a391da 0x21f23adc75b0412) (w 0x1eaa3ccc8eb03fa 0x3c2a679c89103fa 0x3e7a728c41d17d6 0x39443f0841d1f7e)) (q (w 0x1e441d24e5184fa 0x2afc18180b11cca 0xdcc48984dd08c6 0x3e3449e8933115e) (w 0x6540c5888510ce 0x1064479894700fa 0x23cc1818c06874b 0x221443383f10832))))) (q (q (q (w 0xe943f08a21030e 0x5c420e88df1f3e 0x9f447989471ca2 0x108444243a58832) (w 0x9f447983a503fa 0x14c069427d8832 0x2296452845a874b 0x29d2510c09901a1)) (q (w 0x29d23f3cf3d0fce 0xe2a603c249048a 0x360c51d8297053e 0xe2c5978e518c92) (w 0x29d416b8f3c965f 0x20a41d2884a9def 0x211c368884a874b 0x24ec36889369e43))) (w 0x1e53 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14647012050793696149510),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(16,2158003674857811199545077031855264946255767951643041210382),(21,117660227911766),(31,1044962122311057576),(33,82209907429036953385967623),(43,954875282531164297),(45,1049431081818857606),(59,129207784038539),(64,75264635322574957832405161),(65,16616688715103144019930474951534026758),(66,1121529913650462902),(71,7564029863616033464461),(73,39216972464638635146480075737721340042),(78,16712081601),(114,56831271426894235268499945912483201058),(118,14942159955973921456143),(120,134700644655253),(123,98416425255046),(128,64383048328715367900954771),(147,132506923434160),(152,117660630597718),(163,963870386017198219),(190,163425615864559321056148537350),(232,166029477363729),(239,123709554942103),(262,7084234350619175419937),(289,91819019944070),(290,94018043199622),(291,98416089710726),(292,124804368777350),(295,14905419600110310195234),(296,92918531571846),(297,95117554827398),(298,99515601338502),(305,194621209395299),(312,10847144912192706764806),(316,100066833784966),(317,126456052383911),(318,9150666050926625734753),(319,126456052375686),(326,16616688727486171559200521059907477510),(340,264949393987766173110248816646),(343,1693488165703065656),(344,10994736881380184383498),(347,1058472916629209118),(349,102266125508746),(350,128654404575370),(351,16242262202),(355,24846642993039092099235815724867576661325478240270),(361,8966176092743229816966),(365,1067478468093370536),(383,1099011914171326642),(388,123616834470152191827386402),(402,131954281685136),(403,123709554942107),(410,11289920815357093109778),(417,837769598330101906),(418,1089971177462849682),(419,1089973376620322962),(420,1360119526280503334),(425,63475689917244338323857497),(428,7627097171416228316220263823319101),(429,127243722429311588778786836),(430,9150422813659485626426),(433,1482931),(438,1121523863249158325),(442,1121521666641985696),(465,133056612008000),(466,4908858160339018662918310913572880),(468,129206173704365),(470,963853886832238615),(483,1116998273120706712),(491,16309199036),(495,133605831123131),(497,16376488141),(542,3837386676579871416342),(543,75264635255000071962632344),(550,14794739153262386675778),(556,1121528264047395029),(559,436896997509955606),(562,132506251952273),(563,12027736550504451858438),(569,1035946125889290383),(592,117571983898560719302574086),(593,1486246156249423882),(601,1616854395612930118),(605,12953460790),(606,129206643695786),(609,8412728725739174199456),(612,130302598029450),(613,13577312604386515877903),(630,8412728725739240947857),(639,65288783476248604570755208),(642,157783140155406),(643,1522279351851835410),(666,55616823422433217888854151),(680,972895731307823254),(695,9150404799260976144438),(724,1117024664621293736),(728,30226576963107594317611036),(737,157232310509590),(739,16242262243),(741,15705358563),(742,16242229475),(743,136355885244595),(744,130307833077937),(756,3837386676579334406158),(760,8523418197380820164758),(763,1040455772025438313),(769,9039999101135031689382),(771,128657223270486),(772,13282160193960348811304),(773,13282196222757367775272),(774,2434166482744992868098160277864488),(780,1040442028130115750),(785,1117024664621465800),(786,1080992019110232232),(787,74962293209726508034818248),(788,1117024664621220008),(803,32947139713123221101887532),(805,132506923409578),(809,8670987640872774353051),(813,1080994218401956012),(820,1008905284121591904),(821,1121528809910419486),(822,157232310509594),(829,931039112868091513011654033446),(838,73753441132027985081565363),(844,13872496542212319518776),(847,1675403390463148084),(849,1121529913046376658),(855,123615100178952993743429638),(857,1117027414004367540),(865,7896044219949998620695),(871,9187577559522083152025),(875,213862662881338),(883,14351864145614343323654),(884,1008893738108371040),(885,14315123789751604543522),(886,2312442300355490579888528234397714),(887,14942159955973048975366),(888,15089733908562725388294),(889,132506251927697),(890,1508763056686546982),(891,3023169),(892,3514655),(893,7896026205551489368087),(895,123159598211216),(896,8744526868602383892494),(897,3481873),(898,3514641),(899,3547409),(900,14499591230488700059682),(901,1085492868750647441),(902,9150675057029187633305),(903,3449113),(904,3547417),(905,1288077325875019807),(906,3416349),(907,3383583),(910,1121530462063755417),(911,3547423),(912,14647165183078376472610),(913,14794739135668052885538),(914,106394327382951212360319008),(915,217710953578554),(916,219909976834106),(917,136905506881720),(918,3186983),(919,4169401058205691543583),(920,49519706133885707933737775932218081319),(921,3186987),(923,222109000089658),(924,2398346971950981890080),(925,8892294512816187121750),(927,3481903),(929,4169432579003291844622),(930,3186995),(932,282270278373146871828672757766),(933,3055923),(934,224308023345210),(935,1589801458478759958),(936,8892380107599735521449),(937,1085494517279621265),(940,3547447),(941,864778000343506977),(942,75264524664632914107711688),(943,13872496542762075086873),(945,247606446115881701997610811420),(946,80273610948675),(952,3547457),(953,13097638688034136662050),(954,2028448957264014187361744988487686),(955,3187015),(956,14647165200672710262850),(957,3252579),(958,14942313105852063088706),(959,15052993570294320398402),(960,3285347),(962,3187019),(965,3023183),(967,3481935),(968,3514703),(970,282280555201983913344918634514),(972,8486367051903113371681),(974,2810177),(975,3449175),(977,3514711),(980,132506923581645),(981,711649014735487006),(985,34155991763778153507848224),(986,1013428677374058641),(988,1035908187906162790),(989,1089951383434608754),(990,1080944184179867760),(991,9187573055373639614641),(993,3383655),(994,2941263),(995,963870386016215063),(1000,133605830877331),(1001,111526358554691710335696904),(1002,16308986003),(1004,702641815480746012),(1007,75264524664629064541733009),(1008,1116972981198831736),(1011,132506923581626),(1012,222109201236019),(1013,16711983320),(1014,1053922586415644778),(1016,1896081971361808440),(1017,4316911943906366947368),(1021,1090000867430719627),(1022,436897544447148049),(1023,20106601897586841678289148997976522786),(1024,299616552525258930575983132742),(1025,1117015863091470423),(1026,125359426314385),(1027,133606367994060),(1028,1026919683100868776),(1029,3383631),(1033,11806208973589243494429),(1049,684627416971264024),(1064,9150404801458388541468),(1077,1445717610041311280),(1092,819735405792378934),(1094,837749804301860922),(1096,864771402066083904),(1098,13758578827),(1100,963869287847886934),(1102,1008886590141939808),(1104,4464634531228745654297),(1106,74962293182703809685225672),(1108,1094503917570941109),(1110,2951812335760220307470),(1112,2730433392477196206094),(1127,9150593984536695742522),(1163,1035926881885814886),(1170,1089970077414260850),(1172,16242262245),(1174,1080962878159519856),(1189,133605160050886),(1190,1639370194860736556),(1191,105562780868657),(1192,1504264404458881094),(1193,1026940026280878283),(1194,1360113478563782673),(1195,2629919),(1196,1445673074652561430),(1197,26599578080260235488075790),(1198,3800421136335905357838),(1199,9150621011627119288416),(1200,9150593972441799458873),(1201,2941215),(1202,1292568830941724704),(1203,3449209),(1204,3088705),(1205,1445722008624889912),(1206,36574286156377732283760672),(1207,3088753),(1208,9150593986187708997784),(1209,1094503917638443206),(1210,1026940026482163865),(1211,3383599),(1212,1697874653785276430),(1213,36574286124867380446691360),(1214,299615645461932312132019552281),(1215,36574286124865180886564896),(1216,12986944725439260139551),(1217,13872496542763753201752),(1218,1292586425275514912),(1219,1589788262728384526),(1220,4464580488031405129753),(1221,1035946675981140168),(1222,36573843430029008950460454),(1223,10551929453568162258961),(1224,74962256293719262832951494),(1225,1933429),(1226,269902968788123804504984715298),(1227,1360143716006101034),(1228,15839109291),(1229,1008893188419747873),(1230,1441214007528063008),(1231,157782737469454),(1232,8855139778499468304443),(1233,1040450275608043655),(1234,1008911880251637793),(1235,1020099166546597742856454406176),(1236,1094477525801844870),(1237,11437526296992653131814),(1238,1657391190910009385),(1239,118211527385238),(1240,1771076599854733148174),(1241,11806461178466844016657),(1242,2250768510263448821774),(1243,10551974489564368805902),(1244,837771247731761298),(1245,1117015867252736089),(1246,132506923630800),(1247,125359426371738),(1248,1121523864993988761),(1249,136905506832562),(1250,19647258394216945615552526),(1251,103914385440826),(1252,1121530463808848073),(1253,129207851638972),(1254,55314591967526261657600136),(1255,3514721),(1256,2892097),(1257,1085496717913694368),(1258,206716307021912),(1259,3449143),(1260,29319845686869884500394006),(1261,86322065752122),(1262,594245071879327059109264850984),(1263,127558852329543),(1264,176474837794830),(1265,3383607),(1266,36574286084320138514333728),(1267,1400655221998616608),(1268,19647073926779507122053142),(1269,2810167),(1270,1292563883072208918),(1271,229),(1272,119311240405195),(1273,1013429227398774944),(1274,2810143),(1275,1292581477405999126),(1276,3383639),(1277,3088727),(1278,2547999),(1279,74962330053665162068918432),(1280,151046518514938761147261861910),(1281,1292563332980850710),(1282,3547439),(1283,2810191),(1284,9150548936445525671993),(1285,9150593984536427307062),(1286,12654903332112488210463),(1287,1771058585456223633422),(1288,14315123807345938333762),(1289,1876156),(1290,16309330098),(1291,118761685434515),(1292,108203325431494843432378406),(1293,136905506963634),(1294,1094504467595583658),(1295,2398346971950713405454),(1296,7674566190327542120463),(1297,2892111),(1298,132504909906065),(1299,136905507012824),(1300,2744607),(1301,4169279430226541232145),(1302,16309387477),(1303,8486340029205837258813),(1304,8929061886975671803965),(1305,13208413754460270542886),(1306,19647110820264355939139598),(1307,5829855740962542395422),(1308,132505111175335),(1309,9150670557827942449320),(1310,8486340030308973068315),(1311,16711983288),(1312,132505715417264),(1313,3481969),(1314,9150675064174335721653),(1315,134156526633164),(1316,15772237997),(1317,1080987070167130256),(1318,1441187618644819985),(1319,4169450606597081743374),(1320,6494024117452704669832),(1321,1116998273120780461),(1322,864792845160382608),(1323,1026938926702100680),(1324,65289669010057027776749704),(1325,2029367051181713702926),(1326,106394622792077815088644128),(1327,2028404384168011861222355525255174),(1328,13872496542762679066649),(1329,2398346971950981840910),(1330,1441255788969918496),(1331,1116976274834137143),(1332,14094393503),(1333,1612345298024710199),(1334,1103514963975757970),(1335,129207784136843),(1336,1549697656571709014030),(1337,13872496541113814548536),(1338,132506923581610),(1339,34156139261156903524630560),(1340,1998909),(1341,1441216206551318560),(1342,16376537323),(1343,7084261359569871495198),(1344,118211057508499),(1345,1117027414004408500),(1346,34154552728568325870919702),(1347,19647258430258388293386262),(1348,958573),(1349,1540213),(1350,14094393491),(1351,1933493),(1352,58336906516558436010918024),(1353,9187573055923462873301),(1354,1540205),(1355,892989),(1356,1085497268072218825),(1357,188030850195478),(1358,16711852220),(1359,131951059542065),(1360,1116998270905163831),(1361,133605092835482),(1362,3449191),(1363,118211594494102),(1364,125358889902268),(1365,1026944424662982860),(1366,7084401006900703273116),(1367,123709018071197),(1368,68917073725762763497234582),(1369,1121521666642092236),(1370,1026940026280837319),(1371,105563787100214),(1372,13872496542762007986201),(1373,7084382990303170535576),(1374,11806208971389213605905),(1375,3579060207452397232153),(1376,1085492869623087313),(1377,1049464071731683532),(1378,8539496118570289373311757392994342),(1379,9150598488137598763160),(1380,15101141152),(1381,1933373),(1382,15839469781),(1383,119311374540934),(1384,29319845722916825407553568),(1385,12987016787981636993041),(1386,1657386792527863856),(1387,133605160050838),(1388,15772262554),(1389,8412683683694915035271),(1390,16309199002),(1391,1121530462063894697),(1392,136905573990569),(1393,819734300642762767),(1394,1040432130444902538),(1395,1080982122229792827),(1396,26599578134303431016529942),(1397,6973675491067398676618),(1398,10551929440923711389721),(1399,123708817023121),(1400,127007620407462),(1401,1099011915513651410),(1402,1999021),(1403,15705194700),(1404,16926990841650492131688462),(1405,1292595222710714416),(1406,1080987620124303517),(1407,1085497268072095913),(1408,1121528813870252208),(1409,1544788004408262688),(1410,29319698144468883111936022),(1411,1067468024075223221),(1412,1026944424662892697),(1413,132505110650929),(1414,7626978365443625745080110658355225),(1415,29319698112917294823981070),(1416,26296202859679909463449626),(1417,10551974491763392094230),(1418,711654513233231905),(1419,15772434637),(1420,1585329197751697440),(1421,3579064711052293357600),(1422,1292563883072307222),(1423,16926990841650492131721238),(1424,36573216146123571549315086),(1425,29319698112917294823981078),(1426,1657386792527921249),(1427,26599578080260235488083990),(1428,26599578080272879938953242),(1429,1085494518957400233),(1430,1585333595798052896),(1431,5030634339837428051827738801258630),(1432,55616491349509745386070151),(1433,118761685926023),(1434,15101198369),(1435,1121523865061089449),(1436,136904298914000),(1437,15906521293),(1438,1540287703315832914),(1439,10551929453568162258970),(1440,130307229155533),(1441,289712427268365160154757873716),(1442,13208413754460270772294),(1443,1121523315976634537),(1444,292766963208470545),(1445,129207784259723),(1446,1044962122311319761),(1447,15101198425),(1448,1121530463808970968),(1449,16712098028),(1450,15772303565),(1451,133604756594787),(1452,500915750973232424705161973518060919259202),(1453,36574286156395326617550880),(1454,11437373169657520209951),(1455,12322934004627232448586),(1456,9187577560622870315189),(1457,1121528814205984976),(1458,8194885791725961331992154069024800),(1459,1288047087694594065),(1460,183631797157902),(1461,11806425149669825052697),(1462,123708816728209),(1463,133053121257526),(1464,36574175471422335386845216),(1465,596758433233301074223644999712),(1466,1657386792527462417),(1467,4169297444625050714129),(1468,15839273147),(1469,13758980284),(1470,8892371089404894642320),(1471,74055413859582765645103136),(1472,1261651),(1473,679963),(1474,14094573773),(1475,26599578134303431016529945),(1476,1040449725516931207),(1477,1292568831210225696),(1478,4169450606598088638534),(1479,14295916732),(1480,16376094877),(1481,118761685827607),(1482,12618009843415447429145),(1483,1612345298024849463),(1484,113650833504966254321401888),(1485,124531165881497916893757472),(1486,12655011418502538395680),(1487,2271889873848535090615370251567138),(1488,9187559541276088565960),(1489,1720347),(1490,1654811),(1491,614427),(1492,1121526064889823432),(1493,1720395),(1494,680011),(1495,34155991687204313848217632),(1496,16175161525),(1497,136355684122836),(1498,118211594018951),(1499,1117025762723635405),(1500,14094393501),(1501,100957333674372041076719688),(1502,931039717331005828323848421448),(1503,972895731106177177),(1504,15839273117),(1505,15839142061),(1506,132506990543021),(1507,70427898814747242860322966),(1508,136355684122841),(1509,11806353092076122865689),(1510,1085494518957547718),(1511,1085494518957662409),(1512,1040450275608436886),(1513,132506990485703),(1514,132506990485680),(1515,1085481872358776937),(1516,163425615864572832405390508047),(1517,7626485626920758319577906935300162),(1518,133605831139541),(1519,1044962120432017577),(1520,133605830860978),(1521,133605830877365),(1522,183624683593798),(1523,1012735900393173226457181380626),(1524,15906463915),(1525,15771844747),(1526,15771869323),(1527,94569476907146),(1528,968389381894381703),(1529,1040449725516685447),(1530,12323911287394498347078),(1531,62871706699349633019265160),(1532,118761685434439),(1533,297137347494716228791800496162),(1534,4464548965583463874585),(1535,8892371093253520957623),(1536,103916332474506),(1537,14352192925980401221638),(1538,1094492920508293259),(1539,1085496712611577990),(1540,15772115083),(1541,827043987806001474250431717394),(1542,183632065593358),(1543,15772434571),(1544,127008761258150),(1545,15839223963),(1546,128656484958379),(1547,130307833028779),(1548,1094507216374489290),(1549,118211593429015),(1550,1040450275608019079),(1551,8412683688093364199559),(1552,129754922901659),(1553,1085496717242679497),(1554,132506923507913),(1555,11437508310082001494038),(1556,133605830910133),(1557,133055269994698),(1558,133056679297229),(1559,1085492869623087264),(1560,1085492869623111840),(1561,1261643),(1562,136355684163789),(1563,128656551919754),(1564,1089999767047143628),(1565,1090003616613032137),(1566,534854176828936409132123234440),(1567,6774587281134231325916529580097602),(1568,1085496716772778129),(1569,16376537293),(1570,1121523866068074712),(1571,15237406969485557424159),(1572,1121521666105204940),(1573,1040450275608289415),(1574,1044962122311344342),(1575,1121521666105114777),(1576,8892389116998885998797),(1577,8892398125847945208020),(1578,1058471270986350780),(1579,1121523865061171353),(1580,14094147731),(1581,134705879621836),(1582,1121528813870399704),(1583,136904768413877),(1584,15772115117),(1585,16711639221),(1586,75263159357832243644145800),(1587,15772262587),(1588,19647110820264355939139601),(1589,127008761233513),(1590,15839109277),(1591,15772000413),(1592,1121528814138753193),(1593,65288746528717261354746001),(1594,1121520016703463627),(1595,8892389116999087431892),(1596,133056611729438),(1597,616566683599825468032627966121),(1598,10551785325185745502233),(1599,1121529913180627159),(1600,53199119357155448965939336),(1601,132503769030773),(1602,9187573055923261440200),(1603,9187573055923261432008),(1604,15101263953),(1605,9187527987483609186358),(1606,1058470170803519626),(1607,1103507267192979656),(1608,9150675060877680083144),(1609,9150670557277784318166),(1610,1860035030454779974),(1611,10551929453568162258958),(1612,132506923630673),(1613,100066833784975),(1614,1657452767856173164),(1615,14094327955),(1616,1094493471136735379),(1617,1085496718115152076),(1618,1085495067505270953),(1619,1117015867454570701),(1620,9150634522432981614804),(1621,851282596369686674),(1622,819754099772031030),(1623,4169450606599229603872),(1624,14295449747),(1625,16308740243),(1626,1612345848116207671),(1627,1121523865060974745),(1628,1121523315305160857),(1629,1067478470241165512),(1630,5030644245775963120674594247737542),(1631,131951059804241),(1632,5903674262249538740366),(1633,13577348635934461657136),(1634,58337349238422802915295372),(1635,16926990841650492131713038),(1636,16308994229),(1637,133606502006965),(1638,1121523315305357481),(1639,1121528812930728141),(1640,26296534923593984359268377),(1641,8412670170694258139277),(1642,1116992773347090489),(1643,1117024664621359281),(1644,4908907690333666459953158031581330),(1645,111611974123661),(1646,614091710584585833374241325254),(1647,116009685147786),(1648,2150183023526277184971203076702218),(1649,6715331001493094449206),(1650,846764701547470988),(1651,1013428126947156118),(1652,127558851551271),(1653,1094503917571096746),(1654,176474837827598),(1655,123615100291544634567647238),(1656,14315123796898967068706),(1657,58034269170230913495998497),(1658,842261101785809043),(1659,133605831155925),(1660,1094503917571219669),(1661,1654931),(1662,4169401058205691543566),(1663,1450157),(1664,127243907148985244444270679),(1665,129207784546474),(1666,73450914551760238665187532),(1667,131955691233424),(1668,132505111339181),(1669,869296444452053046),(1670,711654512695975969),(1671,972895730300936330),(1672,571996609764109550677930729494),(1673,1008921229120831632),(1674,8966135548799832473746),(1675,1035946125889290374),(1676,1035946121862733958),(1677,133605831139506),(1678,8966135551548611543186),(1679,16616688737389691836617105506075492358),(1680,1040455772025569414),(1681,11806208973588706598929),(1682,1040450824424702118),(1683,968361341193633816),(1684,8523422700980582056135),(1685,1080966174814453809),(1686,1008885483583037465),(1687,11031603344631304355874),(1688,711652309847171095),(1689,128107534688406),(1690,1445686270402904102),(1691,1040455773099180175),(1692,13557293213),(1693,1657439569421631536),(1694,1288077324331507737),(1695,1035951071812124711),(1696,1094500067468443802),(1697,14295728282),(1698,1121528813870399654),(1699,10604380175),(1700,1657386792259026961),(1701,1008885488952279121),(1702,12617969311018801094687),(1703,3800425643782279782425),(1704,716156463526002742),(1705,8855274911783164182555),(1706,160949132097932079029763121166),(1707,26296202859679909463449614),(1708,1504264404458881038),(1709,100954161410866409458188302),(1710,34155991790804699544371238),(1711,105563719991311),(1712,31131869213115185679745038),(1713,837768498281513018),(1714,1035914781552861214),(1715,810742502202261534),(1716,864790096045736000),(1717,1040455773099180166),(1718,1094503917571063974),(1719,1035945574924869696),(1720,1094503917638443174),(1721,1589827849979445286),(1722,12013748371),(1723,129207784284330),(1724,1585329197751664672),(1725,62871706577759590912499848),(1726,13577348635934797389872),(1727,8892375604000980631728),(1728,1860039977384157198),(1729,132506923630768),(1730,8301958174457740894356),(1731,8966153565944704819334),(1732,1117019163639873575),(1733,1585320401054203921),(1734,136905507045564),(1735,435806883542358030672054009992),(1736,65289927304997658451706002),(1737,1026919682631098536),(1738,1026944424327389329),(1739,1085496716369961130),(1740,13577348635934797389889),(1741,1085494518957547689),(1742,8892141388778314014750),(1743,65289410570967669760229521),(1744,3247018815225808371782),(1745,111232981829703800906448928),(1746,136903694655641),(1747,869298093518282912),(1748,1121528814205984944),(1749,16174776493),(1750,136905036882101),(1751,133053390503966),(1752,1085492869623120084),(1753,16376045725),(1754,945858186933665938),(1755,1094503917571219657),(1756,123615100178952994481725455),(1757,136905573990581),(1758,134156593750204),(1759,16711876789),(1760,1466515),(1761,74962330121226302499750032),(1762,1085497817626738888),(1763,1049465171511795922),(1764,9150449805020680085568),(1765,6936750478822166659216),(1766,1085491219281461263),(1767,12281397278),(1768,1914133203309428784),(1769,16308936861),(1770,1504258906900848657),(1771,918845935957803149),(1772,837756402579759239),(1773,15772262588),(1774,8707727996186025885852),(1775,100066161770511),(1776,14027432124),(1777,157232243359766),(1778,1080963972637270070),(1779,1044962118284271751),(1780,123709018071185),(1781,1008925627905581208),(1782,1090003058869936177),(1783,16175112368),(1784,7084252339176946802713),(1785,9150666051479267508390),(1786,1094500067199631499),(1787,1062978719843827884),(1788,9150296691430516383774),(1789,9150675058121249792105),(1790,9002875901365378711708),(1791,1116991675178483832),(1792,9150688575523980214422),(1793,6715326496793754263686),(1794,132506923311291),(1795,124806650757288),(1796,1026919682631073959),(1797,1089950282312196177),(1798,128656887865482),(1799,9150548930945954291766),(1800,13872496542763753201720),(1801,134156727894231),(1802,133605160050823),(1803,123615100178952994481725446),(1804,13557522589),(1805,136903225057464),(1806,122407429003676895716900930),(1807,72542412077327683131154459),(1808,5829869268256850755614),(1809,8523413693229625057414),(1810,13208413754460270772262),(1811,1612345298024849446),(1812,1121521114201645228),(1813,133605092581515),(1814,1053941280395296874),(1815,75263602025642968384438417),(1816,16309215386),(1817,837768498281513075),(1818,136905507012792),(1819,9187564043226314096808),(1820,837749804301860971),(1821,133605092892873),(1822,4169401060401896218646),(1823,183623408467999),(1824,1504258906229653535),(1825,11437373169657520111647),(1826,411077715929231053555777610326019267510278),(1827,10551803352778528759833),(1828,8194885798074592952549514999496733),(1829,129207784399021),(1830,123155906297871),(1831,1117023007769755754),(1832,614091105937186040932786897046),(1833,1441214007528095776),(1834,11806208974138932191257),(1835,11437247068317056942099),(1836,133050571571215),(1837,216193674982449174),(1838,292764764185214993),(1839,131954281414705),(1840,1080969476101775532),(1841,9150688561780017922200),(1842,1504258906229702670),(1843,8744693534779314937998),(1844,963857187447382031),(1845,15975317252734481530905),(1846,11806461196059701379097),(1847,292766963946749969),(1848,91284894117785883143143462),(1849,127008761258023),(1850,8560329705972183736487),(1851,9150404794861318774800),(1852,123617129618052973334986786),(1853,117658348077071),(1854,1067464723661152394),(1855,50180425894264476946820392258879422498),(1856,117570471193471488694116358),(1857,1121530463808970936),(1858,1121530462734844057),(1859,129758144340138),(1860,1026944423790117017),(1861,1026944420635943057),(1862,963817603619627039),(1863,203543699298603833271004418297796624095009789440016390),(1864,1657386792259166225),(1865,75264598474125008059506897),(1866,1657386792527863873),(1867,117570471175457090184601610),(1868,1080969470195408960),(1869,1085496718316142761),(1870,125359426601120),(1871,1445758842062897200),(1872,16712097980),(1873,105562780467215),(1874,11142698198518026551334),(1875,4169401060404111015968),(1876,1445673074652561425),(1877,247606446115904219445924741148),(1878,9150675054829426393177),(1879,133055269781590),(1880,1396207697464320050),(1881,16175161461),(1882,14564368572),(1883,61151628041330302333717630303365873674),(1884,72846451466291096052924572),(1885,123314123386407213708361757),(1886,1360120626530353166),(1887,1085497268139008167),(1888,1121529913650503862),(1889,1121528813870317752),(1890,6936754982421794078865),(1891,30225580726326077035995175),(1892,53198971783200660266270860),(1893,163425616196627736531044548614),(1894,779210707002671249),(1895,55617266144289887205113992),(1896,815239504021635225),(1897,1085497268072161446),(1898,12027736550505055838214),(1899,1121529913650028701),(1900,301758769300455438),(1901,55616823422429918951276689),(1902,1504261104782893070),(1903,702640713217089569),(1904,8634098644228005576842),(1905,1121529912375025817),(1906,8376917447770183825685918350065698),(1907,113643491624268673533354039),(1908,64684505060910222651138134),(1909,810742502202245148),(1910,103915124400186),(1911,1080990361923018823),(1912,41210449345230768672792641907717226632),(1913,65288783422209257534333078),(1914,1121529913448792245),(1915,1085496717980704954),(1916,105565599457344),(1917,1026919682966642856),(1918,6862891410292029530143),(1919,1053944579467083944),(1920,133056612188246),(1921,16174817453),(1922,931005871798895159290219675704),(1923,124807523311784),(1924,128655814009000),(1925,136355146842232),(1926,128655343992862),(1927,102265185058831),(1928,1589829497702973454),(1929,1121528814071783651),(1930,128655344189494),(1931,1080992565912535083),(1932,1094506666551582924),(1933,1058457524204880006),(1934,864774697848676383),(1935,711652310518341665),(1936,133056611680280),(1937,711654513232846881),(1938,1085496718316282025),(1939,9150422813660022513722),(1940,133056612319334),(1941,711652313672720417),(1942,8560181065193173598266),(1943,869295894763380881),(1944,73147133381172415805235314),(1945,75264598415575460902961320),(1946,1121529913180430504),(1947,616567590146598210915469172888),(1948,131953878499435),(1949,131957100331120),(1950,1085496717980680364),(1951,128658297012326),(1952,75264524430413293931511944),(1953,9150593986187239162008),(1954,1022435325195247754),(1955,15906480282),(1956,720662262378037309),(1957,1080982122230399088),(1958,74961665925842512922214550),(1959,7121289975503831335057),(1960,1080950778497736734),(1961,1080994214576455824),(1962,1360173958548553770),(1963,837764648984051736),(1964,8855401009271242760281),(1965,133605092483211),(1966,1504255606821888014),(1967,5608458783280471924752),(1968,102264246001680),(1969,133053390389264),(1970,102264782872600),(1971,133053390454808),(1972,128655343943704),(1973,72544183090852946040463403),(1974,614090803336724207551904940176),(1975,9150548933144977547322),(1976,1089973376486047912),(1977,8855148809893817745441),(1978,73148424815411904158269600),(1979,7121271974300937879709),(1980,1085492869622661273),(1981,1117025764334379168),(1982,8560307172581151916090),(1983,12322934004626560786446),(1984,8634040080387332194393),(1985,36574286196933771584536624),(1986,26599578080260235488075793),(1987,8264843959342521901081),(1988,118761684787223),(1989,73450914547256639574696136),(1990,16309215434),(1991,8928926776787827171359),(1992,34154737214013565804191761),(1993,126456320385126),(1994,133055940870240),(1995,131953878524016),(1996,133057014612080),(1997,9150666047630171045977),(1998,136351925076083),(1999,136355683713144),(2000,36574175471427284732747808),(2001,9150639020532969963609),(2002,128657893621819),(2003,128657894359136),(2004,12987016787981636984849),(2006,7121289990348245041297),(2007,15772303499),(2009,1094503916496961675),(2010,118761685704851),(2011,12322934004627232448526),(2012,36574175471422335386648601),(2013,864778000075071521),(2014,7084387477404552478753),(2015,16308715667),(2016,131953677172766),(2018,55616380669045303128760456),(2019,133053792387131),(2020,16376103021),(2021,128655745876027),(2023,55616380669045303061651592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569788,get4 s2569788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10747d5c7e7057d 0x3c327d8c5cd04fa 0x1e843c78e410842 0x169c24e84630a82) (w 0x3cfc28085130262 0x3bfa7e1c419083a 0x3f0a7e6c25304a2 0x169428981310ac6)) (q (w 0x3f0e7d88419083a 0x169428c8beb180d 0x3f0e7e18fb104fa 0x2bda7e8c50115ed) (w 0x107415f4fd3986a 0x3ec07e86949fab 0x3f6628085a29faf 0x75438c879f0a82))) (q (q (w 0x1f40ca8f0d0162 0x38e43f64fdb82e2 0x158c79f84631fb6 0x3f0c20c841d0262) (w 0x91c03e85a29c73 0x38e42898d1b1fb7 0x3f0c7d885cb1fae 0x1ec32486409c73)) (q (w 0x9f47e18c0700fa 0x33fc7034fdd9c72 0x1aa45978e510532 0x3d407e8fd70d22) (w 0x3f0c13e8fdd01f6 0x203207ecfb11c72 0x1f62597c211041e 0x3f1c46547d98412)))) (q (q (q (w 0x62c0c38cf29c73 0x1064210875b1f86 0x81c40c40fd81fa 0x37f2103cedf10ae) (w 0x3ee44174dfd95ea 0x1a9c17f4e519102 0x346609e8d1885ff 0x59a76fc4a70b45)) (q (w 0x6446584fb18a62 0x11542608c2a9963 0x176c2ee866e9f87 0x22560ca88948bb7) (w 0x3f1e253819b0b4d 0x3f764ce830313c1 0x2bda7efc5151519 0x3ebc57b4edf9dbe))) (q (q (w 0x2aac2628bc89fc3 0x304c2d34fe38b02 0x3f9e2bf8c909fcb 0x9e237dcd310df5) (w 0x17ec24d8a390062 0x8144064fe98c22 0x2aac2898b549fd7 0x3fb62bc89ef1922)) (q (w 0x203a403c455100d 0x20b27f7c2010416 0x9446f94feb9fd6 0x6545f54ff18486) (w 0x3fce16f809697d7 0x2dd27fac0d101ae 0x34a44a54b75861e 0x96c1e18a3e9297))))) (q (q (q (q (w 0x3a444624d2984c2 0x160c2df4ff7902a 0x3fee10d85be9ff3 0x10fe350843f1d41) (w 0x63e0c781930f79 0xaa0c9c4890a9d 0x13145a94ffd883e 0x42e079810a9fff)) (q (w 0x59c0b683670219 0x3fae7f78feaa003 0x3fbe41b820110a9 0x155a801caa11169) (w 0x203a802c039006a 0x31a2803c1f903de 0x205c1878113072a 0x89411488cb106e))) (q (q (w 0x21da634c1e90456 0x34b6795883f1a5a 0x3cae48d81fd11d9 0x7ac438500990fe) (w 0x20b2805c8571072 0xe6c688500d83ea 0x395408989589a23 0x40463528b50a01f)) (q (w 0x2cbc41f820b103d 0xe64134837e965f 0x40360f7900ca027 0x39ba80ac4211175) (w 0x13cc3da501787e2 0x40662358ada8f6b 0x239442d81ef10ed 0x27b40e9475b8eb6)))) (q (q (q (w 0x40c0968166a037 0x407e3248bd4a03b 0x10aa810c39d0dd5 0x83447250238606) (w 0x26e427f420d965e 0x268447750258686 0x409e66a84309343 0x40344178201109d)) (q (w 0x13845d7500ba016 0x40a61368a1ea01b 0x40ae411826d1029 0x40b618a831b1ac5) (w 0x2312562c3971589 0xc0c817c93904da 0xc0c78782eea063 0x40d60ab81baa067))) (q (q (w 0x28d24f6c9ed0b85 0x1d6a81bc0a1061e 0x28c3a15039883e 0x23bc40c8e5f09c2) (w 0x40f608989eca077 0x40fe42782051021 0x2472820c26d1589 0x2212821c8630412)) (q (w 0x21b2822c92103fa 0x35ca823c8bb03fa 0x9b481e4d738b8a 0x21fc49b88472093) (w 0x23145158814926f 0x1924370504b90da 0x1efe14c87bea09b 0x32ba799ce071e65)))))) (q (q (q (q (q (w 0x255c729504f8bfe 0x2e2e1d08b8aa0a3 0x2aca81fd007207d 0xa644925053999e) (w 0x1b7c1b28924a0ab 0x116c3558ae10d96 0x415e49886550cae 0x1b6a82cc41b1105)) (q (w 0x11442c586ab20ae 0x32164f78c84a0af 0x1bee3e386fb10d9 0x134a1c1c3831371) (w 0x296a82dc7a10f1e 0x2724642505d84da 0xea433949c98d42 0x27d42a3464d8c9a))) (q (q (w 0x41862318546a0bf 0x418e01c802d0935 0x242c43e8d571181 0x419e20c802aa0cb) (w 0x21d445c8d611215 0x39a6734881c9ac3 0x170a834c0a103ad 0x1c7c834506b8e3e)) (q (w 0x3e267c484d0a0db 0x41be050830f1389 0xf0a838cb191289 0x106c478507386d2) (w 0x106c5b588f0a0eb 0x41e64e885baa0ef 0x33a61788ce909a1 0x134283dc9771016)))) (q (q (q (w 0x1084463507d9016 0x41f683e8766a0ff 0x348c840c95703a9 0x130422d4d2382ee) (w 0x421611b80cea107 0x1b34365861b191d 0x323e05884d08c37 0x13e2843c0b11469)) (q (w 0x28a46ac5089897e 0x3a7e74f8430a117 0x75a16ac2d520a9 0x135426845058a0a) (w 0x2612846c45d20ab 0xbb2847c5c309ba 0x3743ba5091850a 0x7414645298a52))) (q (q (w 0x754070805f059e 0x27c0eb80bf0182 0xa1468f401d86a2 0xbbc07080670052) (w 0x28140eb81d505e2 0x1bc2146c3510e3e 0xbbc070802900ce 0x25dc2e181d505e2)) (q (w 0x2492014c0b10e2e 0x1aac5a842cf8cae 0x2d8c1708b008eeb 0x2fee1478bfa85c3) (w 0x10ba68fd0911cfd 0xa363b88431051a 0x4440a880dd03a5 0xe3c1f6842a81bb))))) (q (q (q (q (w 0xa9c15586ef049e 0xbc4177826704d6 0x2512088c771140a 0x116c0628d59203e) (w 0x32c456c81bd093a 0x24c43c982bf1a72 0xa9e04c817f083e 0xafc658870b024d)) (q (w 0xc0c4a2841f1262 0x264153811105ea 0x36c081817f03ce 0x231c4558901125e) (w 0x20a420f88dd0842 0x212c10488650422 0x7f444181e9041e 0x2d405987ba8223))) (q (q (w 0x5fc0c181e682ff 0x219410888290222 0x7a40fe88830412 0x5fe2548d388223) (w 0x1eec20f82a7857e 0x21940888129025e 0x83c10488831096 0x2a44492411183fa)) (q (w 0xaae2058407036e 0x2492548c11120e9 0x41c0678f2f062e 0x24920aac15502ae) (w 0x5540e24e7f876a 0x17ec7c1893aa0eb 0xdc434b8bc90c8a 0x156c66b818d068e)))) (q (q (q (w 0xed4632816f1292 0xc7418b8945124a 0x23404582ab05ea 0x39fa1a3c8650366) (w 0xd1c22083718776 0xf415590750116 0xd409a803b005e 0x23c407a818b0f76)) (q (w 0xaae43288291096 0xdc41a3c40f0881 0x3d3a66bc08b18cb 0xc5c4928107080e) (w 0x335e432808b19ae 0x101c49283171d91 0x335c0aa81bb0816 0x41c662415590ca))) (q (q (w 0x31940628317124a 0x102c81a8f2e818b 0xaac0aa80c50116 0x7c4425882910ca) (w 0x2a4444181f703f6 0x31608888f103d2 0x556045840b0381 0x41c4928317068d)) (q (w 0x3cc21a3c15506e2 0xd1c0b281bb00a6 0x24921a3c15506e2 0xdc408381b91f5a) (w 0x3247bb89249523 0xd1c548816500a6 0x20a4432815506e2 0x106c44181fb03e2))))))) (q (q (q (q (q (q (w 0x31408888f103d2 0x1104064816482ab 0x26321a3c1b70366 0x24ec6fd846304da) (w 0xdc48885fb0ac6 0x16a43dd90050072 0x58406780d900ea 0x25141c6815d0206)) (q (w 0x1c2c06c4a919292 0x7140ae81091522 0x22c2058f2f077e 0x231c49882570622) (w 0x3b6c4924a918832 0x101e1b88407036a 0xc5c49281070389 0xdc41a384070882))) (q (q (w 0x7c441488651522 0x44447881e903f6 0x23c482c8155018a 0x7dc82c40c58222) (w 0x44447880c51096 0x16fc2078aa8818b 0x24c4062891f03d2 0x31448f81e90b82)) (q (w 0x178c2fd893a8223 0xbc46a484d104ca 0x55641483051cb2 0x4460888f8f20b1) (w 0x101e0628b35123d 0x101c560858d0b7d 0x31448f81e91262 0x2edc58444078222)))) (q (q (q (w 0x17042df8d070b2a 0x247c0f48407100a 0x4460888931018a 0x57e0de815f01b1) (w 0x24c44024407811a 0x27fa548c0c5123e 0x219426381bd020e 0x2b245488829040a)) (q (w 0x16542c689311612 0x31448f81e90b7e 0x7a42e0811111e2 0x21940c180c5123e) (w 0x20a40fc8883040a 0x27fe08888f11522 0x6f2548c3eb1f91 0x16925dbc0870302))) (q (q (w 0x17046ca852d0306 0x220c41488650b7e 0x212c0fa820b0402 0x247c08888f113fe) (w 0x44649881e9018a 0x103c5768b8b11e1 0x212c4a4891107d6 0x16342c585790dbe)) (q (w 0x1cbc48f49ff8a66 0x220c53e894513fe 0x12740b88183057e 0x4442d185a51772) (w 0x27fe29685330ab6 0x2525c5cdfb195d 0x107c4414c65842a 0x70c63281be998b))))) (q (q (q (q (w 0x247c2f98b8a98cb 0x3cc28d8aab1892 0x1b84322863518ca 0x122c2ad811118de) (w 0x328c4a2845b092e 0x3cc66c4b8b9262 0x137483c4cd79262 0x247c4a48e6d19b3)) (q (w 0x25d45558c491096 0x396273fc55b1262 0x33f404c81e7042a 0x146c07c8aaf123e) (w 0xfac20788f11cfe 0x169465189451716 0x60c24e84a512a6 0x24c420f82bf1a72))) (q (q (w 0x2abe4ff855b0222 0x1294651872f1289 0x156c0888931057e 0x39f43704b8b893a) (w 0x3cc1f481c305b2 0x2ee40c6851b01fe 0x220c4ff8b8b080a 0x75a16cc91f155e)) (q (w 0x414c4a44b8b8e3e 0x133c7058945161a 0x1c5c4b3878f0ece 0x28483487190e36) (w 0x454414855b1262 0x1d9c53d8ab89cfb 0xe8438c871712ce 0x23c473e884a9cff)))) (q (q (q (w 0x1704114822b044a 0x220c088891105b2 0x24c44a9849d155e 0x13045e442d993fe) (w 0x39f64988aab0b02 0x1c5c4b387671731 0x1d9c5cd4b998e32 0xbd45208dec9737)) (q (w 0x16c26f6c1110862 0x16ec2db84b50a4e 0x1dbc4b389cf0d7a 0x24bc1d08ded0ed6) (w 0x156c0cf81111202 0x11d44a48e7d123e 0x25d442589ff08b6 0xb644988bc90982))) (q (q (w 0x6c03085289bdb 0x26dc0e9815102a6 0x1fe425a871f0e22 0x44c35e897f12f6) (w 0x1b7c46386970736 0x37b4478840f0832 0x116c4ba84751096 0x24c44a48bc90982)) (q (w 0x4444558901125e 0x2abc44189ff0ab6 0x37b616c8e7d123e 0x1b8420284a5057d) (w 0x24c46f68c490982 0x107446342d985b2 0x39f620b88f09bdb 0xe8466cccd91339)))))) (q (q (q (q (q (w 0x25d4651884b128a 0x10ba764c55b1262 0x1d9c17884311d56 0x26c438d87170e7e) (w 0x3aae18180b103aa 0x423a76dc2d91c31 0x10644638f318226 0x2aac4a2884b123e)) (q (w 0x1b84327864912ea 0x156c0888931081e 0x30ac15f8aaf1106 0x2abe4ff82d91db6) (w 0x312448f8ec91291 0x1902764c9311556 0xafc15d8ec90c9e 0x30ac55788f118de))) (q (q (w 0x27fc16c8edb057e 0xd8466b42d98222 0x1cc03f81c307d2 0x3f1c5dc8e190a5a) (w 0x2fb415f8189080a 0xe5c83f407f85b2 0x16ec3db8771133a 0xb664a4811109ba)) (q (w 0x30fc1cb8be51d4d 0x2374463845d0daa 0x202c20f84210aae 0x240449784dd134e) (w 0x212c09983030222 0x15d42b585711222 0x252416c855b0ac6 0x13742de891e85b3)))) (q (q (q (w 0x2e944d8436189aa 0x18b44a08641054a 0x27fe322849d0222 0x75431983d50e99) (w 0x281438f802905de 0x27fc33287e50fb6 0x133c08888ab1202 0x24c42c08fe693ff)) (q (w 0x19045248bee955f 0x288c2684be58c92 0x2aba5f7c4dd0b76 0x2a4474a4aaf8af2) (w 0x1ec43b88a43085e 0x137418185bb0f6e 0xcd2062c0c51523 0x31234fc69f0e96))) (q (q (w 0x220a062c5330ab6 0x4442e08d3d043a 0x290c33284d51c16 0x10ac3b3876d0e2e) (w 0x212c32283eb0742 0x2f2436f89111292 0x247c555858b0b1a 0x11544988303018a)) (q (w 0x115457b40c58a66 0x3144a28a7d0a5a 0x1e3c0aa40c58a66 0x1b5c50841558e7e) (w 0x1b5e3ce8bca8b17 0x1d2e38c89d71c85 0x150a3cec30512a9 0x7cc41c495593f2))))) (q (q (q (q (w 0x335e3c584ce9797 0x1f7a753d05f03b1 0x184c45244f589ea 0x113c22a84eb18a2) (w 0x22963a88c768fbf 0x31de16e82e301b1 0x364a764c66b1109 0x236a1dcc3c10772)) (q (w 0x45c45a43318662 0x33548014edb9072 0x2aac24b8c4c9e9f 0x6c420a4f7788b6) (w 0x8746ca85c09f1f 0x3f2621088c49f5b 0x2ba27f3c1f51a79 0x2cec2d3850102e2))) (q (q (w 0x8a42df50038982 0x414e10e85bea06b 0x16fa82cd06d0f25 0x371c363506d842e) (w 0x2bda83acb511b8f 0x317283fc6550c92 0x29f2848c6490b8e 0x5c445650938a5e)) (q (w 0x42562d185a5093a 0x1e3c2a38bad09a5 0x48c38c871b0f3e 0x5c44585097992e) (w 0x42662d185a5093a 0x31b23aec6490eb9 0x31c42e34c6d8cae 0x426e30e8a27168e)))) (q (q (q (w 0x116a84ec4d5099d 0x7d44f44cb19962 0x3a5c0e9509f8226 0x403a850c1ef014a) (w 0xc0c5d7500f83ea 0x15a408a8542a147 0x2bb60fa8aeca14b 0x1e440ec853f09a5)) (q (w 0x429e20f88748a7f 0x752854d0670261 0x4c2855c8751cd2 0x3a362128e8d214e) (w 0x3a34471841720cd 0x419e2108ffc9d1b 0x273602681351399 0xf12853c18d2151))) (q (q (w 0x59a362c6c506d2 0x36406b81b3006a 0x100477450ad808e 0x42be4848e8a9dd3) (w 0x1d8a858c0c70379 0x1d9c216834d0596 0x75c57c8a350e2e 0x5bc0b3838d021e)) (q (w 0x22e47468897120e 0x238c140819f0792 0x26443a802b082e 0x94403c8e18a167) (w 0x14c85981030056 0x126c66950b58442 0x4647654cd381b2 0xbbc38b85c303aa)))))))) (q (q (q (q (q (q (q (w 0x243c18189a712ee 0x244c66984d50e16 0x5b41e08299053e 0x42d400c80350072) (w 0x23d444b90b30212 0xf2445c8e8d1212 0x42bc4828221033e 0xac20b88e300a6)) (q (w 0x1dfa669c09910ea 0x1af43b385270052 0x313c4898a090862 0x135c487873b080e) (w 0x16dc26a84db09ba 0xa343db87f90b76 0x242447a8897120e 0x42bc48282211d1a))) (q (q (w 0xac20b88e304b2 0x19d2203c55b214e 0x4242cc4ecb8c26 0x42ce14f849702ca) (w 0xa8c0b090b10ce9 0x42d602982212166 0x243c85a83c11e81 0xdc20382f50606)) (q (w 0x238c02990af006a 0x264853802b082e 0x23427780d89e83 0x42c4084870a89df) (w 0x43c4bc50b18442 0x19d42ff90b30d7e 0x313c4898a092162 0x884746890909de)))) (q (q (q (w 0xac20b8053215e 0x334c2ad8099214e 0x3d24216497990ea 0x9440818cf49e93) (w 0x3d04015822100da 0x394a67ac87519a6 0x1edc1f58f418ee2 0x36426a89810382)) (q (w 0x3a344bc890f19ea 0x14c85789050442 0x429c015841711c6 0x25e643a8cd30ab6) (w 0x101a67ac1030379 0x264669897905ea 0x3a346bc440790ea 0xa324bcd0af120a))) (q (q (w 0x25e43db8cd38162 0x3a3447a8897120e 0x21d4015841711c6 0x1b34504497985ea) (w 0x42c64718e8d133a 0x2674333838d0bfe 0x1dc44718e8d0606 0x26043d88a430f6e)) (q (w 0xac20b88e309aa 0x28240848f48a167 0x42cc2488c4f08b6 0x2344c087b70ee2) (w 0x25e406b80cf09aa 0x24141108e8d1212 0x105c4718053215e 0x101c43a90a70056))))) (q (q (q (q (w 0x6fc5048a6492f3 0x238c7468909189e 0x42d608785c2a167 0x1dc438f90b302ce) (w 0x1c2c4c081090f6e 0x1cec27780d709aa 0x3a344848979121e 0x96485789050442)) (q (w 0xac20b88e300a6 0x13be2038875214e 0x9403080e702f9 0x75c0e9837d06fe) (w 0x3d243b3871713c6 0x5bc0b3838d021e 0x22e474688f5112e 0x14c110819f0792))) (q (q (w 0x429c015841711c6 0x25e6277855b10ea 0x94422d84890081 0xa4c0678087011a) (w 0x14c11081570532 0x2b0a0abc1030212 0x2b0e06782a3011a 0x42c43b387170b85)) (q (w 0x52401d8ac3053a 0x243c0ab816d021e 0x88474689090e16 0x21d4029802b082e) (w 0x424277855b080e 0x126a0abc9790206 0x5b4128845b007a 0xa6414e8087011a)))) (q (q (q (w 0x40c0ab80d701a2 0x13bc2ad89790212 0x14c1108909080e 0x3ba47624157a0ce) (w 0x884853802b02ae 0x226408381be880f 0xac0ab8ee9080e 0x27120abc221214e)) (q (w 0x75c38b876716ca 0xdb61b2836c880f 0x126e12c825d0641 0x1b321dbc3b71de9) (w 0x2262277c6c720e6 0xbac1bf49798806 0x1994317879c9587 0xc1438d8a430e7e))) (q (q (w 0x26740588cec96cb 0x3b542674ced8606 0x18cc3c1811f09a6 0x2c467680290b86) (w 0x1d9c40587170606 0xdc13f4783933a 0x3b56181909e9d8b 0x3a5a73dcffd1cf5)) (q (w 0x35840ea8ee982ea 0x3a3447a889710ea 0xfd4375841f1172 0x20f437c815710b2) (w 0xe541c9838f0e82 0xc0c7ee82f1143e 0x225c483802b11c6 0x22e413685e11d1a)))))) (q (q (q (q (q (w 0x358673d802b082e 0x72022c4870089 0x238c7ee8a1f09c2 0x241c0158875082e) (w 0x1c1474688f5112e 0xc1417887410df2 0x22e41368d61103a 0x76015841f1cf6)) (q (w 0x1692243c197137d 0x105c0154d618a5e 0x116c7398fdc9deb 0x3b0458b83df1412) (w 0x2424746802b0b92 0x3bd4471801d1216 0x23d444b87829ce7 0x185c4bc4f499d1a))) (q (q (w 0x282471a8ea118c6 0xac739890d1e92 0x21d400e890b1172 0x25e677a88e31ffa) (w 0x20f437d83951469 0x39ce43a88b91d1a 0x3564322849d1fc9 0x39cc40289051d2a)) (q (w 0x39ec14687930fca 0x3a3447a8897120e 0xc0c7fe88751212 0x39ee0158ef511c6) (w 0x16e27a4c0ff0689 0x6344df506789d2 0x39ec7348978a0e7 0x341c5d949799ffa)))) (q (q (q (w 0x2a3c44c8cb9213f 0x16f426a86650c8a 0x3c046308c2d1612 0x1974484802b12f2) (w 0x1f94739801d1216 0x241c73d8e69051a 0x225c47a8ffd10ea 0x3bd474688e30606)) (q (w 0x47c70b90aa803b 0x269c5a488590e2e 0x1b842bb83eb080a 0x120c226877f0f4e) (w 0x199c29284b90c8a 0x3ea427490670cca 0x1f940a5801d120a 0x39a41468e730f6e))) (q (q (w 0x238c1818e7b103a 0xac7fe88751dea 0x3a3447a8897120e 0x114060401d9172) (w 0x3a5c37e84e10cce 0x19c08f811304ce 0x42ac72e879d1fba 0x23d444b88751cd2)) (q (w 0x25dc38b83031172 0x1db43818a430ece 0x3a3400e838d133a 0x116015841f103a) (w 0x3a34060c6fb0b85 0x164c3da457790ea 0x242440285768dfb 0xe344ce87670e2e))))) (q (q (q (q (w 0x3ff40228e8d003a 0x385c3c48eb68aef 0x754177811f00ce 0xc0c47a8897146a) (w 0x1d9c40589770e2e 0x1dbc4e7876d1486 0x24140588e8d133a 0x741c688b910b2)) (q (w 0x15dc0ab8ffd10ea 0x3ff443a80c1008a 0x3a344ce87670e2e 0x238a00ec01d071a) (w 0x76015801d082e 0xd62022c34d0dd9 0x2e7a060c6970c8a 0x8947bc41578516))) (q (q (w 0x11c401e816a8517 0x116c6518e730a6e 0x2bc42fd84bf1cd2 0xa644de82f50e76) (w 0x184c74d82910536 0x243c53e890904b2 0x31842e34359803a 0x1e9e1ff86e08aef)) (q (w 0x171c32485771132 0xbd42ff896c8aef 0x238c1ac85768f6b 0x1734320841f082e) (w 0x243c2e386490056 0x1ed43374359803a 0x413448745778ce6 0xac1ed87b5803a)))) (q (q (q (w 0x25b682685c6912f 0xac44c83ff0f69 0x171c44b83588f6b 0x17e02f817c86b3) (w 0x3a340b881972155 0x20746b0870a912f 0x238c1f583e11cde 0xac53e8e050dc2)) (q (w 0x243c32489091d1a 0x3c0453a82a5003a 0x25e61ac801d121e 0x26f415a829d0f69) (w 0x744878a75024e 0x3c044bc802b06b2 0x75c08f8e16856b 0x2984010435983aa))) (q (q (w 0x28c59683010b72 0x1c0c4e7881d120a 0x1c2c560880b12ce 0x1dac3b6876f09aa) (w 0x10b442c85770ece 0x241c1f584050db2 0x1a5c4848e8d11ea 0x15de38586748043)) (q (w 0x26cc218881d05ea 0x38d23dac9091d1a 0x243c1c68a090c3a 0x216677a82b5003a) (w 0x36aa483c70b0ced 0x7448789798806 0xf942d24b9f8056 0x30542d34e058d12))))))) (q (q (q (q (q (q (w 0x1cec2bb4c1587d2 0x1c5c7028c15112e 0x116c30f87b50ece 0x282437086550c92) (w 0x1a8435388991226 0x243c48488b90d52 0x3bd447182b5003a 0x15de36f8b9f0056)) (q (w 0x14b43388a411b89 0x38d451386910532 0x350230fc6a10c3a 0x19d42e5865515e2) (w 0xa4c14c8d830ce2 0x3d7448247b59212 0x13c424e881d1cd2 0x19546a085a70ea6))) (q (q (w 0x360c33886750b96 0x2c22278c80b1212 0x5ac0b282391886 0x43c28c850f021a) (w 0x20747348e5d1ce6 0x13c417a873b0536 0x242434786910f6a 0x21d415a801d121e)) (q (w 0x10141ec83dd083e 0x226442c842d0ece 0xfac5cf802b07fe 0x3bd44718e8d0aee) (w 0x86353802089e3 0x17fc30990411215 0x187c489802109e2 0xa0442c842d0ed6)))) (q (q (q (w 0xfac1ff83d91132 0x3bd44718b9f0aee 0x243c48488b91d1a 0x7601582b5003a) (w 0x1bea010c4a51c31 0x3fdc45a402b883e 0xbcc7b58d2a856b 0x15843bf44f185e2)) (q (w 0x29cc46045778aba 0x1fbc586461f9192 0x144c1a2473b8ece 0x302c5fa47b58a2a) (w 0x3b942a0844b0a06 0x1eb436a880b13f2 0x712281c4630b76 0xd5452f40c98192))) (q (q (w 0x544144801b0596 0x75c0a9843101ba 0xc1c18590208513 0x2842183c42f085a) (w 0x3fb2185c4e309ce 0x100c49643558afe 0xa2421644e387fe 0x139e4ac842c8513)) (q (w 0x207609e81430f79 0x216646f83971195 0x225e12982510641 0x23c44a483971339) (w 0x3c744724899918e 0x95c32b8a3a9173 0x242618182ec920b 0x15142a3851f0a0d))))) (q (q (q (q (w 0x3f0c31a8f769227 0x247c5578bc91856 0x3145b8893b05b2 0xafc1cb89310ab6) (w 0x108420f88c711e2 0x256620d81110d6a 0x13543328645213d 0x23c418190530b7a)) (q (w 0x251444c876d1486 0x282620d81110842 0x256450482d9123d 0x1ad420d88f1128a) (w 0x24445df884a85b3 0x14bc4f285630aea 0x1b845d9869707d6 0xe5c35a811114fa))) (q (q (w 0x106c4788421118e 0x107c15f82d90c92 0x28266b08a7c92b3 0x24c46d885bf03ba) (w 0x256448f82d914e7 0xafa4acc41f057e 0x3acc4bf4aaf883e 0x2dca586c55b09aa)) (q (w 0x4445868b9f8c92 0x23c421088c7072e 0x25642ad82d90836 0x4445cf4b0d955e) (w 0x23c421088c7072e 0x25642ad82d90836 0x3145604b9f955e 0x2564586891f173e)))) (q (q (q (w 0x106c478893105b2 0x24c482b8ac085b3 0x29ca4acc2d91292 0x107c15f8ad91946) (w 0x256449885c103ba 0x2f94153841492b3 0x12fc3708a8f05ba 0x328c32489bd1b06)) (q (w 0x107c498860f155e 0xa9e20d82d91292 0x173415f841f0fcd 0x3eaa153c41f054e) (w 0x3602539c41f0b9a 0x20a472c8767093a 0xb5438584310c82 0xe341b485c705ea))) (q (q (w 0x2d4484886710cde 0x1dd43078ec318ba 0x256448f82a714e6 0x106c47881111262) (w 0x1b32153c2d91292 0x2ebc16e85ff1cc2 0xc8216ac3031d3e 0xe34366861719fe)) (q (w 0x414c48f84dd05aa 0x4444a282d91292 0x106c153832511e2 0x24c42528c4e85ab) (w 0x247a190c2d91292 0x273c2528ab31af2 0xc8442590770ede 0x108446381111262)))))) (q (q (q (q (q (w 0xa9c4a282d91292 0x15242d143218ab6 0xa442fd8acf12b3 0xaec77d800b0c2e) (w 0x107c16c89491262 0xea4153841b0936 0x193c55a85fa94e7 0x249432086170522)) (q (w 0x31419083a914e6 0x2524498849b05aa 0x106c47882a705b2 0xea637b8e9485ab) (w 0x2acc425891f20ee 0x24c4322864f189e 0xb644a48421118e 0x23c408882a7128a))) (q (q (w 0x124406946f78836 0x17ea02bc45b00ae 0x312402b8acf04f2 0x2cc3fd807115b2) (w 0x252421089310016 0x23c406282d505b2 0xc8437b86410836 0xc843208a490576)) (q (w 0x1bdc20f86db0d82 0x55202bc2d91292 0x1db44058a4316d2 0x394c7058e590ece) (w 0x1b8436083eb00ae 0xb644a486f70db6 0x23c408882a7128a 0x303432040578836)))) (q (q (q (w 0x39bc3b382a51016 0x1c637083eb1ca6 0x1dc45028ebd085d 0x1c432286650fca) (w 0x251418188291cb2 0x107c46e8111054e 0x28c20aac41b11e2 0x1f943b8842f1a72)) (q (w 0xc0c32286350cca 0x107c08882a7128a 0x182a16ac41b11e2 0x1df432387cf049a) (w 0x2c6425c84830a4a 0x273c33286670b76 0x394c3b6876f1486 0x247c16a86e107d6))) (q (q (w 0x24041b0815520a6 0x251418182d9125e 0x106c4788111054e 0x15e2f080570c56) (w 0x1ab45188c6f1249 0xe343b886cb085e 0xd8433390a30fca 0x25246228b470bfe)) (q (w 0xa9c4a2830305b2 0x106c478841f0222 0xb5c31f415580ae 0x55437b8df70dc2) (w 0x1b8202bc41f00ae 0x15c15f415585ce 0xf344cb4057883e 0x9363b88a05085e))))) (q (q (q (q (w 0x191416ac3610cc9 0xfac51886e100fe 0x15c49d824d0fca 0x23c415389450606) (w 0x231c20f88dd0836 0xb5216cc1110842 0xa9431f86450dee 0x9343f282d90e72)) (q (w 0xafc2e688dd0222 0x231c02b893b04da 0x251447883030842 0x15e20f841b054e) (w 0x24c46d485cd0eb9 0x2522153d01f0c92 0x24c41c683970c36 0x103c1158e9c85ab))) (q (q (w 0xc860b6884a85b3 0x2c4c72382a1021e 0x10243668865124a 0x220c219840f081a) (w 0xd8620c88c700ae 0xe344db81131585 0x17fc62b86cd1096 0x15c44186610cca)) (q (w 0x399a305c419118e 0x212c49289b70132 0x1b32360c3bf077a 0x20a43608441193a) (w 0x15c441860b09d2 0x1b063228419118e 0x89c4258e4710c9 0x1b042748829045a)))) (q (q (q (w 0x1b7c32286ad0c16 0x231c02b88830dc2 0x10dc1b042278832 0x1abc0ea4227844e) (w 0x5dc75d8119023e 0xf3c53143619626 0x4204217460b9362 0x182c1e683d50d5f)) (q (w 0x220c08886c18162 0xbd437bc8dd00ae 0x28c615f81270ebb 0x1f9c4928c3b1489) (w 0x23c404e8f03086a 0x49c4de829d1462 0x413415f4a31857e 0x44c1904a49886a))) (q (q (w 0x99413c8a0f0076 0x9b43a14321918e 0xc842fd893b1bf6 0x124c2448e1b0162) (w 0x1b82190c4d5118e 0x24940668321160e 0x251417a81110646 0x1b7a066c9311552)) (q (w 0x1b346e18a4b0d66 0xc8612c829d062e 0xc8406686510dc1 0x10ec20c89311552) (w 0x2c62066c439086a 0x1f8c38f89cf06c2 0x24bc48088ab0fca 0x212c15583468643))))))))) (q (q (q (q (q (q (q (q (w 0x219453081c5037e 0x2b543ee832112ce 0x1ac41b7845b08ea 0x109408889310d2e) (w 0x249435689490176 0x376c67f86451ea6 0x106446386df0dc2 0x10e421a843b05ea)) (q (w 0xf540ea40bb928a 0x1f94502871f0f3a 0x20a404f84e90cca 0x2ec37083170c8a) (w 0x251406685c1123e 0xbd421d84351492 0x237402b8daf0222 0x15d484740bb857e))) (q (q (w 0x212c1de81131292 0xda43288371124a 0x33622086df0dc2 0x35c06c806d012d) (w 0x2bec0ea406d80a6 0x27fa155c09f09d2 0x2c426e81d51452 0x17425143218222)) (q (w 0x9441b0c7850647 0x169c67d8a111bb2 0x127425884790a4a 0x133c26885bb0b72) (w 0x1c6c38b878f0f5a 0x5dc05884dd03aa 0x10242068865124a 0x4444978901081e)))) (q (q (q (w 0x15c46e8daf0daa 0x17346248ccc86e3 0x169c2978a6f0d66 0x442548fe114da) (w 0x333221dc2591262 0x6742e686b300fe 0x168c67d8c8d0a5e 0x96415f80570b4e)) (q (w 0x43c700891080ff 0x1f6c0eb8c97044e 0x202c2ad871f0eb2 0x1274267872f0f26) (w 0x44412c843b00fe 0x376c36f8419118e 0x15c6d780b106e2 0x1fe26e82bf11ba))) (q (q (w 0x199411682231c3d 0x1c7c3ed884b03aa 0x1cbc3c9880b0aea 0x231c05d80cd099e) (w 0x1b8432281110832 0xafc02b8daf0162 0x212a113c94509ba 0x20a44b3822d14c2)) (q (w 0xc840ea83050e32 0x89c24e85a702e2 0x1fc7b886ad1292 0x231c05d80cd0162) (w 0x1a5c0888daf0832 0xdc437086510dbe 0x1fe15f8057128a 0x67c3c283230339))))) (q (q (q (q (w 0x149425885b11422 0x13442dd85b908f2 0x1c5c3c787ad099e 0x5c405881d50e36) (w 0x24bc48085a719f6 0x23746d786d50222 0x33603f84d500ae 0x325c08789af1221)) (q (w 0x133c3c9871f03ae 0x127425284f90162 0x16cc03f84d5019a 0xafc02b8daf0222) (w 0x170203fc419118e 0x1c6c119878f213a 0x2c45bb81d51052 0x1702066c111093a))) (q (q (w 0x89e26a8e0b0466 0x8cc13c8295019d 0x17fc22e88290bf6 0x27fc33084d1060a) (w 0x1c6c521878f044e 0x191408880b103aa 0x1d403785cd0ff6 0x33ec6ec819d14de)) (q (w 0x21940bb80cd0b4e 0x251403f891f05b2 0x237402b8daf1262 0x1be05d8419057e) (w 0x1b842e68aff1e0d 0xafc03786490fce 0x14bc058909480df 0x4441538a7d1766)))) (q (q (q (w 0x23c203fc4d50c92 0x36bc03f806f0eba 0x1fe51882bf00ae 0xc0c03786f711e1) (w 0x1fc4a2806f11e2 0x2ee1b9842280ff 0x4142066c3030d81 0xc0c30581d5079a)) (q (w 0xa9e66b8664844f 0x1ba190c4bf17ed 0x2c0c2a1406f882e 0xdc602b88828647) (w 0x101415f8a7d15f9 0x394a21dc52f0dbe 0x13c0b543a98752 0x1bde51185ba8d63))) (q (q (w 0x2bb23aec2211b3d 0x13e23f1c1f51cfe 0xa744de4a2395fa 0xe844bf4a31824e) (w 0xa9a524cf671e4e 0x168c24e84dd0162 0x192446d864505ea 0x36bc5c78a4b857e)) (q (w 0x32c04a4a738306 0x169429881c3037e 0x1b4c15f865114e6 0x32e370845500fe) (w 0x14cc3248a230b79 0x32c7ca86df0dc2 0x3152065c2bf08aa 0x42b47b34a7391aa)))))) (q (q (q (q (q (w 0x3d8c39781e903ee 0x2ccc6d78ead0ffa 0x276c0c1849d1f2a 0x168c5118afd02e2) (w 0x14bc35585330b4a 0xafc32488db08aa 0x29cc06586e10dbe 0x32e03f86d3057e)) (q (w 0x1174231899111ad 0x3ab47ca84dd1b42 0x127431a8ae11d5e 0x140429685090876) (w 0x236c46a85a50b4e 0x36221dc2bf0c92 0x1ff427c8f630092 0x192422a85b31496))) (q (q (w 0x1f8c7b34991857e 0x2acc5848eaf1f3e 0x156c4c88f951556 0x115446a85a10a72) (w 0x60c6d789db02e2 0x1340b347e38876 0x2e1c5748f67021e 0x3abc7568f9503fa)) (q (w 0x14b428485bf15c2 0x36bc3f185a30a02 0x60c0da81b1036e 0x1b6421d817113b6) (w 0x1b6a21dceed138e 0x5bc7b347e38a5e 0x1a5c4f2838d0742 0x288467e45398a72)))) (q (q (q (w 0x14e465188db09f2 0x23543fe8f630092 0x7f42d982bf08aa 0x156c5998eac8093) (w 0x12747cf85b30092 0x3dec7ca40498b46 0x6dc6d787e30092 0x276c0c181b50362)) (q (w 0x3bb44e383eb02e2 0x115446a843b1752 0x1243f185a48093 0x1fc36980cb0876) (w 0x129415d86408093 0x104c024845b0c9e 0x1b4c46a82bf0196 0x1684320404980fe))) (q (q (w 0x22cc0a185590576 0x40642358f67201e 0x5c422788d5057e 0x22b464c88da8197) (w 0x222c4698f0f1d56 0xafc21dcbb30c42 0x2b247ca81fd08a2 0x32c615849d1b5e)) (q (w 0x6c46d7817108a2 0x31bc0cf89db0306 0x271c1f582bf0092 0x32e03f86d31dda) (w 0x3bb4228819f0875 0xafc06585a7093a 0x2b247ca81fd038e 0x1fc36989c70092))))) (q (q (q (q (w 0x6c40f4843a8363 0x271c0248451033e 0x32c2d3849d1dda 0x71c03f86d3057e) (w 0x3e4079816a8363 0x313c1e089c10a36 0x1884228844f00b2 0xccc5ec81d680b3)) (q (w 0xe543b38a870e2e 0x7d43698e550226 0x36c5ec8cfc81f3 0x30947ca851b11b6) (w 0x2cdc2ad85910b0a 0x3d9c0fa80f91166 0xafc5d9862100b2 0x1b4c44588cd11aa))) (q (q (w 0x27444c040f988a2 0x3e7c7b38f271cda 0x67c07c81b08877 0x3bb44e383eb0092) (w 0x32c2d3849d0b4a 0x2eca07cc07f0da6 0x6c622888d500b2 0x343c802813f0081)) (q (w 0x146c028846b1892 0x114422788d5111a 0xe3436b8b9480a3 0x2cdc3668f951166) (w 0x41e47294539a0da 0x236c7de84dd0daf 0x156c2c88c251f2a 0x18847b382bf0a72)))) (q (q (q (w 0x2ecc02885151d5e 0x271c20783eb08a2 0x3e46d781b10a02 0x12477680cb0b4a) (w 0x3192028c07f0da6 0x137452440cb8306 0x70c0df80950442 0x32c6d781fd1f3e)) (q (w 0x6c65248f9e81f3 0x3f12028c0510dc1 0x1ff45918f63021e 0x3ab409b816a8a73) (w 0x13c29c47e38ab6 0x276c02787e309ba 0x16cc0fe80f902e2 0x3e622780cb1b5e))) (q (q (w 0x3cb229cc2251591 0xf401d8f83092e 0x276c1a387e309fe 0x372c0e282f50192) (w 0x232c1118441037e 0x31bc29c8f9501f2 0xafc32488db0c8a 0x1b6434b807f0da6)) (q (w 0xdbc1b48f9f00a2 0xf602484510d66 0x7dc20c8f311165 0x232c26e81b08193) (w 0x3d9c0fb8f270192 0x1fc369864911b6 0xdbc0658daf0d2e 0x31bc02886d90d66))))))) (q (q (q (q (q (q (w 0x12422782bf08a2 0x5c475440c9807a 0xc3c0e183a10862 0x8ac7b180951196) (w 0x3e54564822903d2 0x36bc01e8f670192 0x3e7c359836f0196 0x1242288c6f089e)) (q (w 0x1b4c15f864911b6 0xf602886d900fe 0x2cdc6d78c691165 0x23545648ab3042e) (w 0x3a7a04ac621089e 0xef446580c98606 0x192446d86cd071a 0x3d9c31086d303ee))) (q (q (w 0x3dc404a8f9509ba 0x1b6401e8c6f0d5a 0x14432488db0092 0x3e603f86d3057e) (w 0x2afc31a84631ef9 0x16142458eaf1856 0x3e5431084dd01f2 0x31bc3568f71012a)) (q (w 0x192446d803d08a2 0x1b4c02482bf00a2 0x169204acf6700fe 0x36bc0c180cb0216) (w 0x1144637844f012a 0x14436c82bf0092 0x32da04ac03d0d5a 0x3dc43108095189e)))) (q (q (q (w 0x113c46a803d0d5a 0x1b4c15f804918de 0x25636f803d80fe 0xea2065c44f2031) (w 0x271c29c8f9503fa 0x1914024809507d6 0xafc028864911b6 0x16c207cc07f0da6)) (q (w 0x2ff421d8699096a 0x1b4c46688d31e4e 0xe84216876b12ce 0x42e7b381f51f3e) (w 0x3d8c2de830f1a75 0x3e5456482290afe 0x10b43b68a430216 0x67c56f8f9f0742))) (q (q (w 0x42e7b381f508ea 0x7d40e38f0f1389 0x42c36183030da6 0x1241f589c71dda) (w 0x14432488db0c8a 0xf403f86d3057e 0x1b7c07c8f67038e 0x85c564403d807a)) (q (w 0x10ac1cb8d5081f3 0x1643b881e71f3e 0x7a47de87e50132 0xc0c1d48e95054e) (w 0x3bb407c8f9509ba 0x2541f5840f138e 0x60c69c85a5093a 0x192446d803d1b5e))))) (q (q (q (q (w 0x235402480510c8a 0xf615f807f0da6 0xc0c58c828d0f6d 0xe546aa40498162) (w 0x25611285c080a3 0x2c4146879313fd 0x44449789011156 0xe5c4f389aa81f3)) (q (w 0x6c626e891e8217 0x287a0e1c1f5198d 0x70a1a3c9c506ee 0x136425141c3872a) (w 0x10ee0c281ba86df 0x13fe2c685931921 0x2282064c4dd0191 0x25f229cc67d0d06))) (q (q (w 0x27e45ca457f89ba 0x2dac54287670d06 0x1e2403584a28d87 0xa471f84d919da) (w 0xdbe1b78e3e89b3 0xdfa3f1c09f141d 0x29323fec113072a 0x2356180809f13c2)) (q (w 0x1d9c40584d9191d 0x19ea26cc3030862 0x36233dc7cb0ff2 0x417c64b497d845a) (w 0x7e483749918246 0x2786657887693b7 0x20424f3ce5f1ea9 0x21124ffc8811a92)))) (q (q (q (w 0x288643e891903ee 0x21dc45cc1f51171 0xdd2524cfbb107e 0x24721bacb6d0452) (w 0x27844404a4b9eb2 0x170c5148e3e93c3 0x29ce058887c9453 0x2abe65f8d4b1239)) (q (w 0x269255ac4932111 0x220255fc1e9019e 0x1dc438f899d03a6 0x97c74982e09587) (w 0x2bb627084d095ab 0x166a57ec47f17f5 0x2c042998a411582 0x166e6f78e831d86))) (q (q (w 0x159457fc1170a89 0x91607d82449603 0x238a581c50115d1 0x2c1e4388839170e) (w 0x1c7c56181d310e1 0x275c3fe8e7c9587 0x2672586c1d70e32 0x2e6463e496b92d6)) (q (w 0x2da61b18344966f 0x325a3a8c7511afd 0x31478085bd1b9a 0x1d9c38b87510a12) (w 0x100c21685a5124a 0x24a41f583dd07fe 0x107c63c8111118e 0x36c23a8c2bf1faa)))))) (q (q (q (q (q (w 0x1b7a5c7c45b1482 0x231c1cb875118b6 0x30d45c789491faa 0x1d4615f8e7d1252) (w 0x2c4087826d1619 0x40642ab8f291e42 0x954536846b179e 0x1acc0cc819b1482)) (q (w 0x173c2978c1508b6 0x171c36f8dab1fa6 0x30d408888c71252 0xafc7ea841f18f2) (w 0x2c360b8866c8b9f 0x26dc7ae84d50749 0x12ac05884cf00f2 0x2c342d3849d1bae))) (q (q (w 0x10b43b387171016 0x10141d18925072e 0xfac1fd83ff0806 0x30d420f8c790b9e) (w 0x4447ea88c7057e 0xe963a8891f1292 0x16418080511e41 0x1c2c57b88291a8e)) (q (w 0x444463861d0cea 0x1aac22d809d0746 0x31e437086550dbe 0x24a47ea83a5083e) (w 0x318c37082cf057e 0x30e2167c2bf074a 0x1b1a2e7c45115be 0x1b642e7845b018a)))) (q (q (q (w 0x187433a8671098a 0x318c1678403124a 0x24a41d2809d0746 0x1441d140c5857e) (w 0xafc20e806f118e 0x31417a80b10222 0xe962fa8f28859f 0x2494132826d0c3a)) (q (w 0x1b841f58403143e 0xafc2e386551b5a 0x2c406282f50222 0x10c22e7c09d0746) (w 0x743b3855305aa 0xbc4087812312ee 0x3174794826d1cb6 0x2741d185cf189e))) (q (q (w 0xbd408889290b8e 0x2c4167884b018a 0x295c2a942d5918e 0x25d41368f29179e) (w 0x48c4bb801d05e2 0x10c451a8767021e 0x44449485c7072e 0xb3c42580c505ea)) (q (w 0xb544a488c70162 0xb5461a82bf1cfa 0xafc66282bf083a 0xb3e5558db0818b) (w 0x36216ac19b0f75 0xc0c73e45cf846e 0x406400e46c7941e 0x113c08981231096))))) (q (q (q (q (w 0x105c44c475186e6 0x171c2fc861515bf 0x4440628945057e 0x1d9c794846d06e6) (w 0x1b1c38b826504da 0x1d44088894503ae 0x1b1e49482bf018a 0x1b1a3a8c5631305)) (q (w 0x3f5446346c78162 0x1b1e15f8cc50d8e 0x48c0588acb1389 0x29a41d18c790606) (w 0x11547e1851b16f2 0x4440628945057e 0x291a586cf01001a 0x2e7e00685a514da))) (q (q (w 0x2cfc38b876715bd 0x107c63c8b9f02e2 0xafc7808b0d1742 0x1b1c08880c5128a) (w 0x247a56fc8c71252 0x1d9c6ac88991672 0x26c438b87930c66 0x2c426281d5051a)) (q (w 0x250449789011156 0x107c63c8adf0222 0x105c1d183031826 0x3144a282bf02e2) (w 0x14242998b32961b 0xf7436f8b0d08b6 0x2b7c49486c7057e 0x3e463a81b0961b)))) (q (q (q (w 0xe8c36d86b30606 0x116c2608b79151e 0x2c342d285a70a12 0x251415f841f18f2) (w 0x2b7c49486c7018a 0x66416a41b19faa 0x1b1e69a899c85ab 0x6c43dd82d51ae9)) (q (w 0x3ba41fb4adf857e 0xa944d88a630a0a 0x1c841f480ed0ec2 0xb04201824f0dd6) (w 0xfde1c783930792 0xd1c39c80ab0551 0xfdc15e83e907d6 0x24044558393071e))) (q (q (w 0xb540888941125e 0x3144a28303057e 0x1eec06d8fd5118e 0x2c47ee42a98362) (w 0x44413682a98552 0x3f5446380c5128a 0x3141548944857b 0x3f7c23842a98222)) (q (w 0x348415482651822 0x31e456f82bd1e52 0x3f542e387bb083e 0x2e82154c2bf0362) (w 0x122c62242bd9f8e 0xfa21fbcd210c2a 0x32da390c4030566 0x165c6d280130c42)))))))) (q (q (q (q (q (w 0x107c63c8ed51096 0xfdc794826d128a 0x24a406282a9057a 0x231c2e381b1057e) (w 0xd1439043f79faa 0xaa400883f704ba 0x3f5415f81b105aa 0x366431789968553)) (q (w 0x14044c843f78606 0x31e42d280b10f06 0x3ca4690845d083e 0x1db44bb8a4307ee) (w 0x252444c83970ece 0x10947ea88c70552 0x250448088ab0b8e 0xb5408880c5128a))) (q (q (w 0xafc73e82bf0362 0x6c62b185b6818b 0x17a154c5630b75 0x2fc0708121034a) (w 0x17e5b380a120d2 0xc0449f89071049 0x14242d240e18606 0xfde08985c285ab)) (q (w 0x1d9c38b841f18f2 0x3f544618395085a 0xfec1d1820107d6 0x1b4415f840510c2) (w 0x17fc1d24761818a 0x26ac35f826504da 0x1d9c3b589e312ce 0x7bc4f2842d0cfa)))) (q (q (q (w 0x101443083eb0b8e 0x1b447ea88c3072e 0xafc1fd83a3018a 0xe9420f8c78874b) (w 0x3143688943057e 0x2c417a89c4874b 0x12fc63c86770246 0x163c36c8c2b083e)) (q (w 0x24a436686c9189e 0x230c1fd83a307d6 0x18744e08f011faa 0xffc2018e2d0782) (w 0x1b443b08847057e 0x8241d28677818a 0xfec1d1840510c2 0x1b2606286d1057e))) (q (q (w 0x28441ac8db92141 0x16ec63c84e51d76 0x16bc38b89cf083e 0x2b443b3876f0b5a) (w 0x1b2449f83031ca6 0x23f445189270412 0x21841fd83a307d6 0x3f5446182bf080a)) (q (w 0x40a2364c0c50da2 0x31e43c1c301013e 0x209479481e90436 0x16544028cb90b7e) (w 0x24a41d286c91236 0x38b41fd83a307d6 0x230c15f83ff0806 0x1b443b088471faa))))) (q (q (q (q (w 0x118c84b43a5818a 0x246c40288248d93 0x1eee4308209040a 0xb1c0d0869b06b5) (w 0x1c0c4a181d5017e 0x1dac3b68cb90e2e 0xd1c1bc8f290ece 0x1e0c2178a1f14c6)) (q (w 0x31e41808b49013e 0x201420f84d5104a 0x21841f589270b7a 0x1eec7ea88c30502) (w 0x1d8442383a50ab6 0xe8c1ff84031c5a 0x1b4415f840507f6 0x1dfa0d0c929018a))) (q (q (w 0x2c464784d706b2 0x23f4451892708ba 0x1eec7ea88c310c2 0xfec1d18761108e) (w 0x31436882bf080a 0x42d42ab43479252 0x202c20f8c79068e 0x10b400e87670e2e)) (q (w 0xe5c2b185710ad6 0x246c7ea88c307d6 0xe942ad87bb0342 0xfec1d18761108e) (w 0x31436882bf080a 0x4dc71743479252 0x3f7c3f68239021a 0xa8461e82bd083e)))) (q (q (q (w 0x270433b84590c42 0xfec1d187bb0342 0x32e41e08929080a 0x100c71683471286) (w 0x1d8442382bf07fe 0xe942ad80c50da2 0x66407985a4857b 0x1b3c5d04359821a)) (q (w 0xd6e22884550d56 0x38bc0b4841f0471 0x2c420342398782 0x107c2568c790efa) (w 0x23f4451892708b6 0x15742b088c307d6 0x8e4087891b1e02 0x250c15e835b06b2))) (q (w 0xe8c3dd81a1068e 0x1d8442383a50ab6 0xffc2018e2d1faa 0x31436883fb080a) (w 0xd0c929057e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14647012050793696149510),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(14,14362787926),(16,129206375112861),(20,124836680609126722669117471),(21,963873136809541655),(30,133053390495882),(31,1044962122311057576),(33,82209907429036953385967623),(34,2312442301262406305528384630046738),(36,2292159902540341457798651080605727),(40,19647073926776208520060942),(43,16241647730),(44,75264561522079068555911321),(45,1049431081818857606),(47,3189376805062066300643631560482242427686739985),(54,4219246330294658387534535309074577),(55,16241926258),(56,584378727103926333581224452110),(59,129207784038539),(63,16241868914),(64,75264635322574957832405161),(65,16616688715103144019930474951534026758),(66,1121529913650462902),(71,7564029863616033464461),(73,39216972464638635146480075737721340042),(74,123709018054809),(78,16712081601),(93,105565599809591),(96,7627097208897392872371151748735037),(98,16242262130),(100,6936484731803360755744),(101,1026938926030594183),(102,508942495980453919),(110,708186330525489717430808944659),(112,4787228092526289985826192921993265),(114,56831271426894235268499945912483201058),(118,14942159955973921456143),(120,134700644655253),(123,98416425255046),(124,73144218453284613567938591),(126,9150620989088540336225),(128,64383048328715367900954771),(133,36572404367797585294180384),(136,16241279009),(147,132506923434160),(152,117660630597718),(163,963870386017198219),(170,12617883789),(171,2271889873848535090615370587144226),(175,4401797920247394928487996469682316),(190,163425615864559321056148537350),(191,129203287859339),(199,8855279415932480438384),(201,972895731106586825),(208,133056612073661),(216,12987052816778924843040),(225,2398324455051618361358),(232,166029477363729),(239,123709554942103),(259,864776900026572833),(262,1008911879848984609),(275,34154552746572828708651022),(289,91819019944070),(290,806238351946498182),(291,98416089710726),(292,124804368777350),(294,130870020295329207393058848),(295,14905419600110310195234),(296,92918531571846),(297,95117554827398),(298,99515601338502),(305,194621209395299),(312,10847144912192706764806),(316,100066833784966),(317,126456052383911),(318,9150666050926625734753),(319,126456052375686),(324,239478555724302879372056982676053456799775627191435274),(325,1085492869622636697),(326,8782530966338704686186579215245326),(339,4169450593403546238990),(340,12987052816778589241376),(341,279807093454510077790952570897),(343,1693488165703065656),(344,10994736881380184383498),(346,111230030706492458335535158),(347,1058472916629209118),(349,102266125508746),(350,133056612196541),(351,16242262202),(355,24846642993039092099235815724867576661325478240270),(359,8892357587952532619468),(361,8966176092743229816966),(362,14430150810),(364,125359426642077),(365,1067478468093370536),(368,1121528813870252205),(383,133605092925618),(387,7870367244415686452791706793541649),(388,123616834470152191827386402),(389,117269494288329120636485649),(400,7564079388915934544008),(401,29319698144469983294652438),(402,131954281685136),(403,123709554942107),(408,8855274888140710928435),(410,11289920815357093109778),(417,837769598330101906),(418,1089971177462849682),(419,133056611983481),(420,1360119526280503334),(425,63475689917244338323857497),(426,1117021915305418967),(429,75264266374176638787461273),(430,9150422813659485626426),(432,1751976678219415627),(433,1482931),(438,136904768463029),(439,827043686792193817293306978314),(440,16241279006),(442,1121521666641600657),(449,102266997989522),(466,133056611983448),(468,4169450602748791193632),(470,963853886832238615),(475,1121529913448865973),(476,9187505471138766872729),(483,1116998273120706712),(491,16309199036),(495,133605831123131),(497,16376488141),(507,1288059732145463321),(541,56826413324833400558870668),(542,3837386676579871416342),(543,9187573042176278667416),(550,14794739153262386675778),(559,436896997509955606),(562,132506251952273),(563,12027736550504451858438),(569,1035946125889290383),(579,1026944422649266335),(589,131954281717937),(592,117571983898560719302574086),(593,1486246156249423882),(601,1616854395612930118),(605,12953460790),(606,129206643695786),(609,8412728725739174199456),(612,130302598029450),(613,13577312604386515877903),(620,2292174749659604364762822614450207),(625,1080967826968477808),(627,19647258430245742634549270),(630,8412728725739240947857),(631,75264192533143952200892568),(632,91282754872004460325158926),(634,9187564045975227605137),(639,74962330098709956113670297),(641,155185875094005305429377068496044394020887),(642,1771076599854733115406),(643,1522279351851835410),(660,16617236399593237087901235419493253126),(666,55616823422433217888854151),(668,4464630027627306311705),(671,1062238995113066030127984623630),(680,972895731307823254),(695,9150404799260976144438),(699,123314123386405015691821122),(703,36574175471427282584993817),(709,282282369181013649247013716026),(717,75264524642103368145567896),(724,1117024664621293736),(728,30226576963107594317611036),(737,157232310509590),(739,16242262243),(741,15705358563),(742,16242229475),(743,37222603098597377640277620367771664520),(744,130307833077937),(749,16175112400),(756,3837386676579334406158),(760,8523418197380820164758),(763,1040455772025438313),(769,9039999101135031689382),(771,128657223270486),(772,13282160193960348811304),(773,19647221500734295821770766),(774,2434166482744992868098160277864488),(780,1040442028130115750),(781,75264524628593670587252920),(783,931005871429744064899861381174),(785,1117024664621465800),(786,1080992019110232232),(787,74962293209726508034818248),(788,1117024664621220008),(803,32947139713123221101887532),(805,132506923409578),(806,1085496716772851885),(809,8670987640872774353051),(813,1080994218401956012),(820,1008905284121591904),(821,1121528809910419486),(822,157232310509594),(829,130568453148416927244681254),(838,73753441132027985081565363),(844,13872496542212319518776),(847,35365286459710967164330002),(849,1121529913046376658),(855,19647258394216945615585294),(856,65289410679054060817121415),(857,1117027414004367540),(864,292766414593589279),(865,2332756908188481746583858545106966),(866,9039881982802352586920),(867,34154552733074675485425696),(868,3800421122590466367502),(875,34155733468824325874745376),(883,14351864145614343323654),(884,1008893738108371040),(885,14315123789751604543522),(886,2312442300355490579888528234397714),(887,14942159955973048975366),(888,15089733908562725388294),(889,132506251927697),(890,1508763056686546982),(891,1508759207389298720),(892,3514655),(893,963870386419859479),(894,123708548259985),(895,123159598211216),(896,8744526868602383892494),(897,3481873),(898,3514641),(899,3547409),(900,14499591230488700059682),(901,1085492868750647441),(902,9150675057029187633305),(903,3449113),(904,3547417),(905,1288077325875019807),(906,3416349),(907,3383583),(910,1121530462063755417),(911,3547423),(912,842270998464249995),(913,14794739135668052885538),(914,106394327382951212360319008),(915,217710953578554),(916,219909976834106),(917,136905506881720),(918,3186983),(919,4169401058205691543583),(920,49519706133885707933737775932218081319),(921,3186987),(923,222109000089658),(924,2398346971950981890080),(925,1020135437826175646525613670425),(927,3481903),(929,4169432579003291844622),(930,3186995),(932,282270278373146871828672757766),(933,10588822942266880737311),(934,224308023345210),(935,1589801458478759958),(936,113643491678320666228826199),(937,1085494517279621265),(940,3547447),(941,1008911880251736097),(942,65289410557456870878118033),(943,13872496542762075086873),(944,133056611983385),(945,247606446115881701997610811420),(946,80273610948675),(952,3547457),(953,13097638688034136662050),(954,1121528813870317781),(955,3187015),(956,14647165200672710262850),(957,3252579),(958,14942313105852063088706),(959,15052993570294320398402),(960,3285347),(962,3187019),(965,3023183),(967,3481935),(968,3514703),(970,282280555201983913344918634514),(972,8486367051903113371681),(974,1360149212691685393),(975,3449175),(977,3514711),(979,15839223989),(980,132506923581645),(981,711649014735487006),(985,34155991763778153507848224),(986,968389930576674995),(988,1035908187906162790),(990,1080944184179867760),(991,9187573055373639557289),(993,3383655),(994,2941263),(995,963870386016215063),(1000,133605830877331),(1001,111526358554691710335696904),(1002,16308986003),(1004,47153494035810483368894497),(1007,74962293205221808694468777),(1008,1116972981198831736),(1009,1771058585456223633425),(1011,132506923581626),(1012,222109201236019),(1013,16711983320),(1014,1053922586415644778),(1016,1896081971361808440),(1017,4316911943906366947368),(1021,1090000867430719627),(1022,11437274089914821238809),(1023,20106601897586841678289148997976522786),(1024,299616552525258930575983132742),(1025,1117015863091470423),(1026,125359426314385),(1027,16309371093),(1028,1026919683100868776),(1029,3383631),(1033,11806208973589243494429),(1038,8855405529915917942896),(1049,684627416971264024),(1064,9150404801458388541468),(1068,9150449853946866901047),(1077,1445717610041311280),(1092,819735405792378934),(1094,837749804301860922),(1096,864771402066083904),(1098,13758619787),(1099,8855301943825617993862),(1102,1008886590141939808),(1104,4464634531228745654297),(1106,72846451628440475592655017),(1108,1094503917570941109),(1110,2951812335760220307470),(1112,2730433392477196206094),(1116,8265006119715432816665),(1127,9150593984536695742522),(1130,2398328952054243123217),(1154,1117025214175510701),(1156,1360149214235279398),(1161,103375628089502813068115986),(1163,1035926881885814886),(1170,1089970077414260850),(1172,16242262245),(1174,1080962878159519856),(1179,579425457450041542543789187104),(1189,73450766964290252902662348),(1190,1639370194860736556),(1191,105562780868657),(1192,1504264404458881094),(1193,1026940026280878283),(1194,1860035030454779926),(1195,2629919),(1196,119311441674439),(1197,26599578080260235488075790),(1198,3800421136335905357838),(1199,9150621011627119288416),(1200,9150593972441799458873),(1201,2941215),(1202,1292568830941724704),(1203,3449209),(1204,3088705),(1205,36574286196931570010882080),(1206,133057082056892),(1207,3088753),(1208,9150593986187708997784),(1209,1094503917638443206),(1210,1026940026482163865),(1211,3383599),(1212,16174768301),(1213,36574286124867380446691360),(1214,62871263855890825760309384),(1215,36574286124865180886564896),(1216,12986944725439260139551),(1217,13872496542763753201752),(1218,1292586425275514912),(1219,1589788262728384526),(1220,4464580488031405129753),(1221,1035946675981140168),(1222,36573843430029008950460454),(1223,10551929453568162258961),(1224,26297162157928485549760526),(1225,1933429),(1226,269902968788123804504984715298),(1227,1360143716006101034),(1228,15839109291),(1229,1008893188419747873),(1230,1441214007528063008),(1231,157782737469454),(1232,8855301932278463569979),(1233,1040450275608043655),(1234,1008911880251637793),(1235,1020099166546597742856454406176),(1236,1094477525801844870),(1237,11437526296992653131814),(1238,1657391190910009385),(1239,118211527385238),(1240,1771076599854733148174),(1241,11806461178466844016657),(1242,2250768510263448821774),(1243,10551974489564368805902),(1244,837771247731761298),(1245,1117015867252736089),(1246,132506923630800),(1247,125359426371738),(1248,1121523864993988761),(1249,136905506832562),(1250,19647258394216945615552526),(1251,103914385440826),(1252,1121529914053034196),(1253,129207851638972),(1254,6752269527285920596103),(1255,3514721),(1256,2892097),(1257,1085496717913694368),(1258,206716307021912),(1259,3449143),(1260,29319845686869884500394006),(1261,4169256927621567135761),(1262,594245071879327059109264850984),(1263,127558852329543),(1264,594278924532538524417847984158),(1265,3383607),(1266,36574286084320138514333728),(1267,11142914389994858741802),(1268,19647073926779507122053142),(1269,2810167),(1270,2066283055127843823638),(1271,229),(1272,119311240405195),(1273,1013429227398774944),(1274,2810143),(1275,1292581477405999126),(1276,3383639),(1277,3088727),(1278,2547999),(1279,111230030553349177599197214),(1280,151046518514938761147261861910),(1281,1292563332980850710),(1282,3547439),(1283,2810191),(1284,132506923475098),(1285,9150593984536427307062),(1286,12654903332112488210463),(1287,1771058585456223633422),(1288,14315123807345938333762),(1289,1876156),(1290,16309330098),(1291,118761685434515),(1292,108203325431494843432378406),(1293,136905506963634),(1294,1094504467595583658),(1295,2398346971950713405454),(1296,8486511167094544711713),(1297,72543519129699226295533725),(1298,132504909906065),(1299,136905507012824),(1300,333304857480126486),(1301,4169279430226541232145),(1302,16309387477),(1303,8486340029205837258813),(1304,132506923434153),(1305,13208413754460270542886),(1306,19647110820264355939139598),(1307,5829855740962542395422),(1308,132505111175335),(1309,9150670557827942449320),(1310,8486340030308973068315),(1311,16711983288),(1312,132505715417264),(1313,3481969),(1314,9150675064174335721653),(1315,134156526633164),(1316,1008911880251703329),(1317,8855446079355061403737),(1318,1441187618644819985),(1319,4169450606597081743374),(1320,6494024117452704669832),(1321,1116998273120780461),(1322,864792845160382608),(1323,1026938926702100680),(1324,65289669010057027776749704),(1325,2029367051181713702926),(1326,106394622792077815088644128),(1327,2028404384168011861222355525255174),(1328,13872496542762679066649),(1329,2398346971950981840910),(1330,1441255788969918496),(1331,1116976274834137143),(1332,14094393503),(1333,1612345298024710199),(1334,1103514963975757970),(1335,129207784136843),(1336,1549697656571709014030),(1337,126454441230351),(1338,132506923581610),(1339,34156139261156903524630560),(1340,1998909),(1341,1441216206551318560),(1342,16376537323),(1343,7084261359569871495198),(1344,118211057508499),(1345,1117027414004408500),(1346,34154552728568325870919702),(1347,19647258430258388293386262),(1348,958573),(1349,1540213),(1350,14094393491),(1351,1933493),(1352,9002520068060374114336),(1353,9187573055923462873301),(1354,1540205),(1355,892989),(1356,1085497268072218825),(1357,188030850195478),(1358,16711852220),(1359,131951059542065),(1360,1116998270905163831),(1361,133605092835482),(1362,3449191),(1363,118211594494102),(1364,125358889902268),(1365,1026944424662982860),(1366,7084401006900703273116),(1367,131956428898385),(1368,68917073725762763497234582),(1369,1121521666642092236),(1370,1080992018707652811),(1371,105563787100214),(1372,13872496542762007986201),(1373,7084382990303170535576),(1374,11806208971389213605905),(1375,554655172533157426116802183201),(1376,1085492869623087313),(1377,1072128616654577519647189581846),(1378,1042418959786412277015595376678),(1379,9150598488137598763160),(1380,15101141152),(1381,1933373),(1382,15839469781),(1383,119311374540934),(1385,12987016787981636993041),(1386,9187573055923462873261),(1387,133605160050838),(1388,15772262554),(1389,8412683683694915035271),(1390,16309199002),(1392,136905573990569),(1393,819734300642762767),(1394,1040432130444902538),(1395,1080982122229792827),(1396,26599578134303431016529942),(1397,6973675491067398676618),(1398,1504264402646474766),(1399,123708817023121),(1400,127007620407462),(1401,1099011915513651410),(1402,1999021),(1403,15705194700),(1404,16926990841650492131688462),(1405,1292595222710714416),(1406,297137347494756763937762803746),(1407,12617969311017995788313),(1408,12618009843414642122777),(1409,63774084003459423694700566),(1410,29319698144468883111936022),(1411,4340911071914721138088384624066586),(1412,1026944424662892697),(1413,132505110650929),(1415,29319698112917294823981070),(1416,26296202859679909463449626),(1417,10551974491763392094230),(1418,711654513233231905),(1419,15772434637),(1420,1585329197751697440),(1421,3579064711052293357600),(1422,1292563883072307222),(1423,16926990841650492131721238),(1424,36573216146123571549315086),(1425,29319698112917294823981078),(1426,1657386792527921249),(1427,26599578080260235488083990),(1428,26599578080272879938953242),(1429,1085494518957400233),(1430,1585333595798052896),(1431,1008889889078911009),(1432,55616491349509745386070151),(1433,118761685926023),(1434,15101198369),(1435,20106358449241106022527410030688550937),(1437,15906521293),(1438,1540287703315832914),(1439,10551929453568162258970),(1440,130307229155533),(1441,289712427268365160154757873716),(1442,13208413754460270772294),(1443,1121523315976634537),(1444,292766963208470545),(1445,129207784259723),(1446,1044962122311319761),(1447,15101198425),(1448,1121530463808970968),(1449,16712098028),(1450,15772303565),(1451,133604756594787),(1452,500915750973232424705161973518060919259202),(1453,36574286156395326617550880),(1454,11437373169657520209951),(1455,12322934004627232448586),(1456,9187577560622870315189),(1457,1121528814205984976),(1458,10588940063896416542737),(1459,1288047087694594065),(1460,133053122240658),(1461,11806425149669825052697),(1462,123708816728209),(1463,133053121257526),(1464,36574175471422335386845216),(1465,596758433233301074223644999712),(1466,1657386792527601681),(1467,4169297444625050714129),(1468,15839273147),(1469,13758980284),(1470,8892371089404894642320),(1471,74055413859582765645103136),(1472,1261651),(1473,679963),(1474,14094573773),(1475,26599578134303431016529945),(1476,1040449725516931207),(1477,1950076232918024206),(1478,4169450606598088638534),(1479,8892357587952331227312),(1480,16376094877),(1481,118761685827607),(1482,12618009843415447429145),(1483,1612345298024849463),(1484,10588976082247068614688),(1485,15200662100674456518688),(1486,12655011418502538395680),(1488,9187559541276088565960),(1489,1720347),(1490,1654811),(1491,614427),(1492,1121526064889823432),(1493,1720395),(1494,680011),(1496,16175161525),(1497,136355684122836),(1498,118211594018951),(1499,5903674262249404506251),(1500,14094393501),(1501,100957333674372041076719688),(1502,931039717331005828323848421448),(1503,972895731106177177),(1504,15839273117),(1505,15839142061),(1506,132506990543021),(1507,70427898814747242860322966),(1508,136355684122841),(1509,7084234306634415071249),(1510,1085494518957547718),(1511,1085494518957662409),(1512,1040450275608436886),(1513,132506990485703),(1514,132506990485680),(1515,1085481872358776937),(1517,7626485626920758319577906935300162),(1518,133605831139541),(1519,1044962120432017577),(1520,133605830860978),(1521,133605830877365),(1523,1012735900393173226457181380626),(1524,15906463915),(1525,15771885707),(1526,15771869323),(1527,4169401058205423108110),(1528,968389381894381703),(1529,1040449725516685447),(1530,12323911287394498347078),(1532,118761685434439),(1533,297137347494716231541116469282),(1535,8892371093253520957623),(1536,103916332474506),(1537,14352192925980401221638),(1538,1094492920508293259),(1539,1085496712611577990),(1540,15772115083),(1542,183632065593358),(1543,15772434571),(1544,127008761258150),(1545,15839223963),(1546,8633923006042299793562),(1547,130307833028779),(1548,1094507216374489290),(1549,118211593429015),(1550,1040450275608019079),(1551,8412683688093364199559),(1552,129754922901659),(1553,1085496717242679497),(1554,132506923507913),(1555,11437508310082001494038),(1556,133605830910133),(1557,133055269994698),(1558,133056679297229),(1559,1085492869623087264),(1560,1085492869623111840),(1561,1261643),(1562,136355684163789),(1563,128656551919754),(1564,1089999767047143628),(1566,534854176828936409132123234440),(1567,6774587281134231325916529580097602),(1568,1085496716772778129),(1569,16376537293),(1571,15237406969485557424159),(1572,1121521666105204940),(1573,1040450275608289415),(1574,1044962122311344342),(1575,1121521666105114777),(1576,8892389116998885998797),(1577,8892398125847945208020),(1579,1121523865061171353),(1580,14094147731),(1583,136904768413877),(1584,15772115117),(1585,16711639221),(1587,15772262587),(1589,127008761233513),(1590,16174653597),(1591,15772000413),(1592,1121528814138753193),(1593,65288746528717261354746001),(1595,7674696810111240904840),(1596,133056611729438),(1597,616566683599825468032627966121),(1598,10551785325185745502233),(1599,1121529913180627159),(1600,53199119357155448965939336),(1601,132503769030773),(1602,1121529914053001416),(1603,9187573055923261432008),(1604,15101263953),(1605,9187527987483609186358),(1606,1058470170803519626),(1607,183623811121183),(1608,9150675060877680083144),(1609,9150670557277784318166),(1610,1860035030454779974),(1611,10551929453568162258958),(1613,100066833784975),(1615,14094327955),(1616,1094493471136735379),(1617,1085496718115152076),(1618,1085495067505270953),(1619,1117015867454570701),(1620,9150634522432981614804),(1621,851282596369686674),(1622,819754099772031030),(1623,4169450606599229603872),(1624,1026932878649581715),(1625,16308740243),(1626,1612345848116207671),(1628,1121523315305160857),(1629,1067478470241165512),(1630,5030644245775963120674594247737542),(1631,131951059804241),(1632,5903674262249538740366),(1633,13577348635934461657136),(1636,16308994229),(1637,133606502006965),(1639,1121528812930728141),(1640,26296534923593984359268377),(1641,1072086299601892661888010158111),(1642,1116992773347090489),(1644,4169401058205087760416),(1645,111611974123661),(1646,614091710584585833374241325254),(1647,116009685147786),(1648,2150183023526277184971203076702218),(1649,6715331001493094449206),(1650,846764701547470988),(1651,1013428126947156118),(1652,100956448816204169169207310),(1653,1094503917571096746),(1654,4169256925423282159647),(1655,123615100291544634567647238),(1656,14315123796898967068706),(1657,58034269170230913495998497),(1658,5903665253401217884300),(1659,133605831155925),(1660,1094503917571219669),(1661,1654931),(1662,4169401058205691543566),(1663,1450157),(1664,127243907148985244444270679),(1665,129207784546474),(1666,73450914551760238665187532),(1667,131955691233424),(1668,132505111339181),(1669,869296444452053046),(1670,711654512695975969),(1671,972895730300936330),(1672,571996609764109550677863374870),(1673,1008921229120831632),(1674,8966135548799832473746),(1675,1035946125889290374),(1676,1035946124077326470),(1677,133605831139506),(1678,8966135551548611543186),(1679,50180425894265383714990096123265630242),(1680,1040455772025569414),(1681,160950038533970314825782403086),(1682,1040450824424702118),(1683,968361341193633816),(1684,1121522214183026840),(1685,1080966174814453809),(1686,1008893188151312417),(1687,11031603344631304355874),(1688,711652309847171095),(1689,128107534688406),(1691,1040455773099180175),(1692,13557293213),(1694,1288077324331507737),(1695,1035951071812124711),(1696,1094500067468443802),(1697,14295728282),(1698,1121528813870399654),(1699,10604380175),(1700,1657386792259026961),(1702,12617969311018801094687),(1703,3800425643782279782425),(1704,716156463526002742),(1705,8855274911783164182555),(1707,26296202859679909463449614),(1708,1504264404458881038),(1709,100954161410866409458188302),(1710,34155991790804699544371238),(1711,105563719991311),(1712,16443416730),(1713,837768498281513018),(1714,1035914781552861214),(1715,810742502202261534),(1716,864790096045736000),(1717,1040455773099180166),(1718,1094503917571063974),(1719,1035945574924869696),(1720,1094503917638443174),(1721,1589895470011703334),(1723,129207784284330),(1724,1585329197751664672),(1725,62871706577759590912499848),(1726,13577348635934797389872),(1727,8892375604000980631728),(1729,132506923630768),(1730,8301958174457740894356),(1731,8966153565944704819334),(1732,1117019163639873575),(1733,1585320401054203921),(1734,136905507045564),(1735,435806883542358030672054009992),(1736,65289927304997658451706002),(1737,1026919682631098536),(1738,1026944424327389329),(1739,1085496716369961130),(1740,13577348635934797389889),(1741,1085494518957547689),(1742,8892141388778314014750),(1744,3247018815225808371782),(1745,111232981829703800906448928),(1746,136903694655641),(1747,869298093518282912),(1748,1121528814205984944),(1749,16174776493),(1751,133053390503966),(1752,1085492869623120084),(1753,16376045725),(1754,945858186933665938),(1755,1094503917571219657),(1757,136905573990581),(1758,134156593750204),(1759,16711876789),(1760,1466515),(1763,9187577553474769576146),(1764,9150449805020680085568),(1767,12281397278),(1768,1914133203309428784),(1769,16308936861),(1770,1504258906900848657),(1772,837756402579759239),(1773,15772262588),(1774,8707727996186025885852),(1775,100066161770511),(1776,14027432124),(1777,157232243359766),(1778,1080963972637270070),(1779,1044962118284271751),(1780,123709018071185),(1781,1008925627905581208),(1782,133053457252406),(1784,7084252339176946802713),(1785,9150666051479267508390),(1786,1094500067199631499),(1787,1062978719843827884),(1788,9150296691430516383774),(1790,1098983874678390940),(1791,1116991675178483832),(1793,6715326496793754263686),(1794,134706483388595),(1795,124806650757288),(1796,1026919682631073959),(1798,128656887865482),(1799,9150548930945954291766),(1800,13872496542763753201720),(1801,134156727894231),(1802,133605160050823),(1803,123615100178952994481725446),(1804,13557522589),(1805,136903225057464),(1806,122407429003676895716900930),(1808,5829869268256850755614),(1809,8523413693229625057414),(1810,13208413754460270772262),(1811,1612345298024849446),(1812,1121521114201645228),(1813,133605092581515),(1814,1053941280395296874),(1816,16309215386),(1817,837768498281513075),(1818,136905507012792),(1819,9187564043226314096808),(1820,133053793386560),(1821,133605092892873),(1822,4169401060401896218646),(1823,183623408467999),(1824,1504258906229653535),(1825,11437373169657520111647),(1826,411077715929231053555777610326019267510278),(1828,8194885798074592952549514999496733),(1829,129207784399021),(1830,123155906297871),(1831,1117023007769755754),(1832,4868169539872460803255099275345950),(1833,1441214007528095776),(1834,11806208974138932191257),(1835,11437247068317056942099),(1836,133050571571215),(1837,216193674982449174),(1838,292764764185214993),(1839,131954281414705),(1840,1080969476101775532),(1841,9150688561780017922200),(1842,1504258906229702670),(1845,15975317252734481530905),(1847,292766963946749969),(1848,91284894117785883143143462),(1850,8560329705972183736487),(1851,9150404794861318774800),(1852,123617129618052973334986786),(1855,10588976081697312604185),(1856,117570471193471488694116358),(1857,1121530463808970936),(1858,1121530462734844057),(1859,129758144340138),(1860,1026944423790117017),(1861,1026944420635943057),(1862,14362001441),(1863,203543699298603833271004418297796624095009789440016390),(1864,1657386792259166225),(1866,1657386792527863873),(1867,117570471175457090184601610),(1868,1080969470195408960),(1869,1085496718316142761),(1870,125359426601120),(1872,16712097980),(1873,105562780467215),(1874,11142698198518026551334),(1875,26297162157915291007500302),(1879,133055269781590),(1880,1396207697464320050),(1882,14564368572),(1884,72846451466291096052924572),(1885,123314123386407213708361757),(1887,1085497268139008167),(1888,1121529913650503862),(1890,126456052375695),(1891,30225580726326077035995175),(1892,1085462078800461854),(1893,1085494517749383337),(1894,779210707002671249),(1895,55617266144289887205113992),(1896,815239504021635225),(1897,1085497268072161446),(1899,1121529913650028701),(1900,301758769300455438),(1901,7084369463005371957271),(1902,1504261104782893070),(1903,15705194635),(1904,8634098644228005576842),(1905,1121529912375025817),(1906,8376917447770183825685918350065698),(1907,113643491624268673533354039),(1909,810742502202245148),(1911,1080990361923018823),(1912,41210449345230768672792641907717226632),(1913,65288783422209257534333078),(1915,1085496717980704954),(1916,105565599457344),(1917,1026919682966642856),(1918,6862891410292029530143),(1919,1053944579467083944),(1921,16174817453),(1922,931005871798895159290219675704),(1923,124807523311784),(1924,128655814009000),(1925,136355146842232),(1926,128655343992862),(1927,102265185058831),(1928,1589829497702973454),(1929,1121528814071783651),(1930,128655344189494),(1931,1080992565912535083),(1932,1094506666551582924),(1933,1058457524204880006),(1935,711652310518341665),(1936,133056611680280),(1937,711654513232846881),(1938,1085496718316282025),(1939,9150422813660022513722),(1941,8634085138372831223839),(1943,869295894763380881),(1945,9187573048773214306472),(1946,1121529913180430504),(1947,616567590146598210915469172888),(1948,131953878499435),(1949,131957100331120),(1950,1085496717980680364),(1951,128658297012326),(1952,1950120765420961824),(1953,9150593986187239162008),(1954,1022435325195247754),(1955,15906480282),(1956,1089987120515678387),(1957,1080982122230399088),(1958,74961665925842512922214550),(1959,1116998272919207993),(1960,1080950778497736734),(1963,837764648984051736),(1965,133605092483211),(1966,1504255606821888014),(1967,5608458783280471924752),(1968,102264246001680),(1969,133053390389264),(1970,102264782872600),(1971,133053390454808),(1972,128655343943704),(1974,614090803336724207551904940176),(1975,9150548933144977547322),(1976,1089973376486047912),(1977,8855148809893817745441),(1978,73148424815411904158269600),(1980,1085492869622661273),(1983,12322934004626560786446),(1984,8634040080387332194393),(1986,26599578080260235488075793),(1987,8264843959342521901081),(1988,12323397936960361390094),(1989,73450914547256639574696136),(1990,16309215434),(1991,58035413048530560877863067),(1992,34154737214013565804191761),(1993,126456320385126),(1994,133055940870240),(1995,131953878524016),(1996,133057014612080),(1997,9150666047630171045977),(1998,136351925076083),(2000,36574175471427284732747808),(2001,9150639020532969963609),(2002,128657893621819),(2003,128657894359136),(2006,1026944424326979729),(2007,15772303499),(2008,65289853522512868277403784),(2009,1094503916496961675),(2010,118761685704851),(2011,12322934004627232448526),(2012,36574175471422335386648601),(2014,7084387477404552478753),(2015,16308715667),(2016,131953677172766),(2017,133056813514957),(2019,13758849163),(2020,131952066560054),(2021,128655745876027),(2022,8633913994992606593158),(2023,55616380669045303061651592),(2024,15705145427),(2026,16242262199),(2027,133605830647955),(2028,1654867),(2029,945854338441560198),(2030,4169256925423013724174),(2031,14429937811),(2032,14094532747),(2033,8929251076100085965009),(2034,15839346875),(2035,1288077326546100249),(2036,72846304000435343800713398),(2037,702645114417717281),(2039,6862891440529069260833),(2040,74962256293718157952106630),(2041,918831641232777354),(2042,515044717463179285298995609736),(2044,123709487841433),(2045,123709554942105),(2047,136905506824397),(2048,534854175943384603354314457224),(2049,71636418373601597629653014),(2050,118761685377159),(2051,702640711069343775),(2052,8634085138376321482785),(2053,864778000343957537),(2054,34155991619645371098333201),(2055,2398346975798534291481),(2056,9187573055923462799541),(2057,11437526317883373985814),(2058,123155973406774),(2059,2398342465052148473873),(2060,8412683683695116361863),(2061,16926990787607296603275286),(2062,65289927079803932852248712),(2063,132506923376816),(2065,1441214007528095800),(2066,4381461043096104420541146531512456),(2067,96723215973969593341706272),(2069,1035927979517337616),(2070,8892168412026620747834),(2071,1080990366620844071),(2072,8855473083354800594983),(2073,91280762281330790537576490),(2074,123709554925713),(2075,34154552733062029826506769),(2076,1008911882197893153),(2077,8855301925680856956966),(2078,2066283055127843823641),(2079,711654512695713825),(2081,8855446047466539458593),(2082,9150593953745940783137),(2083,8264961087019841667105),(2084,3800281511002017882137),(2085,594266230811594681704119533594),(2086,16175161532),(2087,8596691704486682099744),(2089,123709554942097),(2090,183632468164622),(2092,1508723469435715601),(2093,188571210792974),(2094,3800277004654282457102),(2095,1292580927314640918),(2096,1540287703248683030),(2097,8560262142083443318919),(2098,4665484102188652763256395961466894),(2099,12987016787981905428497),(2100,1288047087694561297),(2101,238046415151126),(2102,123709554942109),(2104,106394401431145632039141408),(2105,1026944422649266333),(2106,9187577559522083528914),(2109,15238055566996601700366),(2110,176476985540622),(2111,16175177938),(2113,1067478470241116360),(2114,37222278540424197716425408041853223048),(2115,2398328957551801262102),(2117,1292595221972467726),(2118,183632469221390),(2119,4169401058202872963094),(2121,132506923475155),(2122,945799904360652814),(2124,945794406802513934),(2125,1121528813870317737),(2129,4169432579004432842784),(2130,12618117929806504124441),(2132,14362820694),(2134,4381515510643743258064598974210183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6c0d0844f1871 0x156c1a38943057a 0x38b43b08847074a 0x1b4415f83ff0806) (w 0x2ae20d0c929018a 0x10b211cc71912ce 0x3dd215ec1510356 0x16fc2e085331fc6)) (q (w 0x3d3c59b8942868f 0x160c2c083599e42 0x10947ea88c30ab6 0x63443081ef02e2) (w 0x65c63c80c50da2 0x142457b435b857e 0x142460f43799b2a 0x16f41bc823515ee))) (q (q (w 0x65c212835b1682 0x6640cd87ed031a 0x1b7c1a382bf0dc2 0x24a406286d10342) (w 0x29b47e18af6868f 0x1b840cc834706b7 0xd1e0d086df057e 0xafc370819906b5)) (q (w 0xd621adc1a10dbe 0x24a42ad858512ea 0x5c42128fd51186 0x1b440c6886103de) (w 0xafc0cb8c79018a 0x4dc358435986b6 0x1acc5308369108e 0x24da1bcc6971286)))) (q (q (q (w 0x230c80c861b071a 0x142422d8bcf1faa 0x171c49480c50da2 0x211c08786b08747) (w 0x1fe438f8c7d03a6 0xe8c359837906d2 0x41fc284845b06b2 0x5c47ea88c31252)) (q (w 0x7bc0cc819b0fda 0x1b840cb8c7910c2 0x6340d086df01e2 0x1b441a3891b057e) (w 0x4212078c35b018a 0x142422d90190096 0x2a0a1acd0051666 0xaac41283591892))) (q (q (w 0x196c67f825d0606 0x109449480f1127e 0x7bc0cc87ed02e2 0x1b7c0cb8c7910c2) (w 0x68437084c90c8a 0x246c15f818d0336 0xd6c06286d1068e 0x3a5466987e481e3)) (q (w 0x23f445189270606 0x31e40c6886103de 0xd1c48d8645032e 0x1b840788655127e) (w 0x31436881a1057e 0xc3c57d8b6681e3 0xd1e60b83e88557 0x169c1a380ff16d1))))) (q (q (q (q (w 0xafc07886e10b4a 0x23b2078cfd50342 0x1b4415f80f1082e 0x177416d40c5818a) (w 0x686050882a81e3 0x233a15fcfcb1195 0x1ad409885631f4a 0x144c2f885ca85b7)) (q (w 0x23340be43599a36 0xd6e00d81a31116 0x54c0a883cf00c2 0x1c4421681d701ba) (w 0x150c3d287710e3e 0xda608a81f515d2 0x6c0d1888b02f9 0x54c0a883cf00c2))) (q (q (w 0x1c440e981d701ba 0x1af44f287f90e3e 0x1a4434b86a11e16 0x4541b48501088e) (w 0x108478681f5018a 0x2dec2d1401b883a 0x3d342a98aab0347 0x1741e7835a86f3)) (q (w 0x74c0eb815302a2 0x3741bc810f1e8a 0x1fe41f5871f0e22 0x1a8478586bd13ca) (w 0xbfc2ec86910d2e 0x6c0988d1b0a26 0x3c3406282bf03ea 0xe3420e8f690842)))) (q (q (q (w 0xde676f824886b7 0x346c2898ca11c2a 0x2bd471443a3818a 0xe8c7d18a1b0d42) (w 0x31420c835b0ab6 0x7d4801435b883a 0x291c09882bf022a 0x2d4c63f86171e6a)) (q (w 0x1a8451f855b0b96 0x3143958e351436 0x10747b484211e1a 0xe8400d43a586b6) (w 0x3da43038fa30037 0xe9420c82bf1e16 0x267479d4407883a 0x1a5c35e87f90ee2))) (q (q (w 0x144c1d186910ab6 0xafc0fa83a1080e 0x3141d28f0b0832 0x10747b484211e1a) (w 0x116c1f58b7a874b 0x1a5c5ff89e50b46 0xbfc2ec85cb0d22 0x6c0988d1b0a26)) (q (w 0x7d421283a5018a 0x3da41d084211e1a 0xe8c7d1401b883a 0xafa098c41d0ab6) (w 0x3c2c098801b0832 0x3c4c50d401b883a 0xd6c1d2801b1c6a 0x1d6c801401b818a)))))) (q (q (q (q (q (w 0xe2c77f8db3021e 0x17bc30b8af51e6a 0x172c3038b5308b6 0x3a142ad858f0b2e) (w 0x286c3508a3f0e3a 0x3141d9872b1c6a 0x6c20e84211e1a 0x1a9c28786908263)) (q (w 0x168c3ad8b0286b7 0x37d425381710316 0x291a1d1c5d908b6 0x184476f80c50d0e) (w 0x108478683a3089e 0x172c062841d06b6 0x124c2c985bc8747 0x168c8038b02874b))) (q (q (w 0x37d425381710316 0xe8c40283a508b6 0xd6c00d84211e1a 0x107415f85d9018a) (w 0xece34386da8747 0x16f422d84c51dbe 0xe8c2ad82db074a 0x4e409590a90492)) (q (w 0xe2c20c810f026a 0x4c4785801b0bde 0x1764062841d06b6 0x2a7c50f43a38b96) (w 0xc0c79d4407a00e 0x101c402875b143e 0x11c405885fb04ca 0x1a1c36f8c4307d6)))) (q (q (q (w 0x129c0c58f8d0b46 0x3c34062800b1bea 0x116615f85d90b96 0x3b841248de70715) (w 0x3ce407044718b96 0x1d6c50f40e18606 0x33fc20380e1100a 0x19bc00a83eb0162)) (q (w 0x99413986a90dc2 0xe2c3488b3b097e 0x4ac28c8cfb1966 0x1084786845908e2) (w 0x116c1d185cb0036 0xafc062835b0bb2 0x3c5a095c41d0832 0x9ce17982f10606))) (q (q (w 0x3cac0fe86d511a1 0x1a1c2d24407857e 0x1be40ea8171148e 0x9ce06282730e82) (w 0x116640b86d51049 0xbd418087531049 0x11c636a89b5143e 0xc0414687b71b15)) (q (w 0x23344458f0d102e 0x1aa453c44c991a6 0x1d4c17a902d143e 0xb6c13984710992) (w 0x3c2c132838906b2 0x101c095844f057e 0x2c47d381310832 0x108478680c50b96))))) (q (q (q (q (w 0xb6c4fb4273883a 0x4e422e81d70c0e 0x9cc1c585fb021e 0x108478684070162) (w 0x6c20c83a31e16 0x9ce2e58131083a 0xe26523868715ed 0x113c13985931b62)) (q (w 0x3141ad801b0256 0x113c1c4412b8bb2 0x2d3a1c4c0c504e7 0x401c2d189e5097e) (w 0xfac20986970d0e 0x116c32c86e10db6 0x36c41c443a38bb2 0x31440283a30b26))) (q (q (w 0x1a1c5c243898bb2 0x116c67f86db0ce6 0x176432b83851da6 0x279407a83528747) (w 0xfac20985a51b6a 0x1b6c37086970d0e 0x9cc2ec845b0cb2 0xafc1c48fa7080e)) (q (w 0x4c4785838d0756 0x3bfc1d184211e1a 0x4ac00d83af074e 0x31420e835b0b96) (w 0x33fc4828f048257 0x3bfc526876b12ce 0x2f8c00d838d075e 0x314095868f0d2e)))) (q (q (q (w 0x10740988419057e 0x235450c854084e7 0x334c13287a50f96 0x234c139888b0716) (w 0x116418086c1119a 0x6c2108f0d100a 0x140434785df1e16 0x4c420c82bf0d2a)) (q (w 0x346c3038f3f08c6 0x9ce20e80c50256 0x7541a9cba709a5 0x1e943d0871f0f1e) (w 0x9cc16d83898a82 0x14047858f3f08c6 0x4ac68d86070d2a 0x2c40988419018a))) (q (q (w 0x9ce20e84211e1a 0xe8e3f78c6b0d71 0x2cac77f86571789 0x1cbc2678f3b09aa) (w 0x7540b885a7093a 0x11741d187171016 0x2c40628be30712 0x1a5c7858fa705b6)) (q (w 0x181c34a85010d1e 0x1064062812b1a36 0x10742108f0d0262 0x117463543a384e6) (w 0x16f21d5c3890d72 0xeac2ad853d20aa 0x234c66987930ff2 0xc04360888b119a))))))) (q (q (q (q (q (q (w 0x9cc1d1880508b2 0x6c2108f0d0162 0x1a3c2ef86971e16 0x346c30386950a02) (w 0x106415f80c50256 0xebe087841d0262 0x2a7a238c6571e75 0xe8c72d88051582)) (q (w 0x1084786838b04ca 0x1a3c2ef835b0036 0x106415f80c50256 0xe8a264c3af083a) (w 0xe3472e84591b2a 0xd6c2108f0d0992 0x314095868f0bbe 0xebc20e8419057e))) (q (q (w 0x259c2ad83aa8993 0x9cc1d187190b7a 0x108478680b10b86 0x1a3c34b81311e16) (w 0x346c30386950a02 0xebc20e80c50256 0x5642e042738992 0x41ac3d241598b7a)) (q (w 0x56416d85430747 0xeae20c86071e16 0x181c7d382db0645 0x1c6c1f58dd08647) (w 0x3cec187906913b6 0xc8c6ca8ac108b2 0xebc13983ab09aa 0x10847868419057e)))) (q (q (q (w 0xd6c0988f0b0036 0x1a3c2ef841d1a36 0x31409586950a02 0x11640fc82be8037) (w 0x101a098cd950832 0x4c42e042738832 0x177c00d81e904e6 0x3c341ad812b0d1e)) (q (w 0x6e062841d0842 0x48c3d2871f03b1 0x116400e80a11a9a 0x27cc6ca8f8d0a02) (w 0x156c78a80c512a6 0x27bc4df81710b7e 0x4c61ad80c48257 0x3c24139c53504a1))) (q (q (w 0xeae1c68397057e 0xc1413285f70ccd 0x118c79f80a309e2 0x27e4521854108ba) (w 0x1fe43f787f5140a 0x1a5c34383ab0d7a 0x1b8436d88950306 0x3cec22c8f0d003a)) (q (w 0x33ec2808ac7098a 0x30bc6ca812b1f1a 0x4c44a989f308b6 0x6c78a80c51e16) (w 0x16fc2ad8ac909aa 0x2aca095c9ef137e 0x16fc4f7812b1ffe 0x29044e4412b818a))))) (q (q (q (q (w 0x13142e8865b08b6 0x2d4c1ad89ef15ea 0x3c321d7c0c50d42 0x13c615f84c98836) (w 0x14d622c821103f6 0x27bc52385858e16 0x30f47b44593898a 0x106c15f8a53041e)) (q (w 0x311a2ecc1e919ca 0x1af457b87ef0a02 0x3c342038441071a 0x161432d82e70bb2) (w 0x164c34b86a90db2 0x125471d801d0ac6 0x13142e8845b0922 0x3e9c78a81e9018a))) (q (q (w 0x30f22c2c9ef1e16 0x103c7b485938776 0x7a420381f71e12 0x3f4445045d19f4e) (w 0x3c2420785931ed2 0x116c24a849103d2 0xbd438580e0892b 0x11643fc87710856)) (q (w 0xafc1cb82110d7a 0x38ec00e8563092a 0x3c54062845b0926 0xfac54789ef1f4e) (w 0x38636d86970dc2 0x5a40298f090789 0x27e42a1810f02ce 0x4341d586bd0fde)))) (q (q (q (w 0x22847b48d39032a 0x3c221d5cf0b1e2a 0x3c3420385d100a6 0x3e9c2b181e90756) (w 0x3c2c78a88a11ed2 0xeec0ca82728757 0xafc7868f09081e 0xeac22c821103f6)) (q (w 0x166428088a11ed2 0x168c67d85a7003a 0x38422784bf1f1a 0x2a3c37086db0d2e) (w 0x3c540f480c50b0a 0xebc0988f0b1f4e 0x3860f4812b0036 0x9ce42a86d510c1))) (q (q (w 0x82415f81f10991 0xc5c1dd84408757 0x25f40ae81c4892b 0x3bfc18882e71e5e) (w 0x1b8436f86a9092a 0x12aa0aec0c5081e 0x225a264c08d010e 0x34418d80b50166)) (q (w 0x3bfc02984c901b2 0x60c69c8ecd1da2 0x7a40ae84071e1a 0x9cc0628cb30b66) (w 0x13c20aec5350756 0x5747b4820f03ee 0xeac2e08fa68757 0x169a070c1e901c2)))))) (q (q (q (q (q (w 0x10140c686e1068e 0xeae1fd9038868f 0x101e20f84170eb5 0x3840f485c1068e) (w 0x21c40f6881889e3 0x201429ad03f10ae 0xeac4f784872016 0xeae1a381e907f6)) (q (w 0x1b7c37086a71975 0xeac50984071592 0x13c40f480c5068e 0x115462840e181c2) (w 0x101e0a588b88757 0x3c62243c22d0929 0x3468c449588aa 0x161610a8bb689e3))) (q (q (w 0x189a028c1f500a1 0x96c45245938bb6 0x115e22b87de8ba3 0x55a2ecc1ef1a45) (w 0x88485641578ba6 0x16612d80588bb7 0x288a27fc59509fd 0x138415545ef88a2)) (q (w 0xaf610082bc8557 0x3f2024c1fd0091 0x114c06540fd8d6a 0x17c60fc90368197) (w 0x17ba1aac58106a9 0x7e415545ef88aa 0x17de2c18e148557 0x181e04f83010d5d)))) (q (q (q (w 0x346c2ac846f0b95 0x74c00e810f0a26 0x38400d80c5167e 0x178c84786088c37) (w 0x1e5c28380eb0702 0x14843be844d0f9e 0x113623d85b70b5e 0x11ee2a187f30d79)) (q (w 0x18261dd83b5001d 0x1a7a077c0ef0291 0xdf41a7852b01be 0x45c1cd875f02a2) (w 0x1e943ac87110ad2 0x172a295c9f90fde 0x2a2c35e465b8c2e 0x4340b5855b0cdf))) (q (q (w 0x336a33bc12f001a 0x84c69c81c10992 0x95c33b84c98306 0x26fc65384aa8cef) (w 0x60c1098d3902da 0x1dac4b38677082a 0x109417a82990862 0x95c785812f0016)) (q (w 0x362c22c467784b6 0x26fc05a8fa705b6 0x84c3b781e7139e 0xfac20a842d0306) (w 0x96c12b812f084a 0x132612b84c88d37 0x26cc3b789cf1b15 0x3e9c653806d08b2))))) (q (q (q (q (w 0x156c12b8f0b0b82 0x4ac248859880db 0x3c54070816700da 0x1b6098812f0036) (w 0x26cc3b589670cdd 0x86c10c82db08b2 0x1a6c264810d00da 0x3421280e10cee)) (q (w 0x3c5478583970262 0x2b4c238406d8036 0x1dbc65389cf0126 0x116408689b302d6) (w 0x8641098fa705b6 0x3400584250436 0x3392049cf0b025e 0x24c0b2810d02aa))) (q (q (w 0x1af2049c12f001a 0x259c2ad81559326 0x10b4086876b02d6 0x11c61f5841305ca) (w 0x156c1928c830d79 0xc960b2816b0432 0xc94086821319c9 0xb7c218876b12ce)) (q (w 0x3bfc238809305ea 0x14ec070806d078a 0x4c4097800d084a 0x107c78a8f0b072e) (w 0x259c0aa406d8036 0x3fec16d40938ed6 0x24c4d941558ab6 0x3bfc12f845b0cb2)))) (q (q (q (w 0x13c023804d08b2 0xe5c09880e100da 0x3c2c0aa801b1e2a 0x1b629d841f084a) (w 0x3e9a049c21b0b81 0x2a3c26280931522 0x38422d8c431e76 0xb7e06286a904c2)) (q (w 0xd941b581dd02c9 0x31435486df0b4e 0x113c097800b0956 0x55403682df009e) (w 0x107c29d8f0b0262 0x165c5a8406d884a 0x2a420aac6a1190e 0x172c0aa8f3b01c2))) (q (q (w 0x285435086911436 0x16547fd4155818a 0x32e457a8e0685bf 0x3e9c0aa855b1b4a) (w 0x286c35085cb05be 0x1b620f80c500da 0x290436f83651575 0x3cec6438e8316a2)) (q (w 0x3da41ca856519b2 0x109469486a11e2a 0x25520aac0c50b96 0x10b42de87670ab6) (w 0x3e9c36f83eb075e 0x1a84348850102aa 0x45c07080c51436 0x3c540368f69072a)))))))) (q (q (q (q (q (q (q (w 0x1c8a0aac01b083e 0xcd43b88747157a 0xfd41f887f911a6 0x9cc55c89e507e6) (w 0x8ec07581830d2e 0xdfc1be85a50d22 0x150c4f184590a02 0x27bc5ce8b9b1f5a)) (q (w 0x45c07080c50cf2 0x6c78a8f69072a 0x5547d181311e16 0x3ae29d806d083e) (w 0x169415e818304e5 0x1fe428087710e22 0x45c55c88a112f6 0xf2c1be4131872a))) (q (q (w 0x14ac3b88759085a 0x1a4428085430f4a 0x3ac7d381310d2e 0xe540aa8f0b1f46) (w 0x19e40368f69022e 0x3c5429d80e1018a 0x1df2036c01b083e 0x149c23f824f119a)) (q (w 0xa0c1e5834d096a 0x275435e86bf0476 0x1fbc1bf837d0b6e 0x1e944fc87590f5a) (w 0x16cc29d83230a86 0x1baa075c2cb0ac6 0x222c44681319806 0x228c09887ec82ab)))) (q (q (q (w 0x79a098c1550daa 0x62c1098d3900f2 0xfb41f9888d04e6 0x249c36a88d282ab) (w 0x10b407584308427 0x10942a187a50ee2 0x2332075c563072e 0xaf647e824f8daa)) (q (w 0x11dc25a85271685 0x150435e85b70b76 0x1dbc4fc8967139e 0xb7e2b187670ed6) (w 0x10c416582fd0261 0x31433c82df085a 0x922098c2bd0426 0x1dfc2fc86f100ba))) (q (q (w 0x11dc2ff84b51e7e 0x16ec13285e308ba 0xdec2a086bf0b6e 0x278c4fc8967139e) (w 0x1dac3b7869d069e 0x55421689e50ece 0x4947b481310496 0x3ac0878117023a)) (q (w 0x84c06285010a32 0x4c62b18397057a 0x64413983f11119 0x279476f85a50306) (w 0x158c09886910d2e 0xe5c03680e1018a 0x6c20f8f151e16 0x1aa40c88fcc8263))))) (q (q (q (q (w 0x31434885a51dbe 0x86c095809282ab 0x92e5ce85428127 0x24c7b48fa3022e) (w 0x4c47d381550a02 0x14ec0708f0b072e 0x1b420f801b1e2a 0x1dc45328ea08127)) (q (w 0x3e9c7b48b950f4a 0x38d42c88c4f071a 0x37d42278615144e 0x140428c8249032a) (w 0x1a8450a86910b96 0x31403680931436 0x107c00d8f1501c2 0x172c57a808080db))) (q (q (w 0x31450d86a11e6a 0x37c3ca408193de 0x5441be8b0108fa 0x1c443ac89f902a6) (w 0x12d429087f90fde 0x1a5c4bf897b0d7a 0x19e478586910736 0xaf410980e1018a)) (q (w 0x159400d8f15022e 0xed477f40938a02 0x106c15f41318776 0x1702036c41f00da) (w 0x1c7c389412b8256 0x3c2c2b185bb0f6e 0x3c3407084d50102 0x3e9c00d8f1500da)))) (q (q (q (w 0x1d645ae41558256 0x2e1c3d2852b07a6 0x31433c80931a9a 0x3c3400d8f1501c2) (w 0x32fa049c6b500da 0x26432b82e701aa 0x1fe4370871f192e 0x1b7c34b897f0d7a)) (q (w 0x158c0498f690262 0x3c540368f0d01c2 0x5540958fa70036 0x35621c8433071a) (w 0x35606a80811e15 0x1404098c3a31a99 0x158c06281230d22 0x1b478680811e16))) (q (q (w 0x3e9c070801b1e2a 0x423c79d42df8256 0x158c36c84350ce6 0x2b4a173cf0d0246) (w 0x116479d809f130e 0xc9624383190647 0x3bfc18883130645 0x1aa41738441064a)) (q (w 0x3c340918563018a 0x24e1cd809285cf 0x158c16f82e71ed2 0x55406a80811e16) (w 0x6c78a812b1f4e 0x35620b806d01c2 0x151435e828f0899 0x1e7c3d686b91a9a)))))) (q (q (q (q (q (w 0x1c6438b896713ae 0x88c22c8273131e 0x84c0628679045a 0x5562b18123057a) (w 0x158c00d80931e29 0x24e20b80811e16 0x26c2d686e70615 0x1eb464b85b70b76)) (q (w 0x1e944fc888b0e3e 0x150c0bb817502e6 0x55204dc12315d2 0x26c28086910d2e) (w 0x8b4111845904e6 0x3142b180931ed2 0x6c78a80d501c2 0x1b478682bd0426))) (q (q (w 0x24e20b80811e16 0x1a444c786970471 0x1b478680e1018a 0x3da41cd823308b2) (w 0x3540498fa70462 0x105c78a80811e16 0x5dc295409b8036 0x26c2808ae90a86)) (q (w 0x8ac7b48fa304e6 0x3c2c0498fa70462 0x3c5478681230102 0x19e400d80d5082e) (w 0x1b429d80e1018a 0x24e2b483688103 0x156c6d885f11e75 0x3da411784590496)))) (q (q (q (w 0x3e9c09589ef0126 0x314280850f01d6 0x1b4786812301c2 0xafc00d8f15072e) (w 0x12fc57b40938102 0x156c16d85a30b7a 0x26e29d80930102 0x9c11d834d14bd)) (q (w 0xb2c14180e900c2 0xdfc1be8d4d0a8a 0x27e42188b3f192e 0x1fbc3b8871f0eb2) (w 0x26c4f286bd0ff2 0xe5c04986910d2e 0xaf410980e1018a 0x3c340918081057e))) (q (q (w 0x9e00d8f1500da 0x3e9c049cd791e75 0xe347b48e851d06 0x1b7c1f5842d1caa) (w 0x1e944fc87710f5a 0x31435081230a86 0xd941728efe8137 0x1cac57086df16a6)) (q (w 0x172c280809b0ab6 0x3c2c50d86a10d22 0x3c5478682bf004e 0x1b4070801b018a) (w 0xffc70340278102 0x35636f809b8806 0x31450d86a115c2 0xc6c3a940e9804e))))) (q (q (q (q (w 0x116c5238b491056 0xfac2e5850f126a 0x132c2a340eb8136 0x1d9c3b689f91486) (w 0xc0c091842f138a 0x19140758c43128e 0xfac46481230a02 0x31434786df0db6)) (q (w 0x204479802701c2 0x156c074806d110a 0x6bc08640eb8036 0x100c0b5816d07d2) (w 0x38241e28a67054a 0x337c01889ed14e2 0x2c058826504ea 0x118c49e85fd1a42))) (q (q (w 0x1404058899108ba 0x232409188f3126a 0x143c07586a90d0e 0x156c07488850a32) (w 0x1b4070801b018a 0x4c2075c0270102 0x6c44288c90246 0x3ac280806d01c2)) (q (w 0x5561e080d48257 0x6be3b88a790859 0x55437d85430f4a 0x3520aac53b071a) (w 0x55471a82398c2e 0x1b4070801b10e2 0x3ac28080270102 0x4ac50d85cb0d42)))) (q (q (q (w 0x1a8411c4155818a 0xb7e75080c48473 0x116c0b88f470db5 0x17ec37d848b15d2) (w 0xb7c04d82930782 0x14b40aa82391c6a 0x1a840748a150b96 0x1404075812b1436)) (q (w 0x14ec070801b018a 0x2bda074c02700da 0x2cec60940eb889e 0x116c013812b8b4a) (w 0x270c49a86910d4e 0x75a0aac0c501d2 0x3a457b4239a116 0x116a074c155089e))) (q (q (w 0x1a442ef86a70256 0x21b2095c0c5004e 0xd340ab415594fe 0x1aec35e842d0906) (w 0xbdc18189670ece 0x355c38c87170476 0x2c42e189ed146a 0x3ac09542df8246)) (q (w 0xb9e17b81568257 0x334a185c12320c1 0xd5c3ff4323884e 0xb7c21682cb0bae) (w 0x99c11d80b1146a 0x170c38b876713da 0x2d041d942cb8246 0xb2c47588e50bfa))))))) (q (q (q (q (q (q (w 0x1e7c6a6855b0ac6 0x1c64132844308ba 0x27b425689910d92 0x285422d80b10b86) (w 0x384091850f0a02 0x31409580e90102 0x12fc5d2904a8597 0x15bc2de8db1100a)) (q (w 0x22fc29d855b1416 0xb7c5ce854085bf 0x1dc453d42df8d6a 0x35e426e87b712fe) (w 0x2d0425f8fe4864b 0xd3e2ad8a0b0b7a 0x12fc36d8b731979 0x7540b885a70982))) (q (q (w 0x2304058834f1732 0x116c16f845d08c6 0x6c16588bf116a 0x204036853b01c2) (w 0x140407486b5004e 0xb2e062812b0a1e 0x26c5238a390c31 0x13546908c150d0e)) (q (w 0x12ac267800b0e42 0x7540b885a7093a 0x113c070801b0162 0x117423188c1018a) (w 0x2e645ce880b0a82 0x3a401380e11736 0x22d4165812b0a02 0x41f216fc0810036)))) (q (q (q (w 0x17c405084310a7a 0x205426a88c5061e 0x15bc40285bd1b62 0x22d416f855b1416) (w 0x20429d80e10036 0x4ac28780e90d6a 0xb7e1658453018a 0x3841a7c0b11321)) (q (w 0xda616f812b0a02 0x14ec7cd85f312bd 0xdae2ff85630d6a 0x17e41d7c26513d9) (w 0x208c2f889388767 0x16f427983b31ade 0x48c29d85ff06d6 0xdae231845d0ab6))) (q (q (w 0xdac35d906b0ff1 0x291c34b868706d2 0x3a404080e1018a 0x48c165844f0256) (w 0xebc2fd436985be 0x117423189190c22 0xda46d8834f0246 0x4ac287850101c2)) (q (w 0xb7c1658453018a 0x4c407485630ab6 0x140407082df0246 0x35e443b42cb8256) (w 0x351c76e89e685bf 0x21dc402881109c2 0x25dc43d8881064a 0xc964388b9b1016))))) (q (q (q (q (w 0x20141a7cb7d1611 0x3521b4cac11b62 0x17cc1b5c31b0d0e 0x195422d86110ea6) (w 0x1eda1d7c70b16e6 0x25fc2dd8697035e 0x21dc1d7881109be 0x11746b2832506d2)) (q (w 0x34c45cd89f90a82 0x21ec28785010496 0x18bc4f341af90e2 0x1db44bb8a430cca) (w 0x135418784310ece 0x20142de88811022 0x158c41788771b62 0x21fc0d7855b0ad2))) (q (q (w 0xb2c436887b10e2 0x20403680e10036 0x4ac28780e9004e 0x17c21741af818a) (w 0xc3c3b8871f0e0e 0xad446284d50fca 0x282c35b8db10b7a 0x22fc45b853b0ab6)) (q (w 0x1ad473b8397110e 0x5c461984ce80bf 0x2d946698b670f26 0x28445e8887116e) (w 0x128215ac4e1061e 0xc1c26781210236 0x1c7c191880b20d2 0x26043db87ad0ee2)))) (q (q (q (w 0xd3a090c0a109be 0xad44628db11582 0xe2423188c1117e 0x17c09088bb0142) (w 0x1ad47a783c91cee 0xe5c45e8887116e 0x29041b58c4c80bf 0x3a090cca90b32)) (q (w 0x22243548cff0636 0x116c7e38c43144a 0xe2422e81211fd2 0x1464280853b0162) (w 0x48628788bf0e16 0x230423180b10711 0x3c42090c5010242 0x13746bc80b10606))) (q (q (w 0x201445d8121118a 0x1b40aa88c300be 0x38401385010a1e 0x1ad47a788bf018a) (w 0x6bc1cb812b0102 0x2014505801b01d2 0xe5c45f88c300be 0x1404013853b01c2)) (q (w 0x3d3c062812b0a1e 0x3a40d781550d6a 0x9e00d806d0102 0x201447285630261) (w 0x23ba02fc12311d2 0x16f46d884d516ca 0x35342ad856312c2 0x206483487190f3e)))))) (q (q (q (q (q (w 0x23b4474812300be 0x3d3c0aa8027116a 0x4ac280850f035e 0x1b4070801b018a) (w 0x9e07486b50102 0x17e34b85130d21 0x743f7806d8d7a 0x206062801b004e)) (q (w 0x19e437682eb06f5 0x75408c82fd018a 0x20438b89e303a6 0x10b421883f307ea) (w 0x259c036408181c2 0x9c00e80810ed6 0x922036c0c50036 0x186c718819b0332))) (q (q (w 0x1fe438f8d1b0103 0x7403688d313aa 0x1b6062801b004e 0x3841f8805f13c9) (w 0x31400d8027003a 0x3a6237824880bf 0x38c42ac819b0332 0x1fe438f81d3021e)) (q (w 0x1a442e586970d7a 0x1b445985131a36 0x9c00e80e100be 0x922036c0c50036) (w 0x16942d184a701ea 0x38542a985cb1296 0x285417f85131a36 0x31400d8027003a)))) (q (q (q (w 0x1b6036855b0243 0x66c0cc861b0491 0x222c71886f91a36 0x228c4d586d50eae) (w 0x1b411f823b110e 0x31400d8027003a 0x3f7c5f9824880db 0x4842e589751f8e)) (q (w 0xe5c78a85131a36 0x9c00e8a151e9e 0x109435a80c50036 0x66c23787aa8257) (w 0x4c62898e310ab2 0x20bc4088a2512e9 0x37c0a883011586 0xdfc1be82830dda))) (q (q (w 0x1d64388855b084a 0x6be43c886905ea 0x43c71881990261 0x19e420f886d035e) (w 0x15640c880e88263 0x3a62898f5b1c62 0xa0c0a880df0dd9 0x4cc1bf837d1ed2)) (q (w 0x3c3444580e9021e 0x10c40988f150426 0xfd43b887110eb2 0x1af44f287f907e6) (w 0x172c2ad869700be 0x144c68d81210d22 0x7450a80e10cf2 0x1b4062801b004e))))) (q (q (q (q (w 0x6542d2405f8256 0x3a409f813b0492 0x742898d1b0b96 0x1b6062801b004e) (w 0x9cc30d8cb306f1 0x346c2898f151e1a 0x31400d8027003a 0x213c040885281bf)) (q (w 0x1fe438f80df068e 0x1a442ad86970d7a 0x742898d1b0242 0x4ac062801b004e) (w 0x169202fc05f00da 0x420c370406d87ba 0x285417f8f8d01d6 0x6c013801d0a26))) (q (q (w 0x144c040c06d018a 0x31400d8027003a 0x10d433a809281bf 0x3e9c2d186e112a6) (w 0x17fc4ba85831676 0x1eb43af86b91ed2 0x75438c871712ce 0x144c20d8f0d0162)) (q (w 0x3c5415f80c50ab6 0x484348869701be 0xbfc070805f0a26 0x6c013801d142a) (w 0x204785405f818a 0x9c00e85131386 0x2e8c02f80c50036 0x6c013801d0a26)))) (q (q (q (w 0x8ac2df401b818a 0x20628482ce80bf 0x13ac2968ca315ed 0x24e2e089ef185e) (w 0x399206fc4091991 0x28a2070c4630dea 0x3ef446840e988c6 0x3c8c7c3883e81d7)) (q (w 0x20dc1d088de8243 0x184c75f85f48257 0x6be1a587488263 0x3a845a982e51011) (w 0x411447942839436 0xb2e0aa8884856b 0x251a167c8591165 0xc1e46288ef072e))) (q (q (w 0x23cc41c857f11dd 0x13ea191c8e511d6 0x19d432a870b0912 0x394444243258ce2) (w 0x202c647434790fa 0x3a841728b52869f 0x2204187881085cb 0xdae0968fce86d3)) (q (w 0x26c21bcc9752039 0x2c444043af854a 0x14641a086908767 0x10261cb8a868683) (w 0x3c631e80f10c85 0x10e626887c51465 0x11360ca81911121 0x114e460812310f9))))))))) (q (q (q (q (q (q (q (q (w 0xd947b883bd0829 0x11de5b788b288e3 0x98412d825f1ee1 0x232c7f38dce84b7) (w 0x1c7c03f86d30832 0xf420a42618f6e 0x1b84547807b05ae 0x12943278ad90c82)) (q (w 0x3ac6bc447d818a 0x3abc2ad85b304c2 0x11f46278f671892 0x96c03f86d30832) (w 0x2acc7ca8ca311b6 0x96c062841908fa 0x1b0a130c07f0da6 0x236c7b380eb022e))) (q (q (w 0x328c6278eaf1f2a 0x232c23e8c491566 0x1fc369825b018a 0x36ba075c26108ee) (w 0x27446d908f0836 0x3145f6803c88fb 0x19043278c48807b 0x169c296807b1856)) (q (w 0x190223fc4a90b46 0x129432786e11802 0x45c101847c8943 0x31246278eaf1ece) (w 0x98423b855b04b6 0x1b4c01e885501d6 0x11fc25040eb80fe 0x2acc0758f948407)))) (q (q (q (w 0x3ae12d80c50406 0x190456c807b0941 0x80e06284a50c9e 0x98635680eb1b75) (w 0x2a7432884710d95 0x31422d8ba90d56 0xf410180eb04b6 0x3146bb8f7088fb)) (q (w 0x34c7b1447f8b9a 0x11fa250c0990146 0x18847b886511332 0x984062847d0c2a) (w 0x11fe328899888fb 0x129e06282611ee2 0x2dc0f08c770dc1 0x17ec831848f0172))) (q (q (w 0x3143288c9b15e2 0x8240388f62816f 0x137446584a101a6 0x1b847ca840d05c6) (w 0x31432885bd19fe 0xf403f86d310aa 0x3e640758489091e 0x194412d82031752)) (q (w 0x1c606282611ee2 0x10340ee816709dd 0x4343708db50b4a 0x343c006803b0a36) (w 0x1c42fd82790062 0x11f401e80eb016e 0x96c1018ba908a2 0x194425386410952))))) (q (q (q (q (w 0xc606282611ee2 0xc425385cd0c7d 0x3141308f710ca2 0x1c63c78e3e8063) (w 0x38e437083eb2045 0x17344ef8e3e816f 0xe14210863f1b5e 0x202c0628641093a)) (q (w 0xc420c80b70ece 0x1944253847d1f32 0xe3406282611ee2 0xc623e80eb0d9a) (w 0x13547b1830f14ed 0x3247ca85bd09e6 0x4443698fee816f 0x191405b40c9807a))) (q (q (w 0xe340758f990dc2 0x95c2388a9d08b6 0x32412d8203007a 0xc41e083bd1c72) (w 0xc6075847d0d9a 0x2ea45ea8aad0dc1 0x984018809d0c92 0x31412d8203007a)) (q (w 0x18944548ec08063 0x1a3204ec25906da 0x2de018801b0b96 0x216c4728205103d) (w 0x125c39540c9840e 0x3ae2548c0481a7 0x236a086cab30d99 0x1a945b041e189ba)))) (q (q (q (w 0x96e0fb8d4e840f 0x3dc07a82490d29 0x2ccc25485530b4a 0x59a130cf8d0a26) (w 0x30fa171c0470432 0xe1626684b1088a 0x413a103c20701e1 0x131471a8f3b02ba)) (q (w 0x313c1e08c851f4e 0x19142cb858f0b2a 0x2024570855b16a6 0x27bc172801b06c6) (w 0x17020aec0310d42 0x3cdc20c85a71f1e 0x172c05b84c1098a 0x125c30e86171742))) (q (q (w 0x31fc7508b531c6a 0x6c1b1880915c2 0xc435089ef05ca 0x32cc20a40b782ba) (w 0x2dc1de83b11372 0xb9400d83631012 0x2de4f780311d42 0x1e944178e6b10ed)) (q (w 0x14042a18ae9160e 0x168c52486fb02e2 0x21431a8d390b4e 0xe341de83b1082a) (w 0x96475083eb05ca 0x42a45598c4f0ab6 0x2dc3278ae11892 0x27bc01886a116a6)))))) (q (q (q (q (q (w 0x116c29685a282bb 0x38d479b84970c6a 0x313c6248ab302ba 0x193c35089ef15c2) (w 0x5760188b53016e 0xd941b680d30139 0x2dc324815d1e66 0xb945a98ea113de)) (q (w 0x118c22940318062 0x1a4204ec5430a82 0x1a5205bc6a906c6 0x177405b88091c0e) (w 0xe8444240b78ca2 0x8c438640d3905e 0x2ccc710855282bb 0x158c70a90a886db))) (q (q (w 0x101480543b18ab6 0x40c21d43bd87f6 0x365427b85ee8877 0x11465b684c31556) (w 0x3994229c78b0ccd 0x48c21e44718c02 0xc144ae447d88c6 0x330c47944978146)) (q (w 0x59a250c8ef11d6 0x2b821b3c16d06ce 0xca400d44a78d42 0x12b637c853e8957) (w 0x13062fd845d191d 0x130e3248a2d0ba1 0x2052264caa51689 0x3cca265c8b503f2)))) (q (q (q (w 0x7bc43144f3894e 0xc0c33244fb9102 0x22142b4882e8a7f 0xeae1d58aaa8aff) (w 0x213441588051241 0x24d410082050412 0x2484108882a8b1f 0x165e0068d868b23)) (q (w 0xe4c67883490dd5 0x47472b4349871e 0x17465848ffa8b33 0xcee062833b0035) (w 0x120c24287d30ccd 0x419c0d380be890b 0x69e2748705139e 0x129c3f583651e65))) (q (q (w 0x3f5a1b2cea10e56 0x82441c45d78b92 0x216a2eec82d107e 0x30d465145df8402) (w 0x17fc4de8e988bc7 0x13542ba87f90d7e 0x120624085288bdf 0x5441bf8025014a)) (q (w 0x1d644db81d302a6 0x12d42f7871f0e22 0x238447385bb0b6e 0x16cc2038575111e) (w 0x3b43f440258226 0x3741be8a610d32 0x1c443ac8967136e 0x943db87af0e3e))))) (q (q (q (q (w 0x223c47084070226 0x23cc41c85750b66 0x2242012cf4f116a 0xc7a06ec12d026e) (w 0x30da076c1271462 0x107401844079886 0x17be45a88f30a53 0x397c270849708e2)) (q (w 0xc22f8c81911de 0x23942b188f3083e 0x1e7c59e855b1b62 0x35bc2f884d30f1a) (w 0xe405a85fd11d6 0x14642878891006e 0x169c2d2849d0a02 0x17e6471809911d2))) (q (q (w 0x16942fec68714f9 0x17e42e488eb0be2 0x238c05a800b0132 0x17e66b688ea8be3) (w 0x144c5da844d1c61 0x189603c85a68c37 0x18963128fbf1121 0x3db22f8c61b0be2)) (q (w 0x174456485bf1946 0x3d742b186f68c5f 0x18bc47280c909be 0x238c474849d094a) (w 0x17e2317c8f31032 0x23bc72f84e108e2 0x23cc31785a31832 0xe405a80311032)))) (q (q (q (w 0x65c0ed8183006e 0x186c47185f1089a 0x144c5da41978132 0x26442b185ee83b7) (w 0x12742d18501167a 0x1c6c3cf878f1c82 0x21c404c81d50e32 0x35bc47588e3032e)) (q (w 0xdc01c8d6d03b6 0x128c82d8b3c8bdf 0x37222bbc7890aee 0x1e343cf8b3d0062) (w 0x5ec2bb84d71cca 0x22d420e88cb19de 0x223c47088e71322 0x2642f781711702))) (q (q (w 0x65c43880190c56 0x76c6b788eb11c6 0x15de01b80391ada 0xe242f7c5012131) (w 0x76c47188710132 0x21c404c85ee8713 0x35b40cb81db1ade 0x42622f7c0370072)) (q (w 0x17022f8c8710132 0x39946ec822509aa 0x4543c785a71072 0x22c4753871b093a) (w 0x23ca2fcc87103aa 0x134c018878d0992 0x169c3e0849d04c6 0x23bc2fc817119de))))))) (q (q (q (q (q (q (w 0x223c47088e91b62 0x238c43888eb0032 0x10742f8850f1196 0x156c2f78991116a) (w 0x35bc2bb88e50712 0x21c431586790132 0x35b40ed88e3032e 0x7621c4c0370072)) (q (w 0x1e8438f878f06a6 0xf8a1a9c5450f4a 0x23bc28088010d2e 0x16546178b5511e6) (w 0x45441c858d1612 0x35bc2df855b06a6 0x23ac471887111d2 0x3a62264c1e91ada))) (q (q (w 0x1e3c73280311926 0x15de47288e30f42 0x23bc3a88b571689 0x1fdc3e488f31946) (w 0x127425284ad189e 0x15dc59e85010b46 0x48c0e488b5083a 0x238c474855b06a6)) (q (w 0x15de6b788e511d6 0x31cc0da80b70dc1 0x48c28088b50b4a 0x7a42b18353167a) (w 0x23cc76b8364816f 0x239447588e3016e 0x15dc0b38d6f0eb6 0x29240f48871134a)))) (q (q (q (w 0xe46b681db0992 0x26401a8037005a 0x168a016c389032e 0x134c74c849d1832) (w 0xb43d0878f1cca 0x35bc47288eb11c6 0x35b40ed83890992 0x26401b8039032e)) (q (w 0x1d40c38890805b 0x224201ac02d0b4a 0xb401a851917da 0xde0168624806b) (w 0x2de458849d19f5 0x1d6c8058b551d11 0x2646b780b703d2 0x178429d887111d2))) (q (q (w 0x1d444885191122 0xb401a803702e2 0x1dc05c4035832e 0xb401a88eb0b92) (w 0x175c7184035832e 0xb42e480771122 0x11ca01bc03511c6 0xb403a889101ea)) (q (w 0xdc01a88e30a26 0xb601a88e31c62 0x38da01ac2e506c9 0xde6a28da90522) (w 0x1de31e87010c85 0x220202dc2a100b5 0x2de477882703f2 0x2f2a05cc4cb10d9))))) (q (q (q (q (w 0x65e47488190516 0x7e440688210515 0x116a0cbc19703ea 0x168a1a9ccf91b6e) (w 0xd9671d85131a26 0xe2605a812f03cd 0x11ce180809f0519 0x1502264c52d02cd)) (q (w 0xaa448c44cb8ac6 0x22122bbc90b127a 0xa222f7c84d03ea 0xe9c7674289814a) (w 0x132629884c8874f 0x21722f8c3030f65 0x7a42df45f983de 0x21ea312c5830c37))) (q (q (w 0x37ca2fcc8e90bf2 0x18a2317c5f5053e 0x3532150c4990542 0x2cc0f3463d8ab6) (w 0x153468a41818302 0x381c6a2466f9a42 0x39d42fa46779c12 0x187465286cc8d1b)) (q (w 0x64e0c9898a8c3b 0x35220c0c2150301 0x262449046998f16 0x114234dc8bb107e) (w 0xe6c81e469d8452 0x26c40d387408d3f 0x69e04f83050f3a 0x44c63e839b1639)))) (q (q (q (w 0x16fc5778ab28d5b 0xe841078cd88d5f 0x1ac62ba806f11e2 0x3143248b7f14f9) (w 0x1a5c1f58dbc8d73 0x1ac435c89448d87 0x212c10783a10aea 0x26da358c06f11e2)) (q (w 0x107c44181130512 0x24044558529118e 0x23c4018820f125e 0xe546f6428980de) (w 0xc403788f10512 0x1edc3b8871f0e22 0x1bc478820f0b6e 0x1ff417584308513))) (q (q (w 0x231c4418395136e 0x1c7c3ac841d00ae 0x1bc478820f0ee2 0x9b44f642eb8062) (w 0xe5430781131276 0x15c46384ef1106 0x1bc478841d0c3a 0x16e426a90711096)) (q (w 0xa242ad82eb0f6e 0x23c4425820f0062 0xa26358894900de 0x360a175c41d00fd) (w 0x13be136893b0c1e 0xfda30ed03d06e1 0x15c3b388830e2e 0x187427782f50862)))))) (q (q (q (q (q (w 0x1bc4788395041e 0xbac46380c51292 0x162a02bc84b0d62 0x35e425c856d0ae6) (w 0x83c49789011d2a 0x1bc47880c50c56 0x1db43b78a43139e 0x231c02b894516d6)) (q (w 0xa2401883c905d6 0x212c10786b11292 0x231a02bc06f11e2 0x13be1ca828985d6) (w 0x23c4180805106e1 0x3964144882900de 0xfdc1b842899096 0x1d9c38b82eb118e))) (q (q (w 0x212c03788f10862 0xbd409342eb8222 0x15c48f84f705d6 0x2b6455542898512) (w 0x244422e81711726 0x3f9c2e184d903aa 0x24c448088ab0162 0x26743b387170c56)) (q (w 0x247c0888289128a 0x1bc478884b00ae 0x23c442584ef06e2 0x31202bc0c500de) (w 0x29b453e428989fe 0x127467d85a30a12 0x16f46d884d5099e 0x1e4c04f8289018a)))) (q (q (q (w 0x24bc10d888308e6 0x1bc47888ab1202 0x24c47bc822f1052 0x3e2175c11100ae) (w 0x3fec2de888309aa 0x23c417589450606 0x24c402b828900de 0x247c26e80f880af)) (q (w 0x1bc478830300ae 0x57e110815e81f3 0xbae7208a071679 0x1f9c53a87a71df5) (w 0x24c40938a310c92 0x3e44a280c50b9a 0x118c2b1854489b3 0x1fc1ff8a4489df))) (q (q (w 0x192418a89251532 0x31426c81271462 0x1fe35a80f9128a 0x1c2c05890932129) (w 0x444498807f09aa 0x1fe06280f9128a 0x13660b88bab1159 0x28c418a8c631249)) (q (w 0xc432484f5024e 0x2514062807f1292 0x387203fc93101f2 0x16e439b84790a4a) (w 0x1edc7ae84d10b76 0x240445584730f26 0x15c088891f125e 0x20a404f806f11e2))))) (q (q (q (q (w 0xf2431584d500fe 0x176401e886481f3 0x23c418080f911ba 0x1fc414809f00de) (w 0xb240d340f9818a 0x149425c86470b62 0x2b4c833853f090a 0x69e04f830109d2)) (q (w 0x19240938bc301d9 0x69c4a280f901db 0x22ac23987b70fca 0x1fc41480c50c56) (w 0x23c402b891f0222 0x15e480892f00de 0xa3c24186b70c19 0x15e02b837080df))) (q (q (w 0x1b8203fc4b71329 0xe6c1bf40f997d2 0x69e2b48afe8223 0x119c5dd80010945) (w 0x284461f87770f0a 0x2cb42b585af16b2 0x290c4e785bb0b72 0x1d9c3b6876f1016)) (q (w 0x1e6c489437189ba 0x113c32a859288cf 0x121634c8aec88f3 0x6c1ec8e050dbd) (w 0xd5442386d100ae 0x15a25bc3551ed2 0x142c0c944b984c2 0x1b820c9c5bd1b62)))) (q (q (q (w 0x142484a44e9880a 0x2ccc07a883289eb 0x142416a8fe10aa6 0x210c2de8db109d6) (w 0x405c40644ff896e 0x12dc8369053105a 0x15b620f88371072 0xab44238fb31ecd)) (q (w 0xab620f88370ada 0xab40f481df03cd 0x3d9a0efc195096e 0x77c03c80751546) (w 0x2b5c7b34075883e 0x12dc20f80751a4e 0x1aec214866680eb 0x12dc1308f6880f3))) (q (q (w 0x2c427a41df9ece 0x186c41788431b2a 0x1d425b85bd09aa 0x199423987e4855b) (w 0x101454a4429861e 0x203411a84d50852 0xab430d85bd0b7e 0x20e4420883b1062)) (q (w 0x21240ef8075105e 0x41a203ac4b709fe 0x1d211ac0a11f12 0x77e0ef8075882e) (w 0x19246128acd0b39 0x17243d48d04855b 0x12de6b680568853 0x15a0a3c1470301)))))))) (q (q (q (q (w 0x21402b41819d42 0x16942fe8df6810b 0xf47ab8f690c92 0x35b227acf1f0306) (w 0x118c0f3884519be 0x20cc6d080b508ba 0x200c659849d0a02 0x3da40188d390b4a)) (q (w 0x13d442484dd007a 0x20f40a38183083e 0x3c7c21285dd0842 0x13d60f48b2f107e) (w 0x79c28a80b51065 0x3da227fcd270b4a 0x13d420f84ff17da 0x2cbc78f85dd0306))) (q (q (w 0x13d641f81e9084a 0x172c27fc6351781 0x105c20c8cb31a3a 0x3d9a2b6c4171ece) (w 0x346c02b45739f1a 0x105c2b685728b17 0x9861a982608adb 0x1b544238ddb1ece)) (q (w 0x20bc090856d081e 0x210c20b841b106e 0x1a6a2b6c4f51072 0x34fc48c891d0c02) (w 0x423c46245739242 0xd8c6e083428bbb 0xa1c17845fd8036 0x1c644eb82671c86)))) (q (q (q (w 0x16fa306c71b0e7e 0x44c03a40938126 0x111471f40758df6 0x191e3c7861d8886) (w 0x203a34cc11303bd 0x105c46c469b8466 0x1a5634a80568d63 0x1a1628085c50d0a)) (q (w 0x3a7235bc41b10d9 0x105c6fb46b9881e 0x1bd64e180568d9f 0x1bde51f8c4918f5) (w 0x3dfa1d6c6990759 0x138424b46998142 0x6c4d480c4892f 0x15a380c011001a))) (w 0x16542df45978b2e 0xe0b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(4,14647012050793696149510),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(13,1917106),(14,14362787926),(16,129206375112861),(18,5030619471559233034823523358998559),(19,15704932439),(20,124836680609126722669117471),(21,963873136809541655),(22,1094503914953367616),(24,2039994),(26,16712098008),(27,9187564045975429071030),(30,16241868957),(31,1044962122311057576),(33,82209907429036953385967623),(34,2312442301262406305528384630046738),(36,279804675603069025610186899487),(40,2398324453952106733582),(43,1982578),(44,9187568535829147361433),(45,128102769434758),(47,123709555220637),(54,14094409915),(55,277330306792439746886575341625),(56,233651187531807),(58,557129541675814602756499693591),(59,71032730740470033236230158),(60,7627097171416228316218063256559649),(63,269902968788146322503121567778),(64,8892357587952532611276),(65,16616688715103144019930474951534026758),(66,1121525514999611506),(71,7564029863616033464461),(73,16175079584),(74,123709018054809),(77,124807254859944),(78,103371643899066700337438802),(91,8855301933380123099169),(92,7084369466307731963937),(93,105565599809591),(96,7627097208897392872371151748735037),(98,1982698),(100,1008911880117420065),(101,118210990121095),(102,508942495980453919),(105,9150296712868308394014),(106,134155653832872),(110,7932964726946336424000),(111,16309035189),(112,3837386685927330725902),(114,56831271426894235268499945912483201058),(116,3800421133035826831382),(117,1094503916496986251),(118,1085496716772769936),(119,7896026205551422775430),(120,1058470170803470504),(123,98416425255046),(124,13624639659),(126,1035928528602734689),(128,64383048328715367900954771),(133,36572404367797585294180384),(134,9187523509180333392056),(136,11437526291493953937430),(144,8264852999535111446559),(147,132506923434160),(149,9150422813657874776121),(152,1085497268072366249),(163,64684246680384153739993227),(170,7084369466306188484638),(171,277330306866150144393750085666),(172,123709018022039),(174,9150675057029187903641),(175,537328847686436063783228153996),(190,163425615864559321056148537350),(191,129203287859339),(192,16711647346),(199,8855279415932480438384),(201,73451135908185524089323735),(203,72846082531392026856136735),(208,1116971880478400527),(209,14094540988),(211,12618117929805699014681),(215,282270278373169389826809610246),(216,12987052816778924843040),(225,2398324455051618361358),(232,166029477363729),(237,133605092352135),(239,123709487775768),(240,1080966171660525626),(257,16242024634),(259,9187573052624592257192),(262,1008911879848984609),(265,15704997989),(275,34154552746572828708651022),(282,827030392408698227363630276625),(284,34155733405747540530479118),(289,91819019944070),(290,806238351946498182),(291,98416089710726),(292,124804368777350),(293,299608089085196348100224221206),(294,130870020295329207393058848),(295,12483125315),(296,92918531571846),(297,95117554827398),(298,99515601338502),(301,3800466176732372918297),(304,8966176092744169742540),(305,194621209395299),(312,10847144912192706764806),(313,128655343976476),(316,100066833784966),(317,126456052383911),(318,9150666050926625734753),(319,126456052375686),(321,9187573048776301379752),(324,1089996469250498713),(325,1085492869622636697),(326,8782530966338704686186579215245326),(336,136355549880457),(339,4169450593403546238990),(340,12987052816778589241376),(341,4169450585154323169297),(342,9150670557277314531480),(343,1693488165703065656),(344,10994736881380184383498),(346,9150593972440189042721),(347,1058472916629209118),(349,102266125508746),(350,15704997955),(351,128655746875456),(355,24846642993039092099235815724867576661325478240270),(357,9150449851754554531870),(359,9150449853955188408377),(361,8966176092743229816966),(362,14430150810),(364,125359426642077),(365,70730425552676714456227929),(367,106393736979063258690617374),(368,1121528813870252205),(369,65287861012938631364616327),(370,16712097965),(371,277330306866150151540777033762),(373,3800425643785635577887),(383,133605092925618),(387,9150666030035837517881),(388,123616834470152191827386402),(389,12618036865013211652127),(400,7564079388915934544008),(401,5030631862445970881631764957560864),(402,72846340947975483579490480),(403,123709554942107),(408,8855274888140710928435),(410,11289920815357093109778),(413,15705006261),(416,134156727574675),(417,837769598330101906),(418,1089971177462849682),(419,5030631862443535731234865896751134),(420,7870322672226120327016601966919714),(423,227054520418335),(425,8966176092744169758924),(426,129207717535959),(428,8966171580345093513366),(429,16309199026),(430,9150422813659485626426),(432,1751976678219415627),(433,1482931),(434,1094497869183459472),(435,7969808679346279465096),(436,8855148803290908991518),(437,64986551913254707258335368),(438,65289927304984464110731294),(439,827043686792193817293306978314),(440,53337727782238280354887996900680925213),(442,1121521666641600657),(444,564565645203929936007949082760),(449,102266997989522),(450,826975986466621506997858140230),(452,5903674260600472608903),(465,188568391901206),(466,128108205777049),(467,55315034689386229911437448),(468,4169450602748791193632),(469,72846451646456524242100439),(470,1013393482733314071),(471,6309002663585047068686),(472,8965955363578688839769),(473,131951999451151),(475,1121529913448865973),(476,9187505471138766872729),(478,851283144514666529),(483,1116998273120706712),(491,16309199036),(495,133605831123131),(497,16376488141),(507,1288059732145463321),(515,1099010815934283914),(516,36572404390318332344270870),(532,73451135930705171694952662),(540,36574175471417937675730958),(541,56826413324833400894414988),(542,3837386676579871416342),(543,9187573042176278667416),(550,864778550032515136),(552,8412728725735952588945),(553,1508768004556062768),(555,9150670557277851328681),(556,128655343878160),(559,436896997509955606),(562,132506251952273),(563,123323051687096784127180818),(568,36574175471421786637598734),(569,1072086299601892654191294537745),(571,133053390700598),(572,1117025214175772877),(573,511841506800300719987525046715560516452374),(574,3837386685925720252447),(575,15772000427),(576,136128400686889749762659555718424179056646),(578,4169432573505733533710),(579,869298093518168209),(586,133606770819285),(587,508963388580618257),(589,131954281717937),(592,911198831170329078187952701488),(593,1486246156249423882),(595,136905506881705),(597,1916979),(598,129660504260977257531785230),(601,1616854395612930118),(603,1058472919313989746),(604,129207113539698),(605,12953460790),(606,129206643695786),(608,12323470003356264169503),(609,8966203116540755804329),(612,7859263322892843270280),(613,12618117935304398225478),(620,7748330612882866954254),(625,1080967826968477808),(627,19647258430245742634549270),(628,15839223965),(630,8412728725739240947857),(631,12618117938603604238358),(632,126458267099283),(633,9187573048775630291116),(634,1008889883777048600),(637,8855148809891133005857),(639,1058470720626499741),(641,155185875094005305429377068496044394020887),(642,1771076599854733115406),(643,1522279351851835410),(660,2039991),(661,849263441162063704976221536281),(666,864778000343892001),(668,4464630027627306311705),(671,1657386792527724609),(680,972895731307823254),(694,1008924524231794712),(695,9150404799260976144438),(697,614090803521236674389132181591),(699,871584749544235018415329902624),(703,9150296712869919252510),(706,716158662347989131),(709,124259243802738),(711,1116958682647896093),(712,9150593946049359388705),(713,9150670557827942711496),(715,1035946121862733938),(716,11437373171306787553299),(717,75264524642103368145567896),(724,1117024664621293736),(728,30226576963107594317611036),(737,157232310509590),(739,16242262243),(741,15705358563),(742,16242229475),(743,37222603098597377640277620367771664520),(744,1026944423790108825),(747,1094503917570711699),(748,19647221500728248306376718),(749,534852967607865303783185719431),(750,594266228560839694334852063254),(751,8264843959344669401113),(753,9150675064176684859609),(756,3837386676579334406158),(759,9150296712871999447073),(760,34155991763778153507987488),(763,1094498418938814599),(764,1031429878388588577),(766,15704998070),(769,9039999101135031689382),(771,2398346963154150572049),(772,8412584594056007590023),(773,19647221500734295821770766),(774,10588822941716185341966),(780,1040442028130115750),(781,15101263905),(782,22414909471),(783,931005871429744064899861381174),(785,1117024664621465800),(786,123709487783969),(787,74962293209726508034818248),(788,1117024664621220008),(791,9150666051479267647654),(798,12618550275370731888671),(803,28521816095),(805,132506923409578),(806,1085496716772851885),(809,8670987640872774353051),(813,1121524965713928361),(820,1008905284121591904),(821,1121528809910419486),(822,157232310509594),(823,4929197530297747504654025319661702),(827,75264524642111064458494120),(829,130568453148416927244681254),(834,97863179329587),(838,1044962122311057585),(842,124258908258418),(844,12322934004626560901137),(845,8301904116418535981072),(846,1026944424528289937),(847,4464359784710085533721),(849,1121529913046376658),(854,36572035410387666330664985),(855,9187505493130408624273),(856,128655813328954),(857,1117027414004367540),(859,106115086336030),(860,1026944423051919517),(864,292766414593589279),(865,132506922688573),(866,9039881982802352586920),(867,34154552733074675485425696),(868,3800421122590466367502),(871,1062978719843885228),(875,34155733468824325874745376),(883,14351864145614343323654),(884,1008893738108371040),(885,14315123789751604543522),(886,2312442300355490579888528234397714),(887,14942159955973048975366),(888,15089733908562725388294),(889,132506251927697),(890,136903291977842),(891,75264487744112172197150889),(892,3514655),(893,963870386419859479),(894,123708548259985),(895,123159598211216),(896,15705006227),(897,3481873),(898,136904298463385),(899,3547409),(900,14499591230488700059682),(901,1085492868750647441),(902,9150675057029187633305),(903,3449113),(905,1288077325875019807),(906,3416349),(907,3383583),(911,3547423),(913,14794739135668052885538),(914,106394327382951212360319008),(915,217710953578554),(916,219909976834106),(917,136905506881720),(918,3186983),(920,49519706133885707933737775932218081319),(921,3186987),(924,2398346971950981890080),(925,1020135437826175646525613670425),(927,3481903),(929,4169432579003291844622),(930,3186995),(932,282270278373146871828672757766),(933,10588822942266880737311),(934,224308023345210),(935,1589801458478759958),(937,1085494517279621265),(940,3547447),(941,1008911880251736097),(942,65289410557456870878118033),(945,247606446115881701997610811420),(946,80273610948675),(952,3547457),(953,13097638688034136662050),(954,1121528813870317781),(956,14647165200672710262850),(957,3252579),(958,14942313105852063088706),(959,15052993570294320398402),(960,3285347),(967,3481935),(968,3514703),(972,8486367051903113371681),(975,3449175),(977,3514711),(980,132506923581645),(981,711649014735487006),(985,34155991763778153507848224),(986,968389930576674995),(988,1035908187906162790),(990,1080944184179867760),(991,9187573055373639557289),(993,3383655),(995,963870386016215063),(1000,133605830877331),(1002,16308986003),(1004,47153494035810483368894497),(1008,1116972981198831736),(1009,1771058585456223633425),(1011,132506923581626),(1016,1896081971361808440),(1021,1090000867430719627),(1024,299616552525258930575983132742),(1026,125359426314385),(1027,16309371093),(1028,1026919683100868776),(1029,3383631),(1033,11806208973589243494429),(1038,8855405529915917942896),(1064,9150404801458388541468),(1077,1445717610041311280),(1092,819735405792378934),(1094,837749804301860922),(1096,864771402066083904),(1102,1008886590141939808),(1110,2951812335760220307470),(1112,2730433392477196206094),(1127,9150593984536695742522),(1154,1117025214175510701),(1156,1360149214235279398),(1161,103375628089502813068115986),(1163,1035926881885814886),(1174,1080962878159519856),(1189,73450766964290252902662348),(1190,1639370194860736556),(1191,105562780868657),(1192,1504264404458881094),(1193,1026940026280878283),(1195,2629919),(1196,119311441674439),(1197,26599578080260235488075790),(1198,3800421136335905357838),(1199,9150621011627119288416),(1200,9150593972441799458873),(1201,2941215),(1202,1292568830941724704),(1203,3449209),(1204,3088705),(1205,36574286196931570010882080),(1206,133057082056892),(1207,3088753),(1208,9150593986187708997784),(1209,1094503917638443206),(1210,1026940026482163865),(1211,3383599),(1212,16174768301),(1213,36574286124867380446691360),(1215,36574286124865180886564896),(1216,12986944725439260139551),(1217,13872496542763753201752),(1218,1292586425275514912),(1220,4464580488031405129753),(1222,36573843430029008950460454),(1224,26297162157928485549760526),(1227,1360143716006101034),(1229,1008893188419747873),(1230,1441214007528063008),(1231,157782737469454),(1232,8855301932278463569979),(1233,1040450275608043655),(1234,1008911880251637793),(1235,1020099166546597742856454406176),(1237,11437526296992653131814),(1238,1657391190910009385),(1239,118211527385238),(1240,1771076599854733148174),(1245,1117015867252736089),(1246,132506923630800),(1247,125359426371738),(1248,1121523864993988761),(1250,19647258394216945615552526),(1251,103914385440826),(1253,129207851638972),(1254,6752269527285920596103),(1255,3514721),(1256,2892097),(1257,1085496717913694368),(1259,3449143),(1260,29319845686869884500394006),(1261,4169256927621567135761),(1262,594245071879327059109264850984),(1264,594278924532538524417847984158),(1265,3383607),(1266,36574286084320138514333728),(1268,19647073926779507122053142),(1269,2810167),(1270,2066283055127843823638),(1271,229),(1272,119311240405195),(1273,1013429227398774944),(1274,2810143),(1276,3383639),(1277,3088727),(1278,2547999),(1279,111230030553349177599197214),(1280,151046518514938761147261861910),(1281,1292563332980850710),(1282,3547439),(1284,132506923475098),(1285,9150593984536427307062),(1286,12654903332112488210463),(1287,1771058585456223633422),(1288,14315123807345938333762),(1291,118761685434515),(1294,1094504467595583658),(1295,2398346971950713405454),(1296,8486511167094544711713),(1298,132504909906065),(1300,333304857480126486),(1301,4169279430226541232145),(1302,16309387477),(1303,8486340029205837258813),(1304,132506923434153),(1305,13208413754460270542886),(1306,19647110820264355939139598),(1307,5829855740962542395422),(1309,9150670557827942449320),(1310,8486340030308973068315),(1313,3481969),(1316,1008911880251703329),(1317,8855446079355061403737),(1318,1441187618644819985),(1319,4169450606597081743374),(1320,6494024117452704669832),(1321,1116998273120780461),(1322,864792845160382608),(1323,1026938926702100680),(1324,65289669010057027776749704),(1325,2029367051181713702926),(1326,106394622792077815088644128),(1329,2398346971950981840910),(1330,1441255788969918496),(1331,1116976274834137143),(1332,14094393503),(1333,1612345298024710199),(1334,1103514963975757970),(1335,129207784136843),(1336,1549697656571709014030),(1337,126454441230351),(1338,132506923581610),(1340,1998909),(1342,16376537323),(1344,118211057508499),(1346,34154552728568325870919702),(1347,19647258430258388293386262),(1348,958573),(1350,14094393491),(1351,1933493),(1353,9187573055923462873301),(1354,1540205),(1355,892989),(1357,188030850195478),(1358,16711852220),(1359,131951059542065),(1360,1116998270905163831),(1361,133605092835482),(1362,3449191),(1363,118211594494102),(1364,125358889902268),(1365,1026944424662982860),(1366,7084401006900703273116),(1367,131956428898385),(1368,68917073725762763497234582),(1369,1121521666642092236),(1370,1080992018707652811),(1371,105563787100214),(1375,554655172533157426116802183201),(1376,1085492869623087313),(1378,1042418959786412277015595376678),(1379,9150598488137598763160),(1380,15101141152),(1381,1933373),(1383,119311374540934),(1386,9187573055923462873261),(1387,133605160050838),(1388,15772262554),(1389,8412683683694915035271),(1390,16309199002),(1392,136905573990569),(1393,819734300642762767),(1394,1040432130444902538),(1395,1080982122229792827),(1396,26599578134303431016529942),(1397,6973675491067398676618),(1399,123708817023121),(1400,127007620407462),(1401,1099011915513651410),(1402,1999021),(1403,15705194700),(1404,16926990841650492131688462),(1406,297137347494756763937762803746),(1408,12618009843414642122777),(1409,63774084003459423694700566),(1410,29319698144468883111936022),(1412,1026944424662892697),(1413,132505110650929),(1415,29319698112917294823981070),(1416,26296202859679909463449626),(1417,10551974491763392094230),(1418,711654513233231905),(1419,15772434637),(1420,1585329197751697440),(1421,3579064711052293357600),(1423,16926990841650492131721238),(1424,36573216146123571549315086),(1425,29319698112917294823981078),(1426,1657386792527921249),(1427,26599578080260235488083990),(1428,26599578080272879938953242),(1430,1585333595798052896),(1432,55616491349509745386070151),(1433,118761685926023),(1434,15101198369),(1437,15906521293),(1438,1540287703315832914),(1439,10551929453568162258970),(1442,13208413754460270772294),(1443,1121523315976634537),(1445,129207784259723),(1446,1044962122311319761),(1449,16712098028),(1450,15772303565),(1453,36574286156395326617550880),(1454,11437373169657520209951),(1455,12322934004627232448586),(1457,1121528814205984976),(1461,11806425149669825052697),(1462,123708816728209),(1464,36574175471422335386845216),(1465,596758433233301074223644999712),(1466,1657386792527601681),(1467,4169297444625050714129),(1468,15839273147),(1470,8892371089404894642320),(1472,1261651),(1473,679963),(1476,1040449725516931207),(1477,1950076232918024206),(1478,4169450606598088638534),(1479,8892357587952331227312),(1480,16376094877),(1482,12618009843415447429145),(1483,1612345298024849463),(1484,10588976082247068614688),(1486,12655011418502538395680),(1494,680011),(1496,16175161525),(1497,136355684122836),(1500,14094393501),(1502,931039717331005828323848421448),(1503,972895731106177177),(1504,15839273117),(1507,70427898814747242860322966),(1508,136355684122841),(1510,1085494518957547718),(1512,1040450275608436886),(1513,132506990485703),(1514,132506990485680),(1515,1085481872358776937),(1517,7626485626920758319577906935300162),(1518,133605831139541),(1519,1044962120432017577),(1520,133605830860978),(1523,1012735900393173226457181380626),(1524,15906463915),(1525,15771885707),(1526,15771869323),(1527,4169401058205423108110),(1528,968389381894381703),(1530,12323911287394498347078),(1532,118761685434439),(1533,297137347494716231541116469282),(1539,1085496712611577990),(1540,15772115083),(1542,183632065593358),(1543,15772434571),(1544,127008761258150),(1549,118211593429015),(1550,1040450275608019079),(1552,129754922901659),(1553,1085496717242679497),(1555,11437508310082001494038),(1556,133605830910133),(1557,133055269994698),(1558,133056679297229),(1560,1085492869623111840),(1561,1261643),(1562,136355684163789),(1564,1089999767047143628),(1566,534854176828936409132123234440),(1568,1085496716772778129),(1572,1121521666105204940),(1573,1040450275608289415),(1574,1044962122311344342),(1575,1121521666105114777),(1577,8892398125847945208020),(1579,1121523865061171353),(1580,14094147731),(1583,136904768413877),(1584,15772115117),(1585,16711639221),(1587,15772262587),(1590,16174653597),(1591,15772000413),(1592,1121528814138753193),(1593,65288746528717261354746001),(1598,10551785325185745502233),(1599,1121529913180627159),(1600,53199119357155448965939336),(1604,15101263953),(1605,9187527987483609186358),(1606,1058470170803519626),(1607,183623811121183),(1608,9150675060877680083144),(1609,9150670557277784318166),(1610,1860035030454779974),(1611,10551929453568162258958),(1615,14094327955),(1617,1085496718115152076),(1619,1117015867454570701),(1621,851282596369686674),(1622,819754099772031030),(1623,4169450606599229603872),(1624,1026932878649581715),(1625,16308740243),(1626,1612345848116207671),(1628,1121523315305160857),(1632,5903674262249538740366),(1637,133606502006965),(1639,1121528812930728141),(1640,26296534923593984359268377),(1641,1072086299601892661888010158111),(1642,1116992773347090489),(1644,4169401058205087760416),(1645,111611974123661),(1646,614091710584585833374241325254),(1647,116009685147786),(1648,2150183023526277184971203076702218),(1649,6715331001493094449206),(1651,1013428126947156118),(1652,100956448816204169169207310),(1653,1094503917571096746),(1654,4169256925423282159647),(1655,123615100291544634567647238),(1656,14315123796898967068706),(1657,58034269170230913495998497),(1658,5903665253401217884300),(1659,133605831155925),(1660,1094503917571219669),(1661,1654931),(1662,4169401058205691543566),(1664,127243907148985244444270679),(1665,129207784546474),(1666,73450914551760238665187532),(1667,131955691233424),(1668,132505111339181),(1669,869296444452053046),(1670,711654512695975969),(1671,972895730300936330),(1672,571996609764109550677863374870),(1673,1008921229120831632),(1674,8966135548799832473746),(1675,1035946125889290374),(1678,8966135551548611543186),(1679,50180425894265383714990096123265630242),(1680,1040455772025569414),(1682,1040450824424702118),(1685,1080966174814453809),(1686,1008893188151312417),(1687,11031603344631304355874),(1689,128107534688406),(1691,1040455773099180175),(1692,13557293213),(1694,1288077324331507737),(1695,1035951071812124711),(1696,1094500067468443802),(1697,14295728282),(1699,10604380175),(1700,1657386792259026961),(1702,12617969311018801094687),(1704,716156463526002742),(1705,8855274911783164182555),(1707,26296202859679909463449614),(1708,1504264404458881038),(1709,100954161410866409458188302),(1710,34155991790804699544371238),(1711,105563719991311),(1712,16443416730),(1713,837768498281513018),(1714,1035914781552861214),(1715,810742502202261534),(1716,864790096045736000),(1717,1040455773099180166),(1719,1035945574924869696),(1720,1094503917638443174),(1721,1589895470011703334),(1724,1585329197751664672),(1725,62871706577759590912499848),(1726,13577348635934797389872),(1727,8892375604000980631728),(1729,132506923630768),(1730,8301958174457740894356),(1732,1117019163639873575),(1734,136905507045564),(1735,435806883542358030672054009992),(1736,65289927304997658451706002),(1737,1026919682631098536),(1738,1026944424327389329),(1739,1085496716369961130),(1740,13577348635934797389889),(1741,1085494518957547689),(1742,8892141388778314014750),(1744,3247018815225808371782),(1745,111232981829703800906448928),(1746,136903694655641),(1747,869298093518282912),(1748,1121528814205984944),(1749,16174776493),(1751,133053390503966),(1752,1085492869623120084),(1754,945858186933665938),(1758,134156593750204),(1759,16711876789),(1763,9187577553474769576146),(1767,12281397278),(1769,16308936861),(1770,1504258906900848657),(1772,837756402579759239),(1773,15772262588),(1774,8707727996186025885852),(1775,100066161770511),(1776,14027432124),(1777,157232243359766),(1778,1080963972637270070),(1780,123709018071185),(1781,1008925627905581208),(1784,7084252339176946802713),(1785,9150666051479267508390),(1787,1062978719843827884),(1788,9150296691430516383774),(1790,1098983874678390940),(1791,1116991675178483832),(1793,6715326496793754263686),(1794,134706483388595),(1795,124806650757288),(1796,1026919682631073959),(1798,128656887865482),(1799,9150548930945954291766),(1800,13872496542763753201720),(1801,134156727894231),(1802,133605160050823),(1803,123615100178952994481725446),(1804,13557522589),(1805,136903225057464),(1809,8523413693229625057414),(1810,13208413754460270772262),(1811,1612345298024849446),(1813,133605092581515),(1816,16309215386),(1817,837768498281513075),(1818,136905507012792),(1819,9187564043226314096808),(1821,133605092892873),(1822,4169401060401896218646),(1823,183623408467999),(1824,1504258906229653535),(1825,11437373169657520111647),(1826,411077715929231053555777610326019267510278),(1828,8194885798074592952549514999496733),(1829,129207784399021),(1830,123155906297871),(1831,1117023007769755754),(1833,1441214007528095776),(1834,11806208974138932191257),(1837,216193674982449174),(1838,292764764185214993),(1839,131954281414705),(1840,1080969476101775532),(1841,9150688561780017922200),(1842,1504258906229702670),(1847,292766963946749969),(1848,91284894117785883143143462),(1851,9150404794861318774800),(1852,123617129618052973334986786),(1855,10588976081697312604185),(1856,117570471193471488694116358),(1857,1121530463808970936),(1859,129758144340138),(1861,1026944420635943057),(1862,14362001441),(1863,203543699298603833271004418297796624095009789440016390),(1864,1657386792259166225),(1866,1657386792527863873),(1867,117570471175457090184601610),(1868,1080969470195408960),(1869,1085496718316142761),(1873,105562780467215),(1874,11142698198518026551334),(1880,1396207697464320050),(1882,14564368572),(1884,72846451466291096052924572),(1885,123314123386407213708361757),(1888,1121529913650503862),(1890,126456052375695),(1891,30225580726326077035995175),(1892,1085462078800461854),(1893,1085494517749383337),(1894,779210707002671249),(1896,815239504021635225),(1899,1121529913650028701),(1900,301758769300455438),(1901,7084369463005371957271),(1903,15705194635),(1905,1121529912375025817),(1906,8376917447770183825685918350065698),(1907,113643491624268673533354039),(1909,810742502202245148),(1911,1080990361923018823),(1912,41210449345230768672792641907717226632),(1913,65288783422209257534333078),(1915,1085496717980704954),(1916,105565599457344),(1918,6862891410292029530143),(1919,1053944579467083944),(1921,16174817453),(1923,124807523311784),(1925,136355146842232),(1926,128655343992862),(1927,102265185058831),(1930,128655344189494),(1933,1058457524204880006),(1937,711654513232846881),(1938,1085496718316282025),(1939,9150422813660022513722),(1947,616567590146598210915469172888),(1949,131957100331120),(1950,1085496717980680364),(1951,128658297012326),(1952,1950120765420961824),(1953,9150593986187239162008),(1956,1089987120515678387),(1957,1080982122230399088),(1958,74961665925842512922214550),(1959,1116998272919207993),(1960,1080950778497736734),(1965,133605092483211),(1967,5608458783280471924752),(1968,102264246001680),(1970,102264782872600),(1975,9150548933144977547322),(1977,8855148809893817745441),(1980,1085492869622661273),(1984,8634040080387332194393),(1986,26599578080260235488075793),(1989,73450914547256639574696136),(1990,16309215434),(1992,34154737214013565804191761),(1993,126456320385126),(1994,133055940870240),(1995,131953878524016),(1997,9150666047630171045977),(1998,136351925076083),(2000,36574175471427284732747808),(2003,128657894359136),(2007,15772303499),(2008,65289853522512868277403784),(2010,118761685704851),(2011,12322934004627232448526),(2012,36574175471422335386648601),(2016,131953677172766),(2017,133056813514957),(2019,13758849163),(2020,131952066560054),(2023,55616380669045303061651592),(2024,15705145427),(2027,133605830647955),(2028,1654867),(2029,945854338441560198),(2030,4169256925423013724174),(2031,14429937811),(2032,14094532747),(2035,1288077326546100249),(2037,702645114417717281),(2039,6862891440529069260833),(2040,74962256293718157952106630),(2041,918831641232777354),(2042,515044717463179285298995609736),(2044,123709487841433),(2045,123709554942105),(2048,534854175943384603354314457224),(2049,71636418373601597629653014),(2050,118761685377159),(2052,8634085138376321482785),(2053,864778000343957537),(2054,34155991619645371098333201),(2055,2398346975798534291481),(2056,9187573055923462799541),(2057,11437526317883373985814),(2058,123155973406774),(2061,16926990787607296603275286),(2063,132506923376816),(2066,4381461043096104420541146531512456),(2067,96723215973969593341706272),(2069,1035927979517337616),(2070,8892168412026620747834),(2071,1080990366620844071),(2072,8855473083354800594983),(2073,91280762281330790537576490),(2074,123709554925713),(2077,8855301925680856956966),(2078,2066283055127843823641),(2079,711654512695713825),(2081,8855446047466539458593),(2083,8264961087019841667105),(2084,3800281511002017882137),(2086,16175161532),(2089,123709554942097),(2092,1508723469435715601),(2094,3800277004654282457102),(2095,1292580927314640918),(2098,4665484102188652763256395961466894),(2100,1288047087694561297),(2102,123709554942109),(2105,1026944422649266333),(2106,9187577559522083528914),(2109,15238055566996601700366),(2115,2398328957551801262102),(2118,183632469221390),(2119,4169401058202872963094),(2121,132506923475155),(2122,945799904360652814),(2124,945794406802513934),(2125,1121528813870317737),(2129,4169432579004432842784),(2130,12618117929806504124441),(2132,14362820694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569788 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x402c29a85f91009 0x19da388c75b0bf3 0x402a38ec2e12022 0x1c160f4875b0e0a) (w 0xa84314829f02dd 0x45c27a8eda8c53 0x1cbe27a88388e43 0x203239bc55b0a85)) (q (w 0x20ba3a3c81103ea 0x1d1e3a3820b03f2 0x8f411f823b14b5 0x236c5a288d6847f) (w 0x1d7e50e80568ea3 0x15a3b0ca371109 0xcdc02b45138a26 0x1a963528056866f))) (q (q (w 0x15a354c6a900ad 0x1a4402b468f8d1e 0x1a4e34980568d23 0x1aca2e4c5c900ad) (w 0x19e42e346b38cf2 0x1a2e34580568b8f 0xd12343c68700ad 0x1a8402b43458cf2)) (q (w 0x1a9e35380568d43 0x15a285c50b00ad 0x19e428d450f8a1e 0x146628c80568a37) (w 0x15a28bc51700ad 0xcf402b46898d12 0xcfe19f8056867b 0x15a3bbc6790ff5)))) (q (q (q (w 0x19e453647839546 0x173633c85cc8f0b 0x15a3c5cadd00ad 0x28b402b479596a6) (w 0x125624a80568f2f 0x15a3cec6791765 0x2f7402b47a79526 0x1eee4b980568f5f)) (q (w 0x15a3e2c6791871 0x19e461547cf98fe 0x1f7e33c8c2c8fa7 0x2f223f4c6791921) (w 0x19e461a47eb8cf2 0x1fce66e80568fdb 0x15a3faccf700ad 0xf7c02b47f999f2))) (q (q (w 0x1fee659805687bf 0x15a3fecd1d00ad 0x341402b47ff9a82 0x203670a80569007) (w 0x15a407ce1300ad 0x2f8402b481f9b1a 0x20a671a80569043 0x15a416cd1500ad)) (q (w 0x38c402b48319c56 0x20f671d80569067 0x1c32420cc2900ad 0x1cac02b470d8cf2) (w 0x210e76080568e57 0x15a425cceb00ad 0x180c02b47d58faa 0x216657980568c07))))) (q (q (q (q (w 0x15a42dcf8b00ad 0x3d6c02b485d9e6e 0x21ee33c8f9490cb 0x15a3e8c7d100ad) (w 0x19e47e142ff85fe 0x225633c8dae9107 0x15a44bcfd700ad 0x3e3402b4807900e)) (q (w 0x228676b80569133 0x15a452c94b00ad 0x10fc02b48a9958a 0x1efe3df8056887f) (w 0x15a455cd7100ad 0x381402b43b7876e 0x231e33c896c9173 0x15a02cc67900b1))) (q (q (w 0xd6402b48d595aa 0x31633c80c486b3 0x15a1adc35b00ad 0x19e410146a38d46) (w 0xb9617280568407 0x15a0aec67902b9 0x130c02b44f389e6 0x37e06f80568987)) (q (w 0x15a46ecdd300ad 0x19e423b42838506 0x129e253805688ef 0x15a01ec6790079) (w 0x3ac02b43b18762 0xd061a0805681d7 0x15a103c20700ad 0x175c02b43d787ae)))) (q (q (q (w 0xd4e1a980568baf 0x15a016c02d00ad 0x17dc02b466f8cde 0xa2633c82888bef) (w 0x15a01ac03500ad 0xd9402b48e995ae 0x23c633c8f4886cb 0x15a2f1c6790bc5)) (q (w 0xb4c02b41db83b6 0x64e0c9805685a7 0x15a214c42900ad 0x332c02b426184c2) (w 0x1c7638e80568cf3 0xbc202bcee300ad 0x39dc40c4901929e 0x242e4d088da920f))) (q (q (w 0xeb2488ca0303b1 0x2bf4331491f8462 0x7c443f49258cca 0x106c45a492990c2) (w 0x7c4104892f90da 0x24d620b88b49263 0x24de0f8841f10d9 0x312449dcc670189)) (q (w 0x193c743493f917e 0x347c4ba82a51283 0x26741f983f5204e 0x231445a8e530606) (w 0x1dc450285e3082e 0x22f42db87b7018a 0x214c2ad88bf110e 0x1eca4a2c5e1127e)))))) (q (q (q (q (q (w 0x3922272c60509ca 0xc0c272877d06e2 0x178c20b88c5116a 0x221c45e80c50da2) (w 0x14ec2ad88bf116e 0x25142d785ad1192 0x214c49b893f10a6 0x205457788b489cb)) (q (w 0x2aaa302c1ff0402 0x22fc27288bb1276 0x2314275847889cb 0x24fc464855b1f72) (w 0x77c30284e51182 0x214c45f8aab0b06 0x328c0624479926a 0x25d441a8fb9118a))) (q (q (w 0x22d4464855b117e 0x1fb47d088c48c0b 0x105c45a82090c0a 0x139446084791176) (w 0x214c2ad893f1192 0x13962278f4288f3 0x1f1223cc47908ed 0x329c6498af70a5a)) (q (w 0x328a302c5b308f2 0x231430280c5199e 0x22fc2ad85bb09aa 0x368a302c55b1af2) (w 0x328a3bec4dd0606 0x22d43be88c50fbe 0x290c45980c5082e 0x1edc3d887710da6)))) (q (q (q (w 0x24c423c88bf0c0a 0x201440a460590a6 0x168c29687d28efb 0x11dc144802a8f8b) (w 0x11e430288bb117e 0x5c40e9886c8057 0x92c28085a514d2 0x22d47a782011cfe)) (q (w 0x232400e8477082e 0x1fac4418b09106a 0x22ec429855b117e 0xae01584790c0a) (w 0xac55987df0189 0x11e445f86051176 0x87c10d8f4e8057 0x11e625d8440843f))) (q (q (w 0x2acc01e888309d1 0x12ee01588bf0b02 0x350c28d80ff07d1 0x38641aa8bb90c72) (w 0x3143f58405031a 0x12ee01584bb007a 0x13a610b8183137d 0xc2302c1fd1269)) (q (w 0xfc436b47d3882e 0x22644298a0b0412 0x114a36bc5b31a72 0x744608b5f0c02) (w 0x2ad4244883d0f76 0x231424e84bf09f2 0x232436b85b309aa 0xc478a84770606))))) (q (q (q (q (w 0x106c20f88b51166 0x2612229c4d5118a 0x13e236bcd3d0aca 0x116c25c85791946) (w 0x20f428984bf15ee 0x7ac497483d9132 0x22ea100c8530402 0x824102877d8efa)) (q (w 0x7b43be4883917e 0x22d435b88bf03e2 0x21c6a8477d9106 0x3c52441c1e701a2) (w 0x103c23c8d0b18de 0x21b48238605116a 0x22fc40288bb03d2 0x338c67a88888c0b))) (q (q (w 0x31e06380b3016a 0x1c2c40284531175 0x592229c8bf0212 0x104c6a88cad0532) (w 0x114c0e285850822 0xb8a229c0c7019e 0x338c0d981b71552 0x114c0438d5103ce)) (q (w 0x1b12063c8bf018e 0xb8c0b286df0532 0x338c0d981b71aa2 0x35c0688883010e) (w 0x11c2229c0c70836 0x231446084dd0606 0x19d4464801d0bf6 0xa7c0468975159e)))) (q (q (q (w 0x59c14c83c10526 0x40c7e78cad037a 0x338c4448ecd1da2 0x26405980b51aa2) (w 0x201445d80c708a6 0x2ce20d88b5117e 0x338c7668ed11959 0x1814059804700a6)) (q (w 0x1df442940b383d2 0x80441a40b38166 0x13a445d40c78166 0x22fc20d88b5041e) (w 0x80606380b3106a 0x7d445d86b91169 0x31c100886d03ee 0x7a445f80b3106a))) (q (q (w 0x2c240b08d848167 0x20d445d85bf08f2 0x2e40f981fb081e 0x20540f488bf10da) (w 0x31e20d80b98166 0x41b42c689531a71 0x82c45d88350b82 0x2e406388b50422)) (q (w 0x2cc40a81e9117e 0x7b4102892e8173 0x2cc40a80b910a6 0x3443858e608167) (w 0x25a430f40b9819e 0x1fe445a8f4f085a 0xf5c24a83eb081e 0x2cc27b8d95118a))))))) (q (q (q (q (q (q (w 0x1a741ba8e8b1c1e 0x170445f90350976 0x3d3c53240c78452 0x256c4364201916a) (w 0xd4a102c01d0166 0x118c28088c116aa 0x22fc00e82051642 0x81643684bb0ab6)) (q (w 0x2aac105c4a51131 0x81625d88bf040a 0x12ec2898bb91e29 0x2c842278fd0853f) (w 0x201c14f801d0b3a 0x12ec4648835040a 0x205445f84e910da 0x31c40a80a3018e))) (q (q (w 0xa7e45f84e8840b 0x191424e8ae3054d 0x11dc20286e11c32 0x205445a84d5061e) (w 0x231481a805f0b7a 0xa9e25d829f10da 0x3146d890931771 0xa9c25d88bf08ee)) (q (w 0x1c5c4058234854f 0x22d41c68a34846b 0x1a941db86fb1d06 0xa4438e8cad0b2a) (w 0x17ec5608d7f05ea 0x230464587a711aa 0x2cc45f845d08c6 0xede00e865d10da)))) (q (q (q (w 0x16046d887a70325 0x1a1c58b8f148327 0x135426286db212a 0x16fc2e082051612) (w 0x2b8c15380b3117e 0xc414f886d018e 0x1bec73f90688783 0x14ec1e08225106a)) (q (w 0x31c40a88c90166 0xb6445a829f10da 0x16f21e0c8bf0062 0xc41538205107a) (w 0x114e1e0801d117e 0x7422982251ff1 0x378404a43c18782 0x22fc8394095880a))) (q (q (w 0x1bec72e44538782 0x8d43b3447990da 0x2cc2de84d5149a 0x21b41028f4f08f2) (w 0x22d40638815053e 0x81622982250456 0xf04269849d1c31 0x2cc834871b0f1e)) (q (w 0x114c11286fb102a 0x81445f8193076e 0x21b40638ae3054e 0x1bec82c4193853e) (w 0x2ee424e8513099e 0xf0415380b31c32 0x2314270886d15c6 0xa7c06388150326))))) (q (q (q (q (w 0xd0a063c453044a 0x64e1b186df07b2 0x195c37082dd1209 0x3e9c16d8b5a840b) (w 0x17fc06488991e16 0x13543858ac11a26 0x1d7c5ea8d090ce2 0xb7416b8697040a)) (q (w 0x31b44bc8af5081a 0x195c3cb825f0dc2 0x25e4018423585ca 0x8d2102c205053f) (w 0x100c21142a7818a 0xede78183731b56 0x26ec77c89e51f39 0x7740f1809302d2))) (q (q (w 0x9741e283b70b4a 0xfac781825706e6 0x14dc34b85e30806 0x2f543f6845b0a5e) (w 0x97c153865714fa 0x8d414f8dab05ba 0xdcc36982ce82d3 0xb8c7f788ca83bb)) (q (w 0x169412481e30da6 0x24c064875b1962 0x153c0ee816903d2 0x29f422d85370a5e) (w 0x18fc2f184a90bda 0x2f5433882a70c82 0x104c16e82d7040a 0xa7c3f68dab0806)))) (q (q (q (w 0x195c12f82351e06 0x23cc2c7886682d3 0x78e2c888f283bb 0x232c42a820911a1) (w 0x8d65e98bcc840b 0x97e44e81fb002d 0x9e620c8da704f1 0x2ca14fc48b1a49)) (q (w 0x83c2ef42a78842 0xedc6f888e4876f 0x3c8c43b43b78e5e 0x105c0f8887a8783) (w 0xf143698854878b 0x82442f43c5882e 0x2cf2229c91911d6 0x27e426e8ee50a46))) (q (q (w 0x125644b883288f3 0x30842d244f78ffa 0x162c2898aab1676 0x162c45c880e8a47) (w 0x1e542cf458589ee 0x804370458d8b66 0x74c38b876716f2 0x163445d85810166)) (q (w 0x11bc2ac810f026e 0x115459d84a50b96 0x5c444c8585089e 0x29a4436880d0b4a) (w 0x172457b42018a26 0x163e65188c48b1b 0x43c2c685cb211e 0x21b42ad85850166)))))) (q (q (q (q (q (w 0x2aac45d851314d2 0x80640688bf0402 0x156422e8ddf1161 0x2cc534886d0402) (w 0x16940b88899093a 0x189c46242018a26 0x312458d84d509ba 0x216c25286351176)) (q (w 0x1174235846f0b96 0x144c45f80b30ab2 0x156c44c849d0b0a 0x35e42c74591901a) (w 0x156c44c88bf094a 0x36d406388bb101a 0x74c38b87ad001a 0x2cc100813f10da))) (q (q (w 0x16940b88591021e 0x2d8c392458f8a26 0x172c2c68b3b09ca 0x1eb459184d50b1e) (w 0x74c06387171176 0x4dc09f886d1b6a 0x156c1008591021e 0x1614059800d101a)) (q (w 0x80628985a502e2 0x14cc22d84a51e29 0x156447486910916 0x22243ea80f501f6) (w 0x22642d2807d0402 0x205203ec513117e 0x31c40288531f22 0x282a100c8bf0166)))) (q (q (q (w 0x221c281848b8062 0x1f400e80b3116e 0x139626e85b31166 0x2143d68a0b1929) (w 0x112c25885071632 0x1943c4879b0946 0x221c4a884d117ce 0x1f400e80b3116e)) (q (w 0x172426e85b30c56 0x1eb42458d788897 0x1394460844b1016 0x112e2d9807d0166) (w 0x19243cb823508b5 0x22fc11ac5c90f52 0x13962908b3c8917 0x22d2283c6490f29))) (q (q (w 0x205417a831d0d82 0x140c26a84df024e 0x122c46085071416 0x221c2d9844b118a) (w 0x46c45980b3116e 0x3ae208dc07d003a 0x1b8411a8507120a 0x22d42ec82f50c92)) (q (w 0x2014118881515c6 0x71c37d88bf1ef2 0x22cc063885300fa 0x112c10088c48897) (w 0x1bec459811b1176 0x1b9208dc07d038e 0x216434785191956 0x32bc5ad86450d2e))))) (q (q (q (q (w 0x1fcc1d288bb09ba 0x2cc46288431192 0x14f40e386fb117e 0x23043dd85ff0b92) (w 0x117403e801d08c6 0x3469042018236 0x184422d850f105a 0x17243dd82010f52)) (q (w 0x46c22e84631182 0x46e03e801d117e 0xb4414783510ec5 0x3a544ce8e530be2) (w 0x290c3db877109ba 0x231449a8d790f62 0x11dc36980c51946 0x2cc44388bd0ab6))) (q (q (w 0x22ec015819f117e 0x84062419f8976 0x860cf802b08ee 0x592015c7d91121) (w 0xe5c216404d809a 0x6440ca888c833f 0xa3e16482b08403 0x2632225c4d50cc1)) (q (w 0x122e13684630c02 0x18044cb8a050cf5 0x141e4f788048977 0x1afa29eccf31139) (w 0x7f4477458593f6 0x163e50685428b1b 0x1eaa0dec2230379 0x7dc41b425f84be)))) (q (q (q (w 0x151c00e459190de 0x1404087845d0a9a 0x6c1b183428bb3 0x17b63d185d88bbf) (w 0x88c3c180730381 0x88e20b803c80e7 0x2c0a2814900e6 0x2fb400d40738832)) (q (w 0x1cc20c83f91956 0x5264f7869c80e7 0x6ea039c18b00e5 0x4dc12943f98316) (w 0x116e4f7845a8c0b 0x26fa30fc9ef12e9 0x27bc56d462793de 0x1a464f78aaa8caf))) (q (q (w 0x295a34ec9ef1561 0x27bc56046a593de 0x1b164f78ab28d73 0x5238ec9ef1611) (w 0x27bc009401593de 0x3e4f7800e8027 0x328a392c9ef1891 0x27bc618476393de)) (q (w 0x1e0e4f787ce8efb 0x313a3d3c9ef0fd1 0x27bc40447b193de 0x1f664f787fe8f9f) (w 0x36523f4c9ef1005 0x27bc6d847f393de 0x1ff64f78aa88ff3 0x3a2a386c9ef0e19)))))))) (q (q (q (q (q (q (q (w 0x27bc6c947ff93de 0x13b64f784ec9007 0x2292402c9ef10b5 0x27bc1dc480993de) (w 0x1c2e4f7870a8773 0x3822145c9ef0515 0x27bc040480f93de 0x18264f786088103)) (q (w 0x5722e8c9ef0ba1 0x27bc279415d93de 0xa0e4f7828289e7 0xc9242dc9ef20e5) (w 0x27bc086432593de 0xeae4f783aa821b 0x11421bac9ef06e9 0x27bc1a9445193de))) (q (q (w 0x19de4f7867686a7 0x3de2144c9ef0511 0x27bc2f1488393de 0x1abe4f786ae8bc7) (w 0x982444c9ef171d 0x27bc214426193de 0x13a64f784e88853 0x2e241ec9ef1079)) (q (w 0x27bc16c40b993de 0xde64f7837885b3 0x8d2291c9ef0a45 0x45c088423593de) (w 0x225e4b08b5c8223 0x12d40a8848102a5 0x23d40918a9a8903 0x22fe20b824e914b)))) (q (q (q (w 0x38fc46ac41f10e5 0x17d434585a4925f 0x281405882f104ca 0x110c4398e3f0f26) (w 0x1c2c40d4931888a 0x24c417a83010cea 0x107c1f283d91a86 0x5a43e7861311c2)) (q (w 0xaf400d80c50676 0x6fa15ec8bf0c56 0xfac8264675830e 0x3cf245fc19f0f9f) (w 0xaf447e85c902d2 0x982498c6d30792 0x200a130c5c90f52 0x192453a81311762))) (q (q (w 0xbd41cb842a8263 0x231c74d890307d6 0x4c45478e072136 0x5a4324893b0ec6) (w 0x38fc3c9877104c2 0x1114221841711c2 0xaf447e8931119a 0x986608845a8263)) (q (w 0x2a6c038c0710f41 0x110c09888f50246 0x1ea422d4131888a 0x24c420f88cc857b) (w 0x240a098c13110e6 0xabc53e49318062 0xbb432482f50ce2 0x233401883d11206))))) (q (q (q (q (w 0x1114221892e8ce3 0xdec33887c90f22 0x28143e187ef0eb2 0x110c22485eb0f96) (w 0x19c609888fb04da 0x1f243c88445125d 0x110c224826d0bd6 0x24c2497c13111f6)) (q (w 0x310440d4931872e 0x133426984d50146 0x24c447084450886 0x9b42f587c90f22) (w 0x11242218671125e 0x93a098c13111f6 0x4c609888fd125e 0x3141ec88b90dbd))) (q (q (w 0x29aa2f5c62b0036 0x2352338c4490886 0xc0c178837f039a 0x24be1cb813111fe) (w 0x206c47b85071075 0x24c60fc81fd03ea 0x7f440d837511ed 0x2384439870503f2)) (q (w 0x10c4323876c86eb 0x4c447f83031262 0x240c1cb88d50c8f 0x1876405861c8e0b) (w 0x23da46ac76711aa 0x17fc1d2866709ba 0x24d649d89c108b6 0x24d447a81231451)))) (q (q (q (w 0xe341f5883b153a 0x24c4323842f16d6 0x23fc18184450886 0x18743ed87670262) (w 0x1c1420f88e110e6 0x1684425461d91c2 0x17241f283e70d2a 0x264441988f48c8f)) (q (w 0x111c22186470162 0x17ac47e887306ea 0x3382323c41f0c3a 0x10bc1c78393058a) (w 0x28144cb83750862 0x23ec33887cb0ee2 0x224c47c841f0c8e 0x238418183c9000a))) (q (q (w 0xdd62f5813111fe 0x28143ac892f1339 0x9b45a287cb0ee2 0x4c447f84490886) (w 0x25bc35d4647872e 0x1bac2ff83570cc6 0x23e413282671156 0x1c1609888ff1126)) (q (w 0xfc148829501ad 0x2f42ff881b1156 0x290c332866309aa 0x24bc17887550132) (w 0x4c447f830306e6 0x1d7c32281e90b92 0x112148c64711f6 0x275c3ed837b135a)))))) (q (q (q (q (q (w 0x1c14148873d12ee 0x1d7c15886450e66 0x224c47c82a5058a 0xc0c1e48007000a) (w 0x23ec1cb813111fe 0x3bca002c8fd0c8e 0x22ac01f883b0526 0x1af42ff855b029a)) (q (w 0xca434786970d76 0xdcc1bf837b021e 0x275c4b381e90b92 0x198c54486ba800f) (w 0x1c13288ab0bfe 0x1cf44bb89670fb6 0x20ea022c13111fe 0xca40b6837d029a))) (q (q (w 0x156c42c868f0bb2 0x1e7c35d86bf0d2e 0x17241b9896713ae 0x35c40d414d83d2) (w 0x1f7433384d5017a 0x17fc150829d029a 0x12dc4558df30c5e 0xbb417782650132)) (q (w 0x23fc1818005008a 0x23ec2e483970262 0x7a447e89030c8e 0x17fc150814c800b) (w 0x99425b88ab0c5e 0x14215876b000e 0xe5c09888ff0606 0x240c32388fb0b92)))) (q (q (q (w 0x2354218400591fa 0xdd44818397000a 0x4c447f88e10606 0x23da002c61d0bd6) (w 0x1e26a881b1bd2 0x1a002c4170009 0x254426688730146 0x1e44003ce3f09a6)) (q (w 0x172447d86710f92 0xdcc222844309ee 0x93c47e813111fe 0x1446686d3000a) (w 0x20ec7fd88f6808b 0x69c2ad856310e6 0x111c2218541114a 0x1e3c00340bd91ea))) (q (q (w 0xc448180bd0f42 0x23fc2228443008a 0x132a002c0050262 0x12e2003c4470886) (w 0x116a022cb550d22 0x1d9413b8c110d4e 0x1f4442c8b551fc2 0x2f600288b70b92)) (q (w 0x116c098c4a51919 0x1d9413b8c11083a 0x1445b85c90fa2 0x172405e850f181e) (w 0x5361e4824e817b 0x534127c41d1199 0x53647e8005116e 0x108443940bd817a))))) (q (q (q (q (w 0x2d143e487911c7e 0x23ec22484450886 0x240a148c005116e 0x22dc05e82910a52) (w 0x14a445b40bd800a 0x2b644444291800a 0x1b0476c82f502e2 0x1445b841911c2)) (q (w 0x19243cb89310162 0x1074466841911c2 0x2f447f842110e6 0x2f60a68005116e) (w 0x22c20a6c50f0d45 0x111422181710162 0x1064470887303fa 0x2f447b8005116e))) (q (q (w 0x1445b84211066 0x1421088b685db 0x110c038800686eb 0x21cc17688f5088a) (w 0x1e05e88f706ea 0x1e00382911205 0x1445b86d3049d 0xa2c27e4005800e)) (q (w 0x2b2428380950b82 0x2563788466800f 0x1b8a05ec70b0ce5 0x25940ea424f8a66) (w 0x1cb439987308523 0xb141ce839f0dd6 0x40cc4ce8e5305e2 0x3c3c469888b0606)))) (q (q (q (w 0xdd6565842e85db 0x38cc24e82d71b2d 0x19cc26a8bb1115a 0xdd417a86e11d36) (w 0x1d9c17688db0c92 0x75438d87170e7e 0xc477c8f9d1e1e 0xdcc36986d1038e)) (q (w 0xb5e06285e10832 0x259c4eb8c270d75 0x7d41ca89ec85db 0x110e252845a86f7) (w 0x7d41fb89571ca9 0x2ccc06586a4888b 0x112628a85a4888f 0x25ec2db867d0e9d))) (q (q (w 0x119e1cd811303ee 0x1f5a265c3e70b4d 0x21ea294c94d1cf2 0x205c4ce821d06e2) (w 0x3be44de80a31f2e 0x7a416789af1a66 0x79c210845b0836 0x1b4406282d515b2)) (q (w 0x234c0188f9d0a76 0x107c369803d10aa 0x1732299c0050132 0x3143f385e3183a) (w 0xdc44ce45d98062 0x3e74368887b040a 0x1b4c42a88d30062 0x414a2f5c0051df2))))))) (q (q (q (q (q (q (w 0x17647cb85eb06aa 0x106c16780a3102e 0x71c29d80c51b9e 0x14cc100803d0062) (w 0x672051c6d3083e 0x3c3a0cec5a719f6 0x176605185338da6 0x2a9c1ee8eb508b5)) (q (w 0x22022f5c5530b4a 0x2c44f0887d1bf2 0x1fac32286350be6 0x187c39285491492) (w 0x314252855b06aa 0x17ce05887aa8a93 0x26f42a4855708d6 0x17ac35289af1a66))) (q (q (w 0x176405184171fbe 0x8da2a4c0c5094a 0x351c2f5cff5082e 0x2c41a3461d8132) (w 0x191e11b8ff4868f 0x190a331c65712e2 0x176406285490996 0x167c02586628997)) (q (w 0x195c34887250a12 0x17342378c1d0ab2 0x386420b8c670996 0x17642a480a31a8e) (w 0x2a042f980c50132 0x28e05185d90a92 0xd1e1a380b10ec1 0x132e20f8fdf0be5)))) (q (q (q (w 0x1692233c57508cd 0x1b4c446851501ea 0xd1a265c0a30996 0x124c2488e610d9a) (w 0x187411b84f9019e 0x25c6a380991c9a 0x36421a3d00b1abe 0xd542de87f30a12)) (q (w 0xd8c1a24549801a 0xd1e57883468b3f 0x4fc01d802f09f2 0x28c2658137031a) (w 0x2ec418d800e89f3 0x105c11b80cf09f2 0x4dc04c8d470a92 0x28c0a1813f005e))) (q (q (w 0x63404b80c50996 0x6342f580c518c2 0x4dc04c8d470a92 0x28c0a1813f005e) (w 0x31211bc0c50996 0xf9c11b84f99282 0x191c3858346846f 0x351c09b803b005e)) (q (w 0x116c04c80a3027e 0x31411b8ad905aa 0x100c20284170996 0xd1e3f985bc805f) (w 0xb5409f8d47005e 0x8dc2d2854b0996 0x167c1f4402f8146 0x169c01786e117d2))))) (q (q (q (q (w 0x8dc0518143001a 0xccc356402f8996 0x8de0028e170de2 0x119e0028ebb08cd) (w 0x119c4688355068d 0x116c40b8475046e 0xb5456c80a1014e 0x11dc4378f6510aa)) (q (w 0x222c469803d1bb2 0x4dc01780311f3a 0x132c00c8143027e 0xbe36980c50146) (w 0xbc0628beb0a65 0xbe062802f1812 0x6ba051c50d0201 0x325c1c08e4300c2))) (q (q (w 0x1438f8759167e 0x6be6268b468203 0x20e440c81f310e1 0x196c41441f38e8e) (w 0x2bbc348423790ba 0x116289804488cf 0x172445582af0d1d 0xdfc19482650036)) (q (w 0xabe4eb896706fa 0x156407d846f1fb5 0x132e00d85131066 0x143622d835317a1) (w 0x11bc299c5130ab1 0x143428585528a93 0x9142c5450b86a6 0x142c68188311066)))) (q (q (q (w 0x1b9a122c5c90a92 0x142e00280af0152 0x3302286c41f1101 0x10744624215842a) (w 0x904713889e8a97 0x162450b459f8476 0x354c27345d9825a 0x251c07583a11216)) (q (w 0x23bc44081f50062 0x50440e810f083a 0x4e609c88490832 0x4e42f5c41d1f2d) (w 0x6c19e8f3a8273 0x18d43cb433d818a 0x168c252845b0fea 0x10747a588e9154e))) (q (q (w 0x4e62f5833d0272 0xdea2f5c46f096d 0xec2f5437b8226 0xd5c0ab45498a92) (w 0x66c3de435785ee 0x6647cb45eb8332 0x18762eb801a8be7 0x672323c17105ad)) (q (w 0x3bbc1d988b1093a 0x5c40088139121e 0x23bc27d88810332 0x196e0c381910832) (w 0x252331c0f50b2d 0x1e7c77780a7015a 0x243c0918b3f0e32 0x5c445380db0cc6)))))) (q (q (q (q (q (w 0x196c46281911102 0x243a04ac0050be6 0x3d404a86c90b2e 0x231449c81911102) (w 0x209a04ac5f30cb6 0x7c40f6891d0a0e 0x3d643188811ee6 0x18740c38191012a)) (q (w 0x2560cc8f9701f6 0x187628c85f38b4a 0x3bba07fc0ff0be5 0x18d4514845d1a42) (w 0x342d386db093a 0x22044628123012a 0x1454487841f083a 0x3d232dc701151a))) (q (q (w 0x196e32d841f1722 0x107c0f481bf01e9 0x35ac31d85a68cc7 0x29c43808265205e) (w 0x48c54680f30cc6 0x3420e88c5121e 0x220405883e9054a 0x112404a80ff083e)) (q (w 0x11142a54095812a 0x1f7c22d80591092 0x23bc496841f1102 0xfec20183ff0d66) (w 0xfac30e87010cb6 0x17cc2888515012a 0x140218e8e812b 0x187404a8f968087)))) (q (q (q (w 0x3ce09d8244812b 0x325a07fc26d0221 0x154a09dc19f12ae 0x1400443fb825a) (w 0x152e00286ee8013 0x16c22f9c0050de1 0x143bc45b1800a 0x18ee0028a108c3b)) (q (w 0x1b9a32dc0050efd 0x146774663800a 0x19ce0028bda8ce3 0x3912041c0050105) (w 0x1407246a3800a 0x1a960028e9681cb 0x3b1a371c0051d01 0x1475d46e7800a))) (q (q (w 0x5f6002817c8ddf 0x3b92378c0050e91 0x141464705800a 0xa60028028851b) (w 0x140a024c0050091 0x146694503800a 0x1be002806e8e63 0xdc2239c00508e5)) (q (w 0x1423c4371800a 0x16002848088f3 0x16da240c5eb1065 0x1c3c3d681510356) (w 0x403c63e87190e2e 0x5460fe83950226 0x156422e83b32131 0x218c0a88849026e))))) (q (q (q (q (w 0x7f44198171031a 0x247420b88ef038e 0x1074462880d0ab6 0x546240850d0a26) (w 0x251c53382af0b95 0x148c2c088c5008a 0x20342fb81430e32 0x20cc0b885eb03a6)) (q (w 0x218c20b88ef03de 0x43c28981511772 0x4fc0c785a48357 0x63e28981ab1102) (w 0x148c23780450b95 0x63c24088e90ab2 0x4820a8c51302a2 0x440394121838e))) (q (q (w 0x48609083c080e7 0x1d2037c5d300dd 0x7dc36b4075838e 0x6ae2b2825a831f) (w 0x21fc412860711d9 0x26940cb853484b7 0x48c82f8b3e832f 0x1206331863a8783)) (q (w 0x742286c0470641 0x1a5c4f241d18602 0x1af433f837c8a47 0x3f9c41b4581872e) (w 0x141c7c045eb90de 0x1ffc42442db85b6 0x2dc0fe81f5123a 0x2de477888109f6)))) (q (q (q (w 0x1d9c4fc8b810a85 0x17de33186ea89f7 0x852303c5c91059 0x163444042158252) (w 0x232c0fe886e8b1b 0x22c20981c48cff 0x3c670380f08daf 0x26123a3c4dd2129)) (q (w 0x1f6c33047498ac6 0x212477781a68e9f 0xcc619888c48eab 0x35e41a8848317f5) (w 0x1d9c3d6842f0862 0xe6c0898b1e8ec3 0x1de65d88cac8ecb 0xd9a3bfc31b1d95))) (q (q (w 0x116a3ebc137008e 0x3bf443747eb8212 0x88e1118f228feb 0x3c3444c863509ed) (w 0x7dc11186e1082e 0x106c791840f0832 0x88e1e4803c83ef 0x7de2d981f70ad9)) (q (w 0x3e9a2b6c1df107d 0x13da3ffc1f7082e 0x88c20788991396 0x2342111c4190792) (w 0x7dc3ff8223082e 0x172401f41f78292 0x7a423385be8447 0x48620d81f70242))))))))) (q (q (q (q (q (q (q (q (w 0x48458a82d91a59 0x7a47fc81218836 0x4dc039825083ef 0x187c25f85a684a3) (w 0x6d40b681b902be 0xeec1b5825102ca 0x48418b848700a6 0x1b5c00a415f83d2)) (q (w 0x58480241658206 0x5860458253038a 0x1064703803d09ed 0x11041da815f0373) (w 0xdae09081e9081e 0x94c02381611901 0x5840c581c082c3 0x1104090836b0116))) (q (q (w 0x19d20b0c1e9081e 0x48420781610206 0x2cc20b0c41703d2 0x41c33a436b826e) (w 0x95404383f888cf 0xed4083836b08ce 0x7a409084170372 0x103c0b0831102be)) (q (w 0x359c0f8866882bf 0x3ec42a941619dd6 0x1ff46bd41b9a002 0x154c0b1c61f02c6) (w 0x110409683c50a2e 0x95609081e90622 0xba4244865908b5 0x56c0448a5101b2)))) (q (q (q (w 0x2ccc2a9854f04a6 0xf1417f81630a26 0x110420b83830242 0x58412a81e90622) (w 0x4840fb815f090e 0x23a40968db48113 0x11040b186d30a26 0x7a420b87f50622)) (q (w 0x57c090848702c2 0x2260fb808910ee 0x103404440d98866 0x58e2c484a682b7) (w 0x5bc17f81051955 0x82c7864105987a 0x14c20c81050c3e 0x57c0f48d67082e))) (q (q (w 0x48406c815b0112 0x21dc36987f481b3 0x3640af81f7082e 0x3cf479285cc81b3) (w 0x57c1e280d88417 0x24a448d425383ee 0x9fc0058d8e84ab 0x9fe31182a31d8a)) (q (w 0xa8e32785c90d9d 0x161c30f827f1f4e 0x584029810502c6 0x4840af82530832) (w 0x7dc21a843303d2 0xba6044840d0112 0x187c13f82a304e5 0xeec08281630b0e))))) (q (q (q (q (w 0x10340b0831700a6 0x10640f482e903e2 0x2240fb815f0242 0x36620b825301b2) (w 0xeec512861f0209 0x105c0ad816100a6 0x22412980d9063a 0x57c090841903d2)) (q (w 0x16246d2408983ee 0x2241e280de81b3 0x37a082c1f702be 0x105c0448105112a) (w 0x266c01e80de8113 0x4160fb8089082e 0x4dc304804d001d 0x4b4039825e809b))) (q (q (w 0x7dc044899b0242 0x62c0c3825e82b7 0x336c2d3415f9336 0x102c026815f037a) (w 0x2244cd812103d2 0x116a0b1c10503ee 0x59c02780330aa2 0x4dc02680910c3e)) (q (w 0x58c0df81c502be 0x2244cd812103d2 0x97a026c10503ee 0x116a009c00f0026) (w 0x9445e3409188d2 0x57e2c48c57077e 0x5b42ab803300b5 0xcc03986048067)))) (q (q (q (w 0xefc62b815f0026 0x40c08281e90b12 0x2244cd8121009a 0x4dc0ad401383ee) (w 0x117429940338242 0x1ce30f88e880b7 0x1b7c359801b1bb6 0xd0c01980130212)) (q (w 0x1340818419082e 0x2244cd840f020a 0x4e20d812103ee 0x324019c03d1065) (w 0xe40f2841f19ce 0xe609f8013016a 0x23ac41182111231 0x4c0c180c8809b))) (q (q (w 0x7a409f803903ce 0x3262c18ffa8113 0x6cc05c803114a5 0xb8c0b681b90992) (w 0x79c0068013177e 0x107c0648089008e 0x7a409f80390842 0x35c26380ce801b)) (q (w 0xc8410188988173 0x11c20f800d0c3e 0x7a401c80c90112 0xe612284ca801b) (w 0x8340f483550b7d 0x3405a80c50026 0x32627685c08113 0x3fac40c81ff10ad)))))) (q (q (q (q (q (w 0x4c10681df0306 0x4fc04481e7001a 0x60c1db40cf83d2 0x79c06780c98192) (w 0x4fc00981e90112 0x3240f34089801a 0x4fc00981e9016a 0x12fc44c40c9801a)) (q (w 0x4fc3be89af09fa 0x4c006820d0112 0x8342e080c903d2 0x4c0f4800d0192) (w 0x2694286861e801b 0x7a444c8b351492 0x76c406800d0026 0x1d6c0c6803d0113))) (q (q (w 0x326009800d166a 0x4c00684050eb5 0x23406481c1007a 0x1d6c04481e90c3e) (w 0x3459a8a49134a 0x11ac52c40898026 0x234045845b001e 0x32480280d08193)) (q (w 0x1f5c0b3816d0212 0x269409b80470112 0x7a459a8a490eb6 0x2462044c00d0026) (w 0x1b5433f40c98f32 0x2342067d0091f4e 0x5240f941058cfe 0x56e8058a490243)))) (q (q (q (w 0x7a40f98ff91349 0x402a0afc00d0026 0x57c0238a490292 0x402a0afc00d0026) (w 0x3fe400680130242 0xb746f0412183d2 0x1f5c0b68299001e 0x4014065845b0172)) (q (w 0x57c09b81670212 0x2694044875b1492 0x3409081e90026 0x15f44f889588213) (w 0x2240908a490212 0x29220afc013001a 0x4c006812117e2 0x187c101851282c7))) (q (q (w 0x340908a490212 0x38640af81630026 0x4242be89f10eb6 0x3404481211492) (w 0x145462c400d8026 0x1122044c0130eb6 0x1b4c27b41098322 0x65421082010492)) (q (w 0x486084800d0b4a 0x144c00686d30401 0x4860f486270242 0xae0c1802b0dd1) (w 0x21ba0afcaa708b5 0x11420b1c85503de 0x7e4448416783d2 0x247200bc7ab002e))))) (q (q (q (q (w 0x17bc47941878b1a 0x56e009815a8323 0x18045928d9911c9 0x6ce0968596832b) (w 0xca0dcc12102b5 0x56c0dc83b70306 0x219401540338026 0x3400981091066)) (q (w 0xf436982048057 0xae09080130056 0x3be2019c6250065 0x42601e86d302c6) (w 0x22480480eb0a79 0x1c4401981050daa 0x34009802b0212 0x1d6c0c688328057))) (q (q (w 0x6ea019c02b0026 0xfa2044c10707fa 0x41620e80eb868a 0x10ec29e81890566) (w 0x7a412e808b0802 0x1d6c524802b001a 0x22e0198013134a 0x7a401580890209)) (q (w 0x6240088033080a 0xac0098a490eb6 0x4415c80c48023 0x33d2008c0330056) (w 0x7a4008853d030a 0x1d6c524802b001a 0xce405140118026 0x1d74029845b002a)))) (q (q (q (w 0xde40c2812d0206 0x21c046853d0c3e 0x1d6c4d2808b0022 0x3400981e91492) (w 0x1c440b3800d8056 0x216c29a40118026 0x7a4015800d0022 0x36015841f0026)) (q (w 0x1e52008c29d0171 0x1fec2ef40138c9e 0x106c20b8255002b 0xae06285b30832) (w 0x314210841f0029 0x23b4804820910c2 0x128a015c5b30056 0x13da019c0090f0e))) (q (q (w 0x172c0628419082e 0xe409685de80a7 0x105c02980c50832 0x105c20c801480a7) (w 0x327c2ef4087818a 0x1e7c2a185010036 0x21c4308b130e32 0x2434091841711b2)) (q (w 0x21fc20c88c300a6 0xd44a140878836 0x2434043855b0ac6 0x2c7a029c0c500a6) (w 0x21e089839b0956 0x16ec2db801f0009 0x275c3d6815306fe 0xe6c38c87170e1e))))))) (q (q (q (q (q (q (w 0x21c0bd83f70aea 0x250c01589271146 0x230c43f81130fa6 0x1ac402988470832) (w 0x31406f40058836 0xae29b816a803f 0x2e5c1c083290d09 0x94438405384da)) (q (w 0x13545b9402591ca 0x2261f7842e810f 0x1cea045c5031609 0x16042a1408d89aa) (w 0x28e4b389d70f3e 0x2e611e823b05e5 0x41635484111b79 0x241a083c1230235))) (q (q (w 0x486217842d061e 0x41a2009c0130f61 0x325a0a9c4df0e92 0x17cc3e0415b8e96) (w 0x15ac32d416384c6 0x31b446e8e0682cf 0x5ee3098bde82d7 0x61663688dd1ac5)) (q (w 0x199a0c4cc6d1ad1 0x17020dcc4dd0ec2 0x1fac31441bb8fe6 0xd4c2e488ab1822) (w 0x407c504845a837b 0x1bfc3ce41c18fda 0x40b2076c64901da 0x5c40e080ed1762)))) (q (q (q (w 0x358a0e2c6d305ae 0x5a45d8902d1d36 0x3b40e288b303b7 0x6a402441c58da6) (w 0x236c16b803d10aa 0xaa2024c8d31116 0x77e3b78371139e 0xf442a80491ca6)) (q (w 0x137446f88d30c56 0x77a024c8db11a2 0x2b45c541df89ba 0x2c6435286630f6e) (w 0x6a60d4817502e6 0x276459185710ddd 0x127c2b8816683cb 0x1a9405388ad161e))) (q (q (w 0xc2437581a903ca 0x10c41fa83f3061a 0xf442a81df033e 0x18ac02488b3059e) (w 0x137446f888b11a6 0x1260e288db11a2 0x122053c7db0371 0x59e11a80498da6)) (q (w 0xa3424e87931ab1 0x3c3c03bc30300ee 0x137444588d3038e 0x23440b388db0353) (w 0x6c20e2c0490b92 0x1da0f2cbbd0a4e 0x24cc457894709ba 0x1ebc40440778162))))) (q (q (q (q (w 0x645f6824283df 0x354c3718221037a 0x229c2e48b17038e 0x1eb40f289dc83ef) (w 0x1c5c26d84d712ce 0x7dc0ea8b0f0e32 0x212467887090f9a 0x2c42f083a1073a)) (q (w 0xd4c0f790a90ac6 0x24ac45385c9162e 0x2b920f2c2f705fa 0x354c3ec8c1117da) (w 0x172458b87d102e2 0x10b41f6815683ef 0x136c4b387670d7e 0x75458787190e2e))) (q (q (w 0x2a7c17b81e503ee 0x158c06686c1114e 0x2c5c1a981ef2152 0x17243e885e1038e) (w 0x1242e480770162 0x29a0abc167038a 0x1da044c7670112 0x140412540778b92)) (q (w 0x158c04a83070c0e 0x7962e484f72152 0x13742c78b831645 0x42a403b856303ca) (w 0x42a408385c909ee 0x17240b3815709ee 0x33448e40498092 0x1260e2804902ce)))) (q (q (q (w 0x162c07b8a6f1065 0x1de2e482450a92 0x3be207bc6490f39 0x59e11a81578092) (w 0x281425b82651d49 0x2c3c3db845d07aa 0x42a42b182a917de 0x232c0e380771abe)) (q (w 0x23bc4728e9911e6 0x1260ab804902ce 0x55e3fc85090b45 0x192c3bb864d0575) (w 0x169c62986b90f52 0x55c1d585790d22 0x312c369888c82af 0x129425486911f6a))) (q (q (w 0x191c2d3415782ae 0x9241218df282cf 0x1a447da8c4b1e36 0x55c0b384a50952) (w 0x5c46b041578092 0x3de16b80f714fa 0x135441b871d0b79 0x1e4c3d284cf214a)) (q (w 0x169428083030e62 0x236c05882d702e2 0x3e743ef88d31116 0x1240ab90a901ee) (w 0x108c3698167093a 0x337c57840f7838e 0x169434e87a70952 0xd542de82d50b4e)))))) (q (q (q (q (q (w 0x143c26a84d882af 0x2c43fc85bd0f16 0x12407b80770852 0x388c81a8dd882cf) (w 0x124c2d487d909fa 0x2c5c1a985bd169a 0x59c0e2c0770b92 0x59e07b81c70092)) (q (w 0x1e2c28785d70c0d 0x16f42498b4c83cb 0x172458b835308b6 0x67c157876a83df) (w 0x7fe0f281ee83ef 0x59c2e4820189ee 0x3de77c804901ee 0x71c02482350389))) (q (q (w 0x3dc2e4820101ee 0x71c08440498092 0xf43ad40f78092 0x6f20b3c049038e) (w 0x8062e48277162e 0x337c13a88211de1 0x2c5c1a981bd204a 0x80610086070b92)) (q (w 0x1fec44e8047046a 0x1d6c52481e917da 0x1240fe81c7134a 0x11940cb416782ce) (w 0x17e20cbc1e9038e 0x71c0248167007a 0x71400681fe8413 0x1240b381c5832e)))) (q (q (q (w 0x8d20b3c209038e 0x33cc023820101ee 0x1c440f48bed0ff6 0x23940e389a51492) (w 0x59e07b81670092 0x1240b380f70389 0x6c44684049838e 0x6c452e40f791be)) (q (w 0x174c2ea8b2482cf 0x80602480c4838b 0x37f2104c0491e15 0xcdc19f8db50d12) (w 0x12410081c70036 0x1e4c26f8c8e8443 0xbd4816828d08b2 0x184c0bd845d064a))) (q (q (w 0x237440381850162 0x884468888b11a6 0x42520c2c0490402 0x8860e385131e1e) (w 0x1edc05883030519 0x137411090a90552 0x222c468818511b6 0x616104820111a6)) (q (w 0x28943a9880708b5 0x5dc1f882f504b6 0x12413986d50d82 0xc940bd4209838e) (w 0x1b0477f82f50c26 0x31b4024880711ba 0x5ee10081850412 0x3b7c12382490b15))))) (q (q (q (q (w 0xcf2104c5130ff6 0x5ec0c28049019a 0x33e02481c7019e 0x42a208fc11f03ad) (w 0x71c211417b9066 0x242445340cf819e 0x33c15f41858476 0x19143ce40cf8092)) (q (w 0xd641e3838a8443 0x36d45758415027a 0x82454786e10b06 0x2e2476f8b3b0b7a) (w 0x144c41e883315ee 0x16742838b7c827b 0x6c1c3829f08b6 0x71c09e86b90ff2))) (q (q (w 0x8040678049100e 0x2a7c28388488487 0x4ac5cc424b8606 0x133a128c5eb06ba) (w 0x11642708b750c5a 0x1e4c3f282510a0e 0xc0c44588d90e62 0x84c19e80b1019a)) (q (w 0x4f485482431e16 0x71c10080cf0092 0x383209ec049057e 0x16fc31387c50316) (w 0x1240e387110b82 0x4f400681e9019e 0x6d44e6800e8403 0x131400b86e10826)))) (q (q (q (w 0x1fcc22d859d0316 0x2b242df88dd0c4e 0x1fec00681e90b82 0x4f410088070e22) (w 0x17f40678049038e 0x17343f340178092 0x4f60628017019f 0x4f446d85cd0351)) (q (w 0x31443d86d3002e 0x199c168807e827b 0xe741cf84271afa 0x1914225407f8c02) (w 0x2ab448284148317 0x25aa0d4cbb1209a 0x3e5c30086d30256 0x80636f86971f26))) (q (q (w 0x1f940d28707017d 0xc3c6a482ab0142 0x804283881709c2 0x21541f586e10c8a) (w 0x3e5c30086d3007a 0x62c2de40bf9f26 0x1afc34b855b0db6 0x1db44b38a431c22)) (q (w 0x62e300842d0ed6 0x205c23987e51a91 0x4ac1d085070496 0x3e5c30080bf0316) (w 0x3e4c469888b0352 0x3e7406286d3007a 0x2fe77c813d002e 0x1b7a095c4570985)))))))) (q (q (q (q (q (q (w 0x3061f586e10182 0x172a09ec2290375 0x69603e84f7117e 0xc0c72087310f25) (w 0x3f20ddc88b11a6 0x5c441942018286 0x12740388b3c8427 0x158c2d285a70a02)) (q (w 0x84c854846302e2 0x11cc3c9407191ae 0x8bc24e88171c7e 0x234404985a704a2) (w 0x234c0b881c700e2 0x84c85484631116 0x5c46b80bf11be 0x2fbc0e78b0480e3))) (q (q (w 0x6ea117c56309ba 0x1c446d85a7093a 0x84c85488d702e2 0x37da038c017017e) (w 0x169463686db0d0e 0x197478588671c9e 0x298c0e784fa8377 0x1f62121c171085e)) (q (w 0x101a128cad9203e 0x94400d85a50d12 0x20cc854824305ea 0x5c407e800b0762) (w 0x3bda121c3d5079e 0x192453e86e10d0e 0x1bcc737845884a3 0x16941288fa710c2)))) (q (q (q (w 0x1b540b881bb0486 0x6ee1ea83cf02ee 0x163a121c0cd128d 0x73e67e84dd039e) (w 0x12740e782eb1271 0x42a42d285a70a02 0x5c407e88330762 0x94e0668938839f)) (q (w 0x3a448e81150495 0x127412980cd0d82 0x169428985a72152 0x6ec0b88243039e) (w 0x3a603880bf002e 0x2a1c0bdc12302f5 0x177a0ddc85110a6 0x73e2d287fb04a2))) (q (q (w 0x1e84490878f16bd 0x118c41585470a0e 0x3344091884d13b6 0x127449e89471192) (w 0x94e6f282a88487 0x27e43b887ad033e 0x9562b1809d0f4a 0x41c20480c71175)) (q (w 0x42a412182550bbe 0x169c41987fb0a02 0x3a40dd85a5039e 0x1c40bb83d3079e) (w 0x2fc00b81c702e2 0x2114283882280e3 0x12342c940e99232 0x4e20ddc649137a))))) (q (q (q (q (w 0x28042734139819a 0x19246118592839f 0x90c26a90948487 0x1a5476f824684ab) (w 0x18d4127815e848f 0x172c2d183eb094a 0x1f427b88e9033e 0x50c123424f8a26)) (q (w 0x42620a1c5cb0a26 0x50c123c55908ba 0x50e28980b104aa 0x1d1c46881491b69) (w 0x1c6c5218e91102e 0x180478781c703aa 0x144c278814311b6 0x50e46b88df038e))) (q (q (w 0x49c32082f5075d 0x2c2c2f241498c92 0x236431986311362 0x1e3c64784d50292) (w 0x1c6438d849d154a 0x118c05881d51162 0x52646b81432152 0x18c413187810e51)) (q (w 0x22c438c8aa50ea2 0x118c0a48f0f03aa 0x237c46b81432152 0x9547854143838e) (w 0x95628982548293 0x8062898201048d 0x8047d386f31b69 0x9543608301104a)))) (q (q (q (w 0x144c36a81c70292 0x168a0a4c0b109e2 0x2f435c8d1304a2 0x19243cb901f024e) (w 0x182c1e6842e824f 0x39045d68b3c8403 0x20947858f3f05b6 0x80417a8301024e)) (q (w 0x1c5c3cf878f0ece 0x5c0ea87190e36 0x2c485480bf0daa 0x2fc03881430292) (w 0x89c4a34149802e 0x15041258f9a844f 0x12742d18501214a 0x3341008eef1ab6))) (q (q (w 0x1e7c09c90a9044e 0x1d9c38d878f0e32 0x50c05881d50e2e 0x2fc03880170292) (w 0xec47ec8b3c819b 0x1b24854413981fa 0x5c49e80bf04aa 0x2c406688c91e16)) (q (w 0x22ec06381a88287 0x22fc08388c109de 0x69485487190f3e 0x5c05f87170ece) (w 0xd9412141498bfa 0x50c0a4866c834b 0x12e20a1c0cd00e2 0x187a0a4cd790ab6)))))) (q (q (q (q (q (w 0x23a4426820196aa 0x1c7c0e9810f0226 0x251c49081490f6e 0x236a113c0450a26) (w 0x43c0e788d10292 0x1143b387ad049e 0x116a123c07d072e 0x168c25286350f2e)) (q (w 0x1c5c0e9810f154e 0x1f427b8227048e 0x13741c242278a26 0x141c490816708be) (w 0x2ca45508e770a3e 0x118c0e786990782 0x24f446f89471192 0x50c06680171266))) (q (q (w 0x1c5c3d6871b0f1e 0x24e20b3c07103a6 0x91e2b184ef1af2 0x234445d8961039d) (w 0x3042838120849f 0x30646088c5106a 0x236c3a6834d0611 0x73c588843111a6)) (q (w 0x39fc0608397033e 0x167c0b38247049e 0x2a9452187670f5a 0x1c6c38b89670f3e) (w 0x42a408381d30e32 0x3340388017044e 0x3063158143017e 0xca41cb8b112151)))) (q (q (q (w 0x3c2c00d8f1509ee 0x1dc440941218b96 0x33406081208287 0x1c605f801700e2) (w 0x1e3c269849d0271 0x30638c871b0f3e 0x134c25780690065 0x1e5c3fc40339cca)) (q (w 0x33628981a480d3 0x4860b882510b49 0x7548548d6f0181 0x23ac47980b104aa) (w 0x2fc0388121002e 0x1c447281c70846 0x42a46b7822e8183 0x1d1a090c1711066))) (q (q (w 0x2fc0e385131abe 0x2c8a09cc07111de 0x42a20b3c5630a06 0x3a6409081670272) (w 0x223c05f80c111de 0x5c47588f31196 0x6a2060c07111ca 0x5c0958bb10312)) (q (w 0x48606080bf00e2 0x20e440c85691f09 0x189c42b82250452 0x2c9a09cc17102ee) (w 0x141c41c81150ad2 0x35bc09c8a2b1032 0x45646580452152 0x4e62898aa71009))))) (q (q (q (q (w 0x5c47980bf0229 0x1c409088ef0182 0x1c2a038c071057e 0x2fe3248a310f2e) (w 0x1e6c3c6879f1225 0x72c0bc86710066 0x3474684630392 0x17a409a8d3e8067)) (q (w 0xbd414c816d0162 0x156c28085a50bb6 0x11c0f485450a8e 0x32423189a51492) (w 0x3060068e8d038e 0x3043d2871f1bc5 0x1a5c3fb89828183 0x6d424e86df095a))) (q (q (w 0x3a3428085a50b46 0x19140ca4115801a 0x1e8434b8a430db6 0x156c08a8b3d1002) (w 0x73408389cd18e6 0x269452481e9021e 0x1c443fd8bed0a7a 0x347468463038e)) (q (w 0x1b6c34b8078822b 0x202c32289670fb6 0x4862668b8d0f1a 0x1fbc3308a8900f1) (w 0x151c3d089f91486 0x48424e85a30a02 0xcc08a80c109aa 0x3240068e8d08c6)))) (q (w 0x234436a889b056a 0x1fec5f6853d0032 0x19a405f891d12be 0x269438888dd18de) (w 0x7f40e381091f4e 0xcc01700e2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,128655813328993),(3,1013412731234263193),(4,1787947744971800582),(6,1761313),(7,98967590600839),(8,70427492918818678030581896),(9,1121525514395394162),(10,1053944579601178738),(11,1117019714067316767),(12,9150593972442067640351),(13,1917106),(14,14362787926),(15,15705055413),(16,119309226369078),(18,5030619481231008661753662960197696),(19,15704932439),(20,15238852603522245197855),(21,74054676404203765445607560),(22,1058451475145834560),(23,14429347855),(24,2039994),(26,16711876722),(27,9187564045975429071030),(28,127008022642802),(30,12483534963),(31,1044962122311057576),(33,24846642980784274510947335659017392610943487320078),(34,129207717519474),(36,9150643533478849101855),(38,8486511185785705512993),(40,2398324453952106733582),(41,108210298300753607003660310),(43,1121515066619011186),(44,9187428918740993122419),(45,118207567249479),(47,123709555220637),(52,1085497267669631090),(54,14094409915),(55,4132543599405718667321),(56,1116998273186660383),(57,968386080339574898),(58,68008977255345157205909527),(59,129208120172658),(62,118209714733110),(63,61146942257474661218891827075759939618),(64,1085491219684548812),(65,2028369718219765427300904573444102),(66,1121525514999611506),(67,596758430023418982762189094944),(68,68457675951880885720854169159995768864),(69,18943588268311194510422007630669299744),(70,1020135434616293555064157765657),(71,7564029863616033464461),(72,1040449725651321031),(73,16175079584),(74,16107331696),(77,124807254859944),(78,103371643899066700337438802),(81,1042382087327481035551121268758),(83,68457675951880885720854163112413380640),(89,12214255649),(91,1080969474289303585),(92,20267163662),(93,105565599809591),(94,1085497266796888209),(95,1085496714155139186),(98,1917043),(99,123707273224246),(100,8486511185786645037089),(101,118210990121095),(102,614091105937186063475258032242),(103,1085496718249115763),(105,9150296712868308394014),(106,134155653832872),(108,136903627546777),(110,7932964726946336424000),(111,12953493618),(112,3837386685927330725902),(114,6937411062853300203674309803769890),(116,1035883995830878224),(117,465521978768795551508016021619),(118,74962293205219607456120947),(119,7896026205551422775430),(120,1058456975187476648),(121,8671010164365583343730),(122,1080950782457413665),(123,871584749322702885673759096864),(124,13624639659),(126,1035928528602734689),(127,11437526317885521584153),(128,71946777681972486200700469567958466566),(130,1085496714960543858),(131,71031254910872694150127639),(132,864793393640661025),(133,36572404367797585294180384),(134,1121523865665241272),(136,11437526309087280939033),(141,71031254910872691935535127),(143,10551785325735635435527),(144,299615645498749235788178268193),(147,1085496715296243826),(149,9150670557277851033714),(152,1058470171004846218),(156,8671005666267272233074),(157,299607786041985620508739362830),(158,123709286490257),(161,15975173134247602159645),(163,64684246680384153739993227),(164,106394143064138610494939168),(166,136904366006386),(168,1080982120619196528),(169,36573585103523594035707921),(170,7084369466306188484638),(171,74962071826276875731419251),(172,123709018022039),(173,26296202859673312393682958),(174,1117016415599272051),(175,968390482211733654),(176,67706487500997274711064609),(177,34458297014635613919461382),(178,54407860709329341582041233),(180,16174653495),(181,1085492316041617522),(189,6862882412438422282263),(190,17530678889124769464139782),(191,129203287859339),(192,16711647346),(194,1360219033223643171),(195,8855446067260836151329),(197,557109591853892533395273482272),(199,436896997979709465),(200,9150449838560012861473),(201,134152633868434),(203,1085491218139586591),(206,909829389914701962),(207,11806461178467179749408),(208,1116971880478400527),(209,14094540988),(211,12618117929805699014681),(212,74962293205222905991348380),(213,463924093771833369),(215,9187523510829668024489),(216,12987052816778924843040),(217,1035946122064060530),(220,560846487607681651636061236271834883964960),(221,9150670557278186897607),(222,41210936229538909918150507829535121522),(224,9150670557274562576499),(225,2398324455051618361358),(226,202317723639905),(232,166030618214417),(237,72846451641929829500534839),(238,1116998271174115361),(239,794794079396699076218723762205),(240,1080966171660525626),(241,9150593972439249518625),(242,8671010163267883942002),(247,8671010169866833002610),(249,864778000075456545),(251,4685536234389827135951622015025174),(255,71032915311549094213107826),(256,1058465223873806489),(257,13758840947),(258,8265006138415385100321),(259,9187537018878160076914),(260,1053960520841871474),(261,72846451470793045473304691),(262,1008911879848984609),(265,14429339675),(266,5866771764703640297614),(271,9150598470542459920441),(272,136353669865581),(273,8671014676762847412338),(279,299615645240526341752062468123),(282,132506923622514),(283,616564869989672049215032983666),(284,34155733405747540530479118),(287,30238918754318),(289,74962293205222907535048912),(290,1058472920454709362),(291,7140255004016294413478007394271254),(292,124804368777350),(293,1080987609989521432),(294,130870020295329207393058848),(297,871582329921244422996807303200),(304,1040455772965273766),(305,194621209395299),(312,10847144912192706764806),(316,869298093384007814),(317,126456052383911),(318,9150666050926625734753),(321,1121520564110164082),(324,123709622001779),(325,132506251927705),(326,1072086299564922604850210136078),(327,10994750418568285085706),(328,19647110820264355939172366),(336,136355549880457),(339,10670751777),(340,12987052816778589241376),(342,9150670557277314531480),(343,127247965455200005283831830),(344,10994736881380184383498),(346,9150593972440189042721),(347,1058472916629209118),(350,1085496717980893384),(351,128655746875456),(355,24846642993039092099235815724867576661325478240270),(357,9150449851754554531870),(359,9150449853955188408377),(361,8671010163816297185394),(362,14430150810),(364,15101075613),(367,106393736979063258690617374),(368,1121528813870252205),(370,16711524466),(371,277330306866150151540777033762),(374,127243907144476693860114454),(387,9150666030035837517881),(389,12618036865013211652127),(401,5030631862445970881631764957560864),(403,123709554942107),(408,8855274924974552252467),(410,11289920815357093109778),(413,15705006261),(416,134152969150578),(417,837769598330101906),(418,819754100241612915),(419,123709555376273),(420,7870322672226120327016601966919714),(423,227054520418335),(425,1058472920589369458),(426,129207717535959),(427,2373319253934111589753369781477410),(429,14295646322),(432,1751976678219415627),(433,1482931),(435,7969808679346279465096),(436,8855148803290908991518),(438,65289927304984464110731294),(439,827043686792193817293306978314),(442,1441281627493105696),(445,292764214899236889),(450,826975986466621506997858140230),(452,5903674260600472608903),(465,188568391901206),(466,128108205777049),(467,55315034689386229911437448),(468,4169450602748791193632),(470,1013393482733314071),(472,6862796847897752903769),(473,131951999451151),(475,1008911880117485601),(476,1121498023584948377),(478,851283144514666529),(491,14295728242),(495,124259109658738),(497,16376488141),(507,1288059732145463321),(509,972895731106128019),(540,36574175471417937675730958),(542,3837386676579871416342),(543,9187451426293232631922),(545,129206845006024),(546,292766964819157017),(547,972895730703474823),(550,864778550032515136),(553,8486511185786510819361),(556,128655343878160),(557,14228750536),(559,436896997509955606),(568,36574175471421786637598734),(571,102266796138550),(572,8376924878735887951176224853385250),(573,511841506800300719987525046715560516452374),(574,3837386685925720252447),(575,15772000427),(576,247613398103517339262421909510),(578,4169432573505733533710),(579,869298093518168209),(581,36574175471422336863240247),(586,124259243548786),(587,508963388580618257),(589,131954281717937),(592,911198831170329078187952701488),(593,1486246156249423882),(595,136903694557298),(597,1916979),(601,1616854395612930118),(603,1058472919313989746),(604,129207113539698),(605,2454456322406842444385121481343014),(606,129206643695786),(608,12323470003356264169503),(625,1080967826968477808),(626,12618036868312149450837),(628,15100797085),(631,12618117938603604238358),(633,1121515066552057970),(634,1008889883777048600),(635,1017931725769457778),(636,13758709875),(639,1058470720626499741),(642,1771076599854733115406),(643,15100747921),(645,213857293451279),(647,14295916658),(649,14430134386),(652,14161174642),(653,963886882650996851),(657,74051170959814380025741344),(660,2454441465010640245104871907622946),(661,849263441162063704976221536281),(668,4464630027627306311705),(671,1657386792527724609),(676,1058472920454586482),(677,1823976541990764550),(694,118207701319704),(695,9150404799260976144438),(697,614090803521236674389132181591),(699,871584749544235018415329902624),(703,9150296712869919252510),(706,1544801199621603384),(712,6862900447730471485473),(713,9150670557827942711496),(716,11437373171306787553299),(717,75264524642103368145567896),(728,3689767695691845009436),(737,157232310509590),(739,15705333875),(740,129208120270962),(741,15705358563),(742,15436898419),(743,37222603098597377640277620367771664520),(744,123708749635737),(747,1058472916428152946),(748,136903627317395),(750,594266228560839694334852063254),(751,128655344189586),(753,1117025214511390835),(756,3837386676579334406158),(758,1932160251974828183),(760,34155991763778153507987488),(763,247603725516224686323537100806),(766,15704998070),(769,9039972078437486870642),(771,71032915243979706371031154),(774,10588822941716185341966),(780,1040442028130115750),(781,15101263905),(782,1787984033285242952),(783,119311441690777),(787,15100805274),(791,9150666051479267647654),(797,1747451636638908488),(798,12618550275370731888671),(805,132506923409578),(809,8670987640872774353051),(811,968386083359498375),(813,1837523629186318408),(820,1008905284121591904),(821,1121528809910419486),(823,4685796232327918672635962653196402),(825,930967483754975380807849967688),(827,9187564043223227007144),(828,129754990026866),(829,130568453148416927244681254),(835,134705409843314),(836,134704335839346),(837,124808731189362),(838,1044962122311057585),(839,134155586650226),(840,123709622509772),(841,1099002567986659442),(845,8301904116418535981072),(847,4464359784710085533721),(848,16712114290),(849,50180385232885341968700090921890496518),(851,16443416690),(854,36572035410387666330664985),(855,1121520015226699921),(857,1117027411990839411),(859,106115086336030),(865,132506922688573),(866,136904298930380),(867,34154552733074675485425696),(868,3800421122590466367502),(883,3689614557359917850663),(885,14315123789751604543522),(886,2312442300355490579888528234397714),(888,34456525915544701768908806),(889,132506251927697),(890,136903291977842),(891,75264487744112172197150889),(892,3514655),(893,963870386419859479),(894,123708548259985),(896,15705006227),(897,3481873),(898,1022572930636008767783925579810),(901,132505379938449),(902,1117016413384679539),(904,105563720744993),(905,1288077325875019807),(906,3416349),(907,3383583),(910,123709622419609),(911,3547423),(912,554655172754491303161277718551),(913,14794739135668052885538),(914,136903762043084),(915,217710953578554),(916,219909976834106),(917,136903694680178),(918,3186983),(919,1008911879848075288),(920,130869909614858716412379167),(921,3186987),(923,1540350375411466262),(924,2398346971950981890080),(927,3481903),(929,4169432579003291844622),(930,3186995),(931,7748141471044366229518),(934,224308023345210),(935,1855545176132223056),(937,1085494517279621265),(938,846823530906563873359207784503),(940,3547447),(941,1008911880251736097),(943,1062978720179241074),(945,132506923507916),(946,36572035410388216220696601),(952,3547457),(953,13097638688034136662050),(954,1121528813870317781),(956,8892389089507538174006),(957,3252579),(958,132506252402848),(959,1085494517749325969),(961,136903762042994),(962,1103499570611110003),(967,3481935),(968,3514703),(970,16712040562),(971,15839436914),(974,136355281272947),(975,3449175),(977,3514711),(979,1117021914432864371),(980,132506923581645),(981,711649014735487006),(983,124259244089458),(984,136903761952921),(985,34155991763778153507848224),(986,968389930576674995),(988,1035908187906162790),(989,1058473471284658290),(990,1080944184179867760),(991,9187559539073642471538),(993,3383655),(995,963870386016215063),(999,16175161405),(1002,12550561906),(1004,112163609067634),(1007,129206979240051),(1008,1116972981198831736),(1009,1771058585456223633425),(1011,132506923581626),(1012,8671010165468786425970),(1014,136355616759923),(1016,1896081971361808440),(1018,6862900449929494741025),(1020,132506252411092),(1021,10537295986),(1022,14564335804),(1024,299616552525258930575983132742),(1025,98967590625448),(1029,3383631),(1030,118761685311602),(1031,98967590600871),(1033,11806208973589243494429),(1039,136905036890226),(1046,8338874179505261527154),(1049,14429667442),(1056,124257364779122),(1057,1121525515335155826),(1061,1058472919582457970),(1069,123707608793245),(1077,1445717610041311280),(1085,123157785501792),(1089,132506251952281),(1096,864771402066083904),(1098,102265185525790),(1099,51512615428902368443526764086327394335),(1100,14430060658),(1102,1008886590141939808),(1104,1121525511442636914),(1108,1042382087290659613793833115686),(1109,1058473471284396146),(1110,2951812335760220307470),(1116,134702725226610),(1119,96722957958226299228446752),(1123,132506386399347),(1127,9150593984536695742522),(1134,12147990642),(1144,950359589014364275),(1152,11142698190821445124110),(1155,9150449851753615007760),(1156,1360149214235279398),(1160,16624574865262352122691598),(1163,1035926881885814886),(1167,8301904116411758010391),(1170,61146921975065661993044060364001869858),(1174,1080962878159519856),(1181,13758849139),(1198,3800421136335905357838),(1199,9150621011627119288416),(1200,9150593972441799458873),(1201,2941215),(1203,3449209),(1211,3383599),(1215,36574286124865180886564896),(1216,12986944725439260139551),(1220,4464580488031405129753),(1222,36573843430029008950460454),(1224,26297162157928485549760526),(1227,1360143716006101034),(1230,1441214007528063008),(1231,157782737469454),(1233,1040450275608043655),(1234,1008911880251637793),(1235,1020099166546597742856454406176),(1237,11437526296992653131814),(1240,1771076599854733148174),(1245,1117015867252736089),(1246,132506923630800),(1250,19647258394216945615552526),(1251,103914385440826),(1255,3514721),(1256,2892097),(1257,1085496717913694368),(1259,3449143),(1265,3383607),(1266,36574286084320138514333728),(1268,19647073926779507122053142),(1269,2810167),(1270,2066283055127843823638),(1273,1013429227398774944),(1274,2810143),(1276,3383639),(1277,3088727),(1278,2547999),(1279,111230030553349177599197214),(1282,3547439),(1285,9150593984536427307062),(1287,1771058585456223633422),(1295,2398346971950713405454),(1296,8486511167094544711713),(1301,4169279430226541232145),(1303,8486340029205837258813),(1304,132506923434153),(1305,13208413754460270542886),(1306,19647110820264355939139598),(1309,9150670557827942449320),(1310,8486340030308973068315),(1313,3481969),(1316,1008911880251703329),(1317,8855446079355061403737),(1319,4169450606597081743374),(1321,1116998273120780461),(1322,864792845160382608),(1325,2029367051181713702926),(1329,2398346971950981840910),(1331,1116976274834137143),(1333,1612345298024710199),(1335,129207784136843),(1336,1549697656571709014030),(1337,126454441230351),(1338,132506923581610),(1340,1998909),(1342,16376537323),(1346,34154552728568325870919702),(1348,958573),(1351,1933493),(1354,1540205),(1355,892989),(1358,16711852220),(1359,131951059542065),(1360,1116998270905163831),(1362,3449191),(1367,131956428898385),(1370,1080992018707652811),(1371,105563787100214),(1375,554655172533157426116802183201),(1379,9150598488137598763160),(1380,15101141152),(1388,15772262554),(1392,136905573990569),(1395,1080982122229792827),(1396,26599578134303431016529942),(1397,6973675491067398676618),(1400,127007620407462),(1403,15705194700),(1404,16926990841650492131688462),(1408,12618009843414642122777),(1409,63774084003459423694700566),(1410,29319698144468883111936022),(1415,29319698112917294823981070),(1418,711654513233231905),(1419,15772434637),(1420,1585329197751697440),(1426,1657386792527921249),(1427,26599578080260235488083990),(1430,1585333595798052896),(1437,15906521293),(1438,1540287703315832914),(1439,10551929453568162258970),(1445,129207784259723),(1446,1044962122311319761),(1450,15772303565),(1454,11437373169657520209951),(1457,1121528814205984976),(1461,11806425149669825052697),(1462,123708816728209),(1464,36574175471422335386845216),(1465,596758433233301074223644999712),(1466,1657386792527601681),(1467,4169297444625050714129),(1472,1261651),(1482,12618009843415447429145),(1483,1612345298024849463),(1486,12655011418502538395680),(1494,680011),(1496,16175161525),(1500,14094393501),(1504,15839273117),(1515,1085481872358776937),(1525,15771885707),(1526,15771869323),(1530,12323911287394498347078),(1532,118761685434439),(1539,1085496712611577990),(1540,15772115083),(1542,183632065593358),(1544,127008761258150),(1549,118211593429015),(1561,1261643),(1583,136904768413877),(1584,15772115117),(1585,16711639221),(1587,15772262587),(1590,16174653597),(1591,15772000413),(1592,1121528814138753193),(1604,15101263953),(1606,1058470170803519626),(1607,183623811121183),(1611,10551929453568162258958),(1615,14094327955),(1619,1117015867454570701),(1622,819754099772031030),(1626,1612345848116207671),(1628,1121523315305160857),(1640,26296534923593984359268377),(1642,1116992773347090489),(1644,4169401058205087760416),(1647,116009685147786),(1652,100956448816204169169207310),(1654,4169256925423282159647),(1657,58034269170230913495998497),(1661,1654931),(1664,127243907148985244444270679),(1667,131955691233424),(1670,711654512695975969),(1671,972895730300936330),(1672,571996609764109550677863374870),(1675,1035946125889290374),(1680,1040455772025569414),(1685,1080966174814453809),(1687,11031603344631304355874),(1691,1040455773099180175),(1695,1035951071812124711),(1697,14295728282),(1699,10604380175),(1702,12617969311018801094687),(1707,26296202859679909463449614),(1710,34155991790804699544371238),(1711,105563719991311),(1714,1035914781552861214),(1715,810742502202261534),(1716,864790096045736000),(1717,1040455773099180166),(1719,1035945574924869696),(1721,1589895470011703334),(1724,1585329197751664672),(1729,132506923630768),(1732,1117019163639873575),(1736,65289927304997658451706002),(1740,13577348635934797389889),(1741,1085494518957547689),(1742,8892141388778314014750),(1744,3247018815225808371782),(1746,136903694655641),(1748,1121528814205984944),(1754,945858186933665938),(1759,16711876789),(1763,9187577553474769576146),(1770,1504258906900848657),(1772,837756402579759239),(1774,8707727996186025885852),(1775,100066161770511),(1777,157232243359766),(1778,1080963972637270070),(1781,1008925627905581208),(1785,9150666051479267508390),(1787,1062978719843827884),(1790,1098983874678390940),(1791,1116991675178483832),(1793,6715326496793754263686),(1795,124806650757288),(1804,13557522589),(1805,136903225057464),(1810,13208413754460270772262),(1819,9187564043226314096808),(1822,4169401060401896218646),(1823,183623408467999),(1824,1504258906229653535),(1829,129207784399021),(1830,123155906297871),(1833,1441214007528095776),(1837,216193674982449174),(1839,131954281414705),(1841,9150688561780017922200),(1842,1504258906229702670),(1848,91284894117785883143143462),(1852,123617129618052973334986786),(1855,10588976081697312604185),(1862,14362001441),(1868,1080969470195408960),(1869,1085496718316142761),(1873,105562780467215),(1874,11142698198518026551334),(1880,1396207697464320050),(1892,1085462078800461854),(1893,1085494517749383337),(1894,779210707002671249),(1896,815239504021635225),(1901,7084369463005371957271),(1907,113643491624268673533354039),(1911,1080990361923018823),(1916,105565599457344),(1923,124807523311784),(1926,128655343992862),(1927,102265185058831),(1930,128655344189494),(1933,1058457524204880006),(1939,9150422813660022513722),(1952,1950120765420961824),(1958,74961665925842512922214550),(1959,1116998272919207993),(1960,1080950778497736734),(1967,5608458783280471924752),(1968,102264246001680),(1970,102264782872600),(1975,9150548933144977547322),(1993,126456320385126),(1995,131953878524016),(1997,9150666047630171045977),(1998,136351925076083),(2003,128657894359136),(2007,15772303499),(2011,12322934004627232448526),(2016,131953677172766),(2019,13758849163),(2020,131952066560054),(2030,4169256925423013724174),(2032,14094532747),(2039,6862891440529069260833),(2040,74962256293718157952106630),(2041,918831641232777354),(2044,123709487841433),(2048,534854175943384603354314457224),(2049,71636418373601597629653014),(2053,864778000343957537),(2054,34155991619645371098333201),(2057,11437526317883373985814),(2058,123155973406774),(2061,16926990787607296603275286),(2069,1035927979517337616),(2071,1080990366620844071),(2072,8855473083354800594983),(2077,8855301925680856956966),(2078,2066283055127843823641),(2079,711654512695713825),(2081,8855446047466539458593),(2084,3800281511002017882137),(2086,16175161532),(2089,123709554942097),(2094,3800277004654282457102),(2098,4665484102188652763256395961466894),(2102,123709554942109),(2106,9187577559522083528914),(2109,15238055566996601700366),(2115,2398328957551801262102),(2118,183632469221390),(2119,4169401058202872963094),(2122,945799904360652814),(2125,1121528813870317737),(2129,4169432579004432842784),(2130,12618117929806504124441),(2132,14362820694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569788 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce1f18687162d 0x16fc683845b13e6 0x7a422c85c11592 0x127409040798212) (w 0x143c30084630b46 0x4f405b84d50322 0x3a340f485c10a0e 0x1e405bc711001a)) (q (w 0x640748109032e 0x7e40fa81fd038e 0x35a200cc01700e2 0x1e663688dd017e) (w 0x1f6c3ee84791a01 0x2e0440040c18ac6 0x1b6c3708697036e 0x191455f800d1d1a))) (q (q (w 0x304250866105ea 0x1e44778e990c02 0x1fec5f68891008e 0x35bc08482bf005a) (w 0x5c4758711111e 0x158c0e389a51492 0x3a3400c88f311ca 0x2d5208ac071001a)) (q (w 0x19143a740338066 0x116c28e87970e0a 0x16fc26a855b0066 0x42415f85c11592) (w 0x7a40cb88ef0c02 0x23cc447800d1d1a 0x1c400c801711d6 0x1c2a00bc115038e)))) (q (q (q (w 0x19244de86db0d56 0x19dc62f8e368033 0x1c630782e10efe 0x1c2c5a6857b0ee9) (w 0x116a038c60f00e2 0x2e414641158d56 0xc342184121940a 0x2b408f41678726)) (q (w 0x47e0188016815b 0x1e1c26884610c39 0x8e438d84a30f1e 0x156c01a417983ae) (w 0x298c54b8a4e8313 0x1e0c83a41918606 0x371a0cac5130d42 0x65e28986a10f06))) (q (q (w 0x183c00c85c700e1 0x1c630a845a8033 0x69641685d70b49 0x10a0dac91f0b7d) (w 0xcc41968333060a 0x3d84826870304ce 0x5c438d869f0d5a 0x3d9411984d5086e)) (q (w 0x16fc2de815703ae 0x314017885502ba 0x234c20c81b5007a 0x10e36988df1116) (w 0x10e02182030d21 0x2843138233102d 0xe6c3b28d5702e2 0x237c0ae88370a72))))) (q (q (q (q (w 0x11dc02190a90da6 0x17242fe40438832 0x6d6021841909ee 0x212a0dbc2330b7d) (w 0x33ec0ce85df00f6 0x1354267849d0b4e 0x17e20c805f0b7a 0x36d42eb80fb0035)) (q (w 0x22b426a85c10456 0x16942d18171093a 0x17c2ad8d4d0a02 0x1c6438d879f0f1e) (w 0x48c0e380b10b86 0x17e02181b52152 0x17c03e81ff1e29 0x10e01884190086))) (q (q (w 0x30cc71f405f90f6 0x1424048407b88ba 0x187c048c5530aae 0x1b4c41b820301f7) (w 0x43c09181132152 0x137c0ed8f60836b 0x6720e4c0c503c2 0x16b424e863b06c2)) (q (w 0x7242dc84cf0b5e 0x1c5c3c787ad165a 0x21542e18f0f0e36 0x234c46f803d0da2) (w 0x71c02f81b50da6 0x48c854803900bf 0x147d3419d821e 0xbcc1e88380800b)))) (q (q (q (w 0x116c0058130836b 0x6d41328c111ad6 0x142e481e509ee 0x36d2098c4190daa) (w 0x172409b812d0412 0x106428984f70072 0x2f5c339412d838e 0x205c26a81e10a42)) (q (w 0x54c1548543096a 0x4b485488cf01ee 0xabc596839b106e 0x1eb409888df11a2) (w 0x259c4eb879f0e7e 0x2c438c871b0e2e 0x67402f80430b86 0x106423b805f8062))) (q (q (w 0x3dc08d8f1481ef 0x177208dc41900be 0x282c08d8f15046a 0x3dc03e80431176) (w 0x10e018841900be 0x3d7a02fc2311105 0x88a07bc1a10142 0xd4a08dc6111b36)) (q (w 0x2ad406b412d994e 0x37cc2d38047053a 0x4c66b58d370bea 0x1b4c468803d0fe9) (w 0x3d920a9c043038e 0xf442a815d03d6 0x1b4c0a9804302bb 0x2b2427e41538062)))))) (q (q (q (q (q (w 0x1b54002419d8b82 0xf4c1ea8a5a800b 0x3474681230396 0x7641e8899e8343) (w 0x72605881b59222 0x116c60882650342 0x2cc09181e5162e 0x1724021800d1d1a)) (q (w 0x73620c8153000a 0xaf208dc5c90235 0x46c0e7c5c903ca 0xd0c243816483b3) (w 0x109400f801b138e 0x16443fa841903d2 0x23440fd8817038e 0x9e200fc043039a))) (q (q (w 0x37c6378487001e 0x5962e48131081e 0x175c64685a10c0d 0xc40b28a6f03d7) (w 0x205c20c800d03d2 0x23443fa859103f6 0x7c2e48043038e 0x73a0b2c1cd02a6)) (q (w 0x7c0b2831d0ea6 0x7ec40b81530832 0x7e0e6804311a2 0x194a0b2c4190bf9) (w 0x1704313819d097e 0x7aa0e6c5c90a0e 0x73e2e4862717da 0x1abc0db8ac70fd1)))) (q (q (q (w 0x5940e681cf162a 0x340f481c70832 0x7e00f81530086 0x106400f81d902c9) (w 0x1eb40a4401f82a6 0x54e12081628087 0x24e20b1c17102f5 0x75c82e87170086)) (q (w 0x1eb412340438162 0x1c6438b893d0f3e 0x42a40588c9720ba 0x58c1e980310086) (w 0x4172021c6d307aa 0x58c02189191c9a 0x1b4c0e383d307aa 0x58e27f88988087))) (q (q (w 0x144c0b18dd91a2d 0x71c20c817b09ee 0x48c854810f003e 0x40ba0b1c0050da6) (w 0x1eb436981c90292 0x36220b2c1d30e2e 0x1c643cf81c9048e 0x42a40e987170f5a)) (q (w 0x54a0b2c03102ca 0x179c05580a5065e 0x34fc4af81b50702 0x5943698919123a) (w 0x74c38c89d7154a 0x18ac20c804302c6 0x10e018801f000a 0x42a45058107211d))))) (q (q (q (q (w 0x10c45d88c500fa 0x1420c86d30062 0x29624389168087 0x28f42078ecd1da2) (w 0x68482e902b1442 0x7a400f81c703f6 0x2cc0068e8d0246 0x10c0e581710832)) (q (w 0x24620b1c3d507a6 0xf4c1ea816320ba 0x3a34091801f0396 0x106402180b3001a) (w 0x40ac6a381b482c7 0x3a34091801f038e 0x58c20c80b3001a 0x2920b2c04303f6))) (q (q (w 0x217c20780df18de 0x29600f81c71442 0x594052826d0391 0x34746812303e2) (w 0x1b4c0b184190166 0x6d2052c0050086 0x58c0528d3f1c9a 0x3474680b30246)) (q (w 0x7c0e384190086 0x3c1c33c8e068087 0x1f9c09383190626 0x1436980a58c92) (w 0xd2c37840438086 0x9b4055838106fe 0x154800406180c2 0x1424695845b045a)))) (q (q (q (w 0x1d1c3a1861f0a2a 0xf401781e10406 0x237c46d860111a2 0x7c46b826d0062) (w 0x20dc09190a9021e 0x10c20c88b30226 0x3c3c02d843880ab 0x48c854805503c2)) (q (w 0x237c46881c7021e 0x22cc13688db0062 0x7c02188d70832 0x74c03081d680ab) (w 0x5e202dc71f0eb2 0x8e429284b100d6 0x3c3c71e908f14e2 0x71c315805503c2))) (q (q (w 0x9b446d88d111a6 0x10c46b84191166 0x146464f4055803e 0x31400d80df0686) (w 0x323a02ac41900aa 0x13bc23187a10f1e 0x237c00f88d703c2 0x3474681230062)) (q (w 0x234402a84191166 0x192c03940558086 0x1c6c39f82f3054a 0x84c1368f0f03aa) (w 0x44c8548837019e 0x235c0e3810f0246 0x15420c88b3003e 0xc19a40618086))))))) (q (q (q (q (q (q (w 0x1ccc3a283810562 0xe6438c86eb13ae 0x170c53882c30722 0x9b47878e5b13da) (w 0x234c0e38061019e 0x22cc00f88d71116 0x10c01888df0832 0x1bb2001c62b00aa)) (q (w 0xdfc16180e70696 0xbc46f190130702 0x281438f875905e6 0x9b478784ef0f4a) (w 0x3a343fa8123007a 0x234c0e38003001a 0x22cc00f88d71116 0xc446f88d10832))) (q (q (w 0x16c3d240038086 0x237c46888d709de 0x13dc85481230062 0x7c00185cb018a) (w 0x15620c80431166 0x31402a80150fe9 0x106402188d10006 0x3fe48544003838e)) (q (w 0xc09183ad123e 0x69a00ac4191166 0x141c41b40438b0a 0x9b472d869f1a56) (w 0x22cc01888df002a 0xc00f841911ae 0x41c09c90a8802b 0xc00f8419021e)))) (q (q (q (w 0x54369804480ab 0xb64001405b8006 0x189c050869a80c3 0x5c40bb8a3d0d92) (w 0x1840e38003003e 0x156c5818b5480d7 0x8c428385bf033a 0x16c854806b0006)) (q (w 0x1ce00a86d300aa 0x2bac050c6350d25 0x1b6c2878fe10b46 0x2b24731859d0dbe) (w 0x2ae56386270b7e 0x208c8528bad16ed 0x37e49c893d108a 0x118c36480f7164d))) (q (q (w 0x71c055823301be 0x1cc0e987190f3e 0x16c854806100d6 0x1b4c02a8031003e) (w 0x205202dc003002a 0x2c9c515855b036e 0x214c854817708c6 0x230446280c700fa)) (q (w 0xc00f841900b6 0x5600a86d300aa 0x15600a801f019d 0x16e32482ad00d1) (w 0xc02f8069808a 0x5602a8031002a 0x5400186d302b9 0x18405540558062))))) (q (q (q (q (w 0x340f48003038e 0x15602a8031002a 0x17e46b8497102d 0xf4c1ea905d1479) (w 0x9b40f6885e80d7 0x17c03581b52056 0x141c6a3806101ea 0x7c00181c700aa)) (q (w 0x2cc0068e8d0246 0xa00fc419002a 0x7c00a81e90126 0xe12001c4190bfa) (w 0x137458c8463038a 0x225200ac5610aba 0xfea00fc0030836 0x35cc27b40558a2a))) (q (q (w 0x158c045405f8292 0x180402f90a91aca 0x21f420c886f10d2 0xc7a88881056e) (w 0x184018888480c3 0xc15b887d04da 0x106c052800310ee 0xc00f841b1e1a)) (q (w 0x7e00184190d6e 0x22a030c0031129 0x10dc826406b88c6 0x3fe424b90a880e7) (w 0xc43e85071022 0x29402280aa814b 0xc440806105b2 0x15a46b28042814b)))) (q (q (q (w 0xe6c44a80452152 0x18040528231105e 0xc442888110fa 0x2961a1868e8087) (w 0x10e20c80430bf9 0x2ae07f86011091 0x164a039c0730125 0x16fc4e9876309d6)) (q (w 0x37e1248ff0819f 0x14a2073c00d1d19 0x9b465a898d0966 0x3045928667059a) (w 0x21e44348d651ea2 0x180407385630c56 0x18443e88851102 0x18600f800310ee))) (q (q (w 0x34340b0820b017d 0x5a43248bc1151e 0x1840018877003e 0xc43780050062) (w 0x45436540058836 0x225415b401f8c2a 0x3c34001800500c3 0x1ada002c41b0006)) (q (w 0x1600284190006 0x18400280730085 0x17f420d80310006 0x106400186b70832) (w 0x39c27280e48007 0x27e44e78d790b6a 0x1afc3f787f71016 0xc05d40058c02)))))) (q (q (q (q (q (w 0x1860018ef88087 0x215410281df1339 0x234c46888db007a 0x1b4c03083970006) (w 0x1f9c039cf9d0c56 0x22a43b540bb8b9a 0xdcc16788cb133a 0x9b446f86010006)) (q (w 0x52400a801c81cb 0x238c2b1806a81eb 0x3a64300826d00be 0x223c47588e511de) (w 0x17e1b980031196 0x3944cb83d10d8d 0x1d9c4bb830304da 0x5242bb40e5933a))) (q (q (w 0x1dbc4e780e509ba 0x1f2a07bc0bb133a 0x60c53588630286 0x15642e285a508ba) (w 0xdcc57384f7027e 0x3fe04a87bd11b6 0x24e405589eb0ea9 0x126c0478ff28157)) (q (w 0x79c06880d70306 0x2ac09780470432 0x263426a8aaf016a 0x3fc00e846300d6) (w 0xe5c00187bd0762 0x24e404a88a711b6 0x3dc5f58373205e 0x2ec02f83970086)))) (q (q (q (w 0x2464072891c811f 0x2ec02f8397011e 0x1664004878680bf 0x12cc3ac879117ea) (w 0x19405787cb0f92 0x9b46ae80e11466 0x23bc74c8d6f0c02 0x232c44788eb11ca)) (q (w 0xf2c4d540098006 0x23e231898c80cb 0x2ae2b183970915 0x2fac3fd83890f71) (w 0xc02684530306 0xe243de404d83d2 0x410c413818317d6 0x13d402680ab012a))) (q (q (w 0x7a40218211041e 0x17c00680e70012 0x1202055c62b0176 0x2a4259855f0ace) (w 0x32d44c6811d024a 0xc0c231843d0bd2 0x246448e8d3f12be 0xe5c055889b122a)) (q (w 0x17c00680e70012 0x35e2004c62b06e6 0x1e4c3db87e501ea 0x237c3158373049a) (w 0x23cc4a38303127a 0xe243f0405f8006 0x26410a818317d6 0x774107895d09ea))))) (q (q (q (q (w 0x17c0f480e703c6 0x251c49e84dd0606 0xc00488f31242 0xaa2004c0bb0086) (w 0x90a02fc563010e 0x1e5c06685130e16 0x148431d40878c92 0x166459e81b10a16)) (q (w 0x273c26b84db05e2 0x1ac50287590f46 0x2e5c2b187cb0f92 0x49c17a8087003a) (w 0x23ac47988e504da 0xc465888f11ce 0x1f9c2e280bb06e6 0x2ec04340998012))) (q (q (w 0x2e5c48c40ab8012 0x273c055801d00be 0xe5c3b3876f0f86 0x17143248373117e) (w 0x2ae04c80090fce 0x7412687cb172d 0x24f4093808705ea 0xdcc04c80ab11be)) (q (w 0x243f385c50176 0x113424c80408133 0x26f40dd859304f6 0x49c385831b03ce) (w 0x2064087802d0f2e 0x1e443d18dd509de 0x23cc4728b970f92 0x10c1b9800311d6)))) (q (q (q (w 0x1f9c2e286490176 0x26407381e90012 0x10ac36186bc8083 0x1f2c3e187710fde) (w 0xe5c07382f5172e 0x360c2ff808e8157 0x13d4026826d0156 0x39c1cb820f0ac6)) (q (w 0x10aa026c7e70b8a 0xbd43b8875900ca 0x34fc5cb81270f96 0xe5c02688d11232) (w 0x171405d804306e6 0x26407380090fce 0x2fc6ff40418082 0x1040f181dd020a))) (q (q (w 0x2ec00481690132 0x306c53540098006 0x9b44f187c306fe 0x20441b4900c8083) (w 0x1b7c42786a7027a 0x18040c583eb07e2 0xcc27e40439102 0x24c2e08ac9016e)) (q (w 0x6a2026c1e90212 0x10c3f3812b02d6 0x21c44378009112a 0x5c43e83730596) (w 0x21f4438804d0006 0x1360048003002e 0x85c3be828b0559 0x141c81d4065a0da)))))))) (q (q (q (q (q (q (q (w 0x11400e89891072 0x23bc77c826d0c02 0x23e1b9800311d6 0x38c46d81531c49) (w 0xdfc1e8802300c6 0x9b44cb810b05e2 0x1d9c3e189e312ee 0x19ea011c3970862)) (q (w 0x18e300899d0ee2 0x1d5400e40939f2e 0x141c022855b173a 0x8c1818a9f20a6) (w 0x18ac1b9826d0126 0x14fa011c08f072e 0x156c26a89e51512 0x1db452185bf0b82))) (q (q (w 0x1b9c0e84093933a 0x2114411811119a2 0x278c049821b043a 0x1d9c00e8a2f12ee) (w 0x3e4c4ce804509d2 0x8c46b89231272 0x1341b9808f072e 0x1940d440238012)) (q (w 0x2400180230127 0x17447f74023809a 0x26610186d3007a 0x37f42d1835f0141) (w 0x398c29687970dbe 0x2b2401985d108b6 0xce00184e90b7e 0x23c04c800d03d2)))) (q (q (q (w 0x136004804d0046 0x240268649019d 0x30a011c02303d2 0x118c2708545029e) (w 0x9bc1348083035a 0x27a44fc87150e06 0x1db4197832b07a6 0x334418787670ed2)) (q (w 0x20ac1f88813022e 0x87410f8867109a 0x13a400e81e90436 0x251c7ce80450066) (w 0x23cc46f800906e6 0x22bc0018017110a 0x24c011893d1266 0x5c0048023110a))) (q (q (w 0x1bdc6b440098006 0x228402b84f28047 0x2db4805404d8026 0x186c2ca86c503e6) (w 0xc08f886e8107 0x1be2ae806e811f 0x17a004c0310011 0x2342049c8bf13a2)) (q (w 0x237c469862b03be 0x55c1aa83268143 0x3dbc08b80a28157 0x17447b280ab003a) (w 0x1dac42a80a10406 0xb3c46d899d007a 0x22541b988df1196 0x1b4c00180090092))))) (q (q (q (q (w 0x225404c8072807b 0xf400180090092 0x2ec46b4403d80c2 0x1ce0b48a3100c3) (w 0xc00481db01d9 0x377204cc03d0da6 0x5a432480651762 0x1244378099007a)) (q (w 0xf636980030012 0x3c9c41b854d1a21 0x3cc08781330c0e 0x12415b8373048a) (w 0x2401e85c90006 0x233c66c406591be 0xb3c46d88d100ca 0x1f9c1b980031196))) (q (q (w 0x196004803d0b92 0x152412280f30cdd 0xca475840998b92 0x1d6422d868f1822) (w 0x1edc0f28b170d2e 0x23bc74c8d7912fe 0x23942b185c90fce 0x12415b8099003a)) (q (w 0xdcc004803d0006 0x13c2478d208143 0x1174690404f82da 0x28e087812f0a8a) (w 0x13c10c8ea31201 0x116c60882650146 0x79458b8a0513f2 0x3d3c6bc87b70f5a)))) (q (q (q (w 0x23942b180a1071a 0x742e487e711de 0x12415b8099025a 0xf41b980090006) (w 0xf2c1e88738809f 0x16c2050c3030d8e 0x204c35e84b50a4e 0x1d9c3f785bb0362)) (q (w 0x2ae3ab89e3139e 0xca41e585230d1d 0x24747cd80ab1356 0x304413280a11256) (w 0x79458b845b08ea 0x26400e85c90fce 0xf40018049056e 0xe5c03283730012))) (q (q (w 0x994130404f809e 0xdcc05081e5162e 0x17243f3894711be 0xc4798009007a) (w 0x166428582f080cb 0x25dc4f182650692 0x2c5c22d80891822 0x2484181806503ca)) (q (w 0x23cc4578933128e 0x742f0804f11be 0xc02482b70132 0x2401e85c90fce) (w 0xadc04c81ff06e6 0xdcc00480030092 0x16840f3404f807a 0x6945f58c8d19be)))))) (q (q (q (q (q (w 0xb422d8c110b92 0x12415b81e5162e 0xdcc00485c903d2 0xb60278003007a) (w 0xa844558295007d 0xa4c407403f8b92 0x1960b6836714a6 0x43c05189eb06fd)) (q (w 0x2261b9826500ca 0x5b477389fb0145 0x224455862f0bfe 0x172410785630e5e) (w 0xdcc01f80e703d2 0x17b43ab4089872e 0x4bc1bf86071a42 0x994032810f0252))) (q (q (w 0x7a40018049056e 0x17243f3803f009e 0x2661b98009007a 0x37dc09486030149) (w 0x18bc12c825702da 0x12415b80991be6 0xfc02781e90006 0x2401e85c90fce)) (q (w 0x11b444e409986e6 0x12940f2845b0ff6 0x26ec0a38d11191a 0x1cbc390820d076e) (w 0xadc1cb80890132 0x1f9c07380030092 0x13c006812d0b92 0xb401e83730012)))) (q (q (q (w 0x4bc0bf80de8113 0x2641c6816d0252 0x24840ee820f0e5e 0xadc096802d0112) (w 0x340f480030092 0x17243f3803f009e 0xcc1b98009007a 0x240018049056e)) (q (w 0x13c00681e9007a 0xb63d88da48013 0x7e3d8801f0d99 0x1b1201ec617035d) (w 0x1266df8a8f0c9e 0xa4c3558af108b5 0x1b140868ae10b7a 0xc4004404f8c2e))) (q (q (w 0x22632289248013 0x146a04cc003023d 0x16940df85310206 0x241b985fc8143) (w 0xea432287948013 0x28c1f581808147 0x21c443b88810147 0x7c392859a814b)) (q (w 0x1a3432a909b0526 0x183c2fa80371c6e 0xec403590a8806f 0xc08f886c8157) (w 0x1b4c04740b58012 0xc08f8870811f 0x18041d887b28177 0x220426e888504fa))))) (q (q (q (q (w 0xadc18180a510fa 0x2ec08f888110ee 0x2ee001808f016a 0x26605d80991e19) (w 0x2ee210800908ed 0x2403e40c38132 0x30c04c8421019f 0x1ac0518a0a81a3)) (q (w 0x22cc4438de51182 0x30c0048003116a 0x26421080d12152 0x346210809880d7) (w 0x35e0048003156d 0x26406781410071 0x262067c06b0186 0xf3448440d781ae))) (q (q (w 0x1dc44558e5304ca 0x1edc2ff8f1512ee 0x23246bc85f1134e 0x244598de51416) (w 0xc0c067806b0186 0x28a035c0d101ae 0x3f2403580d70186 0x26480a80990012)) (q (w 0x87c0c5406b8012 0x3c5401880331192 0x230436980b500fa 0x22cc063885307e2) (w 0x244628003116a 0xf347a0403380d6 0x351c4ff81910fca 0xc0c02180d30a0e)))) (q (q (q (w 0x21bc43888810c02 0xc00b888510fa 0x1084018808f00d6 0x1f40f740338066) (w 0x1b54461847703ca 0xcc03580091166 0x225415b8f0c8087 0x1084001801700d7)) (q (w 0xce01880330086 0x302021c4851021 0x3d4418186670212 0x21a401980e710ee) (w 0x221443e860110e2 0xca047c003002e 0xca04cc0030212 0x5c43e8871016e))) (q (q (w 0x23e04c808f0006 0xc0c0478d470085 0x39c6b2887d0c02 0x5c43888850066) (w 0x42415b40438006 0x5c78680330006 0x2cc21080430006 0x5c7e080090066)) (q (w 0x2401980b30006 0x49c78640338062 0x1f9c05f816a8087 0x5c01988951e1a) (w 0x334055408f8006 0x137c07e88951e1a 0x21b4442803310ee 0x204443e88690012))))))) (q (q (q (q (q (q (w 0x266001801710de 0xa2c44a80691e19 0x5c04780330132 0xc00b806b0006) (w 0xcc0d48f0c80d3 0x1ac001801700d2 0x10a034c003002e 0x11c1d38d9d0212)) (q (w 0x269443b80fd026a 0x21b444280330eb6 0x5c03481e90012 0x141c81f40438006) (w 0x21c401980430516 0x10e0348003002e 0x29240f986f32015 0xc03480330086))) (q (q (w 0x5e001801700d6 0x5a021c2e50cd5 0x11e05d80178062 0x2fc18a8a8f1c0d) (w 0x3c5409386490fce 0x118c04584df102a 0xcc03e90a91416 0x2445988bb110e)) (q (w 0x6a478a4069808e 0x230403480c70066 0x5c21080090006 0x11c11a8f148007) (w 0x108400480330006 0x5c00482a7002e 0x261e480038062 0xa00bc4170005)))) (q (q (q (w 0xae4001403187fe 0x11e0cd80028067 0xa034c1990005 0xfa4001406b831a) (w 0x23e20280028117 0xa04cc0090561 0x107c00140ab883a 0x2de1f28002816b)) (q (w 0xa05dc3e70005 0xf6c00140bf87b2 0x30e1ee80028183 0xa063c4030005) (w 0x302400140cd87c2 0x3460048726819f 0x1d32069c0090e51 0x319c00140d78012))) (q (q (w 0x38e630800281c3 0xa072cc630005 0x2ee400140ed87be 0x3d60048e7081e7) (w 0xa07bc8410005 0x240be40fd8faa 0x40e7e3800281ff 0xa082ce190005)) (q (w 0x2423d41079172 0x1b603680028213 0xa04dc09b0005 0x24295410b9c96) (w 0x45619d80028223 0xa08bc85b0005 0xef400140d581aa 0x47e1a08002823b))))) (q (q (q (q (w 0xa03ac0750005 0x2414741258e02 0x4a649d8002824f 0x402003c0070005) (w 0x138c00140098012 0x4be0a880028203 0x412001c0eb0005 0x57a075c08f01f2)) (q (w 0x158c00240f98346 0x21f44428f510596 0x24f2002c88110d2 0x282c2b188850616) (w 0x35e204ec01d013a 0x4440d34015802a 0x48c05680088267 0x4d628388108013))) (q (q (w 0x1b843448b3b15ed 0x11c0358aeb0dbe 0x1694288879c8273 0x2b605685f6827f) (w 0x2314477819f128d 0x50e44b88ba8283 0x56a0a3c10f15f1 0x264445a4149872e)) (q (w 0x746af8d6f10e2 0x350c35986de829f 0x141c41c41518182 0x265c539415391ca) (w 0x28ca0abc30305de 0x74552861f17f2 0x44c091873d1072 0x9b45388ea5021e)))) (q (q (q (w 0x23ac47988b51abe 0x23c42d2415d90e2 0x394c0b0c3eb0116 0x58e0ab89770ece) (w 0x33b453187e500fd 0x23044648ddf0e62 0x18ac0b18887117a 0x9b425d41638606)) (q (w 0x21f4436888502aa 0x13e40ae830302c6 0x5020aec151002e 0xc4bb83eb0ece) (w 0x40bc04a83b305e6 0x5060a8801702ba 0x239422e84dd0871 0x43c283861f0aae))) (q (q (w 0x11f44f68839003a 0x180445a826d207a 0x190c78d8d6882bb 0x31c32b861f00aa) (w 0x10e4045845d029e 0x1d1c26e850111e2 0x5747a7850711ca 0x357c13686012076)) (q (w 0x21c447588f3116a 0x17340a8801709f2 0x3a40938b7482c7 0x248c2a581df0e6a) (w 0x46403380ff1486 0xa443b6826d04d6 0xe5c4ce8fdd146a 0x3a61818051047a)))))) (q (q (q (q (q (w 0x362407fc161143d 0x2c4181862b01d2 0x4660b1814102a2 0x13546f285bd1175) (w 0xa3430087e50cce 0x230401088c91bbe 0x50411e8119117a 0x18a08cc1630606)) (q (w 0x21b4442815504da 0x5c0b1811910fa 0x187c2238f1a80c7 0x2124080801d0c86) (w 0xecc1bd80030292 0x40bc04a894711de 0x13e40318881118a 0x3140a880170b9a))) (q (q (w 0x23c313875a80c7 0x7a42d288f10116 0x18e0a8801700c6 0x36e00180db0d45) (w 0x3d61628d2f01e9 0x46600e83b90ded 0x29c408981231072 0xa9423f8d691abe)) (q (w 0x21c40628ad900c6 0x5c45a88eb04da 0x31c02c8d688283 0xb542a9800308b6) (w 0x20e400e87b10bb2 0x2b6408781130246 0x8a0a8c8b5018a 0x1a0c045814f018e)))) (q (q (q (w 0xe344eb83810652 0x5442e189ed0e32 0x23ac45a826d0282 0x2b64031801710e2) (w 0x1c4c00e4023818a 0x1d9c4ce838d0dee 0x265c3a089770df2 0x2b20a0c30315b2)) (q (w 0xe3c1fa817302ea 0x217c37c8a631362 0x3ac3a080b119da 0x50444f892302ae) (w 0xa9423f88030502 0x8c18180c500c6 0xc28a80f8815b 0x48c1f5801d1a86))) (q (q (w 0x2c45078a1f021e 0xddc28240038606 0x3ae058830319da 0x116c0658b4b0f71) (w 0x173400e82d50bb2 0x34fa07cc0c515b2 0x6e4366845b074a 0xfac162838d1a86)) (q (w 0x48c38b89c5146a 0x1ec407580f9192e 0x14409088450fca 0x8ec13680b11246) (w 0x18c35a80ad0006 0x8c18180c515b2 0x2b60858cac8007 0x350c22d86cd0c42))))) (q (q (q (q (w 0x33b4531838d07d6 0x1342075c30315b2 0x155c3c4845d06de 0x1d9c08780670052) (w 0xc0c4ce8a350522 0x221c00e86f7071a 0x399464488ba80cf 0x3ac05680671f6e)) (q (w 0x846ef87310f26 0xc44388bd1182 0x2b6436880630b9a 0xe0118303018a) (w 0x116c41780590b49 0xfac3b38d4316d6 0x265c39c8d6712ee 0x2b6403182a508fe))) (q (q (w 0x9b40118303018a 0x166001886d10fa 0x21da056c30301fd 0x5422d882f0dfa) (w 0x1d9c3ed8d4316d6 0x25dc1f58791139e 0xc0c4cb87390e82 0x1f0c53540eb84da)) (q (w 0x267436387670d02 0x34bc09340f984da 0x281406d40ff8592 0x14fc1d487e507d6) (w 0x141c43b8f5101fe 0xe3c1c98395105e 0x746b280eb01f2 0xbc6a380a9015e)))) (q (q (q (w 0x21b41368059015a 0xc434887910fa 0x1b4456c80230606 0x48c08c4003818a) (w 0xecc1bd8a711092 0x18c152847f125a 0x23bc81788c51102 0x8e0018ad9002e)) (q (w 0x212436c87b115c1 0x22c080837b0c7e 0x2b6404a83450046 0x231444080630b9a) (w 0x5c00188ef205e 0x23c0504003818a 0x20c3ad8a490047 0xc02cc00d03d2))) (q (q (w 0x1b82001c01700c6 0x173453a86490182 0x3662001c003018a 0xc407288c9152a) (w 0x22f409087e5118a 0x2a3c31c808a80c7 0xc2d3803106c6 0x14c2a34003818a)) (q (w 0x192406686e080a7 0x22431f40a194ea 0xa94074838f07ea 0x55c4ce8e530606) (w 0x18ac49c88eb10be 0x1d9c38d873f1486 0xc0c77740ad8e2e 0xbc4341814f0a8e))))))))) (q (q (q (q (q (q (q (q (w 0x8fc056826d1222 0x1734050801700d6 0x1cfc38c879f0246 0x5c400e8b3f0e36) (w 0x38fa057c0b10006 0x36e392854f08ba 0x2124087861f0aa9 0x23bc183837b2036)) (q (w 0x57432b8aa081d3 0x3a418188f31122 0x168406d8e3f08ba 0x397c1528643093a) (w 0x2b413682f105e6 0x1c6c39f878f0172 0x2c5c057802f03aa 0x11c034806b02e2))) (q (q (w 0x173400180a1002e 0x242407a8e52815b 0x21da057c30302ce 0x2e67db8497026a) (w 0x116c05c80cb0039 0x1e4454e882f162e 0x1d04165839507d6 0x9b41788fdd143e)) (q (w 0x21aa05cc8710606 0xc0c48480af01fe 0x273c3ed8014815f 0x2bc3a089770f22) (w 0x20bc28388771ea2 0x3e41c98395071e 0x351c054801d1aca 0x1eac44080b9005e)))) (q (q (q (w 0x21c403480470142 0x21e443e826d002e 0xc2e680ad10d2 0x173405040158c56) (w 0x12747208066808f 0x42c32188c9195a 0x1d9c27c8e5300fe 0x1c5c3c987e5054a)) (q (w 0xa344d880630522 0x221c31585cd03aa 0xc0c4608021117a 0x5c45a8ddf118a) (w 0x5c400a886d008e 0x61444740038006 0xc0624015847a 0x26f484685fa8007))) (q (q (w 0xbb41bf85ff04ca 0x168a023c091021e 0x16f429784d5181a 0x17c43b87f914fa) (w 0x1fb42f1804710ea 0x278c3b5866b0c92 0x1dbc4e787671016 0x21c40b48ec9117e)) (q (w 0x367474d4047802e 0x11c6a38bb11ace 0x5c0b4866b0596 0xb7a023c003018a) (w 0xdb2031c55b0d22 0x17ec2a685a51f5e 0x24408782ed0bfe 0x1dbc4e7876b00c6))))) (q (q (q (q (w 0x18e00b8871133a 0x19e2ad871d05bd 0x2dd2034cf510551 0x16f44088d070442) (w 0x19e44080670a0e 0x20bc37d85391509 0x1a443b806700ff 0xa9427c806310ea)) (q (w 0x25dc52189cf05de 0x1d9c3b6876f04ca 0xb2c442899d1fba 0x21c402388810606) (w 0x18e00180c5002e 0x124071804f1acd 0x1d9c2ff907a80cf 0x286181899d2146))) (q (q (w 0xe341ca801f105d 0x21dc7a880a10153 0x220403180e100ce 0x31400b8871008e) (w 0x141c03f40638006 0x1dbc4e7806910ee 0x21c41658885133a 0x5c01788751a8e)) (q (w 0x1a603180471102 0x3944178cb91acd 0x33642ad856501c6 0x3934054801710e2) (w 0x21d43ef806900ce 0x31400b8871005e 0x18c02388810006 0x1fb42f18090805f)))) (q (q (q (w 0x41340188dfe808f 0x22fc1ba82f51d36 0x75c031c7170ece 0x19240b48047021e) (w 0x1a63e7842c80cf 0x19c00e8063192d 0x1902031c64902d2 0x1b82019c4a90066)) (q (w 0x374012808100da 0xcc3f68017008e 0x3a6c03040258c92 0x13540394061802e) (w 0xa94320849d099e 0x1e3c03082f505de 0x7464b871b0e7e 0xc00b8063004a))) (q (q (w 0x3143248169005e 0x12f2012c02f0162 0x231c70d845b0182 0x6436d8a550d56) (w 0x9401b8da916c6 0x31400b81690c92 0x1a5c3f840198006 0x754372855b0e32)) (q (w 0x1ef40b880cd1346 0x193c0818ad909f2 0x96424809501f6 0x15b4030c4f901f5) (w 0x28467684dd054a 0x960878113004a 0xbb435e848305cd 0xc0c33e832d12ce)))))) (q (q (q (q (q (w 0x8fc51a8af90e32 0x962f0802503ae 0xa94426810f00c1 0xc0c6768051146a) (w 0x2492012c025128e 0x271402e82c501fe 0x15408780df0a0a 0x38430f80fb1346)) (q (w 0x22bc499828d0fca 0xe4c1c78a670606 0x17840128307072e 0xbc00c80170c56) (w 0xb9a012c003018a 0x251c35e86bb0ace 0x28d44ce867d065a 0x1c644b381231aae))) (q (q (w 0x18664b87170ece 0xfac1628a951249 0xe3c1818e530a0a 0x1d9c0308307072e) (w 0x8fc38d87171486 0x9400e8123192e 0xbc00180170bc2 0x11543d340258032)) (q (w 0x44c41c80fb089e 0x1302030c017021e 0xbb413285ff0cbe 0x12c432d406393da) (w 0x423c11c8b2d0ad6 0x39e428388e51c7a 0x397c17d80631542 0x23cc47788e7111e)))) (q (q (q (w 0x1c6c3c78719002e 0x18e0eb87170f5a 0x244701815911c9 0x11bc03d84d509ba) (w 0x1af42fd8ce90ab6 0x2be4176867d0bfe 0x1cfc38c8967002e 0x9940eb871b0f1e)) (q (w 0x141415284f9141e 0x372033c003005e 0x19c55080fb019e 0x18c28282a509f2) (w 0x64477802f00c2 0x31400b802511e6 0x158c0a940618006 0x48c6ab81090a72))) (q (q (w 0x325c38c879f12ce 0x19e74c82a880c7 0xbec2838aa100c5 0x18e47988ef1cbe) (w 0x16f440c84d5058d 0x1af441c855b0a0e 0x355c33e832d0a72 0x1c0c38c896711ce)) (q (w 0x1992036cc970e36 0x16f42708d070442 0x2a842838289120e 0x18c2828a0f00da) (w 0x290c3d6806711ca 0x325c38d87170c1a 0x23cc030801d0246 0xbc00b802511de))))) (q (q (q (q (w 0x9601780b10032 0x24b43de86510065 0x25406c8cb91346 0x142403885fa8067) (w 0x5146c8846f0076 0x1c9404880950066 0x7c053856c8067 0x2dac282838d058a)) (q (w 0xcc181899d1ca6 0x75c11f87170ece 0x4a43928091021e 0x6401780c50bc2) (w 0xce01280030d6a 0xb465c80e31259 0xd1c525402d8f62 0xfac6a68a9d0ab6))) (q (q (w 0x21240e184450d06 0x5c72f8303005a 0x20fa016c7df003a 0x116c0dc8615021a) (w 0xb1400f8a9d1092 0x10bc282838d07d6 0x1f7c01680510862 0x1c5c3cf8a430ece)) (q (w 0x325c11f87190e36 0x1784019801d0246 0x1ad400c802f018a 0x35a200fc003004a) (w 0x2394024804f01c6 0x343c30c402d802e 0x33c07180f108b6 0x1274284854d01ca)))) (q (q (q (w 0x43c01682390e8e 0xce09487250122 0x3940718cb901e1 0x63c2ad849d1072) (w 0xb474c908f0472 0xcc00e81230fbe 0x31400b801f11de 0x9400c802f0006)) (q (w 0x1c200cc02f0162 0xe341f586cd153a 0x43c00fca35138a 0xc0c01080e10122) (w 0x32b2012c017116a 0x7c3e38cb901c6 0xc0c01280e101ca 0x7e00b88b50042))) (q (q (w 0xdc638809b0dc1 0x377c00f88c50c92 0x644368021018a 0x17404c401f8006) (w 0x15437580df0e66 0x33541ce82c51346 0x28d44e28505050a 0x384048810f1cb6)) (q (w 0x262012c3030c56 0x1cb439982710002 0xa141ce82c50dd6 0x396c51a89c50a0a) (w 0x16f4683879c8003 0x141c40a8b750c8a 0x43e382531176 0x1edc3f28025003a))))))) (q (q (q (q (q (q (w 0x17844628303051a 0x22f444380210c56 0x964648017116a 0xbd40e080c32099) (w 0x11a000c62b0002 0xb62f08001021e 0x1de2000c5e10001 0x1e1453e402f9d36)) (q (w 0xa440b885a5027e 0x28c43bc40338c92 0xaa01bc2a909aa 0x1fe46568a7d0536) (w 0x84019838d1762 0x7401b88bb05ea 0xa343db88c901c6 0x43c3e3802f05ea))) (q (q (w 0x94071802d0002 0x22f4443886d1bbe 0xc0628017116a 0x2ac00c801f1192) (w 0x170c4fa84ee8003 0x164035875a8007 0x6600b80010106 0x402a00fc06b0045)) (q (w 0x7a400b870d022e 0x7c52440218002 0x340f480210eb6 0x600b80190002) (w 0x3b6c74c85651609 0x14ec4728d6f1072 0x7e23180528033 0x922000c0b50001)))) (q (q (q (w 0x1a84042811f019e 0x29e44e240218002 0x2943508d471cbe 0x22a011c0011492) (w 0x18d431b85ab0d16 0x173a012c6a10dba 0x13cc04b87bf0922 0xc4063808f0136)) (q (w 0x2b643ec804b004a 0x20d2005c00b0002 0x2be483288bb0356 0x2fc0008180804b) (w 0x2ba2015c0010dea 0x140400581710312 0x6401180210056 0x2140cb801d0df6))) (q (q (w 0x452480a51086 0x2c6f587628017 0x2ac4218197006a 0xf8c362400b8002) (w 0x435080350016 0x6600088328017 0x172412284950289 0x380c2898d168043)) (q (w 0x6600c80010042 0x98c020802910f9 0x1f406880d70ef6 0x25dc00a80010a26) (w 0xc8c181899d0ece 0x409780190a92 0x29240058f4f0c56 0x246ef81d6802b))))) (q (q (q (q (w 0x11742a287a50e3e 0xadc1698d2104ca 0x2600e80010b92 0xecc462902f02b5) (w 0xc8c2b98cd91102 0x151200cca491e9e 0x9d425b845d0746 0x2407b810b001e)) (q (w 0x26ec00c85c9056e 0x400a801d0df6 0x21a007ca490016 0x152401040158002) (w 0x23aa00ac001002a 0x21c447288390356 0x1c5c3b380688033 0x411a40218b86))) (q (q (w 0x22140888b008047 0x20bc43b886d1aca 0x1bec01180190042 0x29240078015003a) (w 0x3e0058f4f0002 0x1724076804503dd 0x412447540158002 0x11200cc871116a)) (q (w 0x20e2010c00f0002 0x40c451a40198032 0x15fc2b780b113da 0xae18190868053) (w 0x251c462902f0291 0x2212015c02b0766 0xac440887d16e2 0x667a780190052)))) (q (q (q (w 0x7cc08e83d70279 0x62014c0010e22 0x7437d802900b6 0x400780150042) (w 0x1d7a005c0ab0016 0xb141a88a430112 0x271438d823b054a 0x2c42e18e5b0a0a)) (q (w 0x3e18185e10002 0x23cc2e182af0e31 0x6600082b7116a 0x88c10386150885) (w 0xabc4624021807a 0x28d438c8303128e 0xae00080b10b86 0x6600082b70032))) (q (q (w 0x20cc0af80bb0c95 0x7c422402d8a26 0x2a943cf89d7072a 0x20d40d588c0803f) (w 0x170c38c801f1176 0x36443c18f4e803f 0x49419487b506fa 0xbe000801b022a)) (q (w 0x1c644eb81130016 0x20e445a887107ee 0xce08381928063 0xc400e8027024a) (w 0xc60008a490016 0x28c41f80511175 0x40ca812f0606 0x51c03e40358162)))))) (q (q (q (q (q (w 0x3d3c00d80390652 0xe600080b1006a 0x231201dc4ab1509 0xa0a01ecb5d133a) (w 0x106350823701aa 0xa6476583eb0ff9 0xf0c216803d2136 0x740008041071a)) (q (w 0x20d404688c8807b 0x50c0158b5d1302 0x1eb401e8f4f1376 0x1c5c19489d70ece) (w 0x170c01381150e32 0x2c01c86fb003a 0xba015c0311492 0x3d32017c5c313fa))) (q (q (w 0x1ebc017810f0a26 0x4005802b0b96 0x1f45248031006a 0xca401240358002) (w 0x74058801f004e 0x2c01580350df6 0x20ca00fc0311492 0x2c000801b016e)) (q (w 0x2dc5c08b94804b 0x5a476480270222 0x7437d803b1102 0x20bc43b886d004a) (w 0x45248031003e 0x1d4017401f8016 0x7c005800100fa 0x140431e843e804b)))) (q (q (q (w 0x2be42d286271e9e 0x1c6419481390f3e 0x20e46af83f7004e 0x7c0058001116a) (w 0xae01286fb003a 0x1e542ad90030d89 0x2be41c68cd50e56 0x9c19480b10002)) (q (w 0x140439b843e805f 0x39fc2d286271192 0x1e7c01788350272 0x42e180270e32) (w 0x7400f800b0056 0x7c01480250df6 0x6c09c8832804b 0x41c36f402b8002))) (q (q (w 0xe540fb83eb004e 0x4ca013c043110a 0x10c44280271aca 0x7437d803b1102) (w 0x21b441780010056 0x7c01288710052 0x2e05a80ab0016 0x21b443b80931109)) (q (w 0x2dc1ad401f8c92 0x96000845b0fb2 0x12e2005c0170015 0x84000800b0b12) (w 0x42e480ab029a 0x9e00080768043 0x25842b1800f11e5 0xadc00c8009060e))))) (q (q (q (q (w 0x2c3a004c01d0002 0x23146ef8de5045e 0x48c45d88c91416 0x9d43dd845d0012) (w 0x94608880f052e 0xadc0858b1701ee 0x9c00e80010b92 0x1ea408d845a8013)) (q (w 0x2400085c901da 0x207a004c0ab0042 0x129c279809b0ca2 0x4c005800100ae) (w 0x3e0058001010a 0x393448e8303141d 0x4e43b88e51a7e 0x24e464b896314d5))) (q (q (w 0x6644083b31dde 0x283c131838f0ee5 0x14043a3402182b6 0x82012cd5f029e) (w 0x40bc49580190246 0x220447783b3114e 0x2ac00740198002 0x80400084b88043)) (q (w 0x9e00580010a26 0x421c1cb8d891cb5 0x4c01280298606 0x21da009c01d0246) (w 0x7400c8013000a 0x243158001004e 0x11c400e40058042 0x23046ef83031bca)))) (q (q (q (w 0x22ec03e88c9118a 0x240008005116a 0x15f401640058042 0x3ebc603880d026e) (w 0x2c00085130366 0x23cc00188ea8027 0x421c1ab86bc8007 0xe5c2b1813b1dce)) (q (w 0x2c411f845f127a 0x48c2e1871912ce 0x27b40378544804b 0x941368463196a) (w 0x274280909509ae 0x170c38c879f154a 0xc00e81230162 0x4c00e81230cba))) (q (q (w 0xe0048021000a 0xc4b08d3f13d9 0x14009801d0246 0x7a001c0090042) (w 0x7400188710596 0x2401080050026 0x1eb426a834e8007 0x205200fc05f16e6)) (q (w 0x9617a8301017a 0x1edc39182c1006d 0xe74012873101a6 0x19243cb801f073e) (w 0x22f4443862b0002 0x232450588c108c6 0xc43688b51176 0x840048013003a)))))))) (q (q (q (q (w 0x1c8a001c0ab000a 0xa1c17c80d30722 0x9b404f87e302b6 0x23cc47588190246) (w 0x444788e7116a 0x4ac18f8a3a800b 0x2c28380010c92 0xa400c4009802a)) (q (w 0x138423840138246 0x23244608815118a 0x241258d470026 0x740718015000a) (w 0x52c0008507008a 0x3c001862b0016 0x125c0048880800b 0x2044007801d01c6))) (q (q (w 0x21b40058507008a 0xc00082b710fa 0x132001c0ab000a 0x33ca002c00b0002) (w 0x2fb409880fd04ea 0x340f4800b00d6 0xc3888005134a 0x35a401180010b92)) (q (w 0x42e4810b01ee 0x35bc6d0400991ca 0x1e4280849d1d32 0x269400680f3020a) (w 0xad407388e50ac6 0xc0008711000a 0x440de40098012 0x172400588ab1a6e)))) (q (w 0x3bc0b7400f8002 0x3c13a829300ca 0xfc08580f70cd2 0x7a400585c9025a) (w 0x413400289a5001a 0x40018711011e 0x1b 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,115),(1,129205502459936),(2,16712032413),(3,123705796829337),(4,1058469070620573760),(5,152),(6,71032915307033399689199712),(11,193),(13,1917106),(25,100067571810418),(71,1548445),(85,183),(89,12214255649),(90,159),(100,8486511185786645037089),(115,704545),(146,1917075),(195,8855446067260836151329),(346,9150593972440189042721),(347,1058472916629209118),(357,9150449851754554531870),(574,3837386685925720252447),(581,36574175471422336863240247),(904,105563720744993),(1199,9150621011627119288416),(2086,16175161532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2569788 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (w 0x34064895f08f9 0x2cc00481fd072e 0x61c00282b501ce 0xc388808f209a) (w 0xb2c2b1848a8013 0x2415b887710fa 0x1415a904d030e 0x2cc0008711011e)) (q (w 0x2ac003800301ce 0x2c00181e90e22 0x6c00080328007 0x2d40558003024a) (w 0x2e 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  intro h23 h39 h55 h59 h61 h95 h97 h109 h110 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569788 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3869,(R u1 Z8 1),(R u1 Z8 1)⟩,Z789,Z1534,Z2652⟩,⟨⟨Z247,Z3977,Z247,Z247⟩,Z970,(R u34 Z1812 34),(R u61 Z2930 61)⟩,⟨⟨Z455,Z4097,Z455,Z455⟩,(R u23 Z1190 23),Z2064,Z3359⟩,⟨Z646,(R (R Z1367 u31 31) u59 59),Z2255,Z3642⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3911,(R u1 Z92 1),(R u1 Z92 1)⟩,Z814,(R u127 (R u95 Z1598 95) 127),Z2693⟩,⟨⟨(R u39 Z309 39),Z4006,(R u39 Z309 39),(R u39 Z309 39)⟩,(R u82 Z1012 82),(R u39 Z1868 39),(R u126 Z2992 126)⟩,⟨⟨Z530,Z4139,Z530,Z530⟩,(R Z1230 u87 87),(R u34 Z2122 34),Z3488⟩,⟨Z676,Z1413,(R u109 Z2320 109),Z3721⟩⟩,⟨⟨⟨Z139,Z3932,Z139,Z139⟩,(R u18 (R u1 Z840 1) 18),(R Z1658 u128 128),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z378,Z4044,Z378,Z378⟩,Z1076,(R u98 Z1937 98),Z3111⟩,⟨⟨Z557,Z4159,Z557,Z557⟩,Z1280,(R (R Z2191 u47 47) u59 59),Z3542⟩,⟨(R Z721 u110 110),Z1440,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3774⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3956,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z914 82),(R u39 Z1752 39),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4065,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1115 82),(R u39 Z2021 39),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨Z607,(R u82 Z1322 82),Z2228,Z3601⟩,⟨(R u95 Z758 95),Z1481,Z2594,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3875,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z793,(R u126 Z1539 126),Z2670⟩,⟨⟨Z276,Z3984,Z276,Z276⟩,(R u18 Z982 18),(R u98 Z1826 98),Z2948⟩,⟨⟨Z498,Z4117,Z498,Z498⟩,Z1197,(R u109 Z2091 109),Z3403⟩,⟨Z652,(R u95 Z1384 95),Z2259,Z3670⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3915,(R u1 Z102 1),(R u1 Z102 1)⟩,Z818,Z1623,Z2699⟩,⟨⟨(R u39 (R u23 Z316 23) 39),Z4010,(R u39 (R u23 Z316 23) 39),(R u39 (R u23 Z316 23) 39)⟩,(R u23 Z1027 23),(R u109 Z1898 109),(R u126 Z2998 126)⟩,⟨⟨Z539,Z4144,Z539,Z539⟩,Z1235,(R u34 Z2135 34),Z3495⟩,⟨Z681,Z1424,(R (R (R u109 Z2327 109) u110 110) u125 125),Z3745⟩⟩,⟨⟨⟨Z173,Z3936,Z173,Z173⟩,(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1669 1) 34),(R u126 Z2781 126)⟩,⟨⟨Z391,Z4048,Z391,Z391⟩,(R u18 Z1083 18),(R u98 Z1950 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z564,Z4165,Z564,Z564⟩,Z1288,Z2198,Z3560⟩,⟨Z725,Z1447,Z2525,Z3791⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3961,(R u1 Z212 1),(R u1 Z212 1)⟩,Z926,Z1780,Z2898⟩,⟨⟨(R u1 Z424 1),Z4072,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1126,Z2031,Z3318⟩,⟨Z614,(R u82 Z1329 82),Z2233,Z3615⟩,⟨Z777,(R Z1498 u125 125),(R (R Z2619 u55 55) u59 59),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3897,(R u65 Z28 65),(R u65 Z28 65)⟩,Z797,(R u126 Z1545 126),Z2679⟩,⟨⟨Z293,Z3988,Z293,Z293⟩,(R u82 Z997 82),(R u98 Z1836 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z513,Z4121,Z513,Z513⟩,Z1222,(R u109 Z2097 109),Z3439⟩,⟨(R u109 Z657 109),Z1398,Z2266,Z3686⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3920,(R u65 Z117 65),(R u65 Z117 65)⟩,Z822,(R (R Z1631 u31 31) u64 64),(R u61 Z2717 61)⟩,⟨⟨(R u39 (R u23 Z320 23) 39),Z4014,(R u39 (R u23 Z320 23) 39),(R u39 (R u23 Z320 23) 39)⟩,Z1048,(R u34 Z1910 34),(R u126 Z3010 126)⟩,⟨⟨Z544,Z4148,Z544,Z544⟩,Z1248,(R u98 Z2152 98),Z3506⟩,⟨Z700,Z1429,(R (R Z2354 u45 45) u62 62),Z3761⟩⟩,⟨⟨⟨Z177,Z3942,Z177,Z177⟩,(R u82 Z901 82),(R u98 Z1736 98),(R u126 Z2788 126)⟩,⟨⟨Z401,Z4056,Z401,Z401⟩,(R u18 Z1094 18),(R (R (R u39 Z1983 39) u47 47) u55 55),(R u63 (R u61 Z3135 61) 63)⟩,⟨Z588,(R u18 Z1299 18),(R Z2218 u111 111),Z3574⟩,⟨(R Z745 u31 31),(R u61 Z1465 61),(R u34 (R u18 Z2551 18) 34),Z3800⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3966,(R u65 Z226 65),(R u65 Z226 65)⟩,Z941,(R (R Z1794 u97 97) u103 103),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4076,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2054,Z3327⟩,⟨Z618,Z1337,Z2240,Z3619⟩,⟨Z781,Z1503,Z2636,Z3860⟩⟩⟩,⟨⟨⟨⟨Z88,Z3903,Z88,Z88⟩,Z808,(R u127 (R u95 Z1586 95) 127),Z2683⟩,⟨⟨Z300,Z3996,Z300,Z300⟩,(R u82 Z1007 82),(R u98 Z1841 98),Z2968⟩,⟨⟨Z524,Z4135,Z524,Z524⟩,Z1226,(R u109 Z2109 109),Z3463⟩,⟨(R u109 Z663 109),Z1403,Z2270,Z3704⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3925,(R u65 Z127 65),(R u65 Z127 65)⟩,Z827,(R u95 Z1637 95),Z2736⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4039,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,Z1069,(R u34 Z1922 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z548,Z4154,Z548,Z548⟩,Z1267,(R Z2166 u110 110),Z3536⟩,⟨Z714,Z1436,(R (R Z2459 u47 47) u64 64),Z3765⟩⟩,⟨⟨⟨Z187,Z3950,Z187,Z187⟩,(R u82 Z907 82),(R u98 Z1742 98),(R u126 Z2799 126)⟩,⟨⟨Z405,Z4060,Z405,Z405⟩,(R u82 Z1108 82),(R u39 Z2014 39),(R u126 Z3221 126)⟩,⟨Z598,(R u18 Z1308 18),(R (R Z2222 u111 111) u123 123),Z3579⟩,⟨(R (R Z750 u31 31) u47 47),(R u95 Z1474 95),(R u98 (R u82 Z2577 82) 98),Z3823⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3973,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z964 u87 87),(R u34 Z1801 34),Z2912⟩,⟨⟨(R u65 Z447 65),Z4087,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u23 Z1185 23),(R Z2058 u103 103),Z3337⟩,⟨Z630,Z1355,Z2250,Z3635⟩,⟨Z785,Z1529,(R Z2644 u123 123),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3870,(R u1 Z12 1),(R u1 Z12 1)⟩,Z790,(R u126 Z1535 126),Z2656⟩,⟨⟨Z249,Z3978,Z249,Z249⟩,(R u18 Z971 18),(R u34 Z1813 34),(R u61 Z2931 61)⟩,⟨⟨Z486,Z4099,Z486,Z486⟩,(R u23 Z1191 23),Z2068,Z3395⟩,⟨(R u109 Z648 109),(R u95 Z1368 95),Z2256,Z3651⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3912,(R u1 Z99 1),(R u1 Z99 1)⟩,Z815,(R u95 (R Z1600 u87 87) 95),Z2694⟩,⟨⟨(R u39 (R u23 Z310 23) 39),Z4007,(R u39 (R u23 Z310 23) 39),(R u39 (R u23 Z310 23) 39)⟩,Z1021,(R Z1877 u45 45),Z2994⟩,⟨⟨Z531,Z4141,Z531,Z531⟩,(R Z1231 u87 87),(R u34 Z2125 34),Z3489⟩,⟨Z677,Z1415,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3722⟩⟩,⟨⟨⟨Z146,Z3933,Z146,Z146⟩,(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1663 1) 34),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z379,Z4045,Z379,Z379⟩,(R u18 Z1077 18),(R u98 Z1938 98),Z3112⟩,⟨⟨Z558,Z4160,Z558,Z558⟩,Z1282,(R (R Z2193 u47 47) u59 59),Z3543⟩,⟨(R Z722 u110 110),Z1441,(R (R Z2486 u111 111) u128 128),Z3784⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3957,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 (R Z916 u66 66) 82),(R u39 Z1763 39),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4068,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1119 82),Z2026,(R u126 (R (R Z3228 u110 110) u125 125) 126)⟩,⟨Z611,(R u82 Z1323 82),Z2229,Z3602⟩,⟨(R u95 Z762 95),(R u95 Z1484 95),Z2604,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,Z794,Z1540,Z2671⟩,⟨⟨Z287,Z3985,Z287,Z287⟩,(R u18 Z983 18),(R u98 Z1827 98),Z2958⟩,⟨⟨(R Z509 u66 66),Z4118,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1199,Z2093,Z3422⟩,⟨(R u109 Z653 109),(R Z1391 u123 123),Z2261,Z3680⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3916,(R u1 Z103 1),(R u1 Z103 1)⟩,Z819,(R (R Z1628 u31 31) u64 64),Z2700⟩,⟨⟨(R u23 Z317 23),Z4011,(R u23 Z317 23),(R u23 Z317 23)⟩,(R u23 Z1037 23),(R (R Z1901 u97 97) u103 103),(R u126 Z3003 126)⟩,⟨⟨Z541,Z4145,Z541,Z541⟩,Z1236,(R u34 Z2137 34),Z3496⟩,⟨Z690,Z1426,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3756⟩⟩,⟨⟨⟨Z174,Z3937,Z174,Z174⟩,(R u18 Z887 18),(R u34 Z1723 34),Z2782⟩,⟨⟨Z393,Z4050,Z393,Z393⟩,(R u18 Z1087 18),(R u39 Z1965 39),(R (R Z3120 u123 123) u128 128)⟩,⟨Z565,(R u18 Z1290 18),Z2200,Z3561⟩,⟨Z726,(R u61 Z1454 61),(R Z2537 u97 97),Z3792⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3962,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u23 Z934 23),Z1781,Z2901⟩,⟨⟨(R u1 Z426 1),Z4073,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u23 Z1135 23),Z2051,Z3321⟩,⟨Z615,(R u82 Z1331 82),Z2235,Z3616⟩,⟨Z778,Z1500,(R (R Z2620 u55 55) u59 59),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3899,(R u65 Z29 65),(R u65 Z29 65)⟩,Z804,(R u126 Z1546 126),Z2680⟩,⟨⟨(R Z295 u66 66),Z3989,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z998 82),(R u98 Z1837 98),(R Z2963 u125 125)⟩,⟨⟨Z518,Z4122,Z518,Z518⟩,Z1223,(R u109 Z2102 109),Z3445⟩,⟨Z658,Z1399,Z2267,Z3688⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3921,(R u65 Z118 65),(R u65 Z118 65)⟩,Z823,(R u95 Z1633 95),(R u61 Z2720 61)⟩,⟨⟨Z328,Z4034,Z328,Z328⟩,Z1057,(R u34 Z1911 34),Z3015⟩,⟨⟨Z545,Z4149,Z545,Z545⟩,Z1251,(R u98 Z2157 98),Z3517⟩,⟨Z702,Z1430,Z2435,Z3762⟩⟩,⟨⟨⟨Z184,Z3944,Z184,Z184⟩,(R u82 Z902 82),(R u98 Z1737 98),Z2789⟩,⟨⟨Z402,Z4057,Z402,Z402⟩,Z1100,(R (R (R u39 Z1984 39) u47 47) u55 55),(R u63 (R u61 Z3137 61) 63)⟩,⟨Z590,(R u18 Z1303 18),(R (R Z2219 u111 111) u123 123),Z3575⟩,⟨(R (R Z747 u31 31) u47 47),(R u61 Z1466 61),(R u34 (R u18 Z2557 18) 34),Z3813⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3967,(R u65 Z227 65),(R u65 Z227 65)⟩,Z952,(R (R Z1795 u97 97) u103 103),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4077,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2055,Z3328⟩,⟨Z619,Z1341,Z2241,Z3620⟩,⟨Z782,Z1512,(R (R Z2641 u119 119) u123 123),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3904,(R u1 Z89 1),(R u1 Z89 1)⟩,Z810,(R u127 (R u95 Z1589 95) 127),Z2690⟩,⟨⟨Z305,Z3999,Z305,Z305⟩,(R u82 Z1008 82),Z1850,Z2969⟩,⟨⟨Z525,Z4136,Z525,Z525⟩,Z1227,(R Z2114 u97 97),Z3464⟩,⟨(R u109 Z664 109),Z1404,Z2271,Z3706⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3926,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 (R u1 Z833 1) 18),(R u95 Z1640 95),Z2745⟩,⟨⟨Z353,Z4041,Z353,Z353⟩,(R Z1070 u87 87),(R u34 Z1923 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z551,Z4155,Z551,Z551⟩,Z1268,Z2170,Z3538⟩,⟨Z718,Z1437,(R (R Z2460 u47 47) u64 64),Z3769⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3952,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z909 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2802⟩,⟨⟨Z406,Z4061,Z406,Z406⟩,(R u82 Z1109 82),(R u39 Z2016 39),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨Z599,Z1311,Z2223,Z3582⟩,⟨Z752,(R u95 Z1475 95),(R u98 (R u82 Z2583 82) 98),Z3826⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3974,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z965 u87 87),(R u34 Z1802 34),(R u61 Z2917 61)⟩,⟨⟨(R u65 Z449 65),Z4091,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u23 Z1186 23),(R Z2059 u103 103),Z3339⟩,⟨Z632,(R (R Z1363 u31 31) u59 59),Z2252,Z3637⟩,⟨Z786,(R u126 Z1530 126),(R (R Z2645 u119 119) u123 123),Z3865⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3871,(R u1 Z14 1),(R u1 Z14 1)⟩,Z791,(R u126 Z1536 126),Z2664⟩,⟨⟨Z261,Z3979,Z261,Z261⟩,(R u18 Z972 18),(R u34 Z1814 34),Z2932⟩,⟨⟨Z489,Z4115,Z489,Z489⟩,(R u23 Z1192 23),(R Z2085 u45 45),Z3397⟩,⟨Z650,(R u95 Z1372 95),Z2257,Z3661⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3913,(R u1 Z100 1),(R u1 Z100 1)⟩,Z816,Z1606,Z2696⟩,⟨⟨(R u23 Z314 23),Z4008,(R u23 Z314 23),(R u23 Z314 23)⟩,Z1023,(R u109 Z1886 109),Z2995⟩,⟨⟨Z532,Z4142,Z532,Z532⟩,(R Z1232 u87 87),(R u34 Z2128 34),Z3491⟩,⟨Z679,Z1418,(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3724⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3934,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1666 1) 34),Z2753⟩,⟨⟨Z382,Z4046,Z382,Z382⟩,(R u18 Z1081 18),(R u98 Z1943 98),Z3113⟩,⟨⟨Z559,Z4162,Z559,Z559⟩,Z1285,(R (R Z2195 u47 47) u59 59),Z3553⟩,⟨(R Z723 u110 110),Z1442,Z2488,Z3787⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3958,(R u1 Z207 1),(R u1 Z207 1)⟩,Z917,(R u39 Z1765 39),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4070,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1120 82),Z2028,(R (R u126 (R Z3229 u110 110) 126) u128 128)⟩,⟨Z612,(R u82 Z1325 82),Z2230,Z3613⟩,⟨(R u95 Z764 95),(R u95 Z1485 95),(R (R Z2615 u55 55) u59 59),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3895,(R u65 Z25 65),(R u65 Z25 65)⟩,Z795,(R u126 Z1541 126),Z2673⟩,⟨⟨Z288,Z3986,Z288,Z288⟩,(R u18 Z984 18),(R u98 Z1828 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z510 u66 66),Z4119,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1200,Z2094,Z3428⟩,⟨(R u109 Z654 109),Z1394,Z2262,Z3683⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3918,(R u65 Z115 65),(R u65 Z115 65)⟩,Z820,(R (R Z1629 u31 31) u64 64),(R u61 Z2708 61)⟩,⟨⟨(R u39 Z318 39),Z4012,(R u39 Z318 39),(R u39 Z318 39)⟩,(R u23 Z1038 23),Z1905,(R u126 Z3004 126)⟩,⟨⟨Z542,Z4146,Z542,Z542⟩,Z1239,(R u98 Z2145 98),Z3498⟩,⟨Z692,Z1427,Z2342,Z3758⟩⟩,⟨⟨⟨Z175,Z3938,Z175,Z175⟩,(R u18 Z890 18),(R u34 (R Z1729 u2 2) 34),Z2783⟩,⟨⟨Z398,Z4051,Z398,Z398⟩,(R u18 Z1089 18),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z3122 u123 123) u128 128)⟩,⟨Z572,(R u18 Z1293 18),Z2211,Z3566⟩,⟨Z729,(R u61 Z1456 61),(R Z2538 u97 97),Z3794⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3964,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u23 Z935 23),Z1782,Z2904⟩,⟨⟨Z429,Z4074,Z429,Z429⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2052,Z3324⟩,⟨Z616,(R u82 Z1332 82),Z2236,Z3617⟩,⟨Z779,Z1501,Z2623,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3901,(R u65 Z31 65),(R u65 Z31 65)⟩,Z805,Z1547,Z2681⟩,⟨⟨(R Z296 u66 66),Z3991,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z999 82),(R u98 Z1838 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z519,Z4133,Z519,Z519⟩,Z1224,(R u109 Z2103 109),Z3452⟩,⟨(R u109 Z659 109),Z1400,Z2268,Z3697⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3923,(R u65 Z125 65),(R u65 Z125 65)⟩,Z824,(R u95 Z1634 95),Z2732⟩,⟨⟨Z331,Z4035,Z331,Z331⟩,Z1058,(R u34 Z1916 34),Z3071⟩,⟨⟨Z546,Z4150,Z546,Z546⟩,Z1260,(R u98 Z2158 98),Z3524⟩,⟨Z703,Z1432,(R (R Z2456 u47 47) u64 64),Z3763⟩⟩,⟨⟨⟨Z185,Z3945,Z185,Z185⟩,(R u82 Z903 82),(R u98 Z1739 98),(R u126 Z2793 126)⟩,⟨⟨Z403,Z4058,Z403,Z403⟩,(R u82 Z1103 82),Z2011,(R u63 (R u61 Z3139 61) 63)⟩,⟨Z593,(R u18 Z1305 18),(R Z2220 u123 123),Z3577⟩,⟨(R (R Z748 u31 31) u47 47),(R u61 Z1467 61),(R u34 (R u18 Z2560 18) 34),Z3816⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3970,(R u65 Z231 65),(R u65 Z231 65)⟩,Z953,Z1799,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4081,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1182,Z2056,Z3333⟩,⟨Z620,Z1344,Z2242,Z3632⟩,⟨Z783,Z1514,(R (R Z2642 u119 119) u123 123),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3907,(R u1 Z90 1),(R u1 Z90 1)⟩,Z812,(R u127 (R u95 Z1592 95) 127),Z2691⟩,⟨⟨(R u39 Z307 39),Z4000,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u82 Z1009 82),Z1852,Z2981⟩,⟨⟨Z528,Z4137,Z528,Z528⟩,Z1228,Z2117,Z3465⟩,⟨Z665,Z1407,Z2273,Z3716⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3929,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 (R u1 Z836 1) 18),Z1643,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z362,Z4042,Z362,Z362⟩,(R Z1072 u87 87),(R u34 Z1924 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z554,Z4156,Z554,Z554⟩,Z1274,Z2179,Z3539⟩,⟨(R Z719 u110 110),Z1438,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3771⟩⟩,⟨⟨⟨Z194,Z3954,Z194,Z194⟩,(R u82 Z910 82),Z1746,Z2859⟩,⟨⟨(R u1 Z411 1),Z4062,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1113 82),(R u39 Z2019 39),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z605,(R u82 Z1316 82),Z2224,Z3591⟩,⟨(R u95 Z753 95),(R u95 Z1476 95),(R u98 (R u82 Z2586 82) 98),Z3828⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3975,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z966 u87 87),(R u34 Z1803 34),(R u61 Z2919 61)⟩,⟨⟨(R u65 Z450 65),Z4093,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u23 Z1187 23),(R Z2060 u103 103),Z3351⟩,⟨(R Z643 u45 45),(R (R Z1364 u31 31) u59 59),Z2253,Z3639⟩,⟨Z787,Z1532,(R (R Z2646 u119 119) u123 123),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3872,(R u1 Z16 1),(R u1 Z16 1)⟩,Z792,Z1538,Z2665⟩,⟨⟨Z275,Z3983,Z275,Z275⟩,(R u18 Z981 18),(R u34 Z1815 34),Z2946⟩,⟨⟨Z497,Z4116,Z497,Z497⟩,Z1196,(R Z2089 u45 45),Z3399⟩,⟨(R u109 Z651 109),(R u95 Z1378 95),Z2258,Z3665⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3914,(R u1 Z101 1),(R u1 Z101 1)⟩,Z817,Z1617,Z2697⟩,⟨⟨(R u39 Z315 39),Z4009,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u23 Z1025 23),(R u109 Z1887 109),(R u126 Z2997 126)⟩,⟨⟨Z534,Z4143,Z534,Z534⟩,(R Z1233 u87 87),(R u34 Z2134 34),Z3493⟩,⟨Z680,Z1423,(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3729⟩⟩,⟨⟨⟨Z172,Z3935,Z172,Z172⟩,(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1668 1) 34),(R Z2778 u62 62)⟩,⟨⟨Z383,Z4047,Z383,Z383⟩,(R u18 Z1082 18),(R u98 Z1944 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z562,Z4163,Z562,Z562⟩,Z1287,(R (R Z2196 u47 47) u59 59),Z3559⟩,⟨Z724,Z1446,Z2513,Z3789⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3959,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u23 Z922 23),Z1770,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u1 Z423 1),Z4071,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1121 82),Z2029,Z3317⟩,⟨Z613,(R u82 Z1328 82),Z2231,Z3614⟩,⟨(R Z772 u111 111),(R u95 Z1487 95),(R (R Z2616 u55 55) u59 59),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3896,(R u65 Z26 65),(R u65 Z26 65)⟩,Z796,(R u126 Z1542 126),Z2678⟩,⟨⟨Z289,Z3987,Z289,Z289⟩,(R u18 Z985 18),(R u98 Z1829 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z512,Z4120,Z512,Z512⟩,Z1202,(R u109 Z2096 109),Z3434⟩,⟨Z656,Z1395,Z2265,Z3684⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3919,(R u65 Z116 65),(R u65 Z116 65)⟩,Z821,(R (R Z1630 u31 31) u64 64),(R u61 Z2709 61)⟩,⟨⟨(R u39 (R u23 Z319 23) 39),Z4013,(R u39 (R u23 Z319 23) 39),(R u39 (R u23 Z319 23) 39)⟩,(R u23 Z1039 23),(R u34 Z1906 34),Z3007⟩,⟨⟨Z543,Z4147,Z543,Z543⟩,Z1247,(R u98 Z2151 98),Z3500⟩,⟨Z698,Z1428,Z2344,Z3760⟩⟩,⟨⟨⟨Z176,Z3940,Z176,Z176⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1735 98),(R u126 Z2787 126)⟩,⟨⟨Z400,Z4054,Z400,Z400⟩,(R u18 Z1093 18),(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z3123 u128 128)⟩,⟨Z580,(R u18 Z1297 18),(R (R Z2217 u111 111) u123 123),Z3572⟩,⟨Z735,(R u61 Z1457 61),(R Z2539 u97 97),Z3799⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3965,(R u65 Z225 65),(R u65 Z225 65)⟩,Z937,Z1792,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4075,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2053,Z3325⟩,⟨Z617,(R u82 Z1334 82),Z2239,Z3618⟩,⟨Z780,Z1502,Z2624,Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3902,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z807,(R u127 (R u95 Z1583 95) 127),Z2682⟩,⟨⟨(R Z298 u66 66),Z3995,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1000 82),(R u98 Z1839 98),Z2965⟩,⟨⟨Z522,Z4134,Z522,Z522⟩,Z1225,Z2106,Z3460⟩,⟨(R u109 Z660 109),Z1401,Z2269,Z3703⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3924,(R u65 Z126 65),(R u65 Z126 65)⟩,Z826,(R u95 Z1635 95),Z2733⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z4036,(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,Z1059,(R u34 Z1917 34),Z3091⟩,⟨⟨Z547,Z4153,Z547,Z547⟩,Z1265,(R u98 Z2163 98),Z3527⟩,⟨Z705,Z1433,(R (R Z2458 u47 47) u64 64),Z3764⟩⟩,⟨⟨⟨Z186,Z3946,Z186,Z186⟩,(R u82 Z906 82),(R u98 Z1740 98),(R u126 Z2794 126)⟩,⟨⟨Z404,Z4059,Z404,Z404⟩,(R u82 Z1107 82),(R u39 Z2013 39),(R (R u61 (R Z3149 u45 45) 61) u62 62)⟩,⟨Z594,(R u18 Z1306 18),(R (R Z2221 u111 111) u123 123),Z3578⟩,⟨(R (R Z749 u31 31) u47 47),(R Z1468 u31 31),(R u34 (R u18 Z2561 18) 34),Z3817⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3972,(R u65 Z232 65),(R u65 Z232 65)⟩,Z963,(R u34 Z1800 34),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z446 65),Z4085,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u23 Z1184 23),Z2057,Z3335⟩,⟨Z621,Z1349,Z2247,Z3633⟩,⟨Z784,(R Z1525 u62 62),(R Z2643 u119 119),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3909,(R u1 Z91 1),(R u1 Z91 1)⟩,Z813,(R u127 (R u95 Z1595 95) 127),Z2692⟩,⟨⟨(R u23 Z308 23),Z4005,(R u23 Z308 23),(R u23 Z308 23)⟩,(R u82 Z1011 82),(R u39 Z1856 39),(R Z2990 u62 62)⟩,⟨⟨Z529,Z4138,Z529,Z529⟩,(R Z1229 u87 87),(R u34 Z2119 34),Z3467⟩,⟨Z671,Z1412,Z2275,Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3931,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 (R u1 Z838 1) 18),Z1644,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z377,Z4043,Z377,Z377⟩,(R Z1075 u87 87),(R u98 Z1932 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z556,Z4158,Z556,Z556⟩,Z1277,Z2185,Z3540⟩,⟨(R Z720 u110 110),Z1439,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3773⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3955,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z912 82),(R u39 Z1751 39),Z2878⟩,⟨⟨(R u1 Z414 1),Z4063,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1114 82),(R u39 Z2020 39),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨Z606,(R u82 Z1319 82),Z2226,Z3596⟩,⟨(R u95 Z756 95),Z1479,(R u98 (R u82 Z2587 82) 98),Z3829⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3976,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z969 u87 87),(R u34 Z1811 34),Z2922⟩,⟨⟨(R u65 Z452 65),Z4095,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u23 Z1189 23),Z2063,Z3357⟩,⟨Z645,(R (R Z1366 u31 31) u59 59),Z2254,Z3641⟩,⟨Z788,(R u126 Z1533 126),Z2647,Z3868⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
