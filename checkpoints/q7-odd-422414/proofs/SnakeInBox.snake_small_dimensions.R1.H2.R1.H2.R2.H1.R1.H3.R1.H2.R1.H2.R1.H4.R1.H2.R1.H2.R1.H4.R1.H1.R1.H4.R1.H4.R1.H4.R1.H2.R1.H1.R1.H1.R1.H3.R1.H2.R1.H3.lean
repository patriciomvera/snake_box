import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2576215 : Store4 := (node (node (node (node (node (lf 155659) (lf 1417379) (lf 14832803989) (lf 3228003)) (node (lf 87420906365063) (lf 35737416622121) (lf 1843297) (lf 136349643374616)) (node (lf 100615582834823) (lf 106115288703129) (lf 1080992568866095278) (lf 13087653934)) (node (lf 1288047087694561294) (lf 113812943986823) (lf 3162391) (lf 16107044931))) (node (node (lf 9597689991) (lf 100617059377319) (lf 1777753) (lf 3252619)) (node (lf 720655664502898824) (lf 1466419) (lf 1876195) (lf 131951865233436)) (node (lf 84626873552489231146975240) (lf 12953542837) (lf 1099011914909499570) (lf 117659958689846)) (node (lf 35736342749209) (lf 14564270217) (lf 3162411) (lf 15369683030))) (node (node (lf 110511187435657) (lf 12416589993) (lf 136903762043081) (lf 102264245534736)) (node (lf 12013756563) (lf 16443154611) (lf 66528037642313) (lf 126454441230366)) (node (lf 50029859676187) (lf 1581121) (lf 136905574121688) (lf 15369453626)) (node (lf 88521357631633) (lf 14832738445) (lf 3350935) (lf 126458870415456))) (node (node (lf 112710479126669) (lf 8633859947400709554314) (lf 6107521051) (lf 10939990040)) (node (lf 47830836387863) (lf 101167352037526) (lf 1062978719843958954) (lf 14362632278)) (node (lf 837755303000948874) (lf 1859779) (lf 3162371) (lf 131954281152576)) (node (lf 123708011454609) (lf 63228026216531) (lf 3342675) (lf 131957099724906)))) (node (node (node (lf 1335431) (lf 1876137) (lf 1540279456911474710) (lf 3424615)) (node (lf 113810124972175) (lf 62126769446957) (lf 15101296800) (lf 100066027552796)) (node (lf 118208171532435) (lf 136901614182553) (lf 1990771) (lf 123156980039726)) (node (lf 720663361889681550) (lf 118211393151111) (lf 3359007) (lf 16644595832))) (node (node (lf 11208351879) (lf 100617059360903) (lf 66526426882073) (lf 3473785)) (node (lf 792721505079361672) (lf 133603213615283) (lf 1892455) (lf 10940039198)) (node (lf 119307817394327) (lf 12550840477) (lf 16712114419) (lf 126456051843126)) (node (lf 53330676293663) (lf 50033081294923) (lf 3440943) (lf 133055269191766))) (node (node (lf 1812062219) (lf 15637881001) (lf 123709622493337) (lf 113259361976336)) (node (lf 15944596496403) (lf 1482901) (lf 136905372803273) (lf 136350046027806)) (node (lf 50029859659795) (lf 175926222913568) (lf 1121530463204868280) (lf 133053390143546)) (node (lf 106113677910169) (lf 5302214727) (lf 3473729) (lf 136354475212896))) (node (node (lf 25839664226311) (lf 1450157) (lf 53332555817037) (lf 105563317338136)) (node (lf 30238650327059) (lf 35737953558553) (lf 16175177933) (lf 15033720928)) (node (lf 10537361557) (lf 1745091) (lf 3260675) (lf 13826023502)) (node (lf 319523) (lf 963886882651390098) (lf 3490135) (lf 136355548954736)))) (node (node (node (lf 1597579) (lf 1026919682631073954) (lf 119311441748119) (lf 3228009)) (node (lf 113810124955783) (lf 106114751766673) (lf 106994141370980030466244642) (lf 13087506460)) (node (lf 118209782210711) (lf 1531963) (lf 7718330419) (lf 131953073193006)) (node (lf 87971601760398) (lf 1646665) (lf 3490079) (lf 15369617486))) (node (node (lf 13356032135) (lf 8486285992611741450374) (lf 66526963769369) (lf 3416479)) (node (lf 3422740499) (lf 133603213598867) (lf 1612345298024710182) (lf 105563719991326)) (node (lf 7969714099905612644488) (lf 12953493661) (lf 16712114389) (lf 136351656640566)) (node (lf 35736342732817) (lf 129206509461643) (lf 3277107) (lf 1876058))) (node (node (lf 10403029131) (lf 90068884532266470469812234) (lf 136904298930329) (lf 15369109520)) (node (lf 117108525703317) (lf 1396146674501828630) (lf 8855486620552901755048) (lf 12483584058)) (node (lf 87421711769747) (lf 1597507) (lf 876635) (lf 113262583201856)) (node (lf 123708011454623) (lf 113813011087502) (lf 3178821) (lf 16107044965))) (node (node (lf 25840603750411) (lf 1360113478899417126) (lf 15101305045) (lf 117657945423896)) (node (lf 47832446984199) (lf 101717107974297) (lf 1974479) (lf 16107044899)) (node (lf 10805813397) (lf 1745101) (lf 3449251) (lf 1597530)) (node (lf 1368227) (lf 7852433429) (lf 3539291) (lf 1368227)))) (node (node (node (lf 1105927) (lf 56628540203047) (lf 972895731106496662) (lf 3482023)) (node (lf 7600842271574514024582) (lf 132503030800529) (lf 8929278099347788546210) (lf 123155772080156)) (node (lf 7896026202252887867526) (lf 12550824107) (lf 133605898215603) (lf 105565330604086)) (node (lf 18144022470673) (lf 14564270279) (lf 3162407) (lf 133054732320846))) (node (node (lf 92918464454791) (lf 11879653543) (lf 119311441764505) (lf 86871082516496)) (node (lf 12013707411) (lf 3557187605) (lf 1044962122311188646) (lf 117658348077086)) (node (lf 1269787) (lf 1581213) (lf 1693419988130267224) (lf 113262180548666)) (node (lf 53328528744465) (lf 893005) (lf 3424567) (lf 16241279066))) (node (node (lf 13624369291) (lf 102816082649227) (lf 9150593986187708924056) (lf 133050571571216)) (node (lf 17044108140563) (lf 101717107859607) (lf 15906726115) (lf 1597603)) (node (lf 102814874558603) (lf 811075) (lf 2007277) (lf 12885729344)) (node (lf 123708011454621) (lf 6510206993) (lf 3359055) (lf 128658296356966))) (node (node (lf 43433863536647) (lf 11745452175) (lf 15101304989) (lf 126454038577176)) (node (lf 118207768879251) (lf 136902151184567) (lf 1925295) (lf 100067235512366)) (node (lf 14832345229) (lf 1630279) (lf 3383707) (lf 15435874371)) (node (lf 434217) (lf 14832836821) (lf 3490145) (lf 434217))))) (node (node (node (node (lf 9518817198302440800262) (lf 1482915) (lf 1761367) (lf 3309923)) (node (lf 96216999387271) (lf 35737416622097) (lf 1585320401323098144) (lf 86871887822876)) (node (lf 118207768879239) (lf 136901614280857) (lf 1974385) (lf 113261375242286)) (node (lf 1288046537603203086) (lf 127008023060679) (lf 3424537) (lf 16107724912))) (node (node (lf 11208302727) (lf 100616656707719) (lf 66526426882133) (lf 3375481)) (node (lf 792713258540826760) (lf 92487031319405306755432466) (lf 1908965) (lf 133051376877596)) (node (lf 84628054252200188107210772) (lf 12953542829) (lf 133605831098546) (lf 12214550582)) (node (lf 53328528793625) (lf 15638012041) (lf 3244331) (lf 126458199326806))) (node (node (lf 110512261177481) (lf 11879653513) (lf 119311441666201) (lf 105562780467216)) (node (lf 14161240211) (lf 1515701) (lf 108807751488355205353373736) (lf 128653464518686)) (node (lf 50029725442067) (lf 35737953509409) (lf 136905574121656) (lf 126456320278586)) (node (lf 106113677910173) (lf 15906480269) (lf 3375425) (lf 128657893703776))) (node (node (lf 918828892453707914) (lf 3288703019) (lf 12765561280206010400794) (lf 95667712540696)) (node (lf 30238247673863) (lf 100617260679318) (lf 1941613) (lf 737315)) (node (lf 1286173) (lf 11953940565911115726914) (lf 3187075) (lf 133053792796736)) (node (lf 7084274890716363292816) (lf 102158438020455122562727954) (lf 3359063) (lf 133056611369066)))) (node (node (node (lf 1597575) (lf 1482925) (lf 1540279456911376406) (lf 3457383)) (node (lf 96217938911371) (lf 62126769446953) (lf 15101264032) (lf 102265050841116)) (node (lf 118209782145171) (lf 7084382990303170461848) (lf 7852679267) (lf 15369355310)) (node (lf 720663361889681550) (lf 127008023044231) (lf 3408159) (lf 117661569302606))) (node (node (lf 13355835527) (lf 127005875364007) (lf 66526963769429) (lf 3539321)) (node (lf 1812111379) (lf 102816619585683) (lf 1612345848116297798) (lf 95668115193886)) (node (lf 119307817394325) (lf 1532085) (lf 136905641320629) (lf 128655075131446)) (node (lf 18143888220177) (lf 50033081278475) (lf 3457327) (lf 136353804124246))) (node (node (lf 2885804043) (lf 15637749897) (lf 136903762026649) (lf 117657408552976)) (node (lf 29139004497941) (lf 2007221) (lf 136905372803241) (lf 11678277678)) (node (lf 32437673615371) (lf 1441187618644951072) (lf 942187) (lf 136351925076026)) (node (lf 123705863954585) (lf 5302181903) (lf 3506497) (lf 15436914790))) (node (node (lf 25840603766799) (lf 11879686285) (lf 53332555816989) (lf 10201096216)) (node (lf 47832446984211) (lf 66524816023607) (lf 8855504637150434525356) (lf 15436374118)) (node (lf 121506572230805) (lf 1679561) (lf 3285391) (lf 14362001475)) (node (lf 352291) (lf 1089987672217763986) (lf 3539287) (lf 136355683172466)))) (node (node (node (lf 1335443) (lf 1368103) (lf 119311441649815) (lf 3285391)) (node (lf 113811198828687) (lf 132503030833297) (lf 133606435250403) (lf 113260167282716)) (node (lf 118209782145159) (lf 3959840811) (lf 7718199347) (lf 133052584837166)) (node (lf 87421510402190) (lf 598087) (lf 3522847) (lf 126457662455886))) (node (node (lf 7305658333200028598407) (lf 8486322024707295297670) (lf 66526426767385) (lf 3383707)) (node (lf 3422773267) (lf 6863008549520194945170) (lf 15638257891) (lf 10603749406)) (node (lf 7969822190145161576596) (lf 1581237) (lf 16712114357) (lf 105565599039546)) (node (lf 53328528777233) (lf 1053954476615417994) (lf 3309875) (lf 15435874394))) (node (node (lf 10403045515) (lf 102816082665643) (lf 136903761928345) (lf 126453501706256)) (node (lf 954862087519248530) (lf 1396146674501730326) (lf 9150634525732254580904) (lf 12885426211)) (node (lf 87421711769739) (lf 581699) (lf 876603) (lf 117660629778496)) (node (lf 88521223381137) (lf 7583948877) (lf 3293509) (lf 16108003440))) (node (node (lf 43433863536651) (lf 1360113478899417102) (lf 123709890928797) (lf 10201284632)) (node (lf 84023517438318590189256710) (lf 136901614297269) (lf 1974447) (lf 16107462768)) (node (lf 14832378013) (lf 1876173) (lf 3482023) (lf 15033172035)) (node (lf 1400995) (lf 14564368595) (lf 3318163) (lf 1400995)))) (node (node (node (lf 1543626759) (lf 88858040197222780681601030) (lf 118761685926038) (lf 3539313)) (node (lf 1187857) (lf 132504104607889) (lf 827491) (lf 15369207836)) (node (lf 7896026205551422750854) (lf 12550824091) (lf 134156727894226) (lf 12214362166)) (node (lf 35736342749213) (lf 15638012103) (lf 3211559) (lf 136353267253326))) (node (node (lf 92919001325703) (lf 12416524455) (lf 123709622509769) (lf 10939924496)) (node (lf 10403111059) (lf 7852171315) (lf 1908841) (lf 10603937822)) (node (lf 17044376608787) (lf 1482909) (lf 1693419988130267192) (lf 117660227125306)) (node (lf 53330676293657) (lf 14832738507) (lf 3473719) (lf 16643981402))) (node (node (lf 13624500363) (lf 129205167055019) (lf 6241869907) (lf 136349106503696)) (node (lf 30238247673875) (lf 828762948696850582) (lf 130307900334251) (lf 13825064995)) (node (lf 102815008776339) (lf 1630403) (lf 2007261) (lf 15369502784)) (node (lf 106113677861009) (lf 7583948817) (lf 3457359) (lf 131956831289446))) (node (node (lf 43433863667727) (lf 792729753094504590) (lf 14832803997) (lf 128653061865496)) (node (lf 87421443301511) (lf 101717107875993) (lf 1892559) (lf 102266258800686)) (node (lf 1302559) (lf 56630687948871) (lf 3178761) (lf 15436636262)) (node (lf 434221) (lf 16443449557) (lf 3514795) (lf 434221))))) (node (node (node (node (lf 1138823) (lf 1417385) (lf 48934106587207) (lf 3342691)) (node (lf 113809185431687) (lf 62126769446959) (lf 15101296856) (lf 10940022812)) (node (lf 118209782161559) (lf 106115288604825) (lf 1657386792527921200) (lf 117659421818926)) (node (lf 88521357615247) (lf 118210990497927) (lf 3522841) (lf 16241942642))) (node (node (lf 13355786375) (lf 127005875314855) (lf 66526963769431) (lf 3424633)) (node (lf 792721505079378060) (lf 102816619602099) (lf 1941733) (lf 136349911810076)) (node (lf 84628054252200188107210760) (lf 12953542813) (lf 2007157) (lf 123157516910646)) (node (lf 35736342749201) (lf 1044953874296258696) (lf 3309867) (lf 128657222615126))) (node (node (lf 900812294652502150) (lf 15637815465) (lf 136903762043033) (lf 9664225296)) (node (lf 14161436819) (lf 12416622741) (lf 136904835915977) (lf 131951999451166)) (node (lf 50031738724379) (lf 175926222979120) (lf 136905573990584) (lf 128655343566906)) (node (lf 123705863954589) (lf 1062970472097464460) (lf 3408193) (lf 131956428636256))) (node (node (lf 1171471) (lf 7315234859) (lf 1810525) (lf 100065759117336)) (node (lf 47830433718279) (lf 1515577) (lf 16175177963) (lf 1335386)) (node (lf 10478164982626875818004) (lf 1646787) (lf 3195139) (lf 136352327729216)) (node (lf 8265006124671624773784) (lf 133605092925651) (lf 3424599) (lf 136355146301546)))) (node (node (node (lf 1204363) (lf 1876141) (lf 1540278906820018198) (lf 3506535)) (node (lf 113810124955787) (lf 62126769446929) (lf 123709823844512) (lf 105563585773596)) (node (lf 100615985488007) (lf 9150449853405433594024) (lf 7852679219) (lf 126455514972206)) (node (lf 87971601793174) (lf 8486430125394151096454) (lf 3440927) (lf 13825163342))) (node (node (lf 11208417415) (lf 127005875298439) (lf 66526426865689) (lf 3187075)) (node (lf 3422724115) (lf 133603213631667) (lf 1612345848116297766) (lf 100066161770526)) (node (lf 119309428072601) (lf 1532077) (lf 16443662549) (lf 131953610063926)) (node (lf 35736342732825) (lf 99740291233316286277107722) (lf 3506479) (lf 15033172058))) (node (node (lf 2885902347) (lf 8560118009301034123400) (lf 136904298930377) (lf 9664413712)) (node (lf 46731190542357) (lf 1499191) (lf 132506789159081) (lf 12215148598)) (node (lf 50029859659787) (lf 12953526433) (lf 942171) (lf 12885450816)) (node (lf 106113677910161) (lf 1504245711217672206) (lf 3522881) (lf 15704342629))) (node (node (lf 43432789811215) (lf 1941677) (lf 51133398294557) (lf 13087473688)) (node (lf 30238650327047) (lf 66524279136281) (lf 1974507) (lf 15704342563)) (node (lf 10537361549) (lf 1745097) (lf 3293443) (lf 14362894422)) (node (lf 417827) (lf 5973385299) (lf 3359067) (lf 417827)))) (node (node (node (lf 1597587) (lf 30239724216359) (lf 118211661586583) (lf 3375473)) (node (lf 6420178585566483398790) (lf 106114751733905) (lf 8634112179769926238370) (lf 117658213859356)) (node (lf 6715326495144419672198) (lf 3959840795) (lf 134706483716307) (lf 136351119769646)) (node (lf 1318945) (lf 7047028807) (lf 3178789) (lf 128656685744206))) (node (node (lf 9740205152083120300038) (lf 1384489) (lf 123709622509781) (lf 83572547584016)) (node (lf 5570453523) (lf 8929043885775664726162) (lf 15504007367) (lf 13087522846)) (node (lf 7969822186296669536392) (lf 12953428125) (lf 9150688575524852891828) (lf 12482797626)) (node (lf 53330676293661) (lf 1053955576127045770) (lf 3326259) (lf 15704342618))) (node (node (lf 11476787339) (lf 102815948431499) (lf 8265118743802991411352) (lf 128652524994576)) (node (lf 954862087519273109) (lf 1396146124410372118) (lf 1925227) (lf 12886237248)) (node (lf 102815008792731) (lf 614467) (lf 745531) (lf 12885639232)) (node (lf 123705863938201) (lf 7583948873) (lf 3342661) (lf 16242221170))) (node (node (lf 25840603750407) (lf 1360113478899384334) (lf 15101305037) (lf 123155503644696)) (node (lf 87421443301523) (lf 106115288719529) (lf 1925351) (lf 16241680498)) (node (lf 10537312397) (lf 1876181) (lf 3514795) (lf 15033983072)) (node (lf 1466531) (lf 14832804051) (lf 3375457) (lf 1466531)))) (node (node (node (lf 2617368583) (lf 88859811084653856798556166) (lf 118761685827734) (lf 3309941)) (node (lf 88520417992841) (lf 7084346957107568115856) (lf 860261) (lf 126454307012636)) (node (lf 1253401) (lf 12550758555) (lf 134156727894194) (lf 13087719478)) (node (lf 53328528793629) (lf 13490512009) (lf 3309863) (lf 14362034262))) (node (node (lf 110511187370119) (lf 11342766217) (lf 136904298930391) (lf 95667175669776)) (node (lf 12013723795) (lf 12416622771) (lf 66528037642343) (lf 123155906297886)) (node (lf 17044376608779) (lf 1417373) (lf 1693419988130136120) (lf 12482986042)) (node (lf 53330676293649) (lf 13758980237) (lf 3506487) (lf 15033213024))) (node (node (lf 86321394720907) (lf 129205167022219) (lf 6241869851) (lf 85772107743256)) (node (lf 17044108140551) (lf 101167352135846) (lf 15772442795) (lf 13825761358)) (node (lf 102815008776331) (lf 1663171) (lf 1941725) (lf 126456722931776)) (node (lf 123705863905425) (lf 7584096273) (lf 3490127) (lf 133056342933606))) (node (node (lf 81605370651179753903570950) (lf 1450033) (lf 14832738461) (lf 131951596797976)) (node (lf 100615985504407) (lf 136901614297257) (lf 1892527) (lf 105564793733166)) (node (lf 1288047087694594070) (lf 56630151012359) (lf 3260681) (lf 15704342595)) (node (lf 10773348927599370633250) (lf 14564368533) (lf 3539297) (lf 10773348927599370633250))))) (node (node (node (node (lf 1204359) (lf 1482921) (lf 1540279456911474758) (lf 3359079)) (node (lf 96217938927759) (lf 62125695688721) (lf 123709823844512) (lf 95667980976156)) (node (lf 100615985488019) (lf 136902151184553) (lf 132506990739632) (lf 11677679662)) (node (lf 87421577519247) (lf 127008023109831) (lf 3391773) (lf 16643981379))) (node (node (lf 10134610055) (lf 127004935774343) (lf 53332287348761) (lf 3449251)) (node (lf 792721505079378056) (lf 133602945179827) (lf 2007269) (lf 10603487262)) (node (lf 101715631349911) (lf 1581243) (lf 13724904574675183108148) (lf 15369420854)) (node (lf 53328528793617) (lf 1663051) (lf 3359023) (lf 131955757547606))) (node (node (lf 1138699) (lf 12416524425) (lf 136904298930389) (lf 13087408144)) (node (lf 7748434236364146507923) (lf 16443187381) (lf 136904835915945) (lf 133051511095326)) (node (lf 32437673615379) (lf 175926222979104) (lf 136904768684216) (lf 131953878499386)) (node (lf 88521357598865) (lf 1695823) (lf 3440961) (lf 133055940280416))) (node (node (lf 25839664226315) (lf 1417387) (lf 53332555817045) (lf 102264782405656)) (node (lf 47832447000599) (lf 35737953558581) (lf 15906726093) (lf 15033172003)) (node (lf 121506840682651) (lf 1679555) (lf 3227907) (lf 13825065027)) (node (lf 8265006124671490523280) (lf 133605092909203) (lf 3473751) (lf 133057014022256)))) (node (node (node (lf 1335435) (lf 1876149) (lf 119311441748167) (lf 3539303)) (node (lf 96217938911367) (lf 106114751783081) (lf 1859683) (lf 10469531676)) (node (lf 118208171532423) (lf 9150449853405299277976) (lf 7718330451) (lf 128654538260526)) (node (lf 87971601793166) (lf 8486466154191170060422) (lf 3473695) (lf 123159127523406))) (node (node (lf 13355901063) (lf 8486322024707362447522) (lf 66526963769417) (lf 3219847)) (node (lf 1812127763) (lf 133602945163411) (lf 1612345848116068390) (lf 102265185058846)) (node (lf 6789122479188201341064) (lf 1532061) (lf 16443662517) (lf 133053121708086)) (node (lf 53328528777241) (lf 129206509478091) (lf 3522863) (lf 827482))) (node (node (lf 5033517067) (lf 1400875) (lf 123709622395033) (lf 123154966773776)) (node (lf 99516339658901) (lf 1396146674501828646) (lf 136904835670185) (lf 12482723875)) (node (lf 50031738740763) (lf 106115221553312) (lf 942139) (lf 13087801408)) (node (lf 123705863954577) (lf 13893197967) (lf 3547567) (lf 15705350250))) (node (node (lf 43433863553039) (lf 1433647) (lf 51133398229021) (lf 113259898847256)) (node (lf 47832447049751) (lf 66524816023577) (lf 1974503) (lf 15704809578)) (node (lf 121506572230797) (lf 1876169) (lf 3326211) (lf 737347)) (node (lf 811043) (lf 7852433491) (lf 3391835) (lf 811043)))) (node (node (node (lf 873787397950750854) (lf 30239724199943) (lf 118761685926086) (lf 3457393)) (node (lf 7600842263877932630150) (lf 132504104607913) (lf 8929260084949279064226) (lf 10469720092)) (node (lf 7895918115861830975622) (lf 3959775259) (lf 134706483585203) (lf 102266795671606)) (node (lf 18144022470681) (lf 7047159881) (lf 3260709) (lf 131955220676686))) (node (node (lf 84122371432583) (lf 3825606697) (lf 136903762043093) (lf 85771570872336)) (node (lf 10403094675) (lf 3825639475) (lf 15504007335) (lf 113260301500446)) (node (lf 7969822190145161576584) (lf 1581229) (lf 2039929) (lf 13087752250)) (node (lf 35736342700049) (lf 1679437) (lf 3359031) (lf 16107044954))) (node (node (lf 13624270987) (lf 129205167038635) (lf 9150562459341049888920) (lf 131951059927056)) (node (lf 1237015) (lf 101717107957911) (lf 7315742819) (lf 1335363)) (node (lf 102814874558611) (lf 680003) (lf 16443613405) (lf 123158187999296)) (node (lf 123705863938193) (lf 7584096335) (lf 3342667) (lf 16644874360))) (node (node (lf 43432789794823) (lf 1360112928808026126) (lf 123709890863261) (lf 15369175064)) (node (lf 100615582834835) (lf 106115288719513) (lf 1925327) (lf 16644333688)) (node (lf 121506572181645) (lf 1026937276964864194) (lf 3547567) (lf 1876163)) (node (lf 1859747) (lf 16443416787) (lf 3440993) (lf 1859747)))) (node (node (node (lf 2617434119) (lf 88859811120682653817520134) (lf 118211594469526) (lf 3342709)) (node (lf 6493974569610265067656) (lf 8855301943827497320616) (lf 958565) (lf 128653330300956)) (node (lf 48929945346069) (lf 102816283967642) (lf 134156727763122) (lf 113261912113206)) (node (lf 18144022437905) (lf 15638143177) (lf 3326247) (lf 123159664394326))) (node (node (lf 92919001391241) (lf 15637749927) (lf 123709622509721) (lf 100065222246416)) (node (lf 14161207443) (lf 1482931) (lf 66527500755017) (lf 15369224222)) (node (lf 32437673631771) (lf 864793395117523100) (lf 1693419987324829752) (lf 123157785346106)) (node (lf 88521357631641) (lf 15906611405) (lf 3522871) (lf 15369764960))) (node (node (lf 95118293082253) (lf 6862972516324592599178) (lf 6107586587) (lf 86871619387416)) (node (lf 30238650343447) (lf 101167352135830) (lf 15772246187) (lf 14362001443)) (node (lf 711654513434574986) (lf 1728707) (lf 16376496348) (lf 128655746220096)) (node (lf 123708011454617) (lf 1728595) (lf 3539279) (lf 136354877866086))) (node (node (lf 87420906365067) (lf 35737416622125) (lf 1008927826794610844) (lf 133051108442136)) (node (lf 118208171548823) (lf 136901614297241) (lf 1695919) (lf 11677491246)) (node (lf 1288047087694594062) (lf 118211393167559) (lf 3244303) (lf 15705071722)) (node (lf 1384611) (lf 16443482325) (lf 3162467) (lf 1384611))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa1e143828d0df9 0xa1c31e82850c85 0x1fb61eb879a850f 0x1fc63f487ef8f92) (w 0x170c303c6330c0d 0x1fd631985888fe7 0x1fe60be87f78b86 0x18243fdc6270b51)) (q (w 0x1f0425e87c88ffb 0x12f421886788fff 0x200e31985c29003 0x5f4402c7f70691) (w 0x1f14218867c900f 0x15cc31448098fd2 0x1732314c60b0a76 0x202e1a585cd8aee))) (q (q (w 0x203630486270b19 0x16441a585750b95 0x20463138624901f 0x205629d88138b8e) (w 0x169a40bc44306ed 0x189c2fb48198c66 0x14e240dc6250bef 0x1fd42fa481d897a)) (q (w 0x20863198622903f 0x12ac411c6070c45 0x194a412c4bd103a 0x182a413c7db07ba) (w 0x200c2d348298ae6 0x208641085b69007 0x164a314c6290959 0x864138482b8aee)))) (q (q (q (w 0x20be142834a905b 0x20c63db846b0d41 0x20ce2d586190b1d 0x107241ac3dd0c85) (w 0x154c39e48378206 0x69432748398aa2 0xac400b483b8352 0xe1c3d9483d83ea)) (q (w 0x73c0c8483f8f3a 0x210e08881929083 0xd1a422c2eb059d 0x15e62bc88478b86) (w 0xaf415945a78b4e 0x212e22285469093 0x602426c5290a3d 0x122a427c3490fee))) (q (q (w 0xcbc3994851889e 0x13242a048538672 0x215e07f819090ab 0x5a42cc0ff0319) (w 0x4c242dc76d0dc2 0x17e242ec43f01fe 0x217e2e585f98bf6 0x17722edc6190bb5)) (q (w 0x15c42dc45dd8bf6 0x17b631985ec8ae3 0x18663b886e5002d 0x1b9639e815702b2) (w 0x1b563a786d5002d 0x1ba63748775002d 0x1b4639b86d1002d 0x12223bac15102a6))))) (q (q (q (q (w 0x113c224837708ea 0x11c41bb48618916 0x10e440b486388ea 0x1dc43d88860902f) (w 0x1864046878c90cb 0x16ae2b985aa90cf 0x2172434c5c904ea 0x83c19f485d8396)) (q (w 0x2343c7486b841a 0x13fc37e486d8dd2 0x18cc2db486f8ea2 0x21c6409853c8b6f) (w 0xb4c439c5b70b85 0x21de2ba85bc90eb 0x157a43cc59105a6 0x179243dc4a5094e))) (q (q (w 0x21fe2c6887d8c4e 0x18cc2f148818816 0x1632442c6231107 0x21dc16a48878ae2) (w 0x1b3400b48778b22 0x15dc2d746cd8e3a 0x1c8417587aa8aef 0x15d42c845af8ea6)) (q (w 0x1d5c17587c89113 0x2340c7488b8e4a 0x57400b488d82ba 0x9d42ba85ac911f) (w 0x15ac2d845758b22 0x8422b5c5970546 0xd8a2c8c7a10dc2 0x22c0c745978ba2)))) (q (q (q (w 0x224e07a818c9123 0x14a42a2489582b6 0x1b843b6888e912f 0x223e253851c8dc3) (w 0x15418f48998942 0x227642f83489137 0xb8a44fc08d0da9 0x1862450c1f103ea)) (q (w 0x64a451c15d02b6 0x1d42452c15d0116 0xd7c20f489f913e 0x24c0c948a786b6) (w 0x22a6294851c8127 0x1762455c8690691 0x18c42f745d98c66 0x22b629485408bdf))) (q (q (w 0x16e22edc5db0b1d 0xd6c1c745b98ff6 0x1fee4408180871f 0x20e43a285550f69) (w 0x1aac3fd87048e8b 0x22c625e84ae915f 0x5a459c80f0301 0x5a45ac6cb0e02)) (q (w 0x34a450c8a71142 0x5ae05b840102d6 0x10063b486dd002d 0x1b7625084a70a35) (w 0x1da613a88330301 0x150a453c1f10461 0xb7a45bc4a3094e 0x185a45cc0f70556)))))) (q (q (q (q (q (w 0xa0c1a548bb8ae6 0x3fc0df818c917b 0x814105830c917f 0xa76120829c9183) (w 0x10661ad835f0831 0x230e39182190f65 0x9da462c2490749 0x99c13045b98b72)) (q (w 0x18b42b048c7863e 0x228c040864c9193 0x23361fe80d29197 0x233e13988030691) (w 0x15862b185610005 0x158e16988210a7d 0x208617482eb0d01 0x1bf2117c1f1045d))) (q (q (w 0x14f2468c6f905d6 0x86425848d385da 0x7dc250849691ab 0x235e0488190892f) (w 0x21122ddc5730b75 0xd2a46cc34b10e6 0xf743cb48db85d6 0x237e25e853e91bb)) (q (w 0x157a2b9c5730b91 0x15cc30b48e18a4a 0x157a30bc34b0ae7 0xbac35848e389ca) (w 0x239e1ee864a91cb 0xd1c439c87305a1 0x238627188e091d3 0x12aa2ddc5bb0c15)))) (q (q (q (w 0x7440c6460b8976 0x1c44141865691d7 0x23be137828511db 0x1d92476c28711d9) (w 0xdfc20e48f185da 0xfd424248f38876 0x182247ac37707e6 0x24444f46098c4e)) (q (w 0xf6c321489f8ea2 0x73c47cc76111ef 0x10d421d837691f7 0x23fe0e2848891fb) (w 0xc3a480c44d06ed 0x10a429e4903840a 0x18562db8614920b 0x16ee25785bb05a5))) (q (q (w 0x1342483c2bd0615 0x24262a085450492 0xb7c485c23b114d 0x304487c2e3121b) (w 0x5a488c107031a 0x282330c66d0cc2 0x23242e84913808a 0x12522e8c3630006)) (q (w 0x5a464c4fd09f2 0x1fc0c741ff83fe 0x245e247851c922b 0x193448cc3db0f6d) (w 0x247615682e29237 0xdac1b884570915 0x247e156831e88af 0x63a490c269069d))))) (q (q (q (q (w 0x231a491c07f039e 0x1252463c4f709fe 0x10c1bb44958942 0x227424140438412) (w 0x24961ed8710913b 0x225241bc817106d 0x11042a049278396 0x9242a24929899e)) (q (w 0x15ac0fe492b8a82 0x24b615d850d0ad7 0x28a497c5550f6d 0x21fc20449318782) (w 0x207c241487f82fa 0xab4291481f82fa 0x24d60f084889267 0x16c26f88c70769))) (q (q (w 0xeac2e843b5863e 0x221c0c043a98752 0x21c41a344df85a2 0x24de0a7817c918f) (w 0x24e6227844906ed 0x5f2480c4471201 0x66432e493b827e 0x84022493d8c6a)) (q (w 0x107a022c0a9014a 0x71c0c8493f870e 0x250e156851c9283 0x6224a2c3d70e11) (w 0x16220c4c07f038e 0x16260be85798af2 0x120a4a3c88705a1 0x10222f2c5e50bee)))) (q (q (q (w 0x164c2f1817d08be 0x17f42fa85cf0c66 0x178e1eb87108b27 0x22040be45f789ca) (w 0x1bea440c0ef0c67 0x97448f49498aaa 0x88c17d82e09297 0x17562ea8362929b)) (q (w 0x1c224a7c037025d 0xbbc37e4951890a 0x12ac411853e92a7 0x25563868711097a) (w 0x146a4abc1df10c1 0x17ec2f4495989b2 0xfec1ff84848bd3 0x1c0c2fb870912b2))) (q (q (w 0x77424545f789ee 0x25662e683468bf7 0xf5c381495b8bfa 0x16fe2e785be92bb) (w 0x257e20b802f0835 0x12124b0c1950911 0x16fc16a49638842 0x257627b895c92cb)) (q (w 0x257e4af838d082d 0xdda4b3c95d0e21 0x1c2c38085f709ce 0x25a621e84848bef) (w 0xb7416f802d114d 0x25764ae870892d7 0x25be272896d8e22 0x12124b8c0ef02f9))))))) (q (q (q (q (q (q (w 0xf6c31e4973877e 0x1c2c38088f492eb 0x17de2fb896f09ce 0x149c2e985f30c39) (w 0x12f425548f586c6 0x25de294855e92df 0x25764bb847512b9 0xdda4bcc23f09a1)) (q (w 0x1c44385870112ba 0x2514388495d8bee 0x102c0708662928b 0x107c082845892f7) (w 0x174c1b1497d882e 0x174e0e8848a86c7 0x1bf417781ad068d 0x1bec19783270d0e))) (q (q (w 0x189431385c70aaa 0x108421f85390cc6 0x157c29284f712be 0x1c042fb896d10c6) (w 0x257438a84bd0e16 0xd1a4b6c70d0e22 0x24cc2e388d112c2 0x2094312848f0c4e)) (q (w 0x258c37e84bd0a72 0x14942aa86fb064e 0x218c381855f06f6 0x1c144b3870909ee) (w 0x1c342fb870712da 0x257438a870b0e02 0xb42312c4ed0e22 0x13b4388482581de)))) (q (q (q (w 0x13dc381895d87ae 0x18941ff83fb12a2 0x157c238894492cf 0x17dc27b870309da) (w 0x120a312c9670c4a 0x25bc388494592b6 0x218c2af49678e1a 0x189627a862492db)) (q (w 0x25fe0c680530321 0x17dc312851512d9 0x252228ac70b0e02 0x145c1f480c3076a) (w 0x1b2c270896d07ee 0x18942fb87010e16 0x8c21dac7070a2a 0x8c616f82e30476))) (q (q (w 0x258c29f8885080d 0x97c118832711a2 0x12f4003800d017e 0x145c133871507d2) (w 0x218c4b6897707ee 0x1b2c382837b076a 0xf7c2fb87010e16 0x13b4388870d0c4a)) (q (w 0x231a118c4f70e06 0x11d41bb425f85de 0x1c04312823107ca 0x1b40bf43b58e16) (w 0x1c0428b896c8d97 0xba41a547018e16 0x1a1c0d6825e91a3 0x1bec193832f0dfa))))) (q (q (q (q (w 0x10fc38a86630aaa 0x14942428421087a 0x8c41da87010a3a 0x145431285f70e0e) (w 0xbe617c85448463 0x12521dac361092d 0x7c4119449583ee 0xfa61af83e88467)) (q (w 0x126224bc4a70a69 0x7d415a449983ee 0xfae1af83ea856b 0xe32130c1f304c1) (w 0x7d4159438d86b6 0xece1ae83b28567 0x1342275c4a509d5 0x128c26944d18946))) (q (q (w 0x14560fa884889a7 0x232229ac34111d9 0x127c29345f783ee 0xeb61aa83ac8a4f) (w 0x130a128c1eb04a1 0x7b415144c3893a 0x86e0f4821a8547 0x87a1f1c35707c5)) (q (w 0x7a410e421f83d2 0x12460f78490843b 0x24b2312c1011299 0xd541d4449f893e) (w 0x15b62b680028753 0xa2b7c56f0005 0x159c00145658aca 0xe2b480028acf)))) (q (q (q (w 0x161a0fec59503f9 0x189c2c145698c62 0x16162e785848b07 0x16022c3c62d0bfd) (w 0x18b42cc45818c5a 0x166631685a08b2b 0x18022b2c62f0ac9 0x188430845a18c42)) (q (w 0x159e31085668b9f 0xa2bec6130af9 0x17cc2b640038c26 0xd8e2f983628adb) (w 0x16d22cfc5c10b3d 0x17042b745b58b82 0x7c60f880168adf 0x5a101c203002d))) (q (q (w 0x7cc00b41f783ee 0x7d60fa801683e7 0x5a100c201002d 0x1aa400b45c18dae) (w 0x17fe37580168be7 0x5a300c6f5002d 0x1a1400b46118de6 0x188637b80168c27)) (q (w 0x5a313c6ef002d 0x2410840178c76 0x3e00782108013 0x842009c0130421) (w 0xd6424842118db2 0xd8424a44918936 0x12662508498892b 0x7da24dc4a10bed)))))) (q (q (q (q (q (w 0xd442e041f786c2 0x8463bb82108b83 0x17fa2f9c6b50be5 0x1e1430045f78ef6) (w 0x18063c186108bff 0x1882308c6910c25 0x1dfc31346138f12 0x5e32380168c43)) (q (w 0x121224fc1ed093d 0x13d411846278776 0x1c3c2a887068463 0x229a118c2310c5b) (w 0xa417140238046 0x3c00481f48c5f 0x18ee01381188c63 0x243a342c90b05c5))) (q (q (w 0x982354c007017e 0x30c36bc31f04ce 0x15b42d946d9801a 0x1bbe0a089708dd7) (w 0x1bce28e83f70a45 0x1bd61e685db02fd 0x7da275c26d09d5 0x25d237bc10d020e)) (q (w 0x7844ba4701839e 0x212605f83e88eef 0x1222464c0c507d1 0x982476c47703ae) (w 0x204c29f492d80aa 0x22d24a4c34b1027 0x22d600780130012 0xa844a6c3df0a3d)))) (q (q (q (w 0x245e150891692eb 0x2606157810705bd 0xb724c1c5510e1d 0xf9c20f49858472) (w 0x1c4c2a68706930f 0x1dde3bb86fc9313 0x6424c5c9590bd5 0x72c42b498d8102)) (q (w 0x264606b8190931f 0x14c4275c4eb0abd 0x1aa606286a89327 0x125e2af82cb092d) (w 0x2272385c70b1169 0x11f41bb48b5836a 0x6ec1a3447b88f6 0x14b41f2851a932b))) (q (q (w 0x14be297851c932f 0x120a4ccc383082d 0x3bc474485f90be 0x1544276870e9337) (w 0x178e2f1899d8e0e 0x10724cfc32f08fd 0xafc15a438b8716 0x268e41e831e9343)) (q (w 0x25ee210844f12f5 0x1b62203c37b080d 0xab416e46d9818a 0x39c072821a934b) (w 0x102c257859f0516 0x220c30386050696 0x18ac31184910b9a 0x6b4177853f12aa))))) (q (q (q (q (w 0x396388870d097a 0xdec07283270df9 0x1c1433184f50e1a 0x122c210843b089e) (w 0x15542a886fb0e1e 0x11e434385090e2a 0x262411884890e0e 0x3964ce85e30e12)) (q (w 0x254210dc32d0e15 0x7844a9459f8bc6 0x1b4311863d0a7e 0xdec4bd88af1106) (w 0x1aac0708195097a 0x267438884210e02 0x10ec382871501ca 0x8c42cf844f0cc6))) (q (q (w 0x167e2f187091312 0x167c38684f50c59 0x18b627689248b3f 0x18f438385510e1e) (w 0x178c38480e5039e 0x774316863c8dfb 0xbbc06f85888c5b 0x118c1e489668c7b)) (q (w 0x147c28e83df091e 0x183c315853b0a4a 0x1be415689590be2 0x11940ca82ef0c7a) (w 0x1a1c0a0862d0cc6 0x12f437e86ab08f2 0x1c3407284ed0e22 0x1bec2a8870f09ea)))) (q (q (q (w 0x1c242cf87070aaa 0x1ddc38a89890bc6 0x154438784ed0e22 0x178c38480e50e0e) (w 0xe2e087838a81cb 0x157a2cfc3850839 0x10dc1bb45e389d2 0x112c1bb44378882)) (q (w 0x13d41da444b88a6 0x17c615582e2876b 0x18b629582f30a89 0x147a31ec0df02f9) (w 0x1c22343c52b0552 0x1022355c98312ba 0x16dc44182d112ea 0x1c1a37cc3470b86))) (q (q (w 0x267c4bb46ab8d56 0x86e161821a8dfb 0x1c0628d88c90a39 0x12ae1bd84ab091e) (w 0x7f2384c2ad12d5 0x86c37d45878b0e 0x1c1c49585450aaa 0x2624118844d0a52)) (q (w 0x63a072c6ab01ca 0x134210dc0890382 0x2240c74231848a 0x1aae4c98376848b) (w 0x125e1bb84e7092d 0x11fa37dc81b0905 0x3bc0c0470d86da 0x1c4627b89828e1f)))))))) (q (q (q (q (q (q (q (w 0x1c561f3810b0835 0x17f23bbc3e70835 0xac418f481b9016 0xf861f08408915f) (w 0x23261bf83e7082d 0x125a492c1070319 0x1c44381449790c6 0x218a072c70701ca)) (q (w 0x1c0e2458489089a 0x642383c0df09bd 0x222c29d471181fa 0xb405f81f09117) (w 0x254e087819292a3 0x1c7a4aac5510e55 0x544366495d87ae 0x25d621f841c92cf))) (q (q (w 0x1c7c4bdc3db0c7d 0x1cb41eb87249307 0x264e17787309313 0x1cb24cec25b063d) (w 0x54c4b3495d92ba 0x267e12e831e92cf 0x269e21882ef1289 0x15ba4d4c80304e5)) (q (w 0x15b20a3c1470296 0xdda0a4c149029a 0x1b320a5c47708e6 0x243938013001e) (w 0xfec1f9851a88e7 0x26b61f983e89357 0x63a3fdc0e10ff5 0x21224d7c155038a)))) (q (q (q (w 0x1c9c239484987e6 0x26c6182834e88e7 0x12f44a449b3852a 0x208c2574949850a) (w 0x26d625e88238a7e 0x2a412583a30089 0xaa4295851c808b 0x644015841c8a57)) (q (w 0x7360e6834e936f 0x26e6180830508e5 0x149a4ddc14102fd 0x1a0a30ec2bb0c3a) (w 0x2141e849bd8366 0x84c13a49bf8712 0x21d643a834a9383 0x7d24e1c10f0dd1))) (q (q (w 0xb0415949c5817a 0xe32160c5230a36 0x271e20f841b0732 0x193a4e4c8110a75) (w 0xba443a49cb87b6 0x43c084861890eb 0x273e0dd8672939b 0x19824e8c1090319)) (q (w 0x14724e9c6710212 0x22dc3eb49d58636 0x276627d87ca93af 0x9c2468c28511a1) (w 0xe6c20e48039006 0x16dc16749db873e 0x1bc13a49dd8b86 0xb0c1a6830a93bf))))) (q (q (q (q (w 0x4621a6c5451256 0x1f024f0c005001a 0x84c13849e38432 0x3d407d861893cb) (w 0x27a62db82d293cf 0x63a4f5c399071d 0x3240b249ed82a6 0x14a44a140c98286)) (q (w 0x138418c82b28287 0x139c2af83bb057e 0xd7c21b870093df 0x147428d80c513de) (w 0xc2a4f8c9ab0a52 0xc9c38086fd087e 0x82425289d70566 0x14dc4d589f1041e))) (q (q (w 0x147428d80c513de 0xcb431844a58a52 0x150428a82bd0946 0x31425285451256) (w 0x14a428e851b06be 0x14561ed8640894b 0xf5c3a846fd8e72 0x195a4f7c75713af)) (q (w 0x18e24f8c7c507b2 0x19224f9c06f00f6 0x27d64f986b700d6 0x1c924fbc3d70ec1) (w 0xa1445949e393c6 0x27ee1bd87fa93f3 0x190a4f7c9ef0ec1 0x27f63ab86b1034e)))) (q (q (q (w 0x1adc4ffc3d70d79 0x280e0aa818c9403 0x1b12502c9890e3d 0x3bc26f4a019402) (w 0x28261eb86b6940f 0x282e3a8807b0d61 0x1f5400780090bfd 0x3c00486d0941b)) (q (w 0x23c0c84a0f8e82 0xf6c3a34a1181f6 0x283e0098a0e9427 0x17ca50ac3d70e71) (w 0x4c35f8009001e 0xf6c31c4a178d7e 0x286e00986d49433 0x286a50ec3dd0ead))) (q (q (w 0x286e3ad8009001e 0x64a50fc08f0da9 0x287a510c0f502b6 0xf643a84a1f8116) (w 0x20d2511c6430eae 0x4b40c84835838e 0x56c0ae86d4825b 0x287650e8642944b)) (q (w 0x289e3ae837b0ea5 0xfa2514c1c71319 0xf40984a2b87ea 0x90411d827a807b) (w 0x23761ec88dc945b 0x1cfc0ae815b0dd1 0x28c624d851c945f 0x1e34519c3d70f6d)))))) (q (q (q (q (q (w 0x1eec2188672946b 0x28e61ed8738946f 0x274251dc6fd0e8d 0x23f42454a3d82a2) (w 0x29061f389c6947f 0x5a4e8c15b13a1 0x290e04780870116 0x195a522c9d70ec1)) (q (w 0x23c0c94a4787ae 0x292e1ec87ac9493 0x2282526c22905c5 0x293e088807f0102) (w 0x1252528c3d90cb5 0xf82529c4ed09de 0x233409745e58bca 0x233607d803b026e))) (q (q (w 0x19ba52ac3db0cdd 0x90c0974a5787b2 0x272e4e587c48487 0xf6c3c64a598f1e) (w 0x291c3244a5b8f6e 0x291e52c88dd91ba 0x25e252ec307069d 0x25e62a18545073e)) (q (w 0x218a52fc1950915 0x1412530c6bf0d6a 0x29961428a63897a 0x299e1498299142d) (w 0x1aea534c1e10915 0x134a535c6c70a9a 0x1b0a269c50709de 0x141a536c6bb0aa2)))) (q (q (q (w 0x152c3614a6f8482 0x29ce36384ed14e3 0x17e4241846b0d75 0x1a0c0dd83470b96) (w 0xc2419786b10cbe 0x132c2a182e5060e 0x14a45394a758842 0x78c3814a7394ea)) (q (w 0x141c1938a67065e 0x1af4480845109d2 0x132c35f86b514e6 0x14a453886c694cf) (w 0x285c53384ed1256 0x155435d4a678656 0x299e5338a718d5e 0x14ba539c4371359))) (q (q (w 0x10a43334a75854e 0x10a43324a778e96 0x10a433a4a798e62 0x109c3e44a7b884a) (w 0x19c253dca7b0d02 0x29ec3d5879f0862 0x2286450885a94f7 0x122a53ec3d70d89)) (q (w 0x56c4504a7f9272 0x2a06088884302ba 0x151a31ec1970c79 0x1af2541c4170736) (w 0x20ee41d8639037a 0x2a16148829508e5 0x1c7a543c47714fd 0x3ec3664a8980f6))))) (q (q (q (q (w 0x73c24446cd81ea 0xdac1b884549517 0x12661b08498951b 0x254224dc3610935) (w 0x1044424495186be 0xbde17b89b88823 0x26ca41dc83b13f9 0x3f436641db83b6)) (q (w 0x18c600986308d9b 0x28a2286c50d0c39 0x44c526461d81f6 0x26ce1af8a729093) (w 0x20da4dcc4411505 0x22dc4bc48378016 0x233610388cc92f3 0x2332318c2110c61))) (q (q (w 0x6ec4d348cd800e 0x27f602c83b2934f 0x12ba507c741141d 0xe3420e4a2986f6) (w 0x29ce0d7868c949b 0x1472541c0fd0319 0xb2c2a14a8f896e 0x210604388409523)) (q (w 0x2400780130c25 0x1bec29f4a938fae 0x2a5608282de8df7 0x23f254bc4bb0a0d) (w 0x8e44d24a9988ee 0xf6c3cc47098e12 0x4c0fb4a9b8cb2 0x2a762508009001e)))) (q (q (q (w 0x7c2152c2a50c61 0x8440078a9f8026 0x2a8e53c87209543 0x15ba552c4bd0a75) (w 0x1382553c13d0276 0xb416f43b5876a 0xb7a554c2ad134a 0xb60168223054a)) (q (w 0x1752555c2c70a39 0xfe42a245d587a6 0x9c1704aad8a62 0x42c16f4aaf8052) (w 0x2ace25e84ac9563 0xd3a55ac37b0d6d 0x158a55bc30503be 0x158e176842901ce))) (q (q (w 0x2ae617982fd1539 0x151255dc2cb1285 0x43c4e94abd8616 0x4c33049d38806) (w 0x19dc0048677001e 0x1b6636c851e957f 0x4c00780090c41 0x240f94ac18f9e)) (q (w 0x242004ac38026 0x2b163c88013001e 0x2b1e3c982190e3d 0x1a5a3fec7fd04e9) (w 0x14a42a1413f827e 0x4fe0a7813e9593 0x2b2e07780df0ce1 0x1ba22ddc2190b75))))))) (q (q (q (q (q (q (w 0x2b3600780130012 0x2b3e0d981af0c69 0x5160a2814f0d05 0x2b2c33280e10e41) (w 0x67c0d1864e95a3 0x2b56007801695a7 0x28323dfc7bf1599 0x15d44dd4a0d8026)) (q (w 0x1cc410c87de8aeb 0xf3603d83cc8fbf 0x3bc1694acd86f6 0xa1430b8a6495af) (w 0x14ec28584ac8c2f 0x12b429289168a17 0x15c4304853b108a 0x9c0c649179022))) (q (q (w 0x2b6e142834895b3 0x2b7617481a1068d 0x2b7e07c810303e5 0x1da2570c07b0f1d) (w 0x15543d64ae380f6 0x27e60cd89f895cb 0x15022dac5b50c3d 0x1d82251c4a70946)) (q (w 0xa7a143c8ef050e 0x1db449c461f8482 0x10fc3d0869508ee 0x24e6156851e91df) (w 0x21ce174887311a1 0x2b9e24d84dd04c1 0x240a574c1cb10a1 0x15543ce49038416)))) (q (q (q (w 0x2bb603586b895d7 0x942577c54d0f39 0x2bc613882750096 0x9c4139801d043d) (w 0x86e0aa821a95e7 0x63a449c1511125 0x54c48a4af5810e 0x2be64768a7e95ef)) (q (w 0x2bee29186f307d1 0x1e2a57ec3dd0f3d 0x3b42b04aff87b6 0x1cee575873a9603) (w 0x1d12575c7f502fd 0x7244d84b0389da 0x258e4b1853e9363 0x12b425883950985))) (q (q (w 0xf040228506872b 0x3a458044c3877e 0x11dc480848a9603 0x277e10c89de960b) (w 0x1292582cb050911 0x18544224b078926 0x15b230ac21914ca 0x1ae2584c07500e2)) (q (w 0x13dc3d24b0b95a2 0x20644e082e0961b 0xd2442785c301ae 0x2c3e07b885a9383) (w 0x225c564839f0461 0x2c462498a748463 0xb724adc2e512b5 0x23fa589c2bf0586))))) (q (q (q (q (w 0x7742444b1588f2 0x2c660d88694962f 0xa8a58dc2eb068d 0x15e438746eb8dd6) (w 0xa0c46d4b1d85d6 0x2c7e2e6834891b7 0x2b5a590c5b7108d 0xb0c1864887910e)) (q (w 0x20ce4198276861b 0x2c961278b238302 0x1da2593c3df1271 0xd5c2064b2980d6) (w 0x96c072435786a6 0x7b405986ea9657 0x3bc4a389708dd7 0x116e22d887e928f))) (q (q (w 0x1f8243fc06b109d 0xdec46a4b2d87ae 0x146628c84a4965f 0x120a43fc28310fd) (w 0xf6432c4b31884a 0x50440f4b338f32 0xf7421287e8903f 0x1d40a44b358906)) (q (w 0xba407388e8966f 0xfe41cf84549673 0x21ca59dc5450a86 0x2a243564b3d81ce) (w 0x20844c986649513 0x208447886689327 0x2b44073865e9043 0x1ec0c048f18806)))) (q (q (q (w 0x2b0a5a0c0e1167f 0x1512561c211001e 0x1ee2299c5330606 0x1d8a5a1c7b50a96) (w 0x3c0af4b458a9a 0x15443f14b478026 0xa1444e47e38a9a 0x2d2e2a687e69693)) (q (w 0xa925a1c7e31685 0xcb400742a5865a 0xcb419587be969b 0x1c45808596969f) (w 0x14162b985049603 0x266a2b9c5510f49 0x2d143aa4b5185d6 0x2d4e15d86ea968b))) (q (q (w 0x207a5a6c32b1699 0x154434f481f88d6 0x2d5e2a887c296ab 0x1e625acc5a704ed) (w 0x2d6e1eb87950a96 0x22025aec54b0fcd 0x1f545064b5f86f6 0x1e342a88794941b)) (q (w 0xa0c03788ce96c3 0x1e662a6879896c7 0x2d9632d82eb0c7d 0x2d9e1a483470506) (w 0xb725b4c54b0fc1 0xa144e04b6b83e2 0x1e663cc878c9383 0x1eda5b6cb570f59)))))) (q (q (q (q (q (w 0x1f825b7c6a10282 0xf5c5b8c7b70aa2 0x2d2e5a587b696e7 0x1df25aacb550d2d) (w 0x19325bac76f0aa2 0x20ac4dd4b778aa2 0x1eb42aa873e96f3 0x2df627687b696f7)) (q (w 0x12ba5bfc5550c99 0x15543914b818ffa 0xbac4a24b838e2e 0x2d424f4945884a) (w 0x1ccc2aa8754816b 0x2e1e2e58348970b 0x233c2e1831715d5 0xb9417043178692))) (q (q (w 0x2bae13a834b0426 0x2e263ce80ef0e45 0x26ea5c5c2251349 0x2b5a5c3cb871112) (w 0x20140bf4b8d9642 0x120c22e845a900b 0x7dc57d445b8b26 0x2e3e23586a28b27)) (q (w 0x2b52577caef0f51 0x1ec256ac0090026 0x1b425c8c7410aaa 0x1c5a5c9c6190aaa) (w 0x445c94b95829e 0x2e6600a8b978016 0x2daa5cdc0cf025d 0x15543dd4b6b83ea)))) (q (q (q (w 0x2e7e0d4845a973b 0x2a525d0c4ed1685 0xb52153c2f1054e 0x6f431b45b98b72) (w 0xf5c3a34ba3836a 0x2e9e07b85f2974b 0x14fa514c2191451 0x1c8a5d4c2eb084a)) (q (w 0x15cc3ce495592aa 0x151e30585468ae7 0x182e38f82eb0f35 0x2a4e23982eb1525) (w 0x18425a4c4211691 0x2eae00780090026 0x150a5d6cba50e71 0x6222a1c309098e))) (q (q (w 0x4c300418982a6 0x1a4a5d7c00f0012 0x8f40114bb1836a 0x2ece1eb84008047) (w 0x1d545dac5510ebd 0x214e429868c976f 0x1a325dcc4ed0ec1 0x2ef60ce8bbb865e)) (q (w 0x1d525dfc2a105a9 0x6743464bc18a9a 0x16062c085969787 0x1e525e2c1590da9) (w 0x18da5e3c7390aa6 0x1eea5e4c19d034e 0x1eca5e5c7e50aa2 0x2bea5e6c7d90aa2))))) (q (q (q (q (w 0x26f431c4bcf8c62 0x1ec35749bd9792 0x66434c4bc98e72 0x19f40dd876097a3) (w 0x15342aa874897a7 0x6a40d186688e93 0x19cc2aa866697ab 0x1cf42a787b897af)) (q (w 0x6ec32f47498e92 0x2e7c3db4bd98352 0x153433f4b9f8f4e 0x109c22d4bdb8ce6) (w 0x2a745e7445b81c2 0x2430c4bcf8026 0x1eca5eec013001e 0x19ea5efc7430aaa))) (q (q (w 0x2f8e3398be18aa2 0x2f960d1819d0cb9 0x2f9432f81af0d05 0x2f9e07087a297cb) (w 0x1d1a5d7c7d3175d 0xdec3ed4be98aa6 0x2fb65b98b6097d7 0x2fbe33784310f35)) (q (w 0x2f725f8c80907ae 0x2fce2aa8bdd8f62 0x194456a4bf5941e 0x19740dc86368ca3) (w 0x1ac0c04acf959e 0x2fde03d89ba95ab 0x2fc62408bf10905 0x2fe60d381b90cbd)))) (q (q (q (w 0x2fe431c81a30c69 0x2ebc1eb8ac497f3 0x1e34037864c97f7 0x2ffe22d875497fb) (w 0x22a2198c3311419 0x133c22a4c018c62 0x26ae56488971356 0x1d125f4cbe90fc1)) (q (w 0x9c48e4c0389ee 0x27ee03d89fa980b 0x1e32603c4f71685 0xdc422c4c098aaa) (w 0x42c08981f69817 0x1fb63f687e8981b 0x2a7a607c3271605 0x84600782110012))) (q (q (w 0xf5c3c6881f0d25 0xf5c5e34a9f9062 0x1a7440f87b29823 0x302660487389827) (w 0x24bc3a34c1587ae 0x303c60acc15182f 0x107c1cc8458981f 0x14a44bc43998836)) (q (w 0x303e6018c0e92f3 0x306602980510145 0x306e3dc881f0d45 0x1fb2607c327181d) (w 0xf5c3c947ed89ee 0x24ec49b8696983b 0x2eae34d8baa926f 0x307e33e84270f4d))))))))) (q (q (q (q (q (q (q (q (w 0x2372610ca390e8d 0x4344c64c23811a 0x293c0888190984b 0x309e2aa8696949f) (w 0x30a632d806f0f35 0xa1a1ddc3bb13f9 0x3fc4e9428784de 0x23c616688f093a7)) (q (w 0x2bda4fec4031501 0xac436c4a818382 0x74e0e98af88db3 0x207a43fc1a510fd) (w 0xf44280481f833a 0x2be61ee801695ef 0x30ae086810703e5 0x30b6326846b0c6d))) (q (q (w 0x1b02617c3270e89 0x2dfc3204ab5956a 0x30842aa8a5a96ff 0xc9c3a44a5b96fe) (w 0x30c61af851a9843 0x18da619ca810dd1 0x24f432f4c35833e 0x1b140cb86a0927b)) (q (w 0x24f40cb8c34986f 0xf841bd87b2986b 0x15345ee43e18816 0xd5c3b54c39941a) (w 0x1e94214867a9877 0x30fe5ce874a987b 0x31063d184290cf1 0x26f43278bd10d79)))) (q (q (q (w 0x1d2c37d873e937b 0x2f4661b867c8df7 0x25f261bc1970d31 0x194a1b4c35b06d2) (w 0xf6c32a497d87b6 0x1ce414a85149887 0x25fc0b04515941e 0x26641bb4c45831a)) (q (w 0x25ae4c2896a9333 0x296a4c2cc0f16f5 0x13dc4c28c4783c2 0x296a624c327185e) (w 0x14543a34a5b89ee 0x296c14a8bf28a2b 0x13dc1a789210a2a 0xc9c6248333185e))) (q (q (w 0x1a0c0d586388a2b 0x1222490cc35127a 0xcdc5fa493d88f2 0xc9c199851505ea) (w 0x153e2a787468a2b 0x1fa43d384250f89 0x285650a873e94b7 0x154c3ca83d70f85)) (q (w 0x13e43a24795942a 0xa3e147834e942b 0x14561938b030a29 0x25ba558c2ab1561) (w 0xd7c1b44bf386f2 0x17c054436586ca 0x147c1fd839886d3 0xf9c38a82af0216))))) (q (q (q (q (w 0x30d6177894897eb 0x17dc36a86010cc2 0x2f545ec86b08bef 0x31260dc864297b3) (w 0x287e50f81bd1485 0x290e39981bb0ccd 0x2436156890d1239 0x312e155810b121d)) (q (w 0x3dc45c890b0be1 0x242e0e388949173 0x2502626c1051141 0x125457d4c4f810e) (w 0x1792629c94b18a3 0x21c0f345e588d6 0x88451689a498ab 0xcac1968053168e))) (q (q (w 0x315e1568259063e 0x1d4c3b185e50ea9 0x314e1568c5298b3 0x1b54540868d18b2) (w 0x35c51281070222 0x317620a83d098b7 0x2f043b1894b176d 0x1a3440f87549783)) (q (w 0x1b545e08c5f82b2 0x1ac406b86690862 0x42c5ff87529783 0x190c62d86b11782) (w 0x2f06334843107ba 0x2f045ffc90d1689 0x2f040d78bba9783 0x20d45414bc18cd2)))) (q (q (q (w 0x31645dd4835944a 0x3dc36a8c5f18a6 0x1ac45ff80d7020a 0x4145ff4835906a) (w 0x20d641a84250ea6 0x6545418bbd0d61 0x1a340ab8bc49777 0x2ef651286b1033a)) (q (w 0x14545e088351776 0xf741778634906b 0x19ca413c8271292 0x2eee338867f0bca) (w 0x19725e0c00d18a5 0x2eee4a482ef1776 0x1e8c34e85e50f65 0x2a045e08bbb0fba))) (q (q (w 0x179606b8111104e 0x17940c9807f104d 0x19722f2c83501ca 0x19cc40f8bbb865e) (w 0x35c4a482ef0cbe 0x1b041978c12978b 0x19ea5e2c0d7178a 0xf5c33784f70a96)) (q (w 0xbbc33f894905de 0x13dc3ec4bff9292 0x1f741eb87930a96 0x17945e2890d17fe) (w 0x1ada2a5c83501ca 0x35c08384f7153e 0xc3c12380a68bcb 0x64c16d81e50c3e)))))) (q (q (q (q (q (w 0x9c410983d70bca 0x233c2e180651032 0xcbc4138349113a 0xc7c1958257049e) (w 0x152c2fb82ab0dae 0x20d414284810a2a 0x207c339454b81ca 0x1b022f2c65f0cba)) (q (w 0x179417789491826 0x1ecc2a687dc8bcb 0x2f6c1778949104f 0x5642f280d7121a) (w 0x1b0254fc0e502ba 0x2f6c177894917ce 0x55c0ad890d0bca 0x2a7c2fb8c4b0176))) (q (q (w 0x20d407285150a96 0x2f6c4a58be08a97 0x201a2f2c431146e 0x44432f85e50272) (w 0x29ec218828501ae 0xcbc0f345e58902 0x17de0c9818d00fe 0x1794486843117b5)) (q (w 0x10c453d8c4b0cc2 0x20d407284810a96 0x6d40dd8bba8a97 0x233a2a5c8350a96) (w 0x2be22f2c31f049e 0x19461185e50556 0x3f45418193038e 0x1e32403c0e5050a)))) (q (q (q (w 0x306c2a68b4309ee 0x2f04467ca6b07ae 0x35c2a58807020a 0x299253dc32f106a) (w 0x204445d881d11c2 0x22742e385c908ca 0x209c142881d8692 0x29ec470c90d01ca)) (q (w 0xcbc3084a7b906a 0x3dc2f98619103e 0x201c53d88e101ae 0x2822403c54b106a) (w 0x13dc2e187f502fa 0xab457d84950692 0xa1406b8105119e 0x13dc3cc48cf801a))) (q (q (w 0x28265a183d711c3 0x5644678a7b921a 0x152c41a80e502ba 0x2bea467c8070272) (w 0xcbc0af4a9f855a 0x2be607e80f702bf 0x2be4486881d104d 0x201c46780e5050a)) (q (w 0x2bba403c54b106a 0x152c53d81051782 0x2c3a40ec807084a 0x20644f24827820a) (w 0xd2417d85c305b6 0x1e84196824f1586 0xaac625831f0656 0xa1440e88271142))))) (q (q (q (q (w 0x10942a580e5106a 0x2c343c542db900e 0x1e741eb881d8aa2 0xc6c4874827820a) (w 0x201c21282db104e 0xcbc34142db8a96 0x6d40ca854b1506 0x152e41a82db0352)) (q (w 0x201e0ae81590d05 0x1842413c0fd174d 0x17ca467c15b02aa 0x201c467868302ae) (w 0xb6c0da81a90a96 0x2f045a542db906a 0x207c19786a08a97 0x152c08886c50f6e))) (q (q (w 0x24345a5454b81ae 0x1204404854b106b 0x2e7c362454b85b6 0x35c08280fd14b6) (w 0x20d428a87610902 0x269a2a5c2db0a96 0x200c1a449e59062 0x19f407b88349007)) (q (w 0x152c300832f13ca 0x152e16d85150ec2 0x207c404810514b5 0x1edc5a5890d01ae) (w 0x5740ac86c50d42 0x2ec41a48098902 0xb6c2a588090c02 0xf5c6018c0885b7)))) (q (q (q (w 0x19a2404c2db0a97 0x2a0c48a881f9892 0x209c0c64835832a 0x19a2413c6610be6) (w 0x64434680fd035e 0x29ee029819502a6 0x1972577cbc30d61 0x2e4a57cc15301fa)) (q (w 0xb6c60b4b0d9222 0x13fc5ad42db9012 0x96418f82ad09f2 0x147a2a5c2db0a96) (w 0x13e45a1480987ca 0x5645a5cc57161f 0x250c3f14b5b82ba 0x128425387b109f2))) (q (q (w 0x13e43ca47e396b6 0x152c3f1848109fe 0x3134330454b85b6 0x96c155831e8f2b) (w 0x153454f85fe96b7 0x188254fc1f70c32 0x1b46368855309f2 0x7fc101811d061d)) (q (w 0x100c1b2879516d6 0xd963688a9f023b 0x129c2f882211585 0x17c64998943017e) (w 0xcac24a832d1686 0x28541558b5b063e 0xb6c240851506ca 0x12041b246d18a96))))))) (q (q (q (q (q (q (w 0x2c3c24d893286cb 0x123c31447958186 0x148c292821305ca 0x1d2428f82e305be) (w 0x30c3ca8bdf097a 0x1b441b280c10176 0xd9616d85150a96 0x2bbc0da81a90d05)) (q (w 0x1d440d486b68a97 0x1d740d486c08c53 0x209e0dd88268da3 0x2ef40ab81a90be5) (w 0x6a45c24a158a96 0x1f9c27c8b68953f 0x2bbe12c831f055a 0x1d1c2a984f90fc1))) (q (q (w 0x2d72577caef0aa7 0xc7c24a87e10be2 0xaac5ad832b065a 0xb6c57785530c02) (w 0x1e5430045f186ca 0xb6c2f885530fc6 0x21c52842db86ca 0x41c04943658f36)) (q (w 0x1d2c4a587ea8aa7 0x1eec5e585550a9a 0xb6c3f68bca8be3 0xdb41f98a4c85b7) (w 0x1d7a1f5c9c707d6 0x269c33d43f389da 0x1a7c5e0846b020a 0xfcc276832f0dae)))) (q (q (q (w 0x145415684f3121a 0xb6a1f9c55105b6 0x2e841f9846b9606 0x28dc12f43f385b6) (w 0x2f0429281050ce6 0x13b452986d71286 0x11ac15684f3121a 0x14541f987551742)) (q (w 0x7d436b425f85b6 0x11ae513875087e7 0x1e5626680430749 0xb6a3f1c11d10b5) (w 0x13cc48747ed9742 0x141c14e8708934f 0xf141bb84cd0f2a 0x269c5a38411082a))) (q (q (w 0x156c62b832d0ab2 0x1440ae81590596 0x129c1f4811d00b2 0x250c379835f0186) (w 0x120428a82ad1266 0x12543f6825f05b6 0x30c291411d8e8a 0x13b416d425f8182)) (q (w 0x6ec31a411d823a 0x3f448a829d837a 0x1b521e2c195106a 0x24940c683c5104e) (w 0x233a1e2c19502f6 0x13365de815d036a 0x6440da81bb15f1 0x1bce0ca805314f6))))) (q (q (q (q (w 0x1c262a581591429 0x29c23cac32f0a95 0xf143ca8827953e 0x2c321e2c11d0a2a) (w 0x65428a84cd0de6 0x47438488268de7 0x4741e286f30a2a 0x190a08ec2db09e6)) (q (w 0xf165d1868d0366 0x1bce35f81a90eb5 0x17c608e85f10c25 0x1fb415786851301) (w 0xd92309c5f1020e 0x41c0c986130aa6 0x1a02083c11d0be2 0x312c45c87ab08b6))) (q (q (w 0xd942aa874a86cb 0x41c36481a90f76 0x17c428a811d0eca 0x24f2083c2db09e6) (w 0xc420e41d983b2 0xdac273896c8063 0x116e04683d086cb 0x148a296c52d1011)) (q (w 0x105a157c2af07ce 0xc3a1adc35f06b6 0x7d45b582e301fa 0x7c610181ff03e2) (w 0x154e417828510d1 0x12640fb8c0d130d 0x17c61ed864c8933 0x27f4156815d1135)))) (q (q (q (w 0x1a1621d84968c27 0xdda3cac8f11615 0x10f421d87d70f12 0x20261bf88628fdb) (w 0x1cb241ac127112d 0x864422489b9306 0x233e0d886349173 0x19ba478c10f1319)) (q (w 0x6dc31b49818852 0x22e43ed4983835a 0x4243bb48b98e5a 0x233e467865c8eef) (w 0x235a4c3c9e10325 0x9ac031498d81f6 0x269e0db801684d7 0x147250ac06f0bc9))) (q (q (w 0x241e2a2892b120e 0x83c104830b116d 0x56c0ae8600916f 0x1f4c3c18376944f) (w 0xd7c00a82c08fa7 0x5744914a3786c2 0x233e4c188ce949b 0x294633381ad0d15)) (q (w 0x18d253dc8210e31 0x9c20e4a9f87b6 0x66c31b4aef8056 0x28643624af9834a) (w 0x1074577838c9433 0x1af2585c1111086 0x2b4e5fc867515a6 0x1d7a314c6290f1d)))))) (q (q (q (q (q (w 0x1d52586c7c30352 0x6f43aa4b478352 0x6a453e4b5b8c9a 0x2d1c35d4a7d93ee) (w 0x2c3658686c2968f 0x1a5a314ca7d0c51 0x1a5a53ec673035a 0x1ac25aec6bb0336)) (q (w 0x2da63468669032e 0x1d525b5c1a10cb9 0xf5c5e949cf939e 0xfc14a80a8973f) (w 0x2e9e08789c49747 0x1fe25ddc1a10e9d 0x193a3fccadd01be 0xa7614e8675036e))) (q (q (w 0x266256ecb470f59 0x59c4db46dd8dba 0x68c5f84999871a 0x26de3c786b70cde) (w 0x1d821bec37d0751 0x266420e43a9943a 0x2a524ccc1111616 0x128c4844a1d85fe)) (q (w 0x2c2e0cd8b6a9213 0x1f225b5ca330f59 0x59c0c84bbd87ae 0xa3a5e0c1111086) (w 0xe1441b428f860a 0x2f0e1888744906f 0x1d5c34c819b0d79 0x21e40be454b8a96)))) (q (q (q (w 0x122c0e78b7e978b 0xc4427687b707b6 0x1ec4274bd38f1a 0x2f5a5f3c0d717c3) (w 0x14fc5bf811f0bf6 0x2044365893702ca 0x17142e387f50ad2 0x4fc18883470b86)) (q (w 0x1b2e1ed8b7e823f 0x47c1778bd70bf6 0x1ecc27687b7097a 0x1a5c5e986bb09ea) (w 0x1eec3aa87ad08f2 0xc4423285550f1a 0xdac386411f9786 0x24de2768a328e1b))) (q (q (w 0x47c5e185550f1a 0x129c159851c823f 0x266423d820f0942 0x230430f80a88567) (w 0xb6a460c13702ee 0x26665e084ed15de 0x28d22cfc1130b3d 0x122c3d64a338aaa)) (q (w 0x28d608f81950aaa 0x2f063aa81b50d2d 0x2f4e51a811f0aaa 0x1bcc27a87770565) (w 0xa141a242b388f6 0x266446081308de7 0x2d1c07f804109f2 0x13d42aa89cf16b6))))) (q (q (q (q (w 0x28d45e984ed0566 0x47c0ca8bc30622 0x147416b8906823f 0x276c24a8703106a) (w 0x128c44b8863098a 0xc2a159c5290a82 0x24ea460c1110586 0x1d5434b86bb0af2)) (q (w 0x20d40ca88c10aaa 0x218c4ed870301ae 0x14a449585410946 0x2422460c89705ca) (w 0x14a4460870d09da 0x207c3ab48c189ea 0x28cc572481f853a 0x11e423d84c91277))) (q (q (w 0x15042518bc31182 0x122a08fc11f0a52 0x2f0c2768311188e 0x2f0c276893b023e) (w 0x1b144b786c0823f 0x37c5e248c18d92 0x266621d88629277 0x1f3a4e7cbb10ea1)) (q (w 0x21ac4cc4a358aa2 0x2d6e4c9834a90d7 0x26643d689371785 0x47c2aa87b10f1a) (w 0x120c5cf89ce823f 0x2ec627c80e4926f 0xc445cb4bc3850a 0x15443bf4b97802a)))) (q (q (q (w 0x47e5cb811e97a7 0x6c43308a4d0c69 0x248c4c14bf1835a 0x2fc432e8611100e) (w 0x6b4341461182f6 0x20446748078cbe 0x2744308810f0322 0x2da458588068c23)) (q (w 0x260e47c8750900f 0x2432585c43f0915 0x18f2018c91d0062 0x1a9436487310282) (w 0x184c450463d8d02 0x18fa309c4030222 0x1b5a450c6530432 0x44c48e4b69907a))) (q (q (w 0x55445f422d845a 0x2cb62a88b2c97f3 0x19bc0dd885f11a1 0x1e3c3a887970e3e) (w 0x2ffe06f8b3e90bf 0x254a596cb2d16ad 0xbac48b495382aa 0xfd41fc895e922f)) (q (w 0xfd41ff893892bf 0x1f6c10c872c981b 0x2af260dc2851827 0xfd41ff86871256) (w 0xffe0cd87f887eb 0xd2c51d85fb14a1 0x12f414289170b8e 0x1d0c10c84ed0e8e)))))))) (q (q (q (q (q (q (q (w 0xbac27c80e509ea 0x1a1e39987170e96 0x276c38188350699 0x1a1c29488358a82) (w 0x11e43a0899910c6 0x284a343c11f0e8a 0x47c39c864109da 0x26643a2868714d2)) (q (w 0x2e92343c11f0e82 0x1cfc39c8a1389da 0x1a1e3a28687023e 0x47c39c84ef1749) (w 0x28d651a87b0957b 0x19525d2c5510fb1 0x308e2e388db0aa2 0x2114150855b0a39))) (q (q (w 0x2e9410c8c230ae2 0x236a623cbb5092a 0x864434c28310d2 0x1d545fe87b30c9a) (w 0x6540e78bcb188e 0x19ec0a0893a91b7 0x8642a8869f0d86 0x169c13a493b974a)) (q (w 0x14742ab850704fa 0x245c42284bb0542 0x2e9461182190ae2 0x39449d85fb13ea) (w 0x122c0ca849509e6 0x21e459f455785d6 0x17ec434864c8b4f 0x8642d380df0ce6)))) (q (q (q (w 0x155c35d87b300f6 0x65427980e505d6 0x236c5db8bcb0916 0x266424580e516c2) (w 0x255427984ef146a 0x19541508a148aaf 0x574491828510e6 0x19ec31087e117e2)) (q (w 0x1792434c69f0ebe 0x21cc49182a117fa 0x19cc4518bf1050a 0x1a5c3aa87b7139a) (w 0x2ba41c588690aa2 0x107406b84fd01ca 0x27e43f048698706 0x27e43db48798d3e))) (q (q (w 0x1ec43c85510d2e 0x21a45db8a6d05d6 0x107406b84fd01ca 0x1b741f38bcb0706) (w 0x11d451a88631332 0x1a1c2ab8b6108e2 0x73c32a46dd92aa 0x122a434c3db0916)) (q (w 0x21a43f04879839e 0x21a42a8891a90d3 0x21a651a899910f2 0xffc33d85fb1885) (w 0x1a7c36187e10282 0x22ca46dcbb50aa2 0x298a48dc06d051a 0x181c45d896f09ae))))) (q (q (q (q (w 0x22cc2e185c90796 0x16321e5c2eb16b6 0x1c1c0c0849f1392 0x160c2e344d781be) (w 0x32c1a381211277 0x15842bd81fd006a 0xa2414584d700ee 0x4ec09e891b0796)) (q (w 0x1ebc33980df07fe 0x12f40cd82eb0dc6 0x17ec2f840cb8f76 0x1aec3d987b70196) (w 0x236c34b87b50eaa 0x155c5ba811f10d2 0x218c1c8899916c2 0x32e4aa86dd146a))) (q (q (w 0x2d84090cb2d16d5 0xf2e27780cb0513 0x17421ffca97122d 0x1e403980b10856) (w 0x211416984bf0906 0x16dc48b85f904ea 0x170c2e385cb1032 0x1e617582190696)) (q (w 0x20403f88af0c41 0x24c4054892d030a 0x134c32a824b040a 0x1e413e82830a0e) (w 0xf041df83b708ca 0x1f943e686ed01ca 0x135e2a887d90ebe 0x154434f81b50ebd)))) (q (q (q (w 0x135e5ab84d70aaf 0x20403f88af07e5 0x81449888cb125a 0x141c269864d0496) (w 0x6d403c827d0506 0x1eec3aa87b30f5a 0x135c3d786e30d2e 0x2d845ba83b70d0e)) (q (w 0xefc38684f301ca 0x119424a899708fe 0x1632269c3cb0196 0x1e44dd827d07fe) (w 0x1b0c3ec807b0432 0x154437687cd0d3e 0xffe5ba8bcb16ae 0x245c26bc5c7068d))) (q (q (w 0x1e413e85070976 0x1ecc3d682eb0432 0xffc3d786e30f76 0x2554269854b176e) (w 0x13cc0728b6116ea 0x11fc1df83b708ca 0x32c1e58495132e 0x171a065c0cb0512)) (q (w 0x2b1c41783bf922e 0xf2e3c984bd0e3e 0x182c3cb899914be 0xffe3c887510f36) (w 0x86425e83bf0695 0x1f2c3eb82851526 0x1f4c1078209041a 0x83e238847510c6)))))) (q (q (q (q (q (w 0xefe3ed89df0cad 0x9d2269c4bd122d 0x25f410c84d31852 0x170c2e38819077e) (w 0x21e441085350696 0x158621d80e515d2 0x16ac2fd8535077d 0x26ec06f858f0cfa)) (q (w 0xbac10c807b0b4e 0x1fa435087db0d8a 0x2fdc36043bf81ca 0x864269457b8d3a) (w 0x170c2e387f50af6 0x15d22bdc2eb105e 0x1a9436487df00f6 0x15841df82850af6))) (q (q (w 0x171a1dfc43b01ca 0xbac10c882f09a6 0xefc3dd87b30f6e 0x13e407283ff041e) (w 0x83e06584f509da 0x1ac41dfc0df0b4d 0x17ec43c88210cd2 0x1d744cc821911f2)) (q (w 0x3941ff820f0eb6 0x32c27a84ed09f2 0x134e43c897a841f 0x170c44d85fb16b5) (w 0x1ab403d89bb0fea 0x1cb44cc828509a6 0x1c8c39386890e32 0x13e407283ff041e)))) (q (q (q (w 0x83e06584f509da 0xc6c35f88590ced 0x1a6c28e819b035a 0xffe0ca84a1094e) (w 0x134e34181b10c71 0xffc2b0c9990915 0x1d6c2b043ff832a 0x1a1c107819507fe)) (q (w 0x182c1e58796841f 0x2bbc49843cb8f36 0x9620e838d004a 0x94210849f0a79) (w 0x22e416980d70162 0x9fc26b88110ae2 0x1e413e82870502 0x1f6c3e282eb0432))) (q (q (w 0x1fa43e886f10f02 0x961e583b708ca 0x1ffc2e38219122d 0xbac1eb882f0f82) (w 0xffe07f894080f3 0x47c01280791779 0xf2c4c483cb0e1a 0x13e423f80e509da)) (q (w 0x1c3406584f512be 0x273c3c74025841e 0x1a840da87c480f3 0x1874517818c8797) (w 0x6c433a864f01fe 0xf5c0ca8699035a 0x152c27680790796 0x83c065811f004a))))) (q (q (q (q (w 0x1d4427689f6804b 0x32c01280798eae 0x6a43644025841e 0x6a435640cb8f92) (w 0x8641df420f8e4a 0x1a1c1978024877f 0xf2e46e8b6c804b 0x9634383270049)) (q (w 0x64a159c43d0565 0x8c226bc18d18aa 0x23744e545618482 0x1141238ac88aeb) (w 0x7942b083cb0152 0x1114208863109ae 0x242419683730782 0x14ac28d89d508fe))) (q (q (w 0x13f424a8a31132e 0x1c34294868709e6 0x79a1e5c0250566 0x63431881ff0102) (w 0x104419681930bee 0x14ac28d89d5120e 0x22dc2948a531152 0xfd226bc0250d0e)) (q (w 0x2040ff43f587f2 0x91c051807f0a57 0x12cc54e8ac90c3e 0x64c2fb852a8af7) (w 0x146c4ea86310822 0x79c1a6857b1152 0x14a4196832b116e 0x14042bd8a46869b)))) (q (q (q (w 0x241c208818c8a57 0xd34295851b13aa 0xf2c36c84d70a02 0xf04294832d0656) (w 0xacc34383f508fe 0x29bc564434d804a 0x125445486310996 0x2a42ba44cb89de)) (q (w 0x187c123885f09af 0x131c4958ac90842 0x14ae0f280e50a52 0xcb41958bfb169d) (w 0x15d429585008aeb 0xcb41e0834d0996 0xfd423f855d0656 0xacc3438465116e))) (q (q (w 0x3002159c3cb004a 0xc0c196834d953a 0x111425188971256 0x9429486870566) (w 0x10f441a88628567 0xacc25284a10a52 0x22744fb4303804a 0x217c1438a59159e)) (q (w 0x2044d143cb8842 0x2a4498807f030a 0x119412583cb07eb 0xa7445544cb8782) (w 0x1c943ab87c10432 0xf2c072452b850e 0x132c564824707ea 0x1194276856109ba))))))) (q (q (q (q (q (q (w 0x11fc1e084f901ca 0xcb454e892b088a 0x13d4386895f0656 0xacc25286870606) (w 0xf2a1fac0250a52 0x2de43584045808a 0x22742fe87550d1a 0xa1c4fa852b126e)) (q (w 0x11456482470152 0x152c0f284ed0ac2 0x24ac210844507ea 0xcac19683c1153a) (w 0xc0c386895f08fe 0x1a1c23284f901ca 0xacc25284f50a52 0xcbc3438327004a))) (q (q (w 0x21e451d40258d0e 0xace2ad8942808b 0xcac54e82470749 0x10744d281051206) (w 0x26641c184b70966 0xacc250849510c6 0xaca181c745004a 0xbbc40d438394a6)) (q (w 0x1e5c33789b7050a 0x135c1d2c7510f36 0x91c17d854b03ca 0x2a3c00789a50482) (w 0x3942ad832b065a 0x13f411686130fc6 0xdcc15684650806 0xe0c606847f0782)))) (q (q (q (w 0x79601287450606 0x1d140f284950565 0x12d44e341e5804a 0xf9c07b82af0932) (w 0x794003800d17ea 0x1d1419780250606 0x17ec177866681ef 0x1fd42e18a3b0696)) (q (w 0x2f240cd814102fe 0x1d1c14280450d5e 0x1ccc39e886b09da 0x13e4072868b0e96) (w 0x1cfa022c11f01ee 0x1ce407b80451426 0x12f437d4045823e 0x199c521874705de))) (q (q (w 0x167c41b842109da 0x1cfc55e811d0e86 0x11423e847908f6 0x1d0407b802508ca) (w 0x11608f874b0e66 0x5f40f2c7f715b5 0x1d4435b8797045b 0x2cfc1778578855f)) (q (w 0xc0e3f486c50cfa 0x1aec46083c908c5 0x1fd42f68607167e 0xc0e1818adb0b86) (w 0x118c4b780cd06f9 0x17bc30481650192 0x2cfc2c5858d0ad2 0x1d843ae86b10cd2))))) (q (q (q (q (w 0x1b4c3aa87650d1a 0xf7c15783030eb2 0x41449c80e5100e 0x156c09c861301ae) (w 0xe4438a859f0062 0x13744318999123e 0x13d427c848f0942 0x3dc27684650566)) (q (w 0x1162066c025008a 0xc416f8029025a 0xab4088891d121a 0x1af41428be0825b) (w 0x44c16d87570f8a 0x11641d2803101ae 0x2432018c12d01ca 0xa9c54a82fb0012))) (q (q (w 0x4b42a58031020a 0x13d423f837309f2 0xab423280cd0e1a 0x3dc276832d181a) (w 0x1141978025008a 0x22ca018c0250a2a 0x44414286af1792 0x276c528874701ae)) (q (w 0x150417282ff0992 0x14a44358863112e 0x2422022c7330e82 0x6d427687471692) (w 0x11439f870d09ea 0x1ccc29484650d16 0x1d1427c80e5023e 0x283a022c031004a)))) (q (q (q (w 0x11ec21b89290c5a 0x1d04294847d067a 0xc4012811f008a 0x225c20882de808b) (w 0xab449c832d1572 0x1cfa066c5290286 0x11417c8999181e 0xc429480cd0e82)) (q (w 0x146a012c11f004a 0x941b0835f0ab6 0xc657c84d2804b 0xb8c424810b03e5) (w 0x3361b08c30808b 0x25dc29484e906ee 0x1e5435640f790f6 0x8642dc411f95a2))) (q (q (w 0x59603d87fa825b 0xa9e294885501ed 0x14a42388a530e01 0x150426488628567) (w 0x334159843d0946 0x281c39442b38a52 0x192a17cc7a30d82 0x1b40c0430395da)) (q (w 0xe0e21e848a86fb 0x48a1c8c9db09a1 0x15ba1d2c82f1276 0x9cc057801f009a) (w 0x206459f817f04ea 0x271a00fc07b0fea 0x5f2057c0070d52 0x2ae06c81230156)))))) (q (q (q (q (q (w 0xf262e6857715d5 0x18740c681510bfd 0x13b43f341898312 0x20403f85fe8797) (w 0x5be0b780a087eb 0x1a8c0de81890cb1 0x1b1c0dd867f036a 0x17fa238c1950352)) (q (w 0x11c407a80fb1502 0x1b1c33f86a30cb2 0x6a40dd81b5037a 0x3ec07a85fe88e3) (w 0x11c419c876288fb 0xa541998a0c8933 0x63c02880a50522 0x19fc32c847d00fe))) (q (q (w 0x126435181af0366 0x2962388763032a 0xa4618283011419 0xd3a23ec2950661) (w 0x1a8c19a847d0522 0x69c0ce867f0cb2 0x65405286c70346 0x2832052c4710ec6)) (q (w 0x11f619a80cf1746 0xcc6097803f0661 0x11f619a829108fa 0xa4423e81750661) (w 0x67432c86a3066a 0x6540c686c7034e 0x5d605284710ec6 0xcd40b482910661)))) (q (q (q (w 0x69c0ce86590d46 0x2942388763032a 0x244599416982ea 0x14c0a881890bfe) (w 0x56c3a441898322 0x1a8c0d9865907ea 0x5a436381910312 0x5a6052819502ea)) (q (w 0x6340a883f50321 0x6bc36386590d46 0x5a433f81a30372 0x1baa052c195014a) (w 0x218c244414d829a 0x65442887850faa 0x4c20b4c0a50f8e 0x267a0b5c48702d6))) (q (q (w 0x2a1c244417582ba 0x69e0ca893c8313 0x19fc0d684790d45 0x1f1c610876302d2) (w 0x2943e38489014a 0xcbc3a44169832a 0xcc627383b48523 0x1e143ea843d0d09)) (q (w 0x2a2c54d4335886a 0x149c2da82a287eb 0x252427a87dc88e3 0x19fc23ec16905de) (w 0x108422384490fd6 0x2e3a223c4ed0fce 0xa14210889d0522 0x13aa052c0a50f72))))) (q (q (q (q (w 0x140c05287c7088e 0x2961fd83f906e2 0x2943f388e31685 0x632052c3f907f6) (w 0xa141e542918392 0xebc19843cb9686 0x7160e28a028663 0x10221d7c62f121d)) (q (w 0x111e1ef83fb9106 0x126615580bb063d 0x3142259c82912dd 0x149459344c9855a) (w 0x23da269c4090997 0x13dc1dd44d78102 0xbc416f43bb87a2 0x53c0a088528a07))) (q (q (w 0x19a407387188a4f 0x15064c98a7a8a57 0x1db22aec1a11681 0x94242435b86b6) (w 0x37c0d088748aeb 0x144e289840c8af7 0x10222c5c1a10ff1 0x1d4a2cfc42901c2)) (q (w 0xca619083291632 0x249c30e8a4d10b5 0x1cea2dac79f0d72 0x18c05445b98642) (w 0x1ae422b82471246 0x6bc3cf8a5d032e 0xc1433883250d2a 0x16e42c88295069e)))) (q (q (q (w 0x17460ca873b0646 0x18c42d8081013d 0x115c2e8815d02b6 0x6bc0cb879f0d72) (w 0xc1412386950ce2 0xa5452e834f064a 0x1cec19185b90b22 0x16d4338409f832a)) (q (w 0x1cec0d681b50336 0x1cea04fc09f0ea6 0x27e04f8695065e 0x6cc34a83250e75) (w 0x1e7c32581bd0ea6 0x23bc244434f813e 0x122c0b1834f032a 0x233222bc34f032a))) (q (q (w 0xca41918591060a 0x6643a986b90e76 0x65422b86950362 0x26ba22bc09f0c96) (w 0x1ae439d815515b2 0x1a540ca834f033e 0x192c22b86710356 0x23457f4457813e)) (q (w 0xa5c0ae87a7031e 0x19c444a8ab710b6 0x16440cc81ab0d72 0xc9419483230d2a) (w 0x27c32581950e76 0x1a5214bc457069e 0x6dc0d886710312 0x192c1a782970ea6)))))))))) (q (q (q (q (q (w 0x1e843b68195013e 0xa5e407817e813f 0xca62e187f5167d 0xa7a1a7c2c31521) (w 0x261a14fc2070416 0x164222bc261125a 0x26a2190c3210646 0xc8e142882f00f6)) (q (w 0x19447482a10bc9 0x16460c6818f01ae 0x15ea2dac4f50ae5 0xc9c3a9457b850a) (w 0xa5614a83208b73 0x159c2bf83d700f9 0x79c025809b00fb 0x64c0c8827102aa))) (q (q (w 0x35c07180db1032 0x19c446888750b86 0x19404f876b0dbe 0xa141a0817b0902) (w 0x1874370818e81c7 0x239c190ca21038e 0x1c14390821901c6 0x732071c73b00ca)) (q (w 0x1d4c1ee864b052a 0x1cea071c73b01c6 0x7ec1514295864e 0x20642db8af1059e) (w 0x15fe142882f0b86 0x20722e8c44b112d 0x1c1407186b900f6 0x72c43040e38f3a)))) (q (q (q (w 0x16942d9857e8bdf 0x15342a8856d0aff 0x19c4174887501b6 0x19c034879d0bde) (w 0x1db436f864b0606 0xc443d0809f0ed6 0x21d206dc753050a 0xc840c8867101ae)) (q (w 0x2522181c09f039e 0x108422887ab0b5e 0x15ec33881dd0916 0xa1406d83030d72) (w 0x38c3cf83270ea6 0x86404f873b00ca 0x22aa071c7050e42 0x86404f8753050a))) (q (q (w 0xa540eec7050e42 0x16d43d140e381c6 0x9d2071c0e3052b 0x16d43d1821901b6) (w 0x206414283410e42 0x38c172882f0b86 0x2bf439d809f0e0a 0x2c403e40db8c96)) (q (w 0xb4c167804b0036 0xa5410c81dd04e2 0xd04390876b0dbe 0x170c2db8819050a) (w 0x1c1407182e5105e 0x5ec06d809b013e 0x864040830280fb 0x5740ad87a310b6))))) (q (q (w 0x1e7c0e785910b6a 0xa1439d872100fa 0x27c07182e50e0a 0x113c2fd407d81b6) (w 0x15fa06dcb1710c6 0x1e74584854d0aa2 0x8640ee82d301d2 0xc44390876b0dbe)) (w 0x170c2db83410e76 0x1c1407182e5105e 0x1f435c8295013e 0x3ec73b0b72))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(15,8377647825138995449960361045000223),(17,126455515504777),(18,133605495595214),(22,68915671629080378624761991),(24,711654512695713825),(30,65289410570967669760229511),(33,7822338328240803946633),(34,532372856547274895651708911754),(60,1058469071560376384),(62,963870387493281878),(73,932341340804694166),(79,14362001441),(82,8929201529900201680943),(85,708186330525489717430808944659),(87,69521167655635012883234963),(90,4316911943906366947368),(100,85837127803393394184757267),(101,9150593953745940783137),(102,16376553667),(109,1026944423118971025),(114,1425454),(123,9187573055922724569288),(131,9150620989089882620001),(142,9150620989088540336225),(143,963870386419859479),(144,131957100642383),(150,31131869222130632009891854),(159,85765866643483),(161,1121529913046163639),(162,711654509138894875),(163,123615100291544634567647238),(164,122407096840658888262115334),(165,8412728729037172129949),(166,2312420019852856447709170228224006),(175,842260002139947146),(178,217903743965704388027491803161),(180,16241279009),(181,557138306314228841378277933192),(183,66799055198962212339302536),(186,1058448728715944075),(196,8412728714191080497305),(211,15100780577),(226,1013412731167154326),(230,869295894964723857),(233,8412728714190879137937),(236,15101075613),(237,106114214731921),(242,1292595219824762912),(248,614076899472173896322188918918),(249,873792345753075846),(250,873796743799586950),(251,124804368777350),(254,14315123789751604543522),(255,873791246241448070),(256,873793445264703622),(257,873797843311214726),(263,8264961087019841667105),(264,1026919682631073959),(269,932347937874485393),(270,10847144907794660253702),(271,10847144912192706764806),(278,34154552692529633180205078),(279,1035927981531660455),(280,9187573055373639614641),(281,1035927981531652230),(289,55617118610871343442477204),(290,932333094467485841),(296,10994736881380184383498),(303,133605830647955),(304,1053937981860438154),(309,918831641232777354),(323,1080969473349263407),(324,131957100642510),(327,869290946692645017),(328,869282149592932502),(331,19647110820264355939172366),(334,1008889889078911009),(335,1080969475833340078),(337,11289920815357093109778),(338,1026923531660058792),(339,9187573055922724602068),(343,4868288394206855342356702957879318),(345,1121529914053107933),(346,1089971177462849682),(352,8966135548799832473746),(365,9150666050926625734753),(379,869296444452053046),(380,4665484102188652763256395961466894),(390,1116998273120780456),(395,19647221500737044600840206),(401,279798327561762288056119066655),(404,11843165505532765397014),(408,1090000316333138090),(410,8929282601297477558386),(422,9187573048773214306472),(423,16712007861),(427,188022327369750),(429,14497112150),(433,14942313105852063088706),(434,9003069579242119995586),(436,6494033124652764766344),(446,10551893412126692392977),(449,136904298913952),(453,1040450275608092807),(454,1035941177416278150),(455,1035945575462789254),(456,8855486620552029077654),(458,891425031574052344718489354278),(460,74961665925842512922214550),(466,2292130182306663800595177550299156),(468,1080987068757311552),(470,12175328519691929477130),(471,8486326530506415587471),(473,128656552321162),(474,1090000867967975594),(477,995409330391179406),(479,255039526444008785631066185753),(482,864776900026572833),(484,1072111387911702669827462397966),(485,1089933786348920879),(486,12322780866295170981919),(496,103371643597287042329468950),(497,12470512453668838203410),(500,117661972979858),(501,73148498557346151113310342),(505,579414578187675272742492520582),(506,73148314112423412758364273),(509,1860035030454779926),(511,968361341327909006),(512,927821796849270862),(515,12618036865563303231567),(520,14564352151),(524,118761685803158),(539,9187505488733838868674),(547,1860102650487037974),(549,9187505488733100589209),(555,4746613740603850056077746822660248),(557,932356186828955787),(565,8486466157489234174016),(568,35365286459710967164330002),(569,819754099772031030),(573,1026942224498704541),(574,4908924992476380781270916479180825),(584,194621209395299),(586,15705358563),(587,614091408168631960482851913922),(588,842273747041968275),(589,1859759),(591,4316799350066922192914),(593,16711983320),(594,1121529913650462902),(597,7261706826296608980219839304622159),(601,15680277460337350688838),(609,72845935015996678770720913),(612,73450877653760793023799442),(613,1094477526070108243),(614,58035339139943329654644769),(616,1080992019110232232),(617,846824436014648203379881992214),(619,58034306050206611356115008),(623,16926990841650492131688462),(629,1099010266179010764),(641,824258249557745814),(642,1445717610041507888),(645,931039112868091513011654033446),(646,222109201236019),(649,12618090908207934758934),(650,1581239),(652,9187573052623585460403),(659,864741160529420315),(661,7084369463005371957271),(662,133605092925618),(663,133605830860978),(665,136903694655641),(666,1080959577744744497),(672,1116998272919207993),(673,1121530463137374361),(675,108208048306936699987705926),(677,1008911880251736097),(679,131953878524016),(681,34154552733070276633559054),(683,8633941003392942563361),(686,86441406191734919298015257),(688,9187573055373639557289),(689,4464580488031405129753),(690,14499438098204019736582),(691,14647012050793696149510),(692,3416349),(693,2312442300355490579888528234397714),(694,14942159955973048975366),(695,15089733908562725388294),(696,3449143),(697,15705227350),(698,1094498419006431438),(699,3547439),(700,157784281120800),(701,34154552728566677006180377),(702,3285257),(704,10293733599277256081474),(705,3449113),(706,3547417),(707,13097638680886774136866),(708,2398328948755641090070),(709,292764214429433881),(713,8966081488009433268358),(714,3186983),(715,14315123807345938333762),(716,3186987),(719,12618117929806504124441),(720,3252579),(723,195611453197918226425913270294),(725,3481903),(731,3383607),(733,31435871654542306642878486),(735,3547447),(736,80273610948675),(742,3547457),(743,3252585),(744,75264598415563367214678169),(745,123709555220639),(746,123314603015258981706301506),(748,3383631),(749,2744607),(750,3514703),(753,134156593627341),(754,463043377573595008880301309966),(756,3514711),(758,3383643),(759,1026944423119020185),(760,79172421238863),(761,711649014735487006),(764,3514721),(768,1080944184179867760),(771,3383655),(772,3449191),(776,4564074531561704300151951996756001),(778,299615645646426766220475121711),(779,299615645646426766220542205984),(780,80273610948698),(782,87421443252359),(784,1053922586415644778),(786,100616656593031),(787,123709555318987),(788,72543814246069859320078369),(792,1026919683100868776),(793,26599578080260235488083990),(797,7896026202252887867535),(798,708176662587380121594640662619),(808,810742502202146832),(816,684627416971264024),(853,616566683747399422821327765698),(869,102264245985359),(870,716156463526002742),(872,8486367051903113371681),(874,864771402066083904),(875,8633918497494601515146),(876,9003105611335123452051),(882,707150362641645626),(884,1008886590141939808),(885,282270278373146871828672757766),(887,86441553801710807428620317),(889,1441214007528063023),(890,23879015370781403396653070),(891,1022417731398590602),(892,4949509608749678336012163389587478),(894,927843787484307514),(896,1099011914909532372),(897,1121521666641903776),(899,16926990841650492131713038),(900,58035339135439730027274273),(901,810743601982406702),(902,123160135016604),(903,10551929453568162258958),(904,824246703410585742),(925,14362820694),(930,1917114),(932,1982650),(948,14508844000472858901004302),(954,6862904954082770862138),(955,1094493471136538771),(972,16242032718),(991,1008905284121591904),(1007,9150620988537844391975),(1014,8302012232500166361208),(1015,1117015866715603057),(1016,1117024664017289336),(1017,2941249),(1018,3383583),(1021,26599578080260235488075790),(1022,1616818657659502606),(1023,9150621011627119288416),(1024,69518842983037269615321177),(1025,2398292928205697630240),(1026,2398292919958622126094),(1027,864778000343957537),(1028,68917073748280761298510018),(1029,1950094376537817120),(1030,2941215),(1032,3449209),(1033,1445722007819452472),(1034,1445722008624889912),(1035,8412692696941886718105),(1036,3383599),(1039,1008911879848984609),(1040,1116998270905163831),(1041,36573843430029008950460454),(1042,11437373169657520209951),(1043,864793393640513569),(1045,3547423),(1046,11142297321521979711530),(1047,11806425149669892284448),(1048,1080949679992873053),(1049,1292558934397468686),(1051,8412683683695116361863),(1052,1523819),(1053,1008911880251637793),(1054,8965991420966902775942),(1055,932354531118497878),(1056,1013406134097330321),(1057,968374535870169230),(1058,11437526296992653131814),(1059,226503757856800),(1061,1121523864993988761),(1062,136905506832562),(1063,2398292919958622093326),(1067,968361891486441614),(1070,8302003194510626160776),(1071,39881383643388025501506792008601681967),(1072,1026944423119028377),(1073,1026944424931295426),(1074,123705796796506),(1075,5866722219609308217422),(1078,67705712620638843091812430),(1079,105558351282222),(1080,1445722008624758840),(1081,279794095952431733781381193750),(1082,19647073926779507122053142),(1083,1292563332980850710),(1084,123709554942097),(1085,1876188),(1086,3449175),(1087,292759816382890001),(1088,26599578080272879938953242),(1089,3383639),(1090,3088727),(1091,10588822942266880737311),(1092,3514655),(1093,7626800096939443895885715120914528),(1094,932347937941610635),(1095,133606032556210),(1096,788217906391629963),(1097,720663362091032723),(1098,842261101920067731),(1099,136905506881720),(1100,16309330098),(1102,3579082729848245190688),(1103,7084265876919165763648),(1104,8486322008206566809616),(1105,842260551895662682),(1106,842269348257251467),(1107,1035923583082487942),(1108,136905506963634),(1109,2398292928205429145614),(1110,136905507012824),(1111,1094477525197996179),(1112,13208413754460270542886),(1113,19647110820264355939139598),(1114,3579082729848245190685),(1117,3481969),(1118,11806208971939372072977),(1119,968361341596418201),(1121,1035927975893524519),(1122,7969898772231695442056),(1123,4464634531777360625696),(1124,8966090515553747280019),(1125,6899798441129872670736),(1126,55616823422433217888854151),(1127,702645114417717281),(1128,96718234826095207838384153),(1129,13872496542762075086873),(1130,13208332681418425950255),(1131,932333094467453063),(1132,299601136617913825975664427040),(1135,13872496541113814548536),(1136,16242270286),(1138,7084261359569871495198),(1140,2398328961401299927062),(1141,1013416029702013078),(1142,123708816728209),(1144,968361891486376071),(1145,1013428127551529110),(1146,289712427268365160154757873716),(1147,864770300876283968),(1148,1080969473349509184),(1149,72543851076490569592725568),(1150,8412728726839155589314),(1151,123709823377565),(1152,9187505493132019597506),(1153,1116998273120706712),(1154,13872496542762007986201),(1156,9187577558973267247304),(1157,842260551761551505),(1158,73450729886136376067539078),(1159,8486326530506415587462),(1160,69519986919886462005698694),(1161,495226796502218654839527800966),(1162,720663361889640587),(1163,1042418959786412277015595376678),(1164,131947435778065),(1166,1094477526070509718),(1167,1094477526070542490),(1168,711654513233231905),(1169,1013397337668722827),(1170,824246703410593939),(1171,1013412731167121555),(1173,136905573990569),(1174,1053937981860438159),(1175,16107044923),(1177,1094498968359362743),(1178,123709823656081),(1180,1099011913835569335),(1182,15100805277),(1183,1040449725517127830),(1186,36573585126071831024295968),(1187,26296202859679909463449626),(1188,299615645461891771489036132384),(1189,8966176068551893532811),(1190,134156727500883),(1191,55616491349509745386070151),(1192,116009685147786),(1193,7932942212247137140871),(1194,15704965174),(1195,1026944423119298713),(1196,238048629948448),(1197,194076217974816),(1198,1080977172481187894),(1200,15101296673),(1201,13872964974300141256760),(1202,1950088878576943126),(1203,6715331001493094449206),(1204,136904298954967),(1205,8486331036855090684078),(1206,9003074082841747325122),(1208,10551929453568162258970),(1209,130307229155533),(1210,1013428126947156118),(1211,136905507045596),(1212,9187573055373639614631),(1213,819734304602578998),(1215,87971601760395),(1216,7600743172038122463310),(1217,1080977173152661568),(1218,15033966778),(1221,188570606698528),(1222,932333094467477639),(1223,1013428124329910414),(1224,87971601694743),(1226,1441205211435040793),(1227,133605831139541),(1228,8412728729038313152706),(1229,26296534905579585849786399),(1230,1058448728716075162),(1232,133053122240658),(1234,1094477526137757862),(1235,44131105699797613446176793),(1237,616567590146598210915469172888),(1238,119311374639250),(1239,1013412731167154318),(1240,869291496448450713),(1241,9187505488733570433170),(1242,36574175471422335722389542),(1244,1121514518809747640),(1245,10551947455322220896270),(1246,1008893188419747873),(1247,968387732895309959),(1248,455617246982524230922429259790),(1249,67707778714526292569571424),(1250,873796744135131270),(1251,8486470663288824971398),(1256,968376734960574611),(1257,968361341193633816),(1259,927847083938684992),(1260,15369625702),(1262,1445686270402904102),(1264,963870386017198219),(1265,8486511180284925698087),(1266,72541305106025881935552537),(1267,716156463526002778),(1268,1860017436120891414),(1269,1035947225669755014),(1270,720663362090942603),(1271,1080987069697228864),(1272,1080987065535823951),(1273,711647911263723535),(1277,255042247670909137507758366745),(1278,7932942225441410891910),(1279,1008893185533534238),(1280,1080987069696950302),(1282,1080987069697146934),(1284,16241270881),(1285,7600923336362504347663),(1287,837768498281513018),(1288,788217906391621767),(1291,810742502202261534),(1292,1080950781651836958),(1293,864790096045736000),(1294,1121514516997619865),(1295,58034896418080613427060769),(1296,842260551761551502),(1297,1008919579114733632),(1298,7084391984856363483200),(1299,8855279415932480438384),(1300,108202698242195238399959087),(1301,121510397894802),(1302,833262149740863630),(1303,8264857502583775559738),(1304,1099011912761753775),(1305,131955220553787),(1306,1917157),(1307,133603750527158),(1308,927843785403482129),(1310,968361891486474387),(1311,8412728725738905682080),(1312,73450730012249808406995078),(1313,7084387477404552478753),(1314,1080977173152276544),(1315,131956429406352),(1316,788217356300238983),(1317,123151342755857),(1319,7932924198398517723281),(1320,6862891440529069260833),(1321,1974499),(1322,927825093705531409),(1323,927825092631789585),(1325,9150666047630171045977),(1327,15101263905),(1328,1013431425616298014),(1329,13577348635934797389872),(1330,111225640025577860217970735),(1331,1121528809910419486),(1332,123709555220625),(1333,16241639454),(1334,15704768542),(1336,12483543070),(1337,7084252339176946802713),(1338,133605830877365),(1339,9150422813659485626426),(1340,9150404799260976144438),(1342,702645110793838625),(1343,8412728719690920362137),(1344,87421711687819),(1345,824246703410593945),(1346,7121262966551994310710),(1348,7600878300365559554063),(1349,123709823377553),(1350,1008925627905581208),(1351,1099011915244781735),(1356,68917073748281861346967709),(1357,1089984369185931377),(1358,124806650757288),(1359,684626315781464088),(1360,8412526040113757872262),(1361,9150548930945954291766),(1362,13872496542763753201720),(1363,123615100178952994481725446),(1364,1094477526137757831),(1365,1094498966681591986),(1366,136904030462136),(1367,101167351849095),(1368,968376736571383955),(1369,13208413754460270772262),(1370,8486430102296889712670),(1372,1121521114201645228),(1373,1094498966815826101),(1375,810742502202212376),(1376,1053941280395296874),(1377,1026919682631098536),(1378,927840490828922958),(1379,8486430115490425069607),(1380,136905507012792),(1381,963853886832238615),(1382,100949106358957323512569887),(1383,702645114417979425),(1385,1008893188151312417),(1386,10551749296938616537105),(1387,11437373169657520111647),(1389,1441214007527989280),(1390,1008911880251195425),(1391,7932973744041330139274),(1392,8265069139324829949967),(1393,23878056036510077672480790),(1394,15033172027),(1395,124806113878154),(1399,118761685377159),(1401,747804643539490373091471999016),(1402,788217906391629969),(1403,72544183289043224811126926),(1405,1094498968627724434),(1408,136126905203972540194504757103782497804303),(1409,1974458),(1410,9187505493130475733149),(1411,1121529913650503862),(1412,122406174417886809864421391),(1413,123709487841433),(1414,8634085138376321482785),(1415,1982639),(1416,1094503917570941109),(1417,12282405030),(1418,15100797085),(1421,1441218405574565920),(1422,36573216069575572493426702),(1423,238048629882912),(1424,170978420654112),(1425,14206428078128464511811598),(1426,51683312953622706023219214),(1428,14508844000472858901004305),(1429,129205167022126),(1431,108202661326189092844003375),(1432,12987052816778924843040),(1434,871584749912597875665628561425),(1435,1002758937318736161087940681743),(1436,3210026233041166532633),(1437,75264635291046463315312792),(1438,279800745413397015364444094489),(1439,10551893420373096783894),(1441,1982698),(1442,16241918016),(1443,864777996384026657),(1445,68915671624572380011266187),(1446,125356876300427),(1448,36573216069575573701394463),(1449,289712426013869455805281026054),(1450,15704752156),(1452,19647110815766254339751950),(1454,711654509071835169),(1455,255042247670909141905804877850),(1456,15705161806),(1457,2914878323463230324753),(1458,9150404794861318774800),(1459,96723215973965195295186976),(1460,601709588411321238805166506118),(1462,15705309280),(1463,1080949679992332315),(1464,16108044400),(1465,131957099601999),(1466,1916995),(1467,9664552976),(1469,15033909344),(1470,15771500634),(1471,12483428368),(1472,31435871654537908059422734),(1473,12483739702),(1474,12886425664),(1475,27505460689152772346716174),(1476,963870381855465495),(1477,8966158054153451397289),(1478,26296534905579585044480031),(1480,1876154),(1481,102264380407942),(1482,6863008500583537827867),(1483,1597499),(1484,1597626),(1485,55617266144289887205113992),(1486,16643981371),(1487,8855301930078433828897),(1488,1982705),(1490,128658296324187),(1491,7932973748439779303562),(1492,113643491624268673533354039),(1493,810742502202245148),(1494,1080977172749623354),(1495,1080962878159519856),(1496,1925166),(1497,7600716159789227188321),(1499,15705047104),(1500,129205502083136),(1501,878307482668359705),(1503,1396214294466838550),(1504,864776896872398881),(1505,129200200097841),(1506,16926990787607296603275286),(1507,128656686399566),(1508,7600896314764337471503),(1509,16644915320),(1510,15705358438),(1511,8966144558197707735208),(1512,8855148809893817745441),(1513,15705071707),(1514,864774697848676383),(1515,12483493912),(1516,864778000075071521),(1517,16241590296),(1518,98967590600794),(1519,15436562534),(1521,15704719384),(1522,711654513232846881),(1523,45639864568776264666841119),(1524,131957100331120),(1525,8855473044873370263623),(1526,131957100494945),(1527,9150512885652569923662),(1529,13208765039629923311714),(1532,968376734893449369),(1535,86441110935733452277014553),(1537,1695930),(1538,8965959893569615552647),(1539,1982671),(1540,13825949774),(1541,9150593986187239162008),(1544,1053955574985531489),(1545,8855473083357954695207),(1546,131955221282913),(1547,16107651184),(1548,792718756300284040),(1549,72544035498842526474166311),(1550,1035941171577012321),(1551,8855401009271242760281),(1552,1982657),(1554,824246703410520199),(1555,10469466140),(1556,9150512881256066572303),(1557,7158160953350030549130),(1558,702640713217318928),(1559,1917121),(1561,67705712670180088998838368),(1562,299615645461891771488432029721),(1563,8264843959342521901081),(1564,133052987965608),(1565,188030850195478),(1566,8634040080387332194393),(1567,16644522104),(1568,8486466127797655748697),(1570,6862909458781977100434),(1573,69521167570066619963170950),(1575,788217356233130129),(1576,8966171588593846730898),(1579,601707774764319385980985639051),(1582,7933050325029493072014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576215,get4 s2576215 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576215 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f603e84f90ae5 0x622071c3f908a9 0x13b42b9418983aa 0x14ba03ec07d0f4e) (w 0x1ca20eec2a914a6 0x175214ac73111be 0x96c457430387aa 0x15442a6872b0e5e)) (q (w 0x259c0c643218e46 0xf56366818c8683 0x55e0ab81590c01 0x115617882fb175d) (w 0x1fea297c4f916e1 0x125449945738852 0x96c4d2822b12a2 0x44c300457f84b2))) (q (q (w 0x2d743aa45918216 0x1d2c17587328b5f 0x1edc0a787468b67 0x16e65ea87568b6b) (w 0x5d22eac99d01c9 0xa1413845f79342 0x10341f683e284e3 0x10c05143e38816)) (q (w 0xa1403d83168087 0xfb61eb8798862f 0x1a8c0cd83cb170d 0x1ec47045fb8a9a) (w 0x17ee23c85fb1686 0x1f9a1e5c3cb0691 0x157427686c707ea 0x170c22887f517b6)))) (q (q (q (w 0x2d1405283cb092e 0x121419a87a9064e 0x1f545a1874910c6 0x2960b487990f0a) (w 0x11343f5842108f9 0x13b43f3844f17b6 0x13e438941699686 0x5a65a18169066b)) (q (w 0x2d0c0b484f70149 0x1b1c0e78a9a814b 0x2d140b4848b0bf6 0x2d0c27687e71842) (w 0x1f543c288630f72 0xf2e2148c3482d3 0x2942428c0702d1 0xcd43a48327168a))) (q (q (w 0xbac46c40a59686 0x30e219ac2a102d3 0xcac3a483f5865a 0x29450487c688a3) (w 0x1a5a052cba10fce 0xf6c3cc447d865e 0x114622887488abb 0x1eca2fdc1a10e0d)) (q (w 0x137c10c8b89127e 0x1eb22ffc7230aa6 0x17fc0ca8b4710ca 0x29ac04c85fb17b6) (w 0x2d140328b0f01ca 0x2942a687231842 0x182e0ca818c8bff 0x8643d984f51685))))) (q (q (q (q (w 0x1c8c032860b0aa6 0x17fc0728c21168a 0x2c3c06084ed0f6e 0x2f4052854d1686) (w 0xad4003800d018a 0xad615082e5057a 0x204048855d0c99 0x17c2309c0a50a9a)) (q (w 0x184c0f8886700fe 0x2942a68c210ee2 0x2d0c22882fd16fa 0x1d2415580a50a9a) (w 0x99453245f1856a 0x16742d2821f04a2 0x5fc139804d0ada 0x37406c87f51032))) (q (q (w 0xf2445985c30c36 0x1edc142882f0aa6 0x8d417e87bb09da 0xb94371876f09aa) (w 0x1144026c1a1059a 0x15341888b4317b6 0x19458780e5014a 0xb5c3a48c21168a)) (q (w 0x3662f88a6b056a 0xad406c82fb07e9 0x1eda06cc749057a 0x15c1da84e51382) (w 0xcbc5ae8aaf0c32 0x394052854d1686 0x30845a28065161e 0x29ac06c87490556)))) (q (q (q (w 0x97455781f281bb 0x37415ac2ab0ee2 0x2d0c052854d01b2 0x139448c40dd8e92) (w 0x1fc02b864d076a 0x15345a1861910ce 0xad406e8aaf014a 0x15345a187490556)) (q (w 0x17ea02bc0d9014a 0x15c4d040dd85d2 0x4d404e8132856b 0x1eec17585fe813b) (w 0x274276844b0f6e 0x2e404a80990662 0x1c00680c5017a 0x29ac06e8bdb056a))) (q (q (w 0x2c3c3b887b11686 0xa846108b4500ca 0x153402b872301b2 0x13d43d94095814a) (w 0xb3c04ec2190133 0xbac1a385c30b6e 0x2d140728b430f76 0x182c02b87230542)) (q (w 0x2c3c61080c1017a 0x2e604a80a50a9a 0x107c4dc84f70719 0x13dc04b413389ea) (w 0x1e7459c8bdb1216 0x2f430580b90266 0x1c00680c1018a 0x30845a28b0f1686)))))) (q (q (q (q (q (w 0x15c39180d90542 0x1d2404a80a50a9a 0x1d2418c80571342 0x25619785ae80af) (w 0x2942a680b98e92 0x4e42f240c19842 0x2b6c2e187f502fe 0x1d2414280c101b3)) (q (w 0x2d140328b0f01ca 0x30653580571842 0x304099cba10f6d 0x5fa060c0a50a9a) (w 0xa1406c413583ca 0x193414185e481b3 0x3940ad890b0c16 0x244525879883cb))) (q (q (w 0x79430c80810c9a 0x2c3c5a1817513ce 0x30845a2805700ca 0x2942a687490182) (w 0x5544668450856b 0x113c24b42bd8e92 0x11440b583090892 0x61415a82bd0586)) (q (w 0x843b887b10bca 0x1864040864d0506 0x5d403289e703ca 0x3043a48b4300ae) (w 0x2c3c07280a50a9a 0x1a5a15acc21168a 0xad430581b102aa 0x79430c80810c9a)))) (q (q (q (w 0x2c3c052854d13ce 0x5d46108b4500ca 0x1d245a180c100ae 0xad60d6847c83cb) (w 0x228c46580910ab9 0x2e843db82850bca 0x3040f28bdb056a 0x1946108b4500ae)) (q (w 0x394052854d0e92 0xf6c5be4057961e 0x2942a68b4311c2 0x7964708b428183) (w 0x28424483c104d5 0xf5c3d681cf014e 0x2d0c0f284ed0f6e 0x193401c832f00ae))) (q (q (w 0x153445184510182 0x2df201cc749014a 0x279c0c940c1850a 0x30ac04e872283cb) (w 0x200c2a687710326 0xad40998285049e 0xe418f81e517b6 0x2942a68b4302ea)) (q (w 0x2d1402b8b0f01ca 0x151a01cc749064e 0x10a420687bb0a1e 0x1e641f0837b0842) (w 0x1e745a187b309ee 0x210c27a80a50a9a 0x35c05e89a105ae 0x220c18d80570326))))) (q (q (q (q (w 0xad41a485c30c0e 0x39401c80c117b6 0x2d0c052854d161e 0x2f63a48327168a) (w 0x28840c980fd0bed 0xe418d80bd03ca 0x15c052854d1686 0x12f42dd40398e92)) (q (w 0x3060b3816e817b 0xc8c2eb804f0759 0x7e00f83cd07a6 0x2d0c03d809d1155) (w 0x1c8c5358b0f01ca 0x15343a4832f16ba 0x2d1413e8039014a 0x13e5a188e11842))) (q (q (w 0xfc5c48b290c99 0x276184824d1096 0x86403d87fd165d 0x2e2416a851111c2) (w 0x1144184884b0f3a 0x1edc142857b17b6 0xe45358b4309da 0x39410c8c21168a)) (q (w 0x2942a68723161e 0x59e17482d28267 0xd0c0c0416f81be 0x183c2bb882b04ea) (w 0xb541698511095a 0x111420e41e58432 0x79406b8b89049b 0x2f6c27b879900f6)))) (q (q (q (w 0x2d0c09984bb02de 0x30845a2803914d6 0x1c8c58780e50432 0x2f6a099c0a50a9a) (w 0x35c5c480df049a 0x1534391803914d6 0x2cfc470416f814a 0x15345a187ad168e)) (q (w 0x29ac58780e5014a 0x16f44448c210072 0x2b520f2c16f0266 0x36c0f2424d834a) (w 0x93432687710f62 0x4cc2de888902de 0xe45358c21168a 0x2942a68b0f01ca))) (q (q (w 0x1edc278879883cb 0x2f6c0d0857b167e 0x16f4444816f03ca 0x2d1401c8a6b0266) (w 0x2c3c07282191842 0x4ce052854d0e46 0x3945a1882f16f9 0x15346108b45161e)) (q (w 0x16dc2e18095014a 0x86401c874905a6 0x2d141758b0f01ca 0x2942a687231842) (w 0x193406d87ac812b 0x1ec40d28b4702df 0xee458041e58ee2 0x185c2a9842f0856))))))) (q (q (q (q (q (q (w 0x1eb427687b71292 0x1b8c3b787af12ea 0x79410c82eb01ae 0x2545c480df17b6) (w 0x3945a181330f76 0x2d1401c8a6b161e 0x2942a687231842 0x2942a68b430132)) (q (w 0x308401c80b8812b 0x152204cc0a50a9a 0x112c1bb85310612 0x22c419884bb0f76) (w 0x93c3038799095e 0x22ac40185c300f6 0xcbc2288b5d15b6 0x1dc43d88b430e92))) (q (q (w 0x2f6c142809506f2 0x2c3c07282190af6 0x2e843db803914d6 0x15343918c21168a) (w 0x2942a687b3014a 0x4ce1968bdc8173 0x22c430781e51015 0xa1404a837905d6)) (q (w 0x39410c857b17b6 0x1edc01c8a6b161e 0x1c8c6108b451742 0x212a0f2c0a50a9a) (w 0x4cc05c8309099e 0x2f6c3a484450a66 0x2c3c07282190af6 0x2e843db803914d6)))) (q (q (q (w 0x1eec3918c21168a 0x2942a687b303ca 0x8cc04e8132849b 0x1d241cd83810656) (w 0x15ec5ed8095009e 0x2b8c3cc81e50f76 0x1ecc10c824d1712 0x2e843db82850e46)) (q (w 0x30845a280a50a9a 0xe45358b0f01ca 0x694053864c813b 0x2e41ce809d032a) (w 0x29ac02b80a50a9a 0x13c6108b450072 0x176400f404f812a 0x7e142834b0b86))) (q (q (w 0x20fc5c485131049 0x220c00f8799070e 0x13541a585c30b6e 0x29ac371876f1686) (w 0x2541bc87230072 0x15345d087b7050a 0x3946108b45014a 0x7e02784a9161e)) (q (w 0x5ba027c0db0c99 0x1dc43d883d707b6 0xba45ed8ba10f6e 0x30845a28099003e) (w 0x2384052854d0e46 0xfb43db401f9686 0x2d0c3d684ed09ee 0x13a02bc0a50a9a))))) (q (q (q (q (w 0x1e643b887b107b6 0x153402b8b4309ee 0x15345a18b7d014a 0x1341704057814a) (w 0xc4430c82a50446 0xaac42780d70f62 0x684142807b01b2 0x2c3c0728c21168a)) (q (w 0xe453587491686 0x2942a6805717b6 0x13d41f5404d803e 0x3843ce804d000a) (w 0x364155884f01ae 0x15345a183c700f6 0x6843a4801f014a 0xe4535805717b6))) (q (q (w 0x3946108b45050a 0x2df45a188e1161e 0x7e5a180a50a9a 0xe6307862b0a15) (w 0x592026c2ad003d 0x16e202bc37b0346 0x2f6433a86bd0342 0x2661d983d0812b)) (q (w 0x1f1204ec4750765 0x176c1e640a5983e 0x1ec36040a7967e 0x38615f85028173) (w 0x2e2a0b2c1cf149d 0xb0c561416f85fa 0x39c20541e58476 0x27aa126c4270467)))) (q (q (q (w 0x13b45b0426b8826 0xa460242a589e2 0xad613384988557 0x1e3215ec429118d) (w 0x1d9c35b817d0292 0x223a0a4c0d70db6 0x99c0f282bf953a 0xb0c11d82ad123e)) (q (w 0x7dc1af893285af 0x2414334433183e6 0x20442e183470eca 0x24ca1a1c58d0fea) (w 0x126405f82b515ce 0xb5c1714381801a 0x243216bc2ad05be 0xb5c12f849b096e))) (q (q (w 0xab4003838105c6 0xb0c1968a9c8703 0xab417182df0476 0xe362708af6870f) (w 0xb1c253832d0011 0xb8c16f823b0a3a 0xcb4550439d855a 0x129c171823b073a)) (q (w 0xb7c1c3851d058e 0x2a3c45342c7855a 0xb2c58980cd1462 0x5d426442cb840e) (w 0x13ec5b04387855a 0xe1c198439d89ea 0x5742c94387923e 0x434088839d070e)))))) (q (q (q (q (q (w 0xe1e1638381055a 0xe761c082ad0b25 0xb6c32480db0f1d 0x1adc4d2897910fe) (w 0x39427b82fb0ea2 0x128424d8495153a 0x45c1ce801115f6 0xcb406b83810a2a)) (q (w 0xb2c1c382a5058e 0x13dc157439d855a 0xabe24d849501ca 0x129c2ac8c570719) (w 0xabc499851d082a 0x56402c8053100e 0xe1c15280d70a2a 0x41418e8139055a))) (q (q (w 0x392157c2c7073a 0x198427f81a1045a 0x1b5430085f30802 0x4e41ce8105055e) (w 0x35c1c082a50a2a 0x45a116c387058e 0x41457d42af98ba 0x12542808933055e)) (q (w 0x15402d894b04b2 0xe04116891f0662 0xab41c382a5058e 0x5242ce8af2845b) (w 0x1d409c891f049e 0x1fd440c884f02fa 0xd1433785c30342 0x8944d282e505f6)))) (q (q (q (w 0x2b1435b8285046a 0x13ec07287970ea2 0xb2c11684a909fa 0x35c1568515059a) (w 0xe1c15282c7065a 0x8b6265859e8293 0x170c2148883118e 0xbf40d083450f36)) (q (w 0x1adc337878b050a 0x14543cb8751158a 0x13ec62842af85ca 0xab407282af09ee) (w 0x1e6a157caa90702 0x149417e81a1057a 0x2b1435b866f0f16 0x9bc27f8a3110de))) (q (q (w 0x44c17282c3055e 0x5240058aa90202 0xab428a832d070e 0x2aaa0a4c2c7054a) (w 0xa96481830f15ce 0x362157c815105d 0x277441742c780f6 0xc3e02682dc8597)) (q (w 0xd1614285070fc1 0xc3a1c3c4850f85 0x10221c6c22305fa 0x5f21cec7a5187a) (w 0x27f43da86c30282 0x170c3fa8883073a 0xcbc34f81ad068e 0x269417282fb0cf6))))) (q (q (q (q (w 0x2b040b782250fca 0xc7416b80d704ce 0xf7c3af80051686 0x156c0838386875b) (w 0x1416b84110286 0x2d0c24a851d0dae 0x99c496832b075a 0x322083c31d0dae)) (q (w 0x15a42cb856508de 0x10b4219859b0b2a 0x231c00e821f0b8a 0x6b440185e50696) (w 0xcbc2ac869f068a 0x90412487b50cf6 0x1f944d282e505f6 0x1254254816f044a))) (q (q (w 0x41c49c89330a4a 0x1f341668b430ebe 0x93c072877d0dda 0x8d418e86d7008e) (w 0xc9c19582671582 0x57408686208193 0x170c3fa817d0d86 0x6b406b8499068e)) (q (w 0xbec11d867b123a 0x2d0c48f813905ca 0xd145718148820f 0x156408286c3100e) (w 0x188428e8afb02ba 0x8fc06b8499092a 0xb7c1098239044a 0x1a7c0838aa9134a)))) (q (q (q (w 0xcb4197875f1582 0x394064891f064e 0x2b02064c32b1686 0x2d0c4d28221065a) (w 0x315a083c0c90656 0x5665a1815d02b2 0x5be5a1849b04bd 0x28b413d82691581)) (q (w 0x5bc31082ab0452 0x2d0c18e810702b2 0x41e064832b0f9e 0x220c49c83df0739) (w 0xd1c46385c30a4a 0x1f9433d81a1187a 0xbec36180450ebe 0xb940f282f505fa))) (q (q (w 0x9642bf8ac11856 0xb5c48f80d704a6 0x1f3c5a180c9020e 0x982022c32b0efe) (w 0x7dc1158499056a 0x2d0c4a88933092a 0x66c03d8b228193 0x3242508b4c820f)) (q (w 0x129c5614159844a 0x8940ac851d1576 0x2aa416f8267134a 0x210c57d41599686) (w 0x1aec083814882df 0xc9c19786970eaa 0x3940ac849502de 0x93c18e825900aa)))))))) (q (q (q (q (q (q (q (w 0x35c10980450aa2 0x269416f80c9001a 0x1932083cb431552 0x8e411e887f0146) (w 0x315c007875501ca 0x1ec41958327065a 0x1b9402980510d76 0x324083891f1146)) (q (w 0x2aa44d282df01ae 0x1142a883111686 0x1d542d7858880a3 0x1b9419380c98d76) (w 0x41e09c83111146 0xbf41a1822d0ec9 0xd1c50d86690ea6 0x16343fa887d0b86))) (q (q (w 0x14f20acc2e502fa 0x10a4441881109a6 0xd1c36485c30b8e 0x285c35c86b105fa) (w 0xcb440381590cbe 0x1445a182e5064e 0x44c080810d065e 0x247c1618139020e)) (q (w 0xb9402285511686 0x2bea080c0d700a2 0xc7408041078936 0x56408386d682b3) (w 0x2d0c00280070226 0x9641c0833082b3 0x524194834682df 0x154407286bb0eaa)))) (q (q (q (w 0x35c02882e5008a 0x404403816f1686 0x2d0c0ac832f064e 0x5be15f8ac282b3) (w 0x1d543dd81ad0579 0x149434b879d17c6 0x170a0f2c32f064e 0x6b41a3842907f6)) (q (w 0x1e745f187550f76 0x24e41ef821f8d2e 0xcbc0ac811103ca 0xb940228551064e) (w 0x5bc17d82fd01ae 0x2d0c08082c304ce 0x1ec5ac410180a2 0x1544161813282b3))) (q (q (w 0x14448e823b008a 0x1022022cb430202 0x1143a240519316 0x1ac40cc8642808b) (w 0x2f02018c0310d1a 0x1d1419781018aae 0x5be19787448267 0x6c433d80db0ca9)) (q (w 0x1d7c0b7869f035a 0x4cc5b687cf0efe 0x6c40278be282df 0x1ec43b88697035a) (w 0x5bc2a8832f0eaa 0xc9c3a2813316da 0x10d43f6416f8e8a 0x896294851a8443))))) (q (q (q (q (w 0x224a114c0071895 0xdcc1b2422b837e 0x8d61b58836845b 0x184211ec0071221) (w 0xbc135423f832a 0x47629b811c8493 0x8d2116c3670459 0x42c057423586de)) (q (w 0x1ac1418804815f 0x102405a853c84a7 0xc141808008816b 0x986292851e84bf) (w 0xe7433d83df120a 0x9ae3f284031686 0x209429e801d16a5 0x1b5a00ec04915ae))) (q (q (w 0x292202dc31f00b6 0x2b9c454427b81f6 0x2d0c2018106856b 0x13f424a8522857b) (w 0x2d0c0c982bd017e 0x10240738320857b 0x1145a1851f07be 0x148215fcbcb0852)) (q (w 0xafc0f981f706be 0x231c2e185251106 0x2f2c2148bb7068e 0x9640b78b4317c6) (w 0xc9c0228541063e 0x2d0c15a82bd011e 0xaf618f8259065a 0xaec1f880ad08e1)))) (q (q (q (w 0xbb4469812305a2 0x16fc2c2842901ce 0x48e44186230bd6 0x41a15fc5510c41) (w 0x2d0c15e810782b6 0x26b449542bd8806 0x9ac17ac5290a3e 0x170c2e388831022)) (q (w 0xcac17483471582 0x2d0c1938bb7065a 0x2554073840302de 0x56c2a88be3008a) (w 0x7944a6821e84d7 0x2edc174832f1686 0xbd4022895517c6 0xc9c196832b0012))) (q (q (w 0x56c13587b11146 0x255407384031686 0x115a0f2cbe3008a 0x79436b831f04aa) (w 0x79615e8403008a 0x228a10fc2790325 0x87a12ac15b057e 0x3ec15f421f863a)) (q (w 0x96410f80f513ce 0x41c18f421f83ca 0x131c24a41079686 0x100c10f810684d7) (w 0x14944a68408820f 0x10942e188c71106 0x225c5e58b6705d6 0x71c094812716da)))))) (q (q (q (q (q (w 0x64c0c780d70396 0xc74193892d176e 0x25540b78b43065a 0x79408380e5008a) (w 0x26b413088c6820f 0x2f2c0b78b430842 0x5ac1eb8b6c8253 0xc245298b710252)) (q (w 0x2444668b6105ca 0xc9c5db832f030a 0x2bec0f2803b01f6 0x2264004840302b6) (w 0x954196832b1686 0x4a6083831f02ba 0x89c09484b50065 0x2bec00484950076))) (q (q (w 0xcac2018b431132 0x95407d832d02b6 0x794083831f02ba 0x12f42b141078e8a) (w 0x1dc20f2c2190253 0xcac54e421f97a6 0x14a44958227865a 0x2f2c3a28b431152)) (q (w 0x131c11342618842 0x17341a38bb684f3 0xc2408f84090bd6 0x9e456482e5044e) (w 0x9845e588a9092a 0x5bc0228b4307be 0x1d1461781070806 0x9844268bca84c3)))) (q (q (q (w 0x239435642619686 0x16741bd821c857b 0x15b40fc8ad7081a 0x2cc37585b71106) (w 0xd1c47485c303da 0x1c3c4b8804900ee 0x2ce0778311167e 0x1bbc0f6c2eb0af1)) (q (w 0x7e4197869e83f3 0x1144aa874502de 0x29b41308c2f176e 0x3220fcc551020e) (w 0x876175816301de 0x170c3fa837d009d 0x10943398b6d068e 0x3bc24f80b5120a))) (q (q (w 0x18ac2f587710f62 0x23a418882eb12b2 0x392027c0ef05d6 0xa045b880b589e6) (w 0xa2e6178bb70516 0x1bac3fa80770e1d 0x7ec1a388e90b86 0xf8a09ec13d01de)) (q (w 0x178400e80b3080a 0x170c55387f50b6e 0x3bc459834b00ee 0xbac4ac862b0bd6) (w 0x13a00ec13b0622 0x4ec09e801d0516 0x5bc5a18509043a 0x255417587450622))))) (q (q (q (q (w 0x9846178bb7008a 0x1dbc371810714da 0x7e43a2847d03f2 0x7e423e8744803b) (w 0xde402d83d0809f 0x1d455385e107c6 0x2d8437180ef04de 0x1dbc4ac85eb003a)) (q (w 0x255413082eb03f2 0x1d146178bb7008a 0x4e45a1850902de 0x41c536804f0276) (w 0x13fc072405b80ca 0x745b0805b00ef 0x1144aa8261163a 0x41c5368c2f176e))) (q (q (w 0x13c0b180c902de 0xbac53680ef03f2 0x30bc1308955176e 0x39200ec045020e) (w 0x2d8403d804f89fa 0x15e40b7817f09f6 0x13c45b0405b82de 0x5bc42340b380f6)) (q (w 0x13cc05980e48193 0x204429d84bd16e2 0x2f340b783470b8e 0x2d0c24a851d0a4a) (w 0x5bc06487f502fe 0xbac4aa405b80b6 0x2ddc32a40b3808a 0xf6c064cb6d1516)))) (q (q (q (w 0x2d84012810787ae 0x13bc09dcb7109f6 0x2d8209ecb43092a 0x4f403e416387ae) (w 0x3220fcc045003a 0x2d84012828d07ae 0x3942e684ff0696 0x12f429d82af0c56)) (q (w 0xedc2c040c99686 0x10c421580f306b2 0x2db405884b106ee 0x12741cb8379070a) (w 0x10742ba82d3108a 0x10842db8607122e 0xd1c46385c30b8e 0x13cc27880e50432))) (q (q (w 0x6408780c916e2 0x2d0c44c852d02de 0x7403e89550166 0x3265e68a6d008a) (w 0x3ce0f98255063d 0x170c10c80d713d1 0x1541a380e50326 0x3cc0ae831f04b2)) (q (w 0x2cc0b78bcd0192 0x1d14536804512aa 0x84c20a84b88193 0x93c02a82710326) (w 0xe2c079815d063e 0x2064408853d0842 0x20bc25d85c30b8e 0x13f45b880e5055e))))))) (q (q (q (q (q (q (w 0xd7c1f380c909de 0x7e428e85230a4a 0x5bc02d874514da 0x2d0c022801d00fa) (w 0x12f45b840558166 0x14945e684f30a76 0x2d0c24d851d09fa 0x3ce1938bb680b7)) (q (w 0x15602a81f98e8a 0x162c5368a530275 0x1d145a18327176e 0x22b42228be3092a) (w 0x2f2c454849504f2 0x1f402a874512aa 0x1565a18045003a 0x2dc4163810714d9))) (q (q (w 0x1f40728b61004a 0x2edc5a18045003a 0x41e0b78745064e 0x86429281590191) (w 0x13bc5298bcd0a3a 0x25540b780b3020e 0x340088327176e 0x1140728b61049e)) (q (w 0x482064c7451686 0x14a44958a53087a 0x2d840648bcb1152 0x7403e8899001e) (w 0xcb41958b43008a 0x13c45b8400f8e8a 0x2f3410c8803050a 0x5bc127800f09f6)))) (q (q (q (w 0xc9c5db804512aa 0x4e418f80e50e8a 0x4e436b874500aa 0x16a007c74500aa) (w 0x2cc1a385c71022 0xc7c12c82b51796 0xcb400780550272 0x5bc3a28327176e)) (q (w 0x11b41b1400f9686 0xab43a2405588de 0x1bc32b4045808a 0x2ce521873e80b7) (w 0x3265f28c370ce9 0x41e33980df0e45 0x4865ec832517c9 0x1adc3c6814f0e71))) (q (q (w 0xf9c15885228277 0x25dc1368630829f 0x1ffc44541599152 0x1d920b7c7c50f92) (w 0xaf436440cb8196 0x9662d98716843b 0x1cb43b082eb0fd1 0x1b0455286c884c3)) (q (w 0x9b6136897684f3 0x30d2145cae10d79 0x1e5c337879b17de 0x1ec3cb428d8f26) (w 0x178c47e42bd8d8a 0x2f32163c87b090a 0x84c25d84bd0972 0x16dc40882cf0a7e))))) (q (q (q (q (w 0x6541a388470b8e 0x10fc24485411796 0x25cc210843d081e 0xc9c275855f176e) (w 0x2dc44aa800f0542 0x13fc4a4870a85eb 0x27643ad82ed035a 0x2f8c1938209041a)) (q (w 0x108421f88fd0442 0x11d45b8895506be 0x2f32104c47916aa 0x2f2a106c21909f6) (w 0xb2c0b482e50a8a 0xa845db828514be 0x8241068327001e 0x3c15480250a2e))) (q (q (w 0x2dc402289550e8a 0xd6c40484168413 0x211c07942218806 0x3c156895505da) (w 0xbd2079c745003e 0xab410f8517058e 0xb1e00f8745001e 0xb1c28d8525118d)) (q (w 0x29b40e88bb7027a 0x3cc2db82d101be 0xbb421082a1032a 0xab44aa843f17c6) (w 0x2f2c3a2801f001e 0x122410f8999087a 0x822079c21f1332 0x13fc11080e509e2)))) (q (q (q (w 0x28d4079801f004a 0x82606b88e8827b 0x28d4079813d0909 0x8645d288c281e7) (w 0x170c2db82cf027b 0x3945e582eb068e 0x2edc08084f3054e 0xc9c19784eb09de)) (q (w 0x255415083e50a2e 0x1d1400f800f055a 0x23a2110c0f316da 0x2edc08082a785d6) (w 0x25541508327065e 0x1d1400f800f055a 0xe6c4568bcb058f 0x106c06b80f316da))) (q (q (w 0xbd600f8221082e 0xddc4cb84b50929 0x87c110841705ea 0xb1a110ca35003e) (w 0x145c5e5841b01ae 0x7c007855f12ee 0x58a163c0f316da 0xbd60798b6d09f6)) (q (w 0x2554280820d01c9 0x1d1400f800f055a 0xc0427f8bec8603 0x170c2db884505ea) (w 0x24ac5e582eb068e 0xb1c274855916e2 0xcb45db81010c62 0xaa41508327065e)))))) (q (q (q (q (q (w 0x7c00782ad12aa 0x3cc5b68a350e8a 0x13fc01241018442 0x225c5e54221803e) (w 0x2edc16582eb05ca 0xab44aa82a1185e 0x8840728745001e 0x40401284f116e2)) (q (w 0xc9c0994221803e 0x2db43a282210553 0x83403b422181e6 0x255408080250442) (w 0x1d1400f800f055a 0x3cc0b18b6c8203 0x2db42798b7282c7 0x1d12106cb6101e6))) (q (q (w 0x4f44aa42218552 0x1d1400f800f055a 0x13bc0b18b70827b 0x83610680e5027a) (w 0x13ec27f84f10601 0x11145f1420d841a 0xb2c17582e91796 0x25541508bb70266)) (q (w 0x1d1400f800f055a 0x83408080f316da 0x4cc03b81628267 0x2c82099cb71185e) (w 0x3da0b1c84505d6 0x2edc0b18bcb0882 0x265c0128221185e 0xa840998a5309e2)))) (q (q (q (w 0x7c00782ad12aa 0x4040798b6d0e8a 0x2fac3cb40f7841a 0x6cc0548b7e8203) (w 0x18342fc8483032a 0x12ec12583c1095a 0xfe4564813386ee 0x8642b083070842)) (q (w 0x2a744848bdf091e 0x2c1c2528b8301ca 0x119428a84f90666 0x218c3d687451606) (w 0x3345c8847b0d2e 0x2c1a106c01f0a52 0x81c1a784d11622 0x11ec106833e840f))) (q (q (w 0x81c29480cd1722 0x83600f8b030e8a 0x24242108bc31169 0x83419b84f5170a) (w 0x15543db87ad0d2e 0x11ec3a28b0308ca 0x14a40668b9110c6 0x256c241420d803e)) (q (w 0x13440da84211592 0xcdc27a8b851212 0x1d1400f8529040a 0x123c10c8132840b) (w 0x8c4556842117be 0x12945c180e51592 0x13e4183892b160e 0x81419f8a0f0a2a))))) (q (q (q (q (w 0x81c106868b0e7e 0x11ec3a28b0308ca 0x14a40668b9110c6 0x2e7c2414133803e) (w 0x1ca40738678840b 0x1be2106c4070812 0x2e1405480e7053a 0x5cc0bc8bd71706)) (q (w 0xbf41838241067e 0xb9400f8529069a 0xcf423f41738586 0x11041d0873b02e6) (w 0xdac2108453089a 0x5ce099836f06da 0x1a643ab81b10c9d 0x12ac39d4179878a))) (q (q (w 0x13dc00f80251812 0x6541a385c30c0e 0x1c345c28bdf0e06 0xd3419e83370e8a) (w 0x22b449584bb098a 0x33417282c302e6 0xdbc1b6801f0a52 0xe7c44b41738266)) (q (w 0x4cc0b98ac90443 0x2b940594133803e 0x2ce5c28bd70376 0xa842e184471099) (w 0x39c0598b39068e 0xbf45eb8b83170a 0x112c21082e5060e 0x24ac21b873b1202)))) (q (q (q (w 0x3344bb874509ce 0x4cc43d801f0a52 0x5cc26c89aa82e7 0x24ac22584371202) (w 0x139c29480cd10f6 0x4cc00f89770e8a 0xd3c1108206819b 0x1394066834d0586)) (q (w 0x9b44bb887b0e8a 0x179a066c01f0266 0x20452341338966 0x1e4c531879a82e7) (w 0x33461f420787ae 0x197c17786c88443 0xa76554890c8463 0xaa6193832f100d))) (q (q (w 0xa52163c8ed147d 0x9400f42f59546 0xc1e380801e8603 0xb1609b82c50261) (w 0x1cf40a081450d15 0x1314431413f827e 0xc86294892a828b 0x2ce2194c2a1001d)) (q (w 0x27ea19fcbe30542 0x142400f43438852 0xd3e5ca8722868b 0xd6e00f83210699) (w 0xd8e03e82a116a1 0xd96362819b0d41 0xd9e36484290cbd 0x1a0432d80db0f91))))))))) (q (q (q (q (q (q (q (q (w 0x1e240d681b1036a 0x1c520436f8fae 0x128c161834c86e7 0x106a161c8970642) (w 0x19a21bec3e50872 0xe1e32e8675036a 0x23fa1c5c1ad0d31 0x13b414343978296)) (q (w 0xf6c5dc439b84ea 0x2e121cec643176e 0x227a1cfc719123a 0xe760038081073a) (w 0x15ac2cc800104a1 0xadc11b826303fa 0x16ac16a82d304ea 0x60c2c6858f0ae2))) (q (q (w 0x60c15b814c8003 0x16b42b8888905a6 0x86413b812d0b52 0x4b42938000825b) (w 0xaac38c80ef0432 0x14240328b850aaa 0x1b4c3a6875909aa 0x1d541ce86b10032)) (q (w 0x39427a875d0ea6 0x149c0c1400189f2 0x37c16985bd1112 0x19a43aa82191042) (w 0x19427c80e5073e 0x25d41ce86b10eba 0x4013841d087a 0x6014802b09ea)))) (q (q (q (w 0xcbc2a5401980f2 0x190c1ee8bb88053 0x43ab8019010a 0x6613682c28003) (w 0x1d8432b81a50d89 0x20407d818a810b 0x5360a4801e825b 0x7a022c045003d)) (q (w 0xbc45cd41fd9552 0x10a4409882e8557 0x13dc02242c385de 0x30c05f82d6873b) (w 0x30e156893315f6 0x1a6a156c4f7001d 0x10fc52f439f8336 0x1d6c1cf86be875b))) (q (q (w 0x122c4cc8488873f 0x54c03f818a876b 0xede07f829082a7 0x5a1dcc969148d) (w 0x42408789d30372 0x54e0e08152878b 0x2bd20e0c1c313d9 0x72c54141c3839e)) (q (w 0x19d42b187c88793 0x75c16343d38e4a 0xf7617682d2858f 0xb7a119c4290465) (w 0x77c53f42ff85fe 0x44c08586d487c3 0x13dc33743e38a2a 0x149411643e581ee))))) (q (q (q (q (w 0xd221f5c62b0a72 0xa141f585cd12c2 0x23f421084f901ca 0x1a0425e86770cda) (w 0xf941e38025087a 0x24d454f43eb8cd2 0xf941e3802507d6 0x19dc24b43eb8cf2)) (q (w 0x10d421d83eb0cda 0x13b433e43eb887a 0xfae07b84f507d6 0xfac24284f10049) (w 0x5744e943ed803e 0x3da0e1c8410386 0x13fc52a43f189f2 0xfb433e81c30c6a))) (q (q (w 0x10741c48a548387 0x19841f583ed0cfa 0x7a1c4c9d302b6 0xfe61f583f58eee) (w 0x64c1fc8aef0cc1 0xe264e983eb0712 0x73c47889d10cc1 0x2efa1c4c3890c6a)) (q (w 0x9d42d4831f0ae2 0xfe633286790432 0x29521fdc08d14a9 0x19a414283f909f6) (w 0x100627b80f687f3 0x19f41fc806f07c9 0x97407b43e587da 0x64c4fe80d707ca)))) (q (q (q (w 0x574491863507f6 0x70c3318389000a 0x70e5eb83ed0cfa 0x51600c81451159) (w 0x12121c4c479090d 0x13dc04e43e587d6 0x4540f18005137e 0x23244798a3f0292)) (q (w 0x218c00f8025078e 0x19b433b847508f2 0xf945eb81c307d6 0x19f427b8a54813b) (w 0x29a208ac0f707da 0x18d20a4c09d07d6 0x2ca08ac149022a 0x19820a4c387065e))) (q (q (w 0x70e54088f1147a 0x2f5a0f1c4a5003d 0x198403f818f02ba 0x27445eb438791e2) (w 0x19d40ca8be5070e 0x1f1425e83d2870f 0xf4e3e489e30f82 0x85456b823704e9)) (q (w 0x163c2d5858d0ae2 0xf9606f8114846f 0x7a1f5c1411789 0xf7c24783ed8a46) (w 0xfee426801e87f3 0x25da201c2a112c9 0xf945654025804a 0x101627a800e87cb)))))) (q (q (q (q (q (w 0x2d0a203c4f91795 0x34003800f107a 0xdce1b9801e8817 0x201c1cf874f01b5) (w 0x36a209c54b0062 0xe7c209819b0d22 0x66e2a58031100e 0x201c1cf86b501b5)) (q (w 0xc60cd854b0062 0x18d20cdc1b90cc1 0x197a0dcc6390342 0x6e60dc81b7034a) (w 0xe7e39d80c300f9 0x7a02dc05b0f2d 0x20f400f44138926 0x10ae294801e884b))) (q (q (w 0x7a1f3c3e7003d 0x24cc00f42b18562 0x10be4a5801e885b 0x7a218c977003d) (w 0x265c00f4433923a 0x50e0a1801e886b 0x7a21cc8a9003d 0xb0400f443d9592)) (q (w 0x110636c801e8583 0x7a223ca75003d 0x26ac00f444995f6 0x114e4bc801e88a3) (w 0x7a22bc90d003d 0x245c00f446d8a5a 0x11c651b801e88df 0x7a23ec519003d)))) (q (q (q (w 0x158400f447f96d2 0x124e48f801e890f 0x7a24bcbcf003d 0x22b400f4225844a) (w 0xace159801e8933 0x7a24ec5d1003d 0xa9400f41dd83ba 0xcc6198801e854b)) (q (w 0x7a15ac2b5003d 0xe0400f42d785ae 0x9b6136801e8703 0x7a1a6c34d003d) (w 0xc8400f415982b2 0x53e0a7801e8643 0x7a14ec29d003d 0x6400f40018002))) (q (q (w 0xdf61be801e8033 0x7a061c0c3003d 0x9400f4145828a 0x7e1cf801e804b) (w 0x8821cfcb650c85 0x5e224fcb8305d6 0x6440c6808902a2 0xe840194151832a)) (q (w 0xce1cc8459081e 0xff40b882c901a9 0xf9c20d80c70256 0x31e08489d10562) (w 0xf9206ac8770305 0x23c4619412b83be 0x77e366834082e3 0x61c1dd84fb0491))))) (q (q (q (q (w 0x9261b58c0a830f 0x2e0a164c0db0c7d 0x6bc3448341865e 0x1c641938b828733) (w 0x11e41d0c689035a 0xe6633283990e4a 0xbdc0e683331509 0x11d41f041cd866e)) (q (w 0x73431f81b30e4a 0xbde1cc871d0e4e 0x6c4164c2c90e49 0x6c638e8727036a) (w 0x1c9c0ce81990591 0xbdc35641998e3a 0xe640d887190332 0xbde19c87188593))) (q (q (w 0x1a2423c8725037a 0x20406043bb8592 0x17436640c1825a 0xf5202ec18b0142) (w 0x3044b3805d00fe 0x1c9c38e847b0082 0x30610782f68083 0x11e41dd863f0082)) (q (w 0x6541cc82c90d12 0x1c9c06d80c08083 0x5b402e40c18e3a 0x2040ef405d8142) (w 0x11ca02ec05d00fe 0x17401f833d0676 0x1ab201fc1950182 0x6c40cc8719039a)))) (q (q (q (w 0x1c9201fc03f0d12 0xe84332405d8912 0x2a2c39240c1807e 0x10419c87190376) (w 0x306060803f0cca 0x30435681a300b9 0x1040ca803f0cca 0x1c640de805c807f)) (q (w 0x18fc02081950672 0x6cc02e40c1807e 0xfc31f80c10d12 0x1a9201fc1950082) (w 0x2dfa020c76506de 0x1765c28b7b037a 0x1cfa060c1ad17c5 0x4b6399868b036a))) (q (q (w 0x1d3c34881ad0cd9 0x666159826c82db 0xda20d1c32d1605 0x13dc18041b18526) (w 0x2a0447886d4839b 0x4244e141df947a 0xa4e0dd838a841f 0x5241498a730ead)) (q (w 0xb265f286bc8527 0x6ce32881b31755 0x227a000c001176d 0x1fc47b42f789ae) (w 0xbde44f82f70daa 0xcee56d82850a09 0x22c0478a1f0dd1 0x1ba40de86d48117))))))) (q (q (q (q (q (q (w 0xec097433d802e 0xda61f880e4825f 0xdd425384a1060d 0x3dc0e6887a860f) (w 0xdec4da4307860e 0x221429f436f8432 0xe2e245883a86eb 0xd221ccc48b0129)) (q (w 0x13dc04c43498a6a 0x9c017800506e2 0x2fc1f4839d0236 0xdc427b84ea8133) (w 0x13dc07b80988237 0xf4431383b28133 0x72c4d6848a8743 0xe8208cc0bf0232))) (q (q (w 0x14048802f135a 0x26405f80f30232 0x242208cc39d09ee 0x10441f4836d07ee) (w 0xdc41f443a1817e 0xeec27b83b28777 0x3dc1ce80bf13c2 0x80c24b43d589ee)) (q (w 0xd7c1d8820103fe 0xf5407f80fb017e 0x2f2a07dc3070132 0x2edc150849d054e) (w 0x49c183800f12aa 0xd7c06b818f0392 0xecc02c808d073a 0x2641ea80ff0776)))) (q (q (q (w 0x1f207dc0fb017e 0x35c1bc8415081a 0xbac5db412787be 0x1aac19382d11796) (w 0x25543a282a109de 0x28ac1af80d7001e 0xfa41b6838f06e2 0x16fc0178415017e)) (q (w 0xc1c1ce81270bd6 0xfa41b6838f09ea 0x49e05f8415005e 0x7261af89c50559) (w 0x26407d812708b5 0xfa41fb811a81f7 0x72408784f11456 0x3ee04c80bf01f6))) (q (q (w 0x83c1e281ff1225 0xef41dd80ff021e 0x63c02c83b306d6 0x26405f835f079e) (w 0x13dc07d81950232 0xe3c1b683e880b3 0x46e05f8415005e 0xd7c4e283c50891)) (q (w 0x13dc27d849501f6 0x2fc013886d0112 0x23408c83c70132 0x26402c811b07a2) (w 0x2340e0405989f6 0x26618382c6811b 0x218205fc30706ed 0xc1c43140fb860e))))) (q (q (q (q (w 0x46e18388168233 0x2402093c30711f9 0xc1c00941c1860e 0x2618380088027) (w 0x10da0e4c30712d9 0xc1c381420f860e 0xab6183844a854f 0x26ca163c30712ad)) (q (w 0xc1c0164371860e 0xdde1838b04805b 0x2b0a0e9c30703a5 0xc1c4cc438f860e) (w 0xece1838a988763 0x52a1ddc307147d 0xc1c0c4414b860e 0xef618385ee8313))) (q (q (w 0x84206dc30701b5 0xc1c12f4211860e 0xd36183834c84bf 0x5621adc30706b5) (w 0xc1c1cb4159860e 0xed618383b4872f 0x2d2a0a2c3070289 0x39c1ee4307860e)) (q (w 0xbcc016830e879f 0x15543b7420b8416 0x264461d43d18e6a 0x2dd21eac3ff038e) (w 0xd4c46a43e189da 0xddc3b943e986b2 0xd4435980310352 0x1bca1a8c1950e9a)))) (q (q (q (w 0x6b446843778b9a 0xf544d7866b0d1e 0x1bc35987730c8a 0x9d41e683d700ca) (w 0x17342bb85dd0bd2 0x8641f4860f0c1a 0x13d427b87790ece 0x1d34142835506a6)) (q (w 0x2dd41f087810dfe 0x21e41d88488879b 0xc9c1e641e183c2 0xec65ba84f907a2) (w 0x1cd21e6c4850ee5 0x13b402243d18aaa 0x642f1820e87ab 0xbf411343e98856))) (q (q (w 0xb721fbc3b10e36 0x13406183f708a6 0xec438d8b7509ea 0xd4457143f787c2) (w 0x35c08882130d66 0x53402682df05ba 0x2dd427c86ff050a 0xec438d85150e9a)) (q (w 0xb761fb83e10f02 0xbf4108c32d0421 0xec438d82dd05e6 0x1acc1a880a685bb) (w 0xb7417180d70222 0x2dd427c86ff07ee 0x14541aa8353029a 0xb761d8871b009a)))))) (q (q (q (q (q (w 0x1bfa179c39d0ecd 0xcbc1548307014e 0x42c08885c10d66 0xd541a981050226) (w 0x29e06b83b10e36 0x42e1d8814d0e35 0xd4c3bc813306ad 0x4ce3b5878706b2)) (q (w 0x30c09984130089 0x1c6c06b810b014e 0xb741f087810762 0x42e25b8432814f) (w 0x8ec08584470421 0x29c219804d05be 0xf32085c3b10e36 0x12f4411842107ae))) (q (q (w 0xd4c180810b0ef2 0x10cc10982dd0f0e 0x13405382df05ca 0x1e041e383b10e36) (w 0x89c061410b87c2 0x13416f823b0216 0xec438d80a70866 0xf441d8871b05e6)) (q (w 0xe341c740a78ede 0x13d410f410b8416 0x84618083e88267 0x30a11dc38d0011) (w 0xa9216ec04509ba 0xb7408982e30446 0xcc408581fd009a 0x42e28a804504ae)))) (q (q (q (w 0x42c31282f1071d 0x114198825703fa 0x68417485a68217 0x95c01681f2854b) (w 0x2040c9402d84ba 0x2e605c8ac685bb 0x974016859105c1 0x10d405f42e19562)) (q (w 0x42a171c4e709b6 0xf9c0f9410b8452 0x46c56f82350836 0x13740a7422986d6) (w 0xaf41548b22829f 0x8d627b86c5049e 0x35c089810f1826 0x8a427a825b01ca))) (q (q (w 0x1e0c12e814f03e6 0x1b1406f82348227 0x1cb43c182290cfa 0x13d412d80e51826) (w 0x10c0f3423584ba 0x8bc0318239064e 0x5cc019819112a6 0x96c12b823509ee)) (q (w 0x49c11484f506da 0x44c20f841d06e2 0x1e0c12e81f3070a 0x13d4085836b029e) (w 0xb82019c25b04ba 0x2c6c1a3872d05ca 0xc44dd87f50b86 0x96c07286c5057a))))) (q (q (q (q (w 0x10e35087610f06 0x6540408b630cad 0x7cc087818d0326 0xcbc18e8043018e) (w 0x96c072825d049e 0x1fa43b087970f06 0xb8c3db8327004a 0xce27b87830066)) (q (w 0x19a4321819f0d61 0x2eec33640438372 0x9ac21e40638d6a 0x119c47a40c788a2) (w 0x1012085c0a708d2 0x44e2b882d10542 0x5f20a7c4f501ed 0x5ce0538181166e))) (q (q (w 0x291a0dcc20b0475 0xcac00441e78396 0x114c17787e88417 0x68421781390b12) (w 0xb6460b85150ec2 0x444362859101ae 0x1622114c1050cfa 0xc3c21782e50272)) (q (w 0x6842c880d7182e 0x14543b081110d8a 0x8a2082c1050cfa 0x2fa2082c10509ea) (w 0x82a088c00f009a 0x10cc4878223065a 0x41427a804d0a5e 0xe52082cc170222)))) (q (q (q (w 0x16842e784911636 0xa0413f82510b46 0x16ac2e1827504ee 0x16342c787f50c12) (w 0x13dc15e41119376 0x1f6c114cc130222 0xc427c84f501ca 0x1d8418f81570d42)) (q (w 0x11c0ba83270d8a 0xf9c30087b70066 0xc4426a81050e5a 0x13e411480e4845f) (w 0x1d840ab86a10062 0x1b143db8327063e 0x1cb4023817504ba 0x1f6c18884d5020a))) (q (q (w 0xc7c5e88b2482af 0xaf41528761064a 0x267433e80e51826 0x42405d80f90d8a) (w 0x13dc3cb837301ae 0xfb420981570c02 0x4143968345045e 0x55e019831e8177)) (q (w 0x2ec003800502bd 0x1fa44f287c48453 0x8be3c18371024e 0x92429e85250391) (w 0xdac27384310fd2 0xd1c2e38811045e 0x1e0c33e82e9035a 0x27c20e4c4210d42)))))))) (q (q (q (q (q (q (w 0x72401d885d0c3a 0xcac196800901a6 0x554087841d083e 0x1c082872d0452) (w 0xc040ab87970176 0xee193876108da 0xf7c1d3805508c5 0x12441f684e10c06)) (q (w 0x11bc25884bf091e 0x170c2e385ed0c0e 0x64435081951636 0x135439687d102aa) (w 0x39460981390fb6 0x29c27a810509f2 0x139c21887e902be 0xe14017802b017e))) (q (q (w 0xc9c3b0803b06f2 0x1e0c3db830108da 0x55c05d8007000a 0x13dc5b8402b8066) (w 0x1a840188110805f 0xc441938761065e 0xaf4019c6c50aa2 0x1e0c0fa80470e5a)) (q (w 0x41460987db0562 0xba40d688e88077 0x1cb406b80ff0cfa 0x58c3f44047820a) (w 0x271c4bf847d032a 0xc9c3508761008e 0x394609803b065e 0x1e0c0fa84f509f2)))) (q (q (q (w 0xa84082872d0f6e 0x2dc4017802b0562 0x654455403b868a 0x6343b0853500b6) (w 0x39418d832705ba 0xfc45d380e51826 0xbc01581050f06 0xec002834516e2)) (q (w 0xb3c2228260800b 0x16341bc8571083a 0x26ec37a867d01ae 0xc41d580dd01aa) (w 0xcc3b086a116de 0x304c15e8327065e 0x1edc3ed80050d8a 0xa843cb81050e5a))) (q (q (w 0xbc01584f901ca 0x160a78b71068a 0x812015c1c70691 0x2cd2017c7c5014a) (w 0x195c1338831056a 0xc7c0ca81bf0f8a 0x109444a89271216 0x305c0068015000e)) (q (w 0x79c0c640338f4e 0xee07a8093189e 0x305c48580971441 0xd22006c00d000e) (w 0x305c07a892702a2 0x11e2e687610112 0x11c0c581950055 0xa443b0803b001a))))) (q (q (q (q (w 0xcc2fe85cd01ea 0x71c044818a8057 0x3601d800c8067 0x17e424188bf1061) (w 0x9840de88bd0b96 0x108421f84450f8a 0x34019865707ea 0x1d84015803b01ca)) (q (w 0xe74006c0f50522 0x24941e481c7148e 0x289c60b400d801a 0x36003800d0057) (w 0x1649780050e8d 0x1222019c219079d 0x305a01dc48b0766 0xaec0854047864e))) (q (q (w 0x20442fa853d0906 0x251c2c687f50726 0x9840d489711102 0x1fa439687d10ec2) (w 0x16e053856680ab 0x15ba001c0a70005 0x29c0a34093814e 0x2ee0538b08814b)) (q (w 0xc0a07ac0a70dd5 0x5ec06440a7814e 0x4160bd813e8193 0x1c22064c0c90591) (w 0x14540f8410b899a 0x15e21380568223 0x6843e281d30cf9 0x1e0c1b280850352)))) (q (q (q (w 0xe42042c7610d8a 0x5a09fc4990642 0x13e410f41478336 0x7dc18c83ec82a3) (w 0x55e5c981f306be 0x57e1bd84270ff5 0xd2a0abc01502ad 0xdc162416390e2)) (q (w 0xc9c345418b8206 0xce40d786970aaa 0x6a64788b928337 0x6540c889ed0789) (w 0x66c0908bd6835f 0x12041c38ace8243 0x2340488146837b 0x70c31a81af14ae))) (q (q (w 0x66c09081bd147a 0x45433a408d832a 0x48651e81708123 0x274451789150dd1) (w 0x2dec0a3c8f10622 0x1a640d5864f02e3 0x23404881950672 0x58400a81e08337)) (q (w 0x58451e8b9282c3 0x5860ca88f10336 0x6a20d7c3010911 0x66c0b088eb0212) (w 0x782084c327032a 0x4260cd81090022 0x5860cd81950769 0x58432381ab0d21)))))) (q (q (q (w 0x426084808d0122 0x14541b0835f0581 0xe5a0b0c195147a 0x4240b0848b0876) (w 0x426193819b032a 0x5860ca84ff035d 0x66e35a819f0c8d 0x5840cfc4f916d9)) (q (w 0x10845344161811a 0xb4c2db86230a7e 0x13d434e8219097a 0xfc0cb80df0d4a) (w 0x32404680910a2a 0x58407281090672 0x10ec530893482c3 0x3240b081a994d2))) (q (q (w 0xbb407b81090672 0x145401f83830d4a 0x3240ca81a9032e 0x42404680910672) (w 0xa6c26183ba82c3 0x1a4449a816117a2 0xce406481a9032e 0x4240468091032a)) (w 0x193 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,105562713940032),(1,1805962143481282566),(2,16107888752),(4,98967590600839),(6,1080951332012187760),(7,1917106),(9,98967590600851),(11,657604719695413264),(12,16711909592),(14,15704932439),(15,15168356438),(17,126455515504777),(18,136905037111502),(20,1008911882197909537),(21,1080951332146298992),(22,581890458266291085233161035922),(23,7140002459411986941418864359735375),(24,105563720744993),(25,93696215596118192817561625),(28,130568453148416927244681254),(29,1013428126678778013),(30,65289410570967669760229511),(31,12214255649),(32,1116998271174115361),(33,864778000075456545),(34,1917111),(35,16107708528),(38,12550856883),(39,1892398),(40,26599578134321574636158998),(42,2765619107595204950145381918234197714673066010),(43,31133418915283602346598425),(44,14161666199),(45,1787947744971800582),(46,1008911882130685985),(49,878307491057958945),(59,1695790),(60,1058469071560376384),(62,14362787926),(66,1080969474289303585),(69,67706930236360894014677025),(70,968380032958079009),(72,118207701319704),(73,1841990940500246534),(74,1008911880251703329),(76,1013428126678753425),(78,1013428126544494616),(79,14362001441),(82,15089702383366206349318),(83,1837530777085706319),(85,708186330525489717430808944659),(87,8486470661088258408595),(89,1008911882130751521),(90,1974318),(92,569514684466311547505743290383),(93,14942074387581001416719),(94,299615645461810701747874029590),(95,116561924391106),(96,1053925880050753565),(97,124259176767671),(99,75264266356161138820194456),(100,968380032958472225),(101,9150593972440189042721),(102,2039994),(106,16624574865262352122691598),(108,463043376060961994285355622414),(109,123708078497937),(110,2398324455051618361358),(112,100617461899414),(113,8265136759850902552728),(114,1425454),(121,15705317591),(122,34456525915544701768908806),(123,1917143),(125,123708078555289),(128,8855473096552094556231),(130,102265050619931),(131,819738701105192983),(132,968380033428291617),(133,7084391982655930638369),(136,74960558977053760920043654),(137,1896142440474533910),(138,123709487775768),(140,123709890822338),(141,977399330331181209),(142,1035928528602734689),(143,963870386419859479),(144,67707778719034290981707872),(145,849263441162063704976221536281),(147,1013429227600052418),(148,36574175471421784959795225),(149,8301904116411758010391),(150,8265006138415385100321),(151,55616823422429918951276679),(153,1892547),(154,34154552692529633180205070),(157,927843788423544859),(158,128658295873575),(159,9187559539076260094102),(161,136904365793463),(162,1121523315909525698),(163,67707778840632030810742880),(164,1008911879848075288),(165,1013431425616593053),(166,12550856782),(167,1892567),(168,1597615),(169,716158662482206859),(171,107213860454534),(172,1121520566794617000),(175,255044967754003262176997089294),(177,36574286084320138245832736),(178,8302003207705168330897),(179,11437274089914821189654),(180,36572404367797585294180384),(181,557138306314228841378277933192),(182,878307490923741217),(183,7626800101776549316084055187292256),(184,8265109706913365500000),(185,1002817873374779577945752330262),(186,1058448728715944075),(188,1008911880117420065),(195,8154438275508886266007),(196,123708078530713),(197,65289927174381174294454407),(204,136905372737709),(205,878288798419787801),(207,15033819232),(209,1974445),(211,15100780577),(215,123709488218272),(216,8892109854235006476424),(217,54408008319310177917214753),(220,1121499123834781831),(224,1121520016837673154),(226,1013412731167154326),(230,15772393687),(233,1013416579323601041),(236,15101075613),(237,106114214731921),(238,16174768309),(239,64986847074673984699244608),(241,136904970092726),(242,36574175471421784959868953),(246,1292599617871339552),(251,124804368777350),(252,1916992),(254,102816686727303),(255,873791246241448070),(256,873793445264703622),(257,873797843311214726),(259,911198830801286066893874798640),(260,5571209475026080645152),(261,102815881298055),(262,846820506821127387566534443087),(263,1121515618656944322),(264,1121528812796494018),(269,932347937874485393),(270,9150449851754554531870),(271,1917123),(272,1523832),(274,16711958738),(275,15235244200),(277,87421711753363),(278,134156191015117),(280,9150296712868308394014),(281,12618117929805699014681),(283,86743637538542289527496718),(286,8486326528306452881555),(287,557138004341023851702978617377),(289,55617118610871343442477204),(290,932333094467485841),(294,12618009843414642122777),(296,10994736881380184383498),(297,2398288416358994755601),(298,8633918487047965851782),(300,9150449853955188408377),(303,869296444452053127),(304,9150666030035837517881),(310,16711909549),(312,11142342363015744405542),(316,931005871429635980159749652510),(317,788217356300263559),(323,1080969473349263407),(324,131957100642510),(325,8265069173412978876431),(326,41210936217151951820151936521968410656),(327,869290946692645017),(329,1008911880117485601),(330,931005871429744064899861381174),(331,19647110820264355939172366),(334,8486344548204064129174),(335,1080969475833340078),(337,11289920815357093109778),(339,136904298741920),(341,55315034689386229911437448),(342,1121515617918664857),(343,299616552525263421529146122272),(344,12550824083),(345,136905372737757),(350,8855364983772758269967),(351,1053922586415644763),(353,299615645498780756036223762457),(354,7969808679346279465096),(355,123708078825625),(357,279794095989347741577211330592),(363,102816619380886),(365,9150666050926625734753),(378,7626800098753644282063944331755574),(379,7084265876919166050368),(380,4665484102188652763256395961466894),(383,1121496924475826326),(384,14832820430),(390,1116998273120780456),(391,102816686727334),(395,34155069282443334821085215),(400,16711876777),(401,279798327561762288056119066655),(404,1916979),(410,54103894832584708849975328),(413,4169450606597081784352),(414,67706930105748257946779681),(415,70728765066429171218440224),(416,12215099446),(417,299612622557006382263531986969),(418,115),(422,136901278662824),(423,837769589873172507),(429,136903694647468),(433,529893349543414572965024759839),(435,9150296712869919252510),(436,1761326),(439,2454451367623817491130020786528303),(441,1035946125620854931),(442,1544801199621603384),(443,1950120765420929071),(446,118211795427478),(448,12550856851),(452,123709554950301),(453,7969858218942516035617),(460,7969858218942516101153),(461,91282570215389442626338830),(462,1695927),(463,9150449851753615007760),(464,9187559539076125843607),(466,2292130182306663800595177550299156),(468,1080987068757311552),(470,123709487783969),(471,8486326530506415587471),(474,123709488119968),(475,968380033428308121),(476,9187559533578634772624),(477,1013428127350145184),(478,123708078547097),(479,255039526444008785631066185753),(485,299615645461887267888804659225),(489,5030631862445970836595770831593519),(490,1974455),(494,11437526291493953937430),(497,968374535333167168),(498,1013393482733314071),(501,225322014140726817328243908630),(502,15168323762),(504,1761455),(505,579414578187675272742492520582),(508,11946188883),(509,16711827634),(511,968361341327909006),(512,1761487),(513,1950157048633409558),(515,16644431992),(517,128655881101459),(524,118761685803158),(530,873801144060690566),(533,2040053),(534,124258908332215),(536,16712040668),(537,102816619479190),(540,16711958706),(542,16712007864),(544,1099006964489633939),(548,124259176693906),(554,8855270421928506237040),(555,8486344547653704138886),(565,8486466157489234174016),(567,127243907094936548807204902),(568,13087752374),(575,70729318626425204192133254),(579,1121528264047075497),(584,194621209395299),(585,102816619511962),(586,15705358563),(589,1859759),(591,102266795728953),(616,1080992019110232232),(623,16926990841650492131688462),(629,1099010266179010764),(646,222109201236019),(650,1581239),(661,7084369463005371957271),(672,1116998272919207993),(673,1121530463137374361),(677,1008911880251736097),(679,131953878524016),(681,34154552733070276633559054),(689,4464580488031405129753),(696,3449143),(697,36573216092080926179401742),(701,34154552728566677006180377),(702,3285257),(705,3449113),(707,13097638680886774136866),(723,195611453197918226425913270294),(725,3481903),(730,1080966172666748955),(731,3383607),(733,31435871654542306642878486),(735,3547447),(742,3547457),(745,123709555220639),(746,1058448728715903022),(753,134156593627341),(756,3514711),(764,3514721),(768,1080944184179867760),(771,3383655),(772,3449191),(778,299615645646426766220475121711),(782,87421443252359),(788,72543814246069859320078369),(793,26599578080260235488083990),(797,7896026202252887867535),(798,708176662587380121594640662619),(869,102264245985359),(872,8486367051903113371681),(874,864771402066083904),(884,1008886590141939808),(891,1022417731398590602),(894,927843787484307514),(902,123160135016604),(903,10551929453568162258958),(904,824246703410585742),(925,14362820694),(930,1917114),(948,14508844000472858901004302),(954,6862904954082770862138),(991,1008905284121591904),(1007,9150620988537844391975),(1015,1117015866715603057),(1016,1117024664017289336),(1017,2941249),(1018,3383583),(1023,9150621011627119288416),(1024,69518842983037269615321177),(1027,864778000343957537),(1030,2941215),(1032,3449209),(1036,3383599),(1039,1008911879848984609),(1041,36573843430029008950460454),(1042,11437373169657520209951),(1043,864793393640513569),(1045,3547423),(1046,11142297321521979711530),(1047,11806425149669892284448),(1049,1292558934397468686),(1052,1523819),(1053,1008911880251637793),(1063,2398292919958622093326),(1067,968361891486441614),(1071,39881383643388025501506792008601681967),(1081,279794095952431733781381193750),(1082,19647073926779507122053142),(1084,123709554942097),(1086,3449175),(1089,3383639),(1091,10588822942266880737311),(1094,932347937941610635),(1096,788217906391629963),(1097,720663362091032723),(1102,3579082729848245190688),(1104,8486322008206566809616),(1105,842260551895662682),(1106,842269348257251467),(1113,19647110820264355939139598),(1117,3481969),(1118,11806208971939372072977),(1121,1035927975893524519),(1122,7969898772231695442056),(1127,702645114417717281),(1130,13208332681418425950255),(1131,932333094467453063),(1140,2398328961401299927062),(1144,968361891486376071),(1145,1013428127551529110),(1147,864770300876283968),(1148,1080969473349509184),(1149,72543851076490569592725568),(1157,842260551761551505),(1168,711654513233231905),(1169,1013397337668722827),(1182,15100805277),(1186,36573585126071831024295968),(1187,26296202859679909463449626),(1188,299615645461891771489036132384),(1191,55616491349509745386070151),(1194,15704965174),(1198,1080977172481187894),(1201,13872964974300141256760),(1205,8486331036855090684078),(1208,10551929453568162258970),(1213,819734304602578998),(1216,7600743172038122463310),(1217,1080977173152661568),(1218,15033966778),(1221,188570606698528),(1222,932333094467477639),(1223,1013428124329910414),(1226,1441205211435040793),(1229,26296534905579585849786399),(1235,44131105699797613446176793),(1238,119311374639250),(1240,869291496448450713),(1245,10551947455322220896270),(1246,1008893188419747873),(1250,873796744135131270),(1256,968376734960574611),(1257,968361341193633816),(1259,927847083938684992),(1264,963870386017198219),(1265,8486511180284925698087),(1271,1080987069697228864),(1273,711647911263723535),(1279,1008893185533534238),(1280,1080987069696950302),(1282,1080987069697146934),(1285,7600923336362504347663),(1288,788217906391621767),(1291,810742502202261534),(1292,1080950781651836958),(1294,1121514516997619865),(1297,1008919579114733632),(1298,7084391984856363483200),(1300,108202698242195238399959087),(1301,121510397894802),(1303,8264857502583775559738),(1305,131955220553787),(1308,927843785403482129),(1314,1080977173152276544),(1315,131956429406352),(1319,7932924198398517723281),(1320,6862891440529069260833),(1321,1974499),(1325,9150666047630171045977),(1331,1121528809910419486),(1334,15704768542),(1336,12483543070),(1339,9150422813659485626426),(1340,9150404799260976144438),(1342,702645110793838625),(1344,87421711687819),(1348,7600878300365559554063),(1349,123709823377553),(1350,1008925627905581208),(1361,9150548930945954291766),(1367,101167351849095),(1369,13208413754460270772262),(1370,8486430102296889712670),(1372,1121521114201645228),(1375,810742502202212376),(1379,8486430115490425069607),(1382,100949106358957323512569887),(1385,1008893188151312417),(1390,1008911880251195425),(1393,23878056036510077672480790),(1399,118761685377159),(1409,1974458),(1413,123709487841433),(1414,8634085138376321482785),(1418,15100797085),(1421,1441218405574565920),(1423,238048629882912),(1424,170978420654112),(1425,14206428078128464511811598),(1429,129205167022126),(1431,108202661326189092844003375),(1432,12987052816778924843040),(1437,75264635291046463315312792),(1438,279800745413397015364444094489),(1439,10551893420373096783894),(1450,15704752156),(1455,255042247670909141905804877850),(1456,15705161806),(1459,96723215973965195295186976),(1462,15705309280),(1464,16108044400),(1469,15033909344),(1471,12483428368),(1472,31435871654537908059422734),(1473,12483739702),(1474,12886425664),(1476,963870381855465495),(1478,26296534905579585044480031),(1481,102264380407942),(1483,1597499),(1484,1597626),(1486,16643981371),(1492,113643491624268673533354039),(1493,810742502202245148),(1494,1080977172749623354),(1496,1925166),(1497,7600716159789227188321),(1507,128656686399566),(1508,7600896314764337471503),(1509,16644915320),(1510,15705358438),(1515,12483493912),(1519,15436562534),(1521,15704719384),(1523,45639864568776264666841119),(1526,131957100494945),(1529,13208765039629923311714),(1532,968376734893449369),(1535,86441110935733452277014553),(1537,1695930),(1540,13825949774),(1544,1053955574985531489),(1545,8855473083357954695207),(1546,131955221282913),(1547,16107651184),(1548,792718756300284040),(1549,72544035498842526474166311),(1550,1035941171577012321),(1554,824246703410520199),(1555,10469466140),(1556,9150512881256066572303),(1558,702640713217318928),(1559,1917121),(1562,299615645461891771488432029721),(1568,8486466127797655748697),(1570,6862909458781977100434)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576215 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x66c0ca84770775 0x2b4c490808d0122 0x2b4c24481090192 0x2360ca81090192) (w 0x253a048c1951616 0x6743df40c98206 0xcdc0ed8bab142e 0xccc19c8091011a)) (q (w 0x97c09780088213 0x40c01e412f8206 0xce44de403d8886 0x6ca048c0910212) (w 0x654147819f0672 0x4bc19c80d28213 0x100404b40d3800e 0xcdc199810901a6))) (q (q (w 0x14c07f837d1616 0x2441db819510ae 0xc1412140d3811a 0x2e4c05b80131362) (w 0x34c4788327066e 0x215c02980ff0666 0x23404883b7032a 0x14e21f816a8027)) (q (w 0x2040bc8bf900b9 0x84029808d8026 0x14e0ca810f031a 0x14c162843f0119) (w 0x644010810f032a 0x207a010c10f032a 0x65447888d7035e 0x86010810f0026)))) (q (q (q (w 0x233c32181ab0d19 0x904134800880a7 0xe14462408d8152 0x18402f80bf0012) (w 0x2bbc050405f8016 0x6541c58195006e 0x6541cc80210026 0xe62048c0210026)) (q (w 0x2de0108013032a 0x12340a581770079 0x34402f403d8016 0xdc0c581370262) (w 0x2dc081803d1076 0x8400981950122 0xf4245854a807b 0xf60108013032a))) (q (q (w 0x32202fc6d10f81 0x2406782ab061a 0x111408181b10532 0x1840ca80370152) (w 0x20ec2a5800b0236 0x4c010803d087e 0xa7c0468aae8123 0x65405080830152)) (q (w 0x23641d854b00c2 0x413a846f0b51 0x603284bd0432 0xfc000814f00bd) (w 0x32c0488085011a 0x394054827d088a 0x65401b80a10106 0x152c005811b00c2))))) (q (q (q (q (w 0xf421f80131076 0x26402140018042 0x404a8037900e 0x6010800b0026) (w 0x452010c82716f5 0x106201ec01300a6 0x6dc04e89d3087e 0x4c008874f0c8e)) (q (w 0x17e222801880a7 0x23cc1bf8059082d 0xde031803680c3 0xeea031c0f906e5) (w 0x122423a847902da 0x4c0598013032a 0x54c613812c80cb 0x17427b80631726))) (q (q (w 0x3dc5c28b7b036a 0x3fc0008013029e 0x106407d405d80ca 0x65407f805d087e) (w 0xe24018405d80ca 0x10fc02e8013032a 0x4c02e802100ca 0x174009802880bb)) (q (w 0x4c01b83ad0053 0xbdc3b040298052 0x6dc4c78abe806f 0x25c10181ff0402) (w 0x1b541f88053002e 0x65402e802913a2 0x2a2a00bc0010026 0x5e01480170602)))) (q (q (q (w 0x63407f803b0079 0x5c008815d1246 0x5e0ca805d0052 0x71410d89a713a5) (w 0x274400b888d0daa 0x4c0ca805d0052 0xeb411f403b8002 0x5c44686d50076)) (q (w 0xa44e880010026 0x63200bc19500ba 0x5e407f81470216 0x400981950526) (w 0x600b805d0052 0x207c09081bb03bd 0x5c0008bf90292 0x654009805d0052))) (q (q (w 0x4e27384308003 0xfe200bc4291739 0x86459782d50542 0xee443870e8053) (w 0xf624880930c09 0x1212029c4f50e89 0x30b4327405d8232 0x1960eb893c80c7)) (q (w 0x1bc2041c2330cd1 0xe22042c1e904e2 0x20444b1408d83aa 0x24625e83470b8e) (w 0x1d141eb84f70e71 0x28e204bcb030b6a 0x96404840a1873a 0x1cdc04c86410142)))))) (q (q (q (q (q (w 0x11e40298bdf0442 0x2b3458f85de8133 0x13e439c80e5050a 0x23453b40a1873a) (w 0x96407780510842 0x26439d80a10e2e 0x2c0c2da80970e7e 0x1d1439e845f08c2)) (q (w 0x1460298bdf020a 0x4ec046c3171761 0x1edc3a2817b073a 0x107204bc5551606) (w 0x1814210849117e6 0x181c40880a50a7e 0x170c2e380d701da 0xd3c24f8b1b11d2))) (q (q (w 0x2c0c3db84bd012e 0x2f7c1108839068a 0x1554371831500a6 0x2e2424f88e8812f) (w 0x2343db4099869e 0x2641ce8b030276 0x1442aa8315012e 0x2cc2028c17b0e8a)) (q (w 0x2f2409a40978bea 0x2c0c3a384f901ca 0x2663a2817b073a 0x29da050c3010121) (w 0xdec31986fd01b6 0x1cfc050873b01de 0x1d2c39b8739175a 0x1d1c04c87170e86)))) (q (q (q (w 0x2ce23785c6814b 0x18402e40b7905e 0x300c052405d887e 0x26412c874509da) (w 0x305a030c05300a2 0x30243a284ed011a 0x7b40bf408d873a 0x5c5af40998442)) (q (w 0x36c0508bd70e76 0x13b460b8a3316f6 0x1d14604806d16fe 0x2642aa87710442) (w 0x2f7c0468b83093e 0x300c028806100a6 0x24c21180a6802f 0x5e00b8b8480a3))) (q (q (w 0x8600b817b0041 0x1cdc32080db0ccd 0x2dfc5eb81d3172e 0x6940bd80310042) (w 0x5e5c280170342 0x62010c30100bd 0x5a029c013041e 0x13d4617405f819a)) (q (w 0x1b64c0879a80c3 0x3540c183131065 0xf60f7803c811b 0x232049c3d7158d) (w 0x2e0c60488c300f6 0xadc07a408d8aaa 0x86403a82d505a6 0x5f40c080498092))))) (q (q (q (q (w 0x1cea03ac82b0b7e 0x3bc1f2812b1616 0x26628a8717130a 0x1634333857107b9) (w 0x180c39e8173058e 0x1d430784ad0922 0xd1427c80e50432 0x1b3c39b84d5130a)) (q (w 0x1d2c25e85150e2e 0x1d1c04c8743019a 0x4ac585409980c2 0x14545c18b89020e) (w 0x41404640a1930a 0x145427c80e503b2 0x1554050898500c2 0x14fa046c09909ee))) (q (q (w 0x13b4046409985da 0x158c1638bd6811b 0x12f427c80e50432 0x1845ef8c170442) (w 0xfc000809f130a 0x2e642768515011a 0xca030ca710e8a 0x3052019c5eb0b7e)) (q (w 0x1d142768b7b1806 0x88404c8bd6811b 0x7440e684888133 0x46424440a180c2) (w 0x1840e885d3089e 0x2963658c0880c3 0x23428a847100c1 0x220c311809880c3)))) (q (q (q (w 0xdec2148233097a 0x11c6048bd70442 0x13dc0308bdf0e76 0x2c0c3a2808d0142) (w 0x18604780e4808f 0x1402043c08701c9 0x126c072408d84de 0x26650880e4811f)) (q (w 0x115a050c26f0881 0x9bc4b540a784de 0x326137823c817f 0xfca065c89101c9) (w 0x229407240cf84de 0x8e137802281a3 0xeba069c26f08fd 0x9bc05740d584de))) (q (q (w 0x3b613d80e4815f 0x39207ac26f0539 0x22c07240f9880e 0x3960a880e48117) (w 0x3ee005801102ad 0x2f5a04fc001013d 0x63a07fcc170252 0x40ca818d0c76)) (q (w 0x41628a8b828207 0x41461784f5008d 0x11c00b8a70808f 0x41602389ee802f) (w 0xb3412c80b70e65 0x8643a584bd008e 0x41e0238b84816f 0x2dc41683130595))))))) (q (q (q (q (q (q (w 0x170c40c82850432 0x13dc60e80b7905e 0x4141758c171762 0x2dc3e2410989ee) (w 0x41417581090f82 0x18aa05bcbb109ee 0xbac25e8ba906ee 0x27c0828bdf182e)) (q (w 0x42627b8bb1016e 0x3ac078807300a1 0xdec2dd8b811046 0x278c3c787ff050a) (w 0x1b9c3de87c10f8a 0x27c08282eb0212 0x2ec427b82cd016e 0x14627684f70fe2))) (q (q (w 0xc2039c89302f1 0x11ac04140b78312 0x8cc21483748107 0x1d1c01e8ab281d7) (w 0xc4c00d804b0162 0x20b40b4827505a6 0x181c2db88190432 0x6e175834b0b86)) (q (w 0x12f441785cd0071 0xa1460b40398a9e 0x135410c80390036 0x2ec45ef810705d6) (w 0xdec075401b89da 0x8641de80fe8073 0x6c5d8809f17be 0xb342388051002e)))) (q (q (q (w 0x14a00dc22109da 0x72c04c403d8602 0x1460ca82a68097 0x6e27a80cd0035) (w 0x1382029c1c713c1 0x3ae1b0835d01f6 0xed2078c0471489 0x1cc40f40fb839e)) (q (w 0x1ce04381950116 0x121200dc01b0e89 0x2c5446740878602 0x19f40d686a08117) (w 0x16602c813e81ff 0x2942082c01b1705 0x28ac00c41098eea 0x17c500410f935a))) (q (q (w 0x3c2023cc03008e 0x6c4ae405f9806 0x187452340f19806 0x300c6084115851a) (w 0x314087411b9762 0x4861eb828c818b 0xb6c02f83d70229 0x11c0788c030236)) (q (w 0x300c5e34047819a 0x305c02383d709ea 0x17e6018a46808f 0x1d12023c04716f5) (w 0xa8421c40f19762 0x46e0668016822b 0x2f7c11083cb17ad 0x1fc3888c170e76))))) (q (q (q (q (w 0x30940648111149e 0x41408d8107039e 0x292023c04701e2 0x3340238c171806) (w 0x41402284f51732 0x309416d8b7a808f 0x11c01f8017032a 0x29f202fc05f0036)) (q (w 0x2a0438881090aaa 0x324088807f1246 0x11c01f8195184a 0x17c07881070036) (w 0x2c5462240a5802e 0x324083808b01fa 0x6c023803f032a 0x5c02f80f1014a))) (q (q (w 0x5e066874509ea 0x5a00dc0ff0ec1 0x66453340179732 0x4141ea8016808f) (w 0x17e0878224802f 0x5a052c311002d 0xcac00b40c9864e 0x3c65958016819b)) (q (w 0x5a07fc425002d 0xc6c00b410582ba 0x4260aa8016820f 0x5a08dc15b002d) (w 0xc7c00b4129865e 0x4b605282508257 0x5a097c0a50545 0xac400b404d809a)))) (q (q (q (w 0x4d618c80168263 0x5a09bc32d002d 0x10b400b413b9146 0x51e2198016827f) (w 0x28ba0a1c143002d 0x289400b414b814a 0x54e4e8801682a3 0x5a0aac30f002d)) (q (w 0x29c00b40a18142 0x33e0678016814f 0x5a0abc90b002d 0x34c00b40d181a2) (w 0x56e249801681a7 0x5a0aec175002d 0x77400b41618baa 0x5360a6801682d7))) (q (q (w 0x5a0b6c227002d 0x36400b417385ae 0x48e052812281b3 0x5a0bac255002d) (w 0x3d400b41778702 0x30e061801681eb 0x5a0bdc40b002d 0x7f400b410b8216)) (q (w 0x606446801682fb 0x5a0c1c1b9002d 0x82c00b402d805a 0x1260528048802f) (w 0x5a03ac0a500e9 0x1dc5f64017826e 0x2960788b6d01e2 0x3dc175899b003d)))))) (q (q (q (q (q (w 0x12544aa81f914da 0x4ac15080f91762 0x4a4064854b003f 0x41c00740a5814a) (w 0x1f207cc0a509ee 0x3dc15082eb128e 0x3c0fc895514da 0x41e09c8bb11796)) (q (w 0x32431440a5814a 0x2db2052c0f9014a 0x17a052c0a51762 0x125407cc0f702f6) (w 0x2940bdcbb10257 0x154456e40a5816a 0x65e5d880448317 0x48c11940a5814a))) (q (q (w 0x3fc10480d08333 0x7e2068c2a101da 0xf6461640ed928a 0x4140ba861d01da) (w 0x6645f180d10212 0x2f345e582eb06f6 0x3c0fc895516c2 0x1dc1a2836900fa)) (q (w 0x2ec45b680a51762 0x42e085814a8337 0x1cc149818f0132 0x66c0ca80c90252) (w 0x1ce0bd8197014a 0x7c0788135001d 0x194021401f820e 0x1960d380308087)))) (q (q (q (w 0x7c0328bb1185d 0x92c268401f80e6 0x2ec404780f880cb 0xbd4396401f803e) (w 0x34401c8be2811f 0x2dc44aa82eb097a 0x3c0fc8bcd16c2 0x7c1b4807d1796)) (q (w 0x29605a80771762 0x72c04c82bf0275 0x7c08d810500e6 0xe40258be28133) (w 0x2dc44aa82eb097a 0x7e45e68b6102ea 0xda403e80731796 0x2940828bb100ee))) (q (q (w 0x20c3b24039803e 0xe605a80388097 0x1844e28161001d 0x7c065818d031e) (w 0x262030c039032a 0x2d52039c0611762 0x1cc0fc80778182 0xe403081091762)) (q (w 0x2ec424a80f9003e 0xea00fc04f032e 0x18f43dd403985d6 0x9cc41680b8809f) (w 0x1032030c28504e2 0x21436940298052 0x1694096407383d6 0x63c03f80ce8107))))) (q (q (q (q (w 0x14c0c74085803e 0x19ba029c07f0326 0xa204ccac702ce 0x8ac19e40a586f6) (w 0x9c0448179103e 0x6540c0818d031e 0x2d60e78244804f 0x10c41ad870d01c5)) (q (w 0x33426c81370252 0x199205cc1e3007a 0x137c17c872500ae 0x60c08b80a68183) (w 0x13d409b8177007a 0xc840b6403d803e 0x2e2065c1e3014f 0x8b40e040cf807a))) (q (q (w 0xf406580cf01a3 0x81c3ff403d8856 0x58a067c2850676 0x14940b782af1002) (w 0x13c06784e30abe 0x1fd414283010252 0x22ec2e388110b86 0x13d44f7882f0b92)) (q (w 0x25401e8541000a 0x304c01d404f803e 0xf5c36282bd0e5a 0x15044f783d3051a) (w 0x13c03e84f5012a 0x932027c03d003e 0x1ab455a86c90246 0x13a067c65f0d7a)))) (q (q (q (w 0xefc3ae404f89da 0x38e35887190ea2 0x9e45ff8ac70af5 0x49c14a822d0a4a) (w 0x170c3fa84f50842 0x441785c71022 0x38c1808485003e 0x13c27a8001013a)) (q (w 0x27600f803d0a82 0x27604e84ed0009 0x22ca071c0e30cd1 0x29e403d85a71836) (w 0x262036c36700da 0x22cc2db8a8900f6 0x3c641782850b86 0x1fa43968c130071))) (q (q (w 0x1b2201cc0f1057a 0xe436286c11292 0xe62a080e300da 0xe2021c0430061) (w 0x1f408f804309da 0x7c02784f5013a 0x4e40ad4039807a 0x1ec1918297049e)) (q (w 0x7c142814d13fe 0x8c45f380f4809f 0xa14027806d85ca 0x1f6a027c14d003e) (w 0x1f1433e87a702be 0x13c00286c5057a 0x53400f809513de 0x35c09c8172809f)))))))) (q (q (q (q (q (q (q (w 0x53400f8b3f02fe 0x23e460c815a813b 0x2fc016802307c6 0x258c172815501ea) (w 0x12f404e858d1022 0x1ac43b28a0b0eba 0x5dc021814d003e 0x13c0e68005009a)) (q (w 0xe401e84ed09ea 0x7c03d809c8047 0x12f44b1402d829a 0x204401686c10d92) (w 0x20bc2e185c70fea 0xa140368043003e 0x53400281cd0046 0x13d40278043003e))) (q (q (w 0x8e01e803909da 0x1d9450585730ea5 0x1b6358866908d6 0x19f43d383430fb5) (w 0x13403d80d90fd2 0x252204ec01f029a 0x1ae41b386c90462 0x1b404e86c50d82)) (q (w 0x13d402780430046 0x7c01e803909da 0x19bc174871e8047 0xa14089872c8073) (w 0x1ec59f88b30b1a 0x29433c403d803e 0x21f42b8801f05d2 0x15c394404f8c12)))) (q (q (q (w 0x163402787250cca 0x12a027c01f167e 0xce334875d0066 0xb52025c4ef13dd) (w 0x38c10c8541022a 0x15c402584950eba 0x19a45ff80df0b1a 0x7c35887190ea2)) (q (w 0x21ca025c0950046 0x20bc39640578652 0x5b40ac406d904a 0x27621580c71676) (w 0x27417284ef00d9 0xf2036c07d003e 0x170c036854109de 0x16343fa82a10ae2))) (q (q (w 0x7c59f801d019a 0x13bc3cb403d80fa 0xf4337871f00ae 0x7c01180f7023e) (w 0x3da01ec04b012a 0xa84060406d8046 0x7c03d804f003a 0x262027c11f00fa)) (q (w 0x13c38f80391642 0x7c01e806d023e 0xf602580950046 0x68c53384ef019d) (w 0x1f408f80570d8a 0xf432f86ad00da 0x8c1a280950096 0xca406e403d803e))))) (q (q (q (q (w 0x8c0fc404b80f6 0x7c0258be2809f 0x8c0278b6112aa 0x13bc55a81988097) (w 0x15c36280470d92 0xd14079807d023e 0x10c356865f003e 0x8c01e804b0d62)) (q (w 0xb941098154807b 0x7c142882f04ea 0x163c3fa85ab0b86 0x53400f802d00f6) (w 0x8c022803c808f 0xf603c80f68047 0x14c081800701a5 0x7c149881f0212))) (q (q (w 0x7420185ea800f 0x1d742358219049a 0x7c03c8a4509de 0xf403e852b0e32) (w 0xa9a01ec6690eae 0x8c2768983039e 0x2a2c47b404b807a 0x1d440a2844d0232)) (q (w 0x13e00f808d0ec2 0xacc2f181c10031 0x12c02780198856 0x63a025c03d0046) (w 0x54c478803702a2 0xca01bc8f9039e 0x7c01b807d09ea 0xf438c87510046)))) (q (q (q (w 0x7e4276804b0eca 0x2ae437b80f48067 0x7c09b814309ea 0x27ba01bc04d02ba) (w 0x23e201ec03307aa 0x1d4400f80af02ca 0x642025c4ed09ea 0x30c37b80d511f6)) (q (w 0x13b40ae84f50096 0x1140268751003e 0xce0118033007a 0x11ba01ec1bb0291) (w 0x278c3e087c90ffe 0x484025c01f0e4a 0x20bc2e384f5009f 0x7c0198001000a))) (q (q (w 0x1fa2036c0b90a82 0x19f403cc1010332 0xd1414683d70e5a 0xf4c01e801f07a6) (w 0x2e4036807d09ea 0x34a01ec01f0066 0x28c0c2807f0102 0x10f412382410152)) (q (w 0xd341e184c70772 0x94180826d09d6 0x9600f842b019a 0x7c046803d0046) (w 0x39c02b406d807a 0x20633a872500af 0x217c2fc802f07ae 0x13ac1a384650b96)))))) (q (q (q (q (q (w 0xc2c1908421151a 0x10ac066809d05ca 0x1c03e8033003e 0xbe011803d00da) (w 0x20bc2e3814f009d 0x7c0198001000a 0x1c7a000c02f0a82 0x2041eb866f00ae)) (q (w 0x403e800716e2 0xcc011801f007a 0xbe27680f68003 0xc84210898b0419) (w 0x894172830b07be 0x5ac529807d013a 0xcc01784ed000e 0xf6011800109de))) (q (q (w 0x2642db85c31329 0x19bc38f803901ce 0xbc03e801f007a 0xe600084ef0066) (w 0x17a420683df0449 0xba41bd82d30b7a 0x1c944f187c101ce 0x1f401c86750f1e)) (q (w 0x7c2778a53005e 0x201cc0010066 0x13b4000402f805e 0x2f8c1bd8198807b) (w 0x13e5e68bcb16c2 0x1c4aa834509de 0xe4017807d007a 0x32a000c0230002)))) (q (q (q (w 0x4003c42b01a2 0xe61ed88a0805f 0x244329403d803e 0xf42a98c2900de) (w 0x2443cd403d803e 0x1407d803d0f26 0x8c276830109ea 0xbc2a080010066)) (q (w 0x16c42be8034807b 0xae4056812f024a 0x26c43c8421074a 0x20bc2e38583068a) (w 0xb0c2608039003e 0x2b1c10b87df042a 0x1e4142887310ea 0xd600f834501ce))) (q (q (w 0x12f441787f31451 0x19bc340867d0cf2 0x1f4276801f006a 0x401984f5007a) (w 0xd601780230a82 0x1a74349837b0179 0xe604f81ad01ce 0xe4337836f0cf1)) (q (w 0x21e400d80410842 0xcc011808b0252 0x1504000801f013e 0xbc01a84f509da) (w 0x10840438aa28037 0x199401f801f186a 0x13b439640358e62 0x6c27a8729006a))))) (q (q (q (q (w 0x6e0008033005e 0xfea017c2a11679 0x28403e810f067e 0x7c046842b004a) (w 0x9600d80330046 0x9601280510001 0x113408c8a8b12f5 0x9438f872d028a)) (q (w 0x400f801b011a 0x600080190046 0x745b8802f17c5 0x3dc03e89550033) (w 0x7600d8033003e 0x6c019812900ed 0x3da00ec01d004b 0x13c4aa402f8036))) (q (q (w 0x13bc00d802f00fa 0x94000801d068a 0x51c11180168003 0x57401b8111021a) (w 0x8c0228177009a 0x5e27b80018002 0x1d843ae81e50ec9 0x143200dc6690e32)) (q (w 0xfbc45980ab0176 0x58c36086790812 0xb4c3ef82191882 0x160c039808f05a2) (w 0x20642db88831022 0x20bc2e185c70fea 0x150400d811f050a 0x5c07b401d80fa)))) (q (q (q (w 0x9627d80008047 0x125421c80c50449 0xbe0118025002e 0x1b143968c131719) (w 0xbc2a0801b003a 0x8c03e801f004a 0x6e00083c7029a 0x6c00ec4f10001)) (q (w 0x6c02180948037 0x8e00b81f88037 0x7c07b801900f9 0x8c00083c7029a) (w 0x255200cc01d002e 0x5c00c83c7029a 0x42414940178002 0x61c0c84019804e))) (q (q (w 0x233c04480b50912 0x8c0ca81290916 0x400d80170032 0xa143b440018192) (w 0x1d5c4f1828b0f8a 0x203446a40178d7a 0xaf408087db0e1e 0xe8c03240198d8a)) (q (w 0x98c17385868037 0x2c8c57185a70922 0x64077870f046e 0x1bc43cb8c130fa2) (w 0xd143628761057a 0x15c40144019803e 0x1d42c685eb0c1e 0x1d443ae846b0e1e))))))) (q (q (q (q (q (q (w 0x3bc1a2801f1416 0x16dc0248970803b 0x3bc1a2801f0fea 0xa1444e80168047) (w 0x7c00c801d01de 0x28042328a0500fa 0x111415684f70026 0x40f180a70842)) (q (w 0x275a00bc4f509aa 0x763ab876109ee 0x963ef8ae30f35 0x1ec2db8ac705a5) (w 0xbac41788b30b86 0x13dc012c285004a 0x24c2a94029803e 0x1c405d8082805f))) (q (q (w 0x1841038265005e 0x206402588bb00e6 0x20bc2e185c70b92 0x7c14287ef05d6) (w 0x135401480e909ee 0x7600e84f5002e 0x7439284f712b9 0x86425e80b2803b)) (q (w 0x87436086c9105e 0x5c00e86b10d5a 0x25a00ec01f09ea 0x15401d845d0046) (w 0x9843ed8c1300fa 0x1fa452d87b70f8a 0xd1436280050e5a 0x5c27a801d003e)))) (q (q (q (w 0x13d41d083fa802f 0x13400082ff143a 0xf1c02389ee803b 0x5f408e4023829a) (w 0x43f487c508aa 0xa40118a008053 0xf1c09b801d09ea 0x5e2768017029a)) (q (w 0x9400c401d800e 0xe6a00cc0ef003e 0x1a344dd858f0b56 0x36c321818900d6) (w 0x1d5410c8001003e 0x13d400f87190eba 0x10fc0434023802e 0x13b400c40258002))) (q (q (w 0x13d426a802500fa 0x66011801d002e 0x1fd42e180db16cd 0xd0454486891376) (w 0x400f80190e46 0x66011801d002e 0x1f7a012c05d0001 0xa6459876905d6)) (q (w 0x22841cf83eb0c6d 0xa0c014402f8c9a 0x1f4077802f00d6 0x7c06d8189004a) (w 0x8c00c84f50002 0x18fa00cc017003a 0x7c00080db04a6 0x1c8c1a086890282))))) (q (q (q (q (w 0x6600b80230032 0x168c09781fb0259 0x2c4001805b0b62 0x20b4169806900ce) (w 0x170c40c85b704ea 0x87436488bd02d2 0x36c31c8283000e 0x1a9c00b84d50002)) (q (w 0x13d436082190d62 0x7c00c86ad068a 0x35c42789828007 0x16ac13a8213028e) (w 0x27cc1e3802d0b1e 0x286400f8287029a 0x5c276800101b6 0xc2001c003029a))) (q (q (w 0xd32001c0030252 0x3342158543026e 0x16401040078002 0x894098805f088a) (w 0x4aa00bc0010872 0x5a003c003000e 0xc0fc4017892a 0x3dc1b1800e8033)) (q (w 0x1c00180191796 0xc536800312aa 0x1c0018044800f 0xc0c58b0c8033) (w 0x2dc00340198032 0xc02280190002 0x13bc27d82888007 0x14c300400789ea)))) (q (q (q (w 0x36006861d0056 0x654013898d0215 0x291c0e380a88033 0xc24243843d0036) (w 0xab400983c102da 0x427b80cb03c6 0x1c00b80070006 0xffc03f8bb28027)) (q (w 0x18740e3800502e2 0x16000800302ae 0x55c30e80531765 0x7dc22440178002) (w 0x1ba200dc10501fe 0x3400d8053002e 0x430e8157000a 0x13dc002ca470006))) (q (q (w 0x2140828174801b 0x40e3861d02ae 0xcd44aa40178006 0x3e0078bcb027a) (w 0x3400b82870752 0x36003801f0026 0x400680190009 0x13b400b40058006)) (q (w 0x13b4002400d800a 0x10ac050805e8027 0x1254002801f0422 0x3da00bc0070026) (w 0x18c07640198026 0x25540078b6d0506 0x288c09480131796 0x3400b801900fa)))))) (q (q (q (w 0x14278801f000e 0x140948178800b 0x400183bd001a 0x44409b8008800b) (w 0x384082811b05f6 0x3f40b982df05fe 0x40018005009a 0xe1b080018192)) (q (w 0x2002c00b0001 0x44000400786be 0x2e00a80008013 0x1d3a006c1330001) (w 0xa843c486150192 0x1c7427183ed044a 0x180410f813f01d6 0xc000800d0ef6))) (w 0x140058009000e 0x87a001c00101ca 0x800309da 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h40 h59 h61 h94 h95 h109 h119 h123 h126 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u55 := (R u119 Z2806 119)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576215 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u82 Z902 82),(R u98 Z2161 98),Z3769⟩,⟨Z331,Z1187,Z2435,Z3938⟩,⟨Z546,Z1432,(R u119 Z2855 119),Z4021⟩,⟨(R (R Z749 u31 31) u47 47),Z1779,Z3422,Z4095⟩⟩,⟨⟨(R u65 Z115 65),Z948,Z2223,Z3854⟩,⟨(R Z401 u104 104),Z1235,(R u98 (R u82 Z2577 82) 98),Z3957⟩,⟨Z586,(R u94 Z1527 94),(R Z2963 u125 125),Z4039⟩,⟨Z783,(R u98 Z1840 98),Z3517,Z4117⟩⟩,⟨⟨Z185,(R u82 Z1007 82),Z2257,Z3902⟩,⟨(R u65 Z449 65),(R u82 Z1323 82),Z2664,Z3975⟩,⟨Z622,Z1606,(R (R Z3118 u123 123) u128 128),Z4058⟩,⟨Z805,(R u98 Z1949 98),Z3613,Z4135⟩⟩,⟨⟨Z288,Z1072,(R u61 Z2296 61),Z3921⟩,⟨Z519,(R (R Z1392 u95 95) u123 123),(R Z2751 u125 125),Z3996⟩,⟨(R Z669 u109 109),(R u98 (R u65 Z1695 65) 98),Z3317,Z4075⟩,⟨Z823,Z2076,Z3706,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z909 82),(R (R Z2193 u47 47) u59 59),Z3787⟩,⟨Z335,Z1197,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3944⟩,⟨Z551,Z1440,Z2912,Z4025⟩,⟨(R Z771 u95 95),Z1790,Z3460,Z4100⟩⟩,⟨⟨(R u65 Z126 65),Z960,Z2233,Z3862⟩,⟨(R Z405 u104 104),Z1268,Z2594,Z3962⟩,⟨Z598,(R u94 Z1532 94),(R u126 Z2992 126),Z4044⟩,⟨Z787,Z1854,Z3539,Z4121⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1011 82),Z2262,Z3906⟩,⟨Z460,(R u94 (R u82 Z1331 82) 94),Z2690,Z3979⟩,⟨Z631,(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z3123 u128 128),Z4062⟩,⟨Z809,(R u40 Z1959 40),Z3617,Z4139⟩⟩,⟨⟨Z306,(R u94 (R u82 Z1113 82) 94),Z2331,Z3925⟩,⟨Z524,Z1400,(R u126 Z2793 126),Z4000⟩,⟨(R u94 Z703 94),(R u98 Z1732 98),Z3323,Z4080⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2112 u109 109),Z3722,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 (R Z916 u66 66) 82),Z2200,Z3795⟩,⟨Z344,Z1222,Z2513,Z3948⟩,⟨Z557,Z1447,(R u61 Z2930 61),Z4030⟩,⟨(R (R Z775 u95 95) u111 111),Z1799,Z3465,Z4107⟩⟩,⟨⟨(R u65 Z130 65),Z966,Z2242,Z3875⟩,⟨(R u1 Z420 1),Z1280,(R (R Z2620 u55 55) u59 59),Z3966⟩,⟨Z613,(R u94 Z1538 94),(R u126 Z3003 126),Z4048⟩,⟨Z791,Z1894,Z3559,(R Z4126 u109 109)⟩⟩,⟨⟨(R u65 Z225 65),Z1048,Z2268,Z3911⟩,⟨Z498,(R (R Z1364 u31 31) u59 59),Z2696,Z3986⟩,⟨Z645,Z1659,(R u63 (R u61 Z3138 61) 63),Z4067⟩,⟨Z813,(R (R Z2006 u104 104) u111 111),Z3632,Z4145⟩⟩,⟨⟨Z314,(R (R Z1151 u31 31) u55 55),(R u126 Z2367 126),Z3929⟩,⟨Z532,Z1423,(R u127 (R u119 Z2840 119) 127),Z4009⟩,⟨(R u94 Z709 94),(R u98 Z1739 98),Z3333,(R Z4084 u109 109)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2137 34),Z3741,(R u82 (R u65 Z859 65) 82)⟩⟩⟩,⟨⟨⟨Z88,Z935,(R Z2218 u111 111),Z3830⟩,⟨Z352,Z1227,Z2539,Z3952⟩,⟨Z562,(R u94 Z1478 94),Z2958,Z4035⟩,⟨Z779,(R u98 Z1827 98),Z3498,Z4111⟩⟩,⟨⟨Z173,(R u82 Z997 82),Z2253,Z3897⟩,⟨(R u65 Z440 65),(R u18 Z1296 18),(R Z2644 u123 123),Z3970⟩,⟨Z618,(R u126 (R u94 Z1542 94) 126),(R (R Z3092 u59 59) u64 64),Z4053⟩,⟨Z795,(R u40 (R u34 Z1917 34) 40),Z3575,(R Z4130 u109 109)⟩⟩,⟨⟨(R u65 Z238 65),Z1063,Z2275,Z3915⟩,⟨Z513,Z1375,(R u119 Z2727 119),Z3992⟩,⟨Z652,(R u34 (R u1 Z1669 1) 34),(R u126 (R u94 Z3221 94) 126),Z4071⟩,⟨Z819,(R u40 Z2020 40),Z3680,Z4153⟩⟩,⟨⟨Z319,(R u119 Z1171 119),(R u126 Z2371 126),Z3934⟩,⟨Z542,Z1427,(R u127 (R u119 Z2847 119) 127),Z4017⟩,⟨(R u94 Z717 94),Z1746,Z3341,Z4091⟩,⟨(R u18 Z891 18),(R u98 Z2154 98),Z3762,(R u18 Z891 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z903 82),Z2170,Z3773⟩,⟨Z332,Z1190,(R (R Z2458 u47 47) u64 64),Z3940⟩,⟨Z547,Z1436,Z2859,Z4022⟩,⟨(R (R Z750 u31 31) u47 47),Z1780,Z3434,Z4096⟩⟩,⟨⟨(R u65 Z117 65),Z951,Z2226,Z3858⟩,⟨(R Z402 u104 104),Z1260,(R u98 (R u82 Z2583 82) 98),Z3958⟩,⟨Z588,(R u94 Z1528 94),(R (R Z2964 u123 123) u125 125),(R Z4040 u109 109)⟩,⟨Z784,(R u98 Z1841 98),Z3521,Z4118⟩⟩,⟨⟨Z186,(R u82 Z1008 82),Z2258,Z3903⟩,⟨(R u65 Z450 65),(R u94 (R u82 Z1325 82) 94),Z2673,Z3976⟩,⟨Z625,Z1623,(R (R Z3119 u123 123) u128 128),Z4059⟩,⟨Z806,(R u98 Z1950 98),Z3614,Z4136⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1077 18),(R Z2298 u47 47),Z3922⟩,⟨Z520,(R (R Z1393 u95 95) u123 123),Z2753,(R Z3997 u109 109)⟩,⟨Z671,(R u34 (R Z1729 u2 2) 34),Z3318,Z4076⟩,⟨Z824,Z2089,Z3716,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z910 82),(R (R Z2195 u47 47) u59 59),Z3789⟩,⟨Z340,Z1200,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3945⟩,⟨Z554,Z1441,(R u61 Z2917 61),Z4027⟩,⟨(R Z772 u111 111),Z1792,Z3462,Z4103⟩⟩,⟨⟨(R u65 Z127 65),Z961,Z2235,Z3864⟩,⟨(R u1 Z411 1),Z1273,(R (R Z2615 u55 55) u59 59),Z3963⟩,⟨Z604,(R u126 (R u94 Z1533 94) 126),Z2995,Z4045⟩,⟨Z788,Z1867,Z3540,Z4122⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1012 82),Z2265,Z3907⟩,⟨Z471,(R u94 (R u82 Z1332 82) 94),Z2691,Z3982⟩,⟨Z632,(R (R Z1631 u31 31) u64 64),(R u63 (R u61 Z3135 61) 63),Z4063⟩,⟨Z810,(R u40 Z1965 40),Z3618,Z4142⟩⟩,⟨⟨Z308,(R u82 Z1114 82),Z2333,Z3926⟩,⟨Z528,Z1401,Z2802,Z4006⟩,⟨Z704,(R u98 Z1735 98),Z3324,Z4081⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2115 u109 109),Z3724,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z917,Z2205,Z3823⟩,⟨Z346,Z1224,Z2525,Z3949⟩,⟨Z558,(R u61 Z1465 61),(R u61 Z2931 61),Z4031⟩,⟨(R (R Z776 u95 95) u111 111),(R u40 (R u34 Z1800 34) 40),Z3467,Z4108⟩⟩,⟨⟨Z139,Z969,Z2243,Z3881⟩,⟨(R u1 Z423 1),Z1282,(R u119 Z2621 119),Z3967⟩,⟨Z614,(R u126 (R u94 Z1539 94) 126),(R u126 Z3004 126),Z4050⟩,⟨Z792,(R Z1903 u109 109),Z3560,(R Z4127 u109 109)⟩⟩,⟨⟨(R u65 Z231 65),Z1051,Z2269,Z3912⟩,⟨(R Z510 u66 66),(R (R Z1366 u31 31) u59 59),Z2697,Z3987⟩,⟨Z646,(R u34 (R u1 Z1663 1) 34),(R u63 (R u61 Z3139 61) 63),Z4068⟩,⟨Z814,(R u40 Z2014 40),Z3639,Z4146⟩⟩,⟨⟨Z316,(R (R Z1153 u31 31) u55 55),Z2368,(R Z3930 u109 109)⟩,⟨Z534,Z1424,(R u127 (R u119 Z2841 119) 127),Z4010⟩,⟨(R u94 Z713 94),(R u98 Z1740 98),Z3335,Z4085⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2145 98),Z3756,(R u82 (R u65 Z862 65) 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z938,(R (R Z2219 u111 111) u123 123),Z3832⟩,⟨Z353,Z1228,(R u34 (R u18 Z2551 18) 34),Z3954⟩,⟨Z564,(R u94 Z1479 94),(R (R Z2959 u123 123) u125 125),Z4036⟩,⟨Z780,(R u98 Z1828 98),Z3500,Z4112⟩⟩,⟨⟨Z175,(R u82 Z998 82),Z2254,Z3899⟩,⟨(R u65 Z443 65),(R u18 Z1297 18),Z2647,(R Z3971 u109 109)⟩,⟨Z619,(R u126 (R u94 Z1545 94) 126),(R (R Z3093 u59 59) u64 64),Z4054⟩,⟨Z796,(R u98 Z1936 98),Z3577,(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z239 65),Z1064,(R u61 Z2282 61),Z3916⟩,⟨Z515,(R Z1388 u95 95),Z2733,Z3993⟩,⟨Z656,(R u98 (R u65 Z1689 65) 98),(R u126 (R u94 Z3222 94) 126),Z4072⟩,⟨Z820,(R u40 Z2021 40),Z3684,Z4154⟩⟩,⟨⟨Z320,(R Z1176 u95 95),(R u126 Z2374 126),Z3935⟩,⟨Z543,Z1428,(R u127 (R u119 Z2849 119) 127),Z4018⟩,⟨Z724,Z1763,Z3351,Z4092⟩,⟨(R u18 Z894 18),(R u98 Z2157 98),Z3763,(R u18 Z894 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z906 82),Z2172,Z3774⟩,⟨Z333,Z1191,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3942⟩,⟨Z548,Z1437,(R (R Z2881 u55 55) u64 64),Z4023⟩,⟨Z752,Z1781,Z3439,Z4098⟩⟩,⟨⟨(R u65 Z118 65),Z952,Z2229,Z3860⟩,⟨(R Z403 u104 104),Z1262,(R u98 (R u82 Z2586 82) 98),Z3959⟩,⟨Z590,(R u94 Z1529 94),Z2965,Z4041⟩,⟨Z785,(R Z1850 u104 104),Z3524,Z4119⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1009 82),Z2259,Z3904⟩,⟨(R u65 Z452 65),(R u82 Z1328 82),Z2681,Z3977⟩,⟨Z628,(R (R (R Z1628 u30 30) u31 31) u64 64),(R (R Z3120 u123 123) u128 128),Z4060⟩,⟨Z807,(R Z1955 u104 104),Z3615,Z4137⟩⟩,⟨⟨Z300,(R u18 Z1083 18),Z2329,Z3923⟩,⟨Z521,Z1394,(R u126 Z2781 126),(R Z3998 u109 109)⟩,⟨(R Z694 u30 30),(R u98 Z1730 98),Z3319,Z4077⟩,⟨Z826,Z2093,Z3719,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z912 82),(R (R Z2196 u47 47) u59 59),Z3791⟩,⟨Z341,Z1202,(R (R Z2487 u104 104) u128 128),Z3946⟩,⟨Z555,Z1442,(R u61 Z2919 61),Z4028⟩,⟨(R (R Z773 u95 95) u111 111),Z1795,Z3463,(R Z4104 u109 109)⟩⟩,⟨⟨(R u65 Z128 65),Z963,Z2239,Z3866⟩,⟨(R u1 Z414 1),Z1274,(R (R Z2616 u55 55) u59 59),Z3964⟩,⟨Z610,(R u126 (R u94 Z1535 94) 126),(R u126 Z2997 126),Z4046⟩,⟨Z789,Z1877,Z3542,(R Z4124 u109 109)⟩⟩,⟨⟨(R u1 Z211 1),Z1021,Z2266,(R Z3908 u109 109)⟩,⟨Z472,Z1341,Z2692,Z3984⟩,⟨Z633,(R u94 Z1644 94),(R u63 (R u61 Z3136 61) 63),Z4065⟩,⟨Z811,(R (R Z1984 u47 47) u55 55),Z3619,Z4143⟩⟩,⟨⟨Z309,(R u94 (R u82 Z1120 82) 94),Z2336,Z3927⟩,⟨Z529,Z1404,(R u127 (R u119 Z2834 119) 127),Z4007⟩,⟨(R u94 Z705 94),(R u98 Z1736 98),Z3325,Z4082⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2119 34),Z3733,(R u18 (R u1 Z838 1) 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z922,Z2211,Z3826⟩,⟨Z347,Z1225,Z2537,Z3950⟩,⟨Z559,(R u61 Z1466 61),Z2946,Z4032⟩,⟨Z777,(R u34 Z1802 34),Z3488,Z4109⟩⟩,⟨⟨(R Z164 u2 2),Z970,Z2250,Z3895⟩,⟨(R u1 Z426 1),Z1285,(R u119 Z2632 119),Z3968⟩,⟨Z615,(R u94 Z1540 94),Z3015,Z4051⟩,⟨Z793,(R Z1904 u109 109),Z3561,(R Z4128 u109 109)⟩⟩,⟨⟨(R u65 Z232 65),Z1057,Z2271,Z3913⟩,⟨(R Z511 u66 66),(R (R Z1367 u31 31) u59 59),Z2700,Z3988⟩,⟨Z647,(R u34 (R u1 Z1666 1) 34),(R u63 (R u61 Z3140 61) 63),(R Z4069 u109 109)⟩,⟨Z816,(R u40 Z2017 40),Z3641,Z4148⟩⟩,⟨⟨Z317,(R (R Z1154 u31 31) u55 55),(R u126 Z2369 126),Z3931⟩,⟨Z539,Z1425,(R u127 (R u119 Z2843 119) 127),Z4012⟩,⟨(R u94 Z714 94),(R u98 Z1742 98),Z3337,Z4086⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2148 98),Z3758,(R u82 (R u65 Z864 65) 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z940,(R (R Z2221 u111 111) u123 123),Z3848⟩,⟨Z384,Z1229,(R u34 (R u18 Z2557 18) 34),Z3955⟩,⟨Z565,(R u94 Z1481 94),(R (R Z2960 u123 123) u125 125),Z4037⟩,⟨Z781,(R u98 Z1829 98),Z3505,(R Z4114 u109 109)⟩⟩,⟨⟨Z176,(R u82 Z999 82),Z2255,Z3900⟩,⟨(R u65 Z446 65),(R u82 Z1316 82),Z2652,Z3972⟩,⟨Z620,(R u126 (R u94 Z1546 94) 126),(R (R Z3094 u59 59) u64 64),(R Z4055 u109 109)⟩,⟨Z797,(R u98 Z1938 98),Z3578,Z4133⟩⟩,⟨⟨Z275,Z1069,(R u61 Z2286 61),Z3918⟩,⟨Z517,(R (R Z1389 u95 95) u123 123),(R u119 Z2739 119),Z3994⟩,⟨Z658,(R u98 (R u65 Z1692 65) 98),(R u126 (R u94 Z3223 94) 126),Z4073⟩,⟨Z821,(R u40 Z2031 40),Z3686,Z4155⟩⟩,⟨⟨Z322,Z1182,(R u126 Z2375 126),Z3936⟩,⟨Z544,Z1429,(R u127 (R u119 Z2850 119) 127),Z4019⟩,⟨(R (R Z747 u31 31) u47 47),Z1765,Z3355,Z4093⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2158 98),Z3764,(R u18 (R Z900 u2 2) 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z907 82),(R (R Z2191 u47 47) u59 59),Z3784⟩,⟨Z334,Z1192,(R (R Z2484 u111 111) u128 128),Z3943⟩,⟨Z550,Z1438,(R (R Z2911 u104 104) u128 128),(R Z4024 u109 109)⟩,⟨Z761,Z1789,Z3452,Z4099⟩⟩,⟨⟨(R u65 Z125 65),Z953,Z2230,Z3861⟩,⟨(R Z404 u104 104),Z1265,(R u98 (R u82 Z2587 82) 98),Z3961⟩,⟨Z597,(R u126 (R u94 Z1530 94) 126),(R Z2990 u62 62),Z4043⟩,⟨Z786,Z1852,Z3536,Z4120⟩⟩,⟨⟨Z194,(R u82 Z1010 82),Z2261,Z3905⟩,⟨Z455,(R u82 Z1329 82),Z2682,Z3978⟩,⟨Z630,(R (R (R Z1629 u30 30) u31 31) u64 64),(R (R Z3122 u123 123) u128 128),Z4061⟩,⟨Z808,Z1958,Z3616,Z4138⟩⟩,⟨⟨Z303,(R u94 (R u82 Z1107 82) 94),Z2330,Z3924⟩,⟨Z522,Z1395,(R u126 Z2787 126),Z3999⟩,⟨Z701,(R u98 Z1731 98),Z3321,Z4079⟩,⟨Z829,Z2106,Z3721,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z914 82),Z2198,Z3792⟩,⟨Z343,Z1213,Z2488,Z3947⟩,⟨Z556,Z1446,(R u61 Z2929 61),Z4029⟩,⟨(R (R Z774 u95 95) u111 111),Z1796,Z3464,Z4105⟩⟩,⟨⟨(R u65 Z129 65),Z965,Z2240,Z3868⟩,⟨(R u1 Z417 1),Z1277,(R (R Z2619 u55 55) u59 59),Z3965⟩,⟨Z612,(R u126 (R u94 Z1536 94) 126),(R u126 Z2998 126),Z4047⟩,⟨Z790,Z1881,Z3543,(R Z4125 u109 109)⟩⟩,⟨⟨(R u1 Z213 1),Z1023,Z2267,Z3909⟩,⟨Z497,(R (R Z1363 u31 31) u59 59),Z2693,Z3985⟩,⟨Z634,(R (R Z1657 u95 95) u128 128),(R u63 (R u61 Z3137 61) 63),Z4066⟩,⟨Z812,(R u119 Z2000 119),Z3620,Z4144⟩⟩,⟨⟨Z310,Z1129,Z2338,Z3928⟩,⟨Z531,Z1413,(R u127 (R u119 Z2837 119) 127),Z4008⟩,⟨Z706,(R u98 Z1737 98),Z3327,(R Z4083 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2125 34),Z3735,(R u18 (R u1 Z840 1) 18)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z934,(R (R Z2217 u111 111) u123 123),Z3829⟩,⟨Z349,Z1226,Z2538,(R Z3951 u109 109)⟩,⟨Z560,(R u61 Z1467 61),Z2948,Z4034⟩,⟨Z778,(R u34 Z1813 34),Z3493,Z4110⟩⟩,⟨⟨Z172,(R u18 Z981 18),Z2252,Z3896⟩,⟨(R u65 Z437 65),(R u18 Z1290 18),(R u119 Z2633 119),Z3969⟩,⟨Z616,(R u126 (R u94 Z1541 94) 126),Z3071,Z4052⟩,⟨Z794,Z1905,Z3572,(R Z4129 u109 109)⟩⟩,⟨⟨(R u65 Z233 65),Z1058,Z2273,Z3914⟩,⟨Z512,Z1370,(R u61 Z2705 61),Z3991⟩,⟨Z650,(R u34 (R u1 Z1668 1) 34),(R u126 Z3220 126),Z4070⟩,⟨Z818,(R u40 Z2019 40),Z3670,Z4150⟩⟩,⟨⟨Z318,(R (R Z1155 u31 31) u55 55),Z2370,Z3933⟩,⟨Z541,Z1426,(R u127 (R u119 Z2846 119) 127),Z4014⟩,⟨Z715,(R u98 (R Z1745 u66 66) 98),Z3339,Z4090⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2151 98),Z3760,(R u82 (R u65 Z866 65) 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z941,(R (R Z2222 u111 111) u123 123),Z3849⟩,⟨Z400,Z1230,(R u34 (R u18 Z2561 18) 34),Z3956⟩,⟨Z569,(R (R Z1499 u95 95) u125 125),(R (R Z2961 u123 123) u125 125),Z4038⟩,⟨Z782,(R u98 Z1839 98),Z3506,Z4115⟩⟩,⟨⟨Z184,(R u82 Z1000 82),Z2256,Z3901⟩,⟨(R u65 Z447 65),(R u94 (R u82 Z1319 82) 94),Z2655,Z3974⟩,⟨Z621,(R u94 Z1547 94),(R (R Z3096 u59 59) u64 64),Z4056⟩,⟨Z804,(R u98 Z1948 98),Z3579,Z4134⟩⟩,⟨⟨Z287,Z1070,(R u61 Z2295 61),Z3919⟩,⟨Z518,(R (R Z1390 u95 95) u123 123),(R u119 Z2742 119),Z3995⟩,⟨(R Z666 u109 109),(R u98 (R u65 Z1694 65) 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4074⟩,⟨Z822,Z2064,Z3688,Z4156⟩⟩,⟨⟨Z328,Z1184,(R Z2377 u109 109),Z3937⟩,⟨Z545,Z1430,(R u127 (R u119 Z2852 119) 127),Z4020⟩,⟨(R (R Z748 u31 31) u47 47),Z1777,Z3385,Z4094⟩,⟨(R u82 Z901 82),(R u98 Z2160 98),Z3765,(R u82 Z901 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
