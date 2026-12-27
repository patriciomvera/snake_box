import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 4094107701) (lf 129758144512202) (lf 17314234378)) (node (lf 47830836371475) (lf 4094124061) (lf 3178789) (lf 47830836371475)) (node (lf 86441664369572614550798358) (lf 14832738445) (lf 3457393) (lf 86441664369572614550798358)) (node (lf 58827026554891) (lf 119311240331416) (lf 126457662455886) (lf 58827026554891))) (node (node (lf 2885804043) (lf 11437260579666835947558) (lf 64329148424243) (lf 2885804043)) (node (lf 119307280490633) (lf 1548449) (lf 3309875) (lf 119307280490633)) (node (lf 1297054836503805968) (lf 1728595) (lf 3359103) (lf 1297054836503805968)) (node (lf 12684992683) (lf 6241869853) (lf 12684992683) (lf 12684992683))) (node (node (lf 43433863667727) (lf 3825655833) (lf 16443408564) (lf 43433863667727)) (node (lf 32437673615379) (lf 1468229558850879559) (lf 3227973) (lf 32437673615379)) (node (lf 56628003282983) (lf 6241853525) (lf 113259898847256) (lf 56628003282983)) (node (lf 96768768688294) (lf 194620672491619) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 792721505079378056) (lf 32439015923739) (lf 3227907) (lf 792721505079378056)) (node (lf 51131384602653) (lf 58829979639883) (lf 3244381) (lf 51131384602653)) (node (lf 7046897705) (lf 12617996332616565440534) (lf 126454441230366) (lf 7046897705)) (node (lf 32439284441139) (lf 127558852591782) (lf 32439284441139) (lf 32439284441139)))) (node (node (node (lf 1237135) (lf 12685058227) (lf 129207784521898) (lf 1237135)) (node (lf 118208171548823) (lf 12685058205) (lf 3326245) (lf 118208171548823)) (node (lf 88521357615255) (lf 12322848423038629232654) (lf 3424627) (lf 88521357615255)) (node (lf 129204361732267) (lf 12765570287955625000986) (lf 1785946) (lf 129204361732267))) (node (node (lf 95118293082253) (lf 101717107957927) (lf 1666395090623021106) (lf 95118293082253)) (node (lf 7969714099905612644488) (lf 1450145) (lf 3424567) (lf 7969714099905612644488)) (node (lf 10805829777) (lf 50033618214931) (lf 3473791) (lf 10805829777)) (node (lf 15906250925) (lf 121510733389981) (lf 15906250925) (lf 15906250925))) (node (node (lf 96217938927759) (lf 12416639157) (lf 206715971371064) (lf 96217938927759)) (node (lf 50031738740763) (lf 14430052551) (lf 3211591) (lf 50031738740763)) (node (lf 11745435815) (lf 14295916693) (lf 86871887822876) (lf 11745435815)) (node (lf 1450033) (lf 15705358563) (lf 1450033) (lf 1450033))) (node (node (lf 5570256915) (lf 11584834533905444192282) (lf 3350935) (lf 5570256915)) (node (lf 103914386137229) (lf 120410416455883) (lf 3309923) (lf 103914386137229)) (node (lf 12416589993) (lf 118761685926038) (lf 102266795671606) (lf 12416589993)) (node (lf 11289668611578937106450) (lf 7047274537) (lf 11289668611578937106450) (lf 11289668611578937106450)))) (node (node (node (lf 1630359) (lf 12416622741) (lf 7315742765) (lf 1630359)) (node (lf 12282224791) (lf 4228341807) (lf 3375405) (lf 12282224791)) (node (lf 87971601793174) (lf 13893189774) (lf 3375481) (lf 87971601793174)) (node (lf 128654538801323) (lf 120410684874907) (lf 1917034) (lf 128654538801323))) (node (node (lf 112161730035853) (lf 101167352135830) (lf 134156727763122) (lf 112161730035853)) (node (lf 1269787) (lf 1745097) (lf 3359035) (lf 1269787)) (node (lf 10805780625) (lf 133605092925651) (lf 102264245534736) (lf 10805780625)) (node (lf 26941189349415) (lf 6376087639) (lf 26941189349415) (lf 26941189349415))) (node (node (lf 113811198828687) (lf 101717107875993) (lf 208914994790460) (lf 113811198828687)) (node (lf 120409073901723) (lf 15503909063) (lf 3440975) (lf 120409073901723)) (node (lf 12282355879) (lf 14832803989) (lf 1277980) (lf 12282355879)) (node (lf 11879702701) (lf 1612345848116297798) (lf 11879702701) (lf 11879702701))) (node (node (lf 117108525703317) (lf 103366643826842) (lf 3514795) (lf 117108525703317)) (node (lf 8117288054694580748428) (lf 119860593524939) (lf 3424615) (lf 8117288054694580748428)) (node (lf 15637749897) (lf 5973401685) (lf 126456051843126) (lf 15637749897)) (node (lf 133602945179827) (lf 15638003880) (lf 133602945179827) (lf 133602945179827)))) (node (node (node (lf 11342651529) (lf 9002857885867424759956) (lf 15906472108) (lf 11342651529)) (node (lf 1253401) (lf 4228243487) (lf 3457327) (lf 1253401)) (node (lf 1318945) (lf 647241) (lf 3219847) (lf 1318945)) (node (lf 4094009387) (lf 120410617757850) (lf 4094009387) (lf 4094009387))) (node (node (lf 43432789811215) (lf 31339772813337) (lf 958549) (lf 43432789811215)) (node (lf 50029859676187) (lf 47834058006599) (lf 3522875) (lf 50029859676187)) (node (lf 1482925) (lf 133055269994707) (lf 126453501706256) (lf 1482925)) (node (lf 11142112670088899674126) (lf 6376054815) (lf 11142112670088899674126) (lf 11142112670088899674126))) (node (node (lf 97316510998665) (lf 1531963) (lf 25636356158) (lf 97316510998665)) (node (lf 33537319477275) (lf 15638012103) (lf 3490135) (lf 33537319477275)) (node (lf 1035927981531660455) (lf 52232641372183) (lf 113260301500446) (lf 1035927981531660455)) (node (lf 11879686289) (lf 127008828350631) (lf 11879686289) (lf 11879686289))) (node (node (lf 30238650343447) (lf 33539064504349) (lf 3408159) (lf 30238650343447)) (node (lf 1302559) (lf 761933) (lf 3457387) (lf 1302559)) (node (lf 58827026571307) (lf 5973286937) (lf 1523770) (lf 58827026571307)) (node (lf 133053122248883) (lf 1630362445917470762) (lf 133053122248883) (lf 133053122248883))))) (node (node (node (node (lf 1171593) (lf 7852204085) (lf 129758144512170) (lf 1171593)) (node (lf 47832447049751) (lf 12685107381) (lf 3195173) (lf 47832447049751)) (node (lf 86441664369572614550798350) (lf 1695823) (lf 3482023) (lf 86441664369572614550798350)) (node (lf 10994736874783114616842) (lf 1794139) (lf 128656685744206) (lf 10994736874783114616842))) (node (node (lf 2885902347) (lf 11437260579666835947542) (lf 1666395641519816786) (lf 2885902347)) (node (lf 119309428007061) (lf 12416589985) (lf 3424565) (lf 119309428007061)) (node (lf 10805829789) (lf 50033618231379) (lf 3383707) (lf 10805829789)) (node (lf 11611234445) (lf 6241820701) (lf 11611234445) (lf 11611234445))) (node (node (lf 10671497359) (lf 3825639449) (lf 7047159865) (lf 10671497359)) (node (lf 50029859659795) (lf 118211393167559) (lf 3293509) (lf 50029859659795)) (node (lf 56628540153895) (lf 14564368595) (lf 119856968712216) (lf 56628540153895)) (node (lf 96768768688270) (lf 194621209362531) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 792721505079361672) (lf 11584834534455804051498) (lf 3260675) (lf 792721505079361672)) (node (lf 121506840682651) (lf 50033081278475) (lf 3318163) (lf 121506840682651)) (node (lf 11879653543) (lf 119311441748167) (lf 128653464518686) (lf 11879653543)) (node (lf 63225878454323) (lf 127008761233574) (lf 63225878454323) (lf 63225878454323)))) (node (node (node (lf 1368207) (lf 12148170901) (lf 1941613) (lf 1368207)) (node (lf 12282175639) (lf 12684992669) (lf 3211559) (lf 12282175639)) (node (lf 88521357615247) (lf 13893189830) (lf 3473779) (lf 88521357615247)) (node (lf 129205167038635) (lf 12765570287955624935450) (lf 126458467762266) (lf 129205167038635))) (node (node (lf 112710479126669) (lf 101717107957911) (lf 133605898215603) (lf 112710479126669)) (node (lf 7969822190145161576596) (lf 103366442483872) (lf 3473719) (lf 7969822190145161576596)) (node (lf 88521223381137) (lf 63227757748243) (lf 3506559) (lf 88521223381137)) (node (lf 12684992653) (lf 121510666338508) (lf 12684992653) (lf 12684992653))) (node (node (lf 11745353871) (lf 101717107974297) (lf 206715166064696) (lf 11745353871)) (node (lf 102815008792731) (lf 127008023109831) (lf 3342663) (lf 102815008792731)) (node (lf 127005338443943) (lf 14832836821) (lf 102265050841116) (lf 127005338443943)) (node (lf 3288719405) (lf 16242229475) (lf 3288719405) (lf 3288719405))) (node (node (lf 5570453523) (lf 103916399648939) (lf 3416479) (lf 5570453523)) (node (lf 121506572181645) (lf 129206509478091) (lf 3342691) (lf 121506572181645)) (node (lf 11879653513) (lf 118761685827734) (lf 113261912113206) (lf 11879653513)) (node (lf 11289920813158069854226) (lf 860233) (lf 11289920813158069854226) (lf 11289920813158069854226)))) (node (node (node (lf 1630375) (lf 16443187381) (lf 893005) (lf 1630375)) (node (lf 14429708439) (lf 4228341791) (lf 3359023) (lf 14429708439)) (node (lf 87971601793166) (lf 13893157006) (lf 3424633) (lf 87971601793166)) (node (lf 128655344107691) (lf 120960977617098) (lf 1982578) (lf 128655344107691))) (node (node (lf 1171471) (lf 101167352037526) (lf 133605831098546) (lf 1171471)) (node (lf 17044376608787) (lf 1745101) (lf 3391803) (lf 17044376608787)) (node (lf 160532187676712) (lf 133605361361107) (lf 113259361976336) (lf 160532187676712)) (node (lf 26941189349391) (lf 6376087631) (lf 26941189349391) (lf 26941189349391))) (node (node (lf 927837191354318991) (lf 12416622745) (lf 208914994659388) (lf 927837191354318991)) (node (lf 102265185861787) (lf 5973286983) (lf 3342675) (lf 102265185861787)) (node (lf 127005875364007) (lf 52232775721043) (lf 95668115193886) (lf 127005875364007)) (node (lf 11879702697) (lf 1612345848116297766) (lf 11879702697) (lf 11879702697))) (node (node (lf 117110136316053) (lf 103366643761306) (lf 3547567) (lf 117110136316053)) (node (lf 8117414157133615939732) (lf 128656686547147) (lf 3457383) (lf 8117414157133615939732)) (node (lf 8560118009301034123400) (lf 5973401673) (lf 128655075131446) (lf 8560118009301034123400)) (node (lf 133603213615283) (lf 1925227) (lf 133603213615283) (lf 133603213615283)))) (node (node (node (lf 92919001391241) (lf 1499191) (lf 860209) (lf 92919001391241)) (node (lf 48930482233367) (lf 12685090977) (lf 3522863) (lf 48930482233367)) (node (lf 18144022470681) (lf 647185) (lf 3375485) (lf 18144022470681)) (node (lf 4094042157) (lf 1810525) (lf 4094042157) (lf 4094042157))) (node (node (lf 43433863553039) (lf 3825655861) (lf 958517) (lf 43433863553039)) (node (lf 32437539397651) (lf 56630687899719) (lf 3350935) (lf 32437539397651)) (node (lf 12081004712) (lf 133055538430163) (lf 128652524994576) (lf 12081004712)) (node (lf 11142112670088899641358) (lf 6375989279) (lf 11142112670088899641358) (lf 11142112670088899641358))) (node (node (lf 6493974569610265067656) (lf 33539064487979) (lf 3162371) (lf 6493974569610265067656)) (node (lf 51129505521691) (lf 15638143177) (lf 3359067) (lf 51129505521691)) (node (lf 1384489) (lf 12617996333166656897094) (lf 117658348077086) (lf 1384489)) (node (lf 11879653521) (lf 127558852821190) (lf 11879653521) (lf 11879653521))) (node (node (lf 47830836387863) (lf 4094124085) (lf 3490079) (lf 47830836387863)) (node (lf 18144022454295) (lf 14832738507) (lf 3539307) (lf 18144022454295)) (node (lf 58827831877675) (lf 119311441764505) (lf 126456320278586) (lf 58827831877675)) (node (lf 133053390684339) (lf 1630362445917274154) (lf 133053390684339) (lf 133053390684339))))) (node (node (node (node (lf 1368201) (lf 93091568025198314593337364) (lf 129758144315562) (lf 1368201)) (node (lf 10671562903) (lf 12685107373) (lf 3260709) (lf 10671562903)) (node (lf 86441664369572614550765582) (lf 5302214671) (lf 3359091) (lf 86441664369572614550765582)) (node (lf 10994736881380184383498) (lf 51133398278171) (lf 133054732320846) (lf 10994736881380184383498))) (node (node (lf 5033385995) (lf 11437260579666835849238) (lf 1666395641519816754) (lf 5033385995)) (node (lf 119309428007049) (lf 1515697) (lf 3359031) (lf 119309428007049)) (node (lf 88521357598865) (lf 63227757764691) (lf 3408255) (lf 88521357598865)) (node (lf 15906218155) (lf 12839352759550854397980) (lf 15906218155) (lf 15906218155))) (node (node (lf 11745239183) (lf 3825541145) (lf 206715971502168) (lf 11745239183)) (node (lf 32437673615371) (lf 127007486189767) (lf 3342661) (lf 32437673615371)) (node (lf 56628540203047) (lf 14832804051) (lf 1245208) (lf 56628540203047)) (node (lf 96768768655502) (lf 194621209395299) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 5570224147) (lf 11584834534455804051482) (lf 3293443) (lf 5570224147)) (node (lf 103914386186389) (lf 12175328513094859710474) (lf 3514795) (lf 103914386186389)) (node (lf 12416524455) (lf 119311441649815) (lf 100067235512366) (lf 12416524455)) (node (lf 32439284424723) (lf 1908841) (lf 32439284424723) (lf 32439284424723)))) (node (node (node (lf 1630351) (lf 16443154611) (lf 893035) (lf 1630351)) (node (lf 14429659287) (lf 851282596235411612) (lf 3244331) (lf 14429659287)) (node (lf 88521357582479) (lf 113813011087502) (lf 3539315) (lf 88521357582479)) (node (lf 129205167055019) (lf 12765570287405265141786) (lf 128657491050586) (lf 129205167055019))) (node (node (lf 112711552868493) (lf 100617327796375) (lf 134156727894226) (lf 112711552868493)) (node (lf 7969822190145161576584) (lf 178126521466952) (lf 3522871) (lf 7969822190145161576584)) (node (lf 10805813401) (lf 12470512453668838203410) (lf 3539327) (lf 10805813401)) (node (lf 15906349229) (lf 121510666338460) (lf 15906349229) (lf 15906349229))) (node (node (lf 13892837519) (lf 12416639145) (lf 7852630077) (lf 13892837519)) (node (lf 120407194837147) (lf 14430101703) (lf 3162443) (lf 120407194837147)) (node (lf 12282306727) (lf 16443449557) (lf 113260167282716) (lf 12282306727)) (node (lf 3288719401) (lf 16242262243) (lf 3288719401) (lf 3288719401))) (node (node (lf 1220629) (lf 103916399583387) (lf 3449251) (lf 1220629)) (node (lf 121508719730837) (lf 129207314784459) (lf 3359079) (lf 121508719730837)) (node (lf 15637815465) (lf 118211594469526) (lf 119858981978166) (lf 15637815465)) (node (lf 11289920815357093109778) (lf 860201) (lf 11289920815357093109778) (lf 11289920815357093109778)))) (node (node (node (lf 891803995751956616) (lf 12685058197) (lf 892973) (lf 891803995751956616)) (node (lf 118209782210711) (lf 4228309039) (lf 3408175) (lf 118209782210711)) (node (lf 87971601760398) (lf 113813011087502) (lf 3449251) (lf 87971601760398)) (node (lf 1417261) (lf 120960977617050) (lf 128658296356966) (lf 1417261))) (node (node (lf 25839664226315) (lf 100617260679318) (lf 2007157) (lf 25839664226315)) (node (lf 17044376608779) (lf 14228750536) (lf 3440955) (lf 17044376608779)) (node (lf 1417385) (lf 133605361377491) (lf 119856431841296) (lf 1417385)) (node (lf 25841409253391) (lf 6376087583) (lf 25841409253391) (lf 25841409253391))) (node (node (lf 1140973581) (lf 12416524441) (lf 208914457788476) (lf 1140973581)) (node (lf 119859250970779) (lf 729161) (lf 3359063) (lf 119859250970779)) (node (lf 15503581351) (lf 52232775720983) (lf 100066161770526) (lf 15503581351)) (node (lf 97318524493969) (lf 1612345848116068390) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 116560313417877) (lf 102816283967642) (lf 3383707) (lf 116560313417877)) (node (lf 8117414157133615939724) (lf 630859) (lf 3359083) (lf 8117414157133615939724)) (node (lf 1400875) (lf 5973401625) (lf 113262180548666) (lf 1400875)) (node (lf 133603213631667) (lf 59930564976683) (lf 133603213631667) (lf 133603213631667)))) (node (node (node (lf 110511187435657) (lf 31339772796951) (lf 202317388120112) (lf 110511187435657)) (node (lf 84628054252200188107210772) (lf 1548473) (lf 3162419) (lf 84628054252200188107210772)) (node (lf 18144022470673) (lf 630801) (lf 3391869) (lf 18144022470673)) (node (lf 90673421238059478307651596) (lf 6241869909) (lf 90673421238059478307651596) (lf 90673421238059478307651596))) (node (node (lf 25840603750411) (lf 31339772715033) (lf 134706483601589) (lf 25840603750411)) (node (lf 32437539397643) (lf 56630687948871) (lf 3547567) (lf 32437539397643)) (node (lf 1368103) (lf 5973385299) (lf 86871619387416) (lf 1368103)) (node (lf 11142112669538808283150) (lf 1859683) (lf 11142112669538808283150) (lf 11142112669538808283150))) (node (node (lf 720655664502898824) (lf 33539064487963) (lf 3187075) (lf 720655664502898824)) (node (lf 51129237069845) (lf 15638012041) (lf 3391835) (lf 51129237069845)) (node (lf 3825541159) (lf 12617996333166656897046) (lf 119857371365406) (lf 3825541159)) (node (lf 797232803100295312) (lf 127558852821158) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 47832447000599) (lf 33539064438813) (lf 3522847) (lf 47832447000599)) (node (lf 18144022454287) (lf 15906480331) (lf 3285391) (lf 18144022454287)) (node (lf 32438747488267) (lf 119311441666201) (lf 119860592590926) (lf 32438747488267)) (node (lf 1482805) (lf 1630361895557480490) (lf 1482805) (lf 1482805))))) (node (node (node (node (lf 1630345) (lf 12416622771) (lf 1062978719843958954) (lf 1630345)) (node (lf 100615985504407) (lf 12685107357) (lf 3309861) (lf 100615985504407)) (node (lf 86441664369572064459407374) (lf 43435743043599) (lf 3391859) (lf 86441664369572064459407374)) (node (lf 102816082665643) (lf 12765570287955625001034) (lf 1753174) (lf 102816082665643))) (node (node (lf 5033517067) (lf 11437260579116744491030) (lf 1666395641519685682) (lf 5033517067)) (node (lf 6789122479188201341064) (lf 1515681) (lf 3408183) (lf 6789122479188201341064)) (node (lf 10805829785) (lf 63228026216531) (lf 3441023) (lf 10805829785)) (node (lf 11879686285) (lf 121510733455517) (lf 11879686285) (lf 11879686285))) (node (node (lf 13892722831) (lf 11511025036863824265240) (lf 206715971502136) (lf 13892722831)) (node (lf 50029859659787) (lf 127008023060679) (lf 3162439) (lf 50029859659787)) (node (lf 1324114368627277863) (lf 16443416787) (lf 126454038577176) (lf 1324114368627277863)) (node (lf 96218677297294) (lf 133606435250403) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 3422773267) (lf 11584834534455803985946) (lf 3326211) (lf 3422773267)) (node (lf 121506572230805) (lf 12175328519691929477130) (lf 3162467) (lf 121506572230805)) (node (lf 15637749927) (lf 118761685926086) (lf 1425454) (lf 15637749927)) (node (lf 63225878470707) (lf 860263) (lf 63225878470707) (lf 63225878470707)))) (node (node (node (lf 1368215) (lf 12685090997) (lf 7315742765) (lf 1368215)) (node (lf 118209782161559) (lf 4228341815) (lf 3309867) (lf 118209782161559)) (node (lf 87421577519247) (lf 113813011087502) (lf 3252619) (lf 87421577519247)) (node (lf 102266259734699) (lf 121510733439179) (lf 1884262) (lf 102266259734699))) (node (node (lf 112711552966797) (lf 101167352135846) (lf 134156727894194) (lf 112711552966797)) (node (lf 7969822190145161560200) (lf 1679561) (lf 3211577) (lf 7969822190145161560200)) (node (lf 10805813393) (lf 120410953392339) (lf 86871082516496) (lf 10805813393)) (node (lf 1433647) (lf 121510666272924) (lf 1433647) (lf 1433647))) (node (node (lf 13892968591) (lf 12416639129) (lf 208914994790492) (lf 13892968591)) (node (lf 120409073885339) (lf 15503843527) (lf 3244363) (lf 120409073885339)) (node (lf 127005875314855) (lf 16443482325) (lf 119857237147676) (lf 127005875314855)) (node (lf 3288719377) (lf 1892455) (lf 3288719377) (lf 3288719377))) (node (node (lf 99516339658901) (lf 103366643826858) (lf 3482023) (lf 99516339658901)) (node (lf 6936696433977169445004) (lf 129207314800843) (lf 3408231) (lf 6936696433977169445004)) (node (lf 15637881001) (lf 1777753) (lf 1490998) (lf 15637881001)) (node (lf 102816619602099) (lf 15638249672) (lf 102816619602099) (lf 102816619602099)))) (node (node (node (lf 10268844169) (lf 16443220149) (lf 130307900154029) (lf 10268844169)) (node (lf 14429905047) (lf 4228309023) (lf 3440943) (lf 14429905047)) (node (lf 87421510402190) (lf 647245) (lf 3187075) (lf 87421510402190)) (node (lf 3288703019) (lf 120960977551514) (lf 3288703019) (lf 3288703019))) (node (node (lf 25840603766799) (lf 1515577) (lf 958579) (lf 25840603766799)) (node (lf 32437673631771) (lf 1630279) (lf 3473723) (lf 32437673631771)) (node (lf 1482921) (lf 119861130461395) (lf 1179664) (lf 1482921)) (node (lf 11142112670088899674150) (lf 6376054863) (lf 11142112670088899674150) (lf 11142112670088899674150))) (node (node (lf 2214731791) (lf 833265998702641304) (lf 778303) (lf 2214731791)) (node (lf 1286173) (lf 14564270279) (lf 3424599) (lf 1286173)) (node (lf 15503646887) (lf 52232641470487) (lf 102265185058846) (lf 15503646887)) (node (lf 11879702673) (lf 1612345298024710182) (lf 11879702673) (lf 11879702673))) (node (node (lf 1237015) (lf 1548349) (lf 3522841) (lf 1237015)) (node (lf 8117414157133615890572) (lf 6241755211) (lf 3391851) (lf 8117414157133615890572)) (node (lf 32438747504683) (lf 5973385241) (lf 119859250413626) (lf 32438747504683)) (node (lf 102266796671155) (lf 1630362445917470794) (lf 102266796671155) (lf 102266796671155)))) (node (node (node (lf 1812062219) (lf 30239992635415) (lf 1990771) (lf 1812062219)) (node (lf 101715094446217) (lf 1548465) (lf 3277107) (lf 101715094446217)) (node (lf 18144022437905) (lf 598033) (lf 3416479) (lf 18144022437905)) (node (lf 11879686315) (lf 6241869901) (lf 11879686315) (lf 11879686315))) (node (node (lf 43432789794827) (lf 3825655849) (lf 16443654356) (lf 43432789794827)) (node (lf 50031738724379) (lf 1468220762757857351) (lf 3178821) (lf 50031738724379)) (node (lf 30239724216359) (lf 6241820755) (lf 100065759117336) (lf 30239724216359)) (node (lf 97318524510375) (lf 63229100089443) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 792721505079378060) (lf 33539064422427) (lf 3195139) (lf 792721505079378060)) (node (lf 51131384569883) (lf 1663051) (lf 3490139) (lf 51131384569883)) (node (lf 3825606697) (lf 12617996333166656798742) (lf 1294366) (lf 3825606697)) (node (lf 1466419) (lf 1044962122311188646) (lf 1466419) (lf 1466419))) (node (node (lf 30238650327059) (lf 4094124077) (lf 3277089) (lf 30238650327059)) (node (lf 17044242358287) (lf 15906611405) (lf 3375473) (lf 17044242358287)) (node (lf 58827831894059) (lf 119311374647496) (lf 1687630) (lf 58827831894059)) (node (lf 3825639475) (lf 129207851638955) (lf 3825639475) (lf 3825639475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x165e29b81cf0acd 0x13b22ccc0370371 0x145424b44ed8a46 0x16761f3858e8b37) (w 0xc4a289c5150a25 0x3242bc459f8012 0x168e1e383da8b43 0x124a2d2c37d0569)) (q (w 0xf9c22244938a46 0x162c064857a8b4f 0x16ae29584588b53 0x16be23d85ad88e2) (w 0x148422c45b1820a 0x16ce288852188ea 0x14422dac5230a21 0x148c25845b789da))) (q (q (w 0x130c27184868963 0x11222dcc2ad0266 0x11bc27945bb8b66 0x169a2dfc3d70b7b) (w 0x16d425245c18b66 0x16d61778392894b 0xfc22d9c5b3088d 0xcd41c945c382ce)) (q (w 0x171e2cf836c8b8b 0x11f22e4c2eb0621 0x11c189447d88e6 0x17360c681c68b97) (w 0x8ca2e7c145036d 0x174e04585d182a2 0x9ba2eac00b0625 0xadc18945d783ea)))) (q (q (q (w 0x176e03b82308bb3 0x16222eec08d06d5 0x40a2efc5870762 0xed42af45e18192) (w 0x5fc0dc45e38b12 0x127628b849c8bcb 0x7ae09981eb0902 0x11022f3c095022d)) (q (w 0x9ec22845e98426 0xfb420e45eb8876 0xa9c08a45ed839a 0x138428784c08bdf) (w 0xf721d2c3a5055a 0x22408a44c182a6 0x17c6028811289c3 0x136a236c46d0951))) (q (q (w 0x147c25944db8a46 0x116223cc4790be7 0xdec2d245278a4e 0x17d623784988b4b) (w 0x146a2fbc3b70b0d 0x1442b344938926 0x145426b45f98afe 0x135629184d489af)) (q (w 0x140c29445fb8a22 0x6ec24cc4590932 0x126e239849a8bfb 0x11ea2ffc51f0a39) (w 0x74409d447188e2 0x180625f82ac88f7 0x11a609984690911 0x1012244c3b90abd))))) (q (q (q (q (w 0x17cc2534603831a 0x181e1e384028c0b 0xc4a26ec51f09b9 0xb0c18946098596) (w 0x12a62cd84a88c17 0x8541a880ed00e9 0x8561f383d481db 0x158a1a8c4890b0d)) (q (w 0xefc2c84489877e 0x154405c85888b37 0x14ae272852a8c1b 0x183e14181ef04dd) (w 0x1622280c46f0a01 0x1012308c5510742 0x1122309c1a1035a 0x148c27a4615886e))) (q (q (w 0xc4a30bc51109eb 0x5fc1334619859e 0x15e42a8861b8502 0x115c05880d1019a) (w 0x4d409c82568c3b 0xb7c190839884af 0x142628a85088c3f 0xc4a291c5230a09)) (q (w 0x13c1894621859a 0x52312c2cd0c47 0x5142c54627859a 0x147c253458b8ada) (w 0x144422546298a0e 0x18b600883128c57 0x18be2bf83b30b11 0x1204318c51708b5)))) (q (q (q (w 0x141a319c1330002 0x148c28846358a3e 0x11241aa82228c6f 0x11d42358511094e) (w 0xd5622b85050a0e 0xd4c11184a50891 0x115c1aa842706ae 0xd56120854486a7)) (q (w 0xf5c283851f09dd 0xd5e1ab83590852 0xd6622e845b0001 0x45a22dc437084d) (w 0x1814113445d8c5a 0x11d60cf819288d7 0x1296259851f0929 0x9a2253c2410a79))) (q (q (w 0x6f2277c45703ce 0x11cc25c4505828a 0x12c6258851a88e7 0x12aa25cc04d0229) (w 0x102c201446f88de 0x90409385448957 0x181617783148a0f 0x15fc316c2ef0621)) (q (w 0x88431484268c73 0xd4e21b83528c53 0x17dc2ef82ef0afd 0x18f61f3844a8c77) (w 0x18fe2bf83bb0abd 0x71a320c5e305de 0x189a321c13d02ea 0x15fa0b5c16302d6)))))) (q (q (q (q (q (w 0x115c28245f78bee 0x13e628184f88a0b 0x11bc2794503896e 0xfec281826688df) (w 0x13de28f84f689e7 0x18ba281c47304c5 0x145c2664627809a 0x19161778398899b)) (q (w 0x45a323c40d08a9 0xe62324c04d001e 0x1454278464b866a 0x1936009836c89e3) (w 0xd2c15a464f801e 0x194e02883108ca3 0xdb232ac2d706d1 0x12a40db4657859a))) (q (q (w 0x112431b84268cb3 0x16dc1e94637886e 0xd1415a45b78c7a 0x196e1ba84488c7b) (w 0x11be1ea846f0449 0xc3232ec4f907f5 0x124c22a465f8012 0x115c0bf840d0372)) (q (w 0x198602883148927 0xab40008631097d 0x7840f28632897f 0x198e10b84408c63) (w 0x9ca332c1f50469 0x19641134667850a 0xeba32cc14508ae 0xda21d6c3ad0566)))) (q (q (q (w 0x16942ee43af866a 0x19a61a7842c8bbb 0xdb2335c2ef0615 0xbec1ca46558caa) (w 0x10dc2dd466d8732 0x19c626e85248cdf 0xfda1c3c459070e 0xa4c0804673881a)) (q (w 0xc8c25f46758192 0x2dc08043238652 0xb2c1b646778526 0x19ee17483108cf3) (w 0x1362187c033061d 0x14ae1af84590a56 0x116233ac5af0ce9 0x944119467d8a4a))) (q (q (w 0x147c2924251829a 0x113c28ec4590a3a 0x131626282ac8a4b 0x114233fc017014d) (w 0xa5c2b246818a36 0x1a0e00983dc8acb 0x16b426f468587b6 0x14a629484588b5b)) (q (w 0x14aa26cc4e509b1 0x14b2295c083052e 0x1a1e22c826908e6 0x14b4256c4bd0959) (w 0xda2344c4590446 0xc2a345c3670022 0x197a346c311001a 0x99232bc657059a))))) (q (q (q (q (w 0x12b4113465f8502 0x10cc10684408d1f 0x3c1184691885a 0xf1c3484693845e) (w 0x1a5e04181008d2b 0xf8a1e8c3e707a1 0x170c1f14699859e 0x147c33e45c387b6)) (q (w 0x147e13384b38966 0x1a6e16785d507c5 0xe2a34ec0c904d1 0x130c156469f8192) (w 0x130e1768392855b 0x137a350c3bd0859 0x20c11144df89ca 0x444004811289cb))) (q (q (w 0xc4a352c0cb0d47 0xbc420046a7809a 0x12ce259826485e3 0x1a322a9c5650aa5) (w 0x19c41c4456585de 0xa1c138467188b2 0x1aae09e83d28d53 0x40a1adc5fb06b5)) (q (w 0x189c2f145fb8072 0xd3e1a786628c4f 0x18fa128c08b04a1 0xa5c34b46638a0e) (w 0x119623280008d2f 0x2233c4670001 0x1184000445f88be 0x6231800088c3)))) (q (q (q (w 0x4ca231c4810265 0x121409944818906 0x4ce24381328907 0x8120cec4910339) (w 0x14b422c42058946 0x81628a820488b3 0x139a23bc4bd08ed 0x145c26344858a2e)) (q (w 0x117e28c845e890f 0x1182240c5190901 0x13f400044618a1e 0x120e27e84828003) (w 0xab2232c4e308c9 0x12ec23342ad89c6 0x12461dc869688cf 0x14aa251c2910c35))) (q (q (w 0xd6c2d344bb8772 0x12f605f865e86b7 0x64216ac2d50b71 0x131e13a82710342) (w 0x19a2250c4650941 0xd1c21944e3868a 0xae425f4347885e 0x12fe19086a08573)) (q (w 0x139e13a82850321 0x10c227ec46709a5 0xc841ca450f8642 0xdb228ac35d0162) (w 0x11c4080451785a2 0x136c1c445198b56 0x12f4210838889b7 0x69420c442188a6))))))) (q (q (q (q (q (q (w 0x1004296c4090a57 0x176e0ef85da8c37 0x19ca32fc0430229 0x10dc1df85a70c2e) (w 0x105420985b88c2f 0x119c26582c08cd3 0x1a86177861a8d2f 0x10861d080bf0841)) (q (w 0xe1a356c00d06d9 0x2241b4438785c2 0x1ac6206844e8d5f 0xe221b3c33b06cd) (w 0x1002359c0b10642 0x10c08946b5878e 0xb44046836c8d6f 0x1aee04b85168d73))) (q (q (w 0x1ac235ec2b706d5 0x10d421746b1886e 0xf8c16c83dc8d7f 0x1ad417d82f08d83) (w 0xb441b542f1878e 0x9cc10481f88d87 0xb1c1b346c584ea 0xbcc1cb43678562)) (q (w 0x1b260fa822e8d8f 0xad235fc3bd0d7d 0x14aa1d4c3a9074e 0x14ae200840905fe) (w 0x7ea365c0930d85 0x1b3611a8233040e 0x63a367c09102ae 0x1b462008409082e)))) (q (q (q (w 0xe4a369c0970d85 0x7e413743938672 0x149c28484228dab 0x1b6600d80ac8daf) (w 0x1b6e0fa818b04dd 0x1a4a36ec02900b5 0xa0421046df83ea 0x14ac15983928843)) (q (w 0xd0c2da43938d42 0x6960d2818e8b6b 0x167e166859f06d5 0xb9630084cd05c9) (w 0xe5a1c9c2ef0725 0xd2c2da44cd8752 0x175616585d48b6b 0x170a370c43708a5))) (q (q (w 0x50c1e946e385b6 0x20c08243e987d2 0x7ae0ff81ea8dcb 0xf82373c0330625) (w 0xacc1bf46e987ca 0x8240fb437f855e 0x1bb616f83148dd7 0x7a231ec2fb0c79)) (q (w 0x17541f141e9893e 0xd0c19d449f8596 0x1b8e37183da8bab 0x8ba377c32706b9) (w 0xef41e946f183be 0xb6c0b683f08de7 0x10ec21c86688deb 0x170e1e385c28def))))) (q (q (q (q (w 0x71237cc18d04e9 0x5d40e146fb83ae 0xfac1f686688dfb 0x30406284668dff) (w 0x9cc10482748e03 0x1c1606782728e07 0xd361a683430859 0xd32383c0450389)) (q (w 0x11d40e34709878e 0x1441894475838a 0x1c360f9826e8e17 0x14b635a83c70a59) (w 0x1c2434282db0569 0x341b546b5878e 0x12fe25f86728e13 0x4ea0a5c14b0381))) (q (q (w 0xad2387c25304aa 0x12c432342c5858a 0x172a258c2810946 0xd2c1ca45cb859a) (w 0x4f40dd4711856a 0x1c5627883d28e27 0xdaa389c49b0e25 0x171c1a84717801e)) (q (w 0xd4431f82cd0c7e 0x18fc1c8830a8b8f 0x171c1a883630bc6 0x178c32083968e33) (w 0xd441b186e28c83 0xb7c30b471b8b8e 0xdbc2c9863f0616 0x1c6c2c7859106c6)))) (q (q (q (w 0x178c2e38335079a 0xc2e38c864106a2 0xc2c1a8859f0c7d 0xe3c346863e8617) (w 0xc2e2f185c70616 0x12429b831b0bf1 0x12c1854351835e 0x171e15481c4871f)) (q (w 0x17dc04981150c9e 0x8822f1c38f0616 0x13bc25a846d0cc6 0x79c15481c302ea) (w 0x171c09e81510ade 0x4542f183350b26 0x2c406885790126 0xe3c31785f708ae))) (q (q (w 0xc6c2bf45e38616 0x4a431fc5370c2f 0xe3c2f181130c83 0x1bf427745e38616) (w 0x17541b546fd8552 0x34404985de8e33 0x15e418581150226 0x1c7631085de8e37)) (q (w 0x71238fc5e3071e 0x1c7c06882a90c92 0xe3c18585790e36 0x18ec23a471f8bc6) (w 0x24c008800f0cc2 0x178c38f82590616 0xd5c2354721871e 0x115c0f383bf0dfa)))))) (q (q (q (q (q (w 0x10b410681f686af 0xd5c235c5930866 0x16441e4864f0b0e 0x15bc33082ef0722) (w 0x5540a880130b1e 0x45405885c7027a 0xe3c1858721022e 0xd5e38f82590bc6)) (q (w 0x1c72330c2b30701 0xd5e1c785e306ae 0x4521c7c41108a1 0x17dc18584118126) (w 0x1bf618d85368bc7 0x834219471d8252 0x10ca106c335085a 0x83619a820d03ee))) (q (q (w 0x1852388c66d0e21 0xa8413946158cc6 0x1c860a982328e3f 0x452391c0510c41) (w 0x177c18580930c4e 0x1c9602686188c4f 0x79c393c2350add 0x1294131472983be)) (q (w 0xd5c2cb44a58372 0x17dc04981108e57 0x10c395472d8616 0x1c9a395c30b0bc6) (w 0x17cc13484ef03be 0x5fc39581b9092a 0xcc1ab856708ae 0x2c06885790162)))) (q (q (q (w 0x341b683350b26 0xc2c2f1872d021e 0x1002134c5f70c4e 0xef40d2c409034a) (w 0x99425a85090852 0x1b342b781e70502 0xcd42c982690b22 0x341b683210722)) (q (w 0x43c2bc85510016 0x1cb405880d1019a 0xd5c22b85f70bc6 0xc2a087c30b0c4e) (w 0xc52134c10f009a 0xbbc13481150022 0x9a6087830b0c4e 0x454008830d021d))) (q (q (w 0x197425b430d8616 0xc3416f861d081a 0x189c089871b02fe 0x164418583570ace) (w 0xc2c087804d04d2 0x9a615b83d6821f 0x43c18581290b2d 0x18d4213430d86ae)) (q (w 0xe4624d81b6862b 0xc4a200c1e70441 0xb2c1f0436386c6 0xb6c16c836a896f) (w 0x15fc38e810e85b3 0x1542277c30b0c42 0x43c18582810246 0x187621b84248bc7))))) (q (q (q (q (w 0x115c13184b50a12 0x178c1ab856702fe 0x12d40058728896b 0xc2c08784ef021a) (w 0x10a225ac58f077e 0x13dc31a83fd0c3e 0x187e1df8505092a 0x15bc30f81750d89)) (q (w 0x43c277810b0066 0x164c1ab85670616 0xa6c119461f8c5e 0x187c08582730016) (w 0xc2c08684b50af2 0x164c2c784ef021e 0x1b8422684488c4f 0xdac11b839b06de))) (q (q (w 0xb7c0068233072e 0x6f41fe83f9027a 0x144428d862702ea 0x142c291849b09f2) (w 0x115c30f84290a1a 0xd5c2b3810b0066 0xc2c08686ad0642 0x163c1df84ef021e)) (q (w 0x18bc2c984b50af2 0x11340ef84c6889b 0xd5c2c984b50af2 0xc2c08784ef0216) (w 0x14ac1cb444d87e6 0x125c2898614896b 0x15bc1b784978a0a 0x2c006823506d6)))) (q (q (q (w 0xcc0ef827502ea 0x163c1ab85670216 0x43435683350b26 0x18bc277810f0616) (w 0xcc24b856e84eb 0x164c2c783570ace 0xc2c08686ad066a 0xdbc31784ef021e)) (q (w 0x8cc11b8636892f 0x341b5836f092e 0x164c19081750016 0xc2c08686ad066a) (w 0x9d431784ef021e 0x146c2558450892f 0xc8421b84270a46 0x9dc13a83cb0b26))) (q (q (w 0x11342c8849704e6 0x18bc08686ad066a 0xc2c08784ef0216 0xe5c17f840684eb) (w 0x198c314440785da 0x43c22b814503ce 0x1b32226c3570ace 0x10dc22644978016)) (q (w 0x9d42bc84970ade 0xcd42c983210b1e 0x43c185810d0d5a 0x1af213ac62f09de) (w 0x341f1444d86de 0xb1c38844978016 0x1292255c36d06d2 0x49c1c044a588ae)))))))) (q (q (q (q (q (q (q (w 0x2c19783e105b2 0x42c25586c3001a 0x13bc08682750c5e 0xfba13ac10f0616) (w 0xdbc1b542d985b2 0x141615082708957 0x9d2285c2a70461 0x9d618584ef009a)) (q (w 0xf8a277c3570acd 0x18ec188450d8022 0x17da30ac2750bee 0x17da30fc2750c32) (w 0xe5a313c2750622 0xcc08584930736 0x177c087830b0c4e 0x178c18684ef04ea))) (q (q (w 0x99c06e86468217 0x11dc239851b013a 0xb7c1fd84fb09ea 0x115c0bf840d0216) (w 0x1f42f184ef0232 0xdd4087830b0a0e 0xd4a04ec2750b0e 0x5142db40dd83ce)) (q (w 0xef41e3858f0b3a 0x43c185850709de 0x42c36886a08217 0x164431d80dd0b26) (w 0x15142838375013a 0xc2c09181270aa2 0x177c2fb810f06ae 0x15bc12c82750b0e)))) (q (q (q (w 0x9d402685f6813b 0x18ec31380dd8616 0x13bc13a817f0b22 0x43c086850a8217) (w 0x24408b410d8616 0x17cc13380b1021a 0x12940dc81df092a 0x178c18684ef08ae)) (q (w 0x436085830b013a 0x43608680330c4d 0x6dc131813d0de1 0x13ec1a9c49b08e6) (w 0x115c153840d07f6 0x178c18684ef021e 0x164416f810b013a 0x17dc2ef810d05de))) (q (q (w 0x244119409d84ea 0x3442fb86490217 0x177c04e85790616 0xd1419c410d84ea) (w 0x8ac026811688af 0x177c18580d10bee 0xa6c138422b84ea 0x344087810d0456)) (q (w 0x177c04e85790616 0x344273410d84ea 0x8ac135871e8457 0x37430a810f06ae) (w 0xc2c04e857901a2 0x163a087c2750bbe 0x77c0ba86590c3e 0x1dc087827104e6))))) (q (q (q (q (w 0x4342b780dd022e 0xc3404e857901a2 0x13bc13a85df0616 0x3760a2858e813b) (w 0xa3c0f0827b04c5 0x43e2068450821b 0x45e20182fd0811 0xee01d80410a5d)) (q (w 0xec2ac80370a65 0xa6414a85548077 0x9d602085b08457 0x18a06ec0dd0add) (w 0x140c22c429b8056 0xc2e0e9847a85fb 0xc36042804b0229 0xd5e0e1800b0381))) (q (q (w 0x1562115c22b0aa5 0xd1c2f444098636 0xf1c1ee4477885e 0x83e107826e88f7) (w 0x124e0b481650381 0x83a092c1250cbd 0xb4031420f840e 0x159c1488578805b)) (q (w 0x25415381150096 0xf0a24ac28f0ade 0x15e2252c46909d6 0x12c2084495892a) (w 0x193c00987188823 0x1046153841089cf 0xbce1cc866d05e5 0x1ab2277c1510469)))) (q (q (q (w 0x15ba27ac00d0e32 0x161227dc567052a 0xa542b34503886e 0xcec33284fa8a17) (w 0x10441b6836b0686 0x34408a800b001a 0x125415380930222 0xd0e1df85708677)) (q (w 0x15bc208c2970abd 0x44c02584fa892b 0x143e21a850e8a67 0x45400883130c7d) (w 0x154e27d81d70096 0x9b400785ef0555 0x14cc2a98357038a 0x13ee24a84fb0096))) (q (q (w 0x712299c18d06ad 0x161624b855382aa 0x7122dbc1490e0d 0xb522efc009001e) (w 0x66c0af820105f2 0x66e20e8451089e 0xb5609a81930925 0xe2a227c3e70839)) (q (w 0xb6c1f845e385c2 0xfe230ac16f0bef 0xb5c2d1461f82fe 0x1274231462785b6) (w 0x10bc1a38440893b 0xefc2df85288883 0xa3e147856e8b7f 0x161c314c3750a89)))))) (q (q (q (q (q (w 0x7ee0fd822e8c5f 0x18de08a800b0465 0x4ea31dc127010e 0x193e14586498512) (w 0x59e0b681670389 0x1a7a057c06f015d 0xec43774659876a 0x49604281248763)) (q (w 0x17ea277c09709dd 0xed42f045fb8776 0xee61dc86e4876b 0xd4a2f0c0090d59) (w 0xa4c1da43538522 0xee614b83b8876b 0xf4a1c3c3b3070d 0x92409d4663877e))) (q (q (w 0xf52350c24d0d3f 0x2411946bd857a 0xf7436083f08d9b 0x13c204852e8da3) (w 0x71414980450096 0x12042578246808b 0xa3c0a88044848f 0x159a022c2910ace)) (q (w 0x63c20144098522 0x181c0cf818e8903 0xa8c0a8810a895f 0xc6c2fc8091022a) (w 0x11414782910a6e 0x102402281d70812 0x8ba022c2930abe 0x45c20c428f83e2)))) (q (q (q (w 0xec42c341178806 0xa4e2c982918b12 0xa8e14282830275 0x102609c81910c1d) (w 0x11da20cc2450b71 0x53c1e445f983ea 0x183e0fa86c90882 0x4ea18fc31f0cd1)) (q (w 0xf9c22341ef83de 0x1bbe0a481c08dcb 0x1a2a378c3350859 0x2cc2334707866a) (w 0x76c0f740b3816a 0x1c4634980b583b2 0x1942255c00d0955 0x19461b4836d05ae))) (q (q (w 0x1b3238cc3170989 0x6a420146cd8016 0x73c297471b822e 0x1c7e28682328e3b) (w 0x8c4119814f03dd 0x1ca628e86e08e4f 0x114e1c4850f08a5 0x16ac29084df0a36)) (q (w 0x1cae04e87288a1f 0x1112396c1d30295 0x1cbe33486ff06e6 0x4ea398c1e70445) (w 0x194a249c20f0926 0x194e0ba83fb05be 0x15aa399c24d0275 0x153a39ac581028a))))) (q (q (q (q (w 0x5fc279454f816e 0x3242a744f3808a 0x11be0a2846e8a9f 0x100239bc07706d1) (w 0x3242a44401808a 0x47c29b4739817e 0x1cee0ef8692823f 0xe521c8c39108b1)) (q (w 0x194619a866d0ca2 0x89239ec0450a51 0x114259473f8106 0x92436d87328967) (w 0x2c2f74733853a 0x17be0488231046a 0x1d060ae82030265 0xeaa3a1c0410afd))) (q (q (w 0xae07980ef0056 0x157a077c4d90525 0x5142ca47458532 0x16560dd85e50ae6) (w 0x7023a3c40d0c3d 0x10c23a4c26f0452 0x4f4368474b83ea 0x1d3e2fc86de8e9b)) (q (w 0xd5a3a8c09d0a41 0x8ca3a9c18d0e36 0xf0a3aac1570116 0x55434c475789d2) (w 0xf740b386d08eb3 0x8fc11d846887bb 0x1b4400681668eb7 0x1306260815307c6)))) (q (q (q (w 0x18623aec3ff0621 0x9dc155475f808e 0x18d631a867c8ec3 0x40a3b1c4f907f1) (w 0x5440e247658082 0xaa41ab47678d9a 0x1dae09186a28ed3 0x3141ac476d8196)) (q (w 0x10343b1873c8edf 0x10cc1a383368ee3 0x11541fa838a866f 0x17fc26e8452868f) (w 0x114e01981c487eb 0x115604e862f0b75 0x17ea13ec27d08c5 0xbbc0d245af8b5e))) (q (q (w 0x8fc09f82208ee7 0x6f407f82268eeb 0x187c35f84508eef 0x1dbe060876e8d7f) (w 0x9fc09f877988c6 0x1a1c131810d0eee 0x116423984ad0936 0x1fc1ac477b808a)) (q (w 0x1dfe1e283d28efb 0x5dc0be813f0c61 0x1140bf82fc8f03 0x118c24283c085fb) (w 0x1e1601e84648f07 0x1e1e0cf81a90809 0x7aa3c4c17f04c5 0x114133826300ce))))))) (q (q (q (q (q (q (w 0x1c862ef872083d7 0x8ca3c5c0410769 0x1e36082813d00ee 0x7b2057c24b015d) (w 0xadc1f0424b8942 0x1e3e23884908943 0x1012125c0670495 0x41220bc18b082e)) (q (w 0x1e4e03d87918082 0x8ca2fec1450bf9 0x16c422c80770e26 0x1e560ef84b28e27) (w 0x12ca3cbc14f03f5 0xc0402e479983ce 0x1af60a286bc8f37 0x160a3cec1f304e1))) (q (q (w 0xc9c2144583881a 0x1dc112479f83ce 0x1dbc08347a1827a 0x1a760bf869c8f47) (w 0x198a3d2c19f0275 0x4e40ee47a7828a 0x1042ab41dd826e 0x2dc2fd45578aea)) (q (w 0x4b409385510abe 0x4742a845fb8232 0x1e363c681ba8f53 0xaaa114c2290da1) (w 0x1eb609787ab83b2 0x149c28c84d70a29 0x1ebe0ec86dc8a2b 0x1c7a36dc2850db5)))) (q (q (q (w 0xf2a38fc14f078e 0x8ca3d8c1370f2e 0xd34348464d8c9a 0x1eb614587ac869b) (w 0x8ca015c0d50055 0xdaa0a6c097029a 0xb2c21587b38dc6 0x1b3418947b58cf2)) (q (w 0x8d400586208f6f 0x1b6c35086de8f73 0x25c0ab86648d43 0x1b6e16587b28ccb) (w 0x45a3cbc1370f2d 0x55c119418f831e 0xa1c09782aa8f67 0x1ef604b87268f77))) (q (q (w 0x15f2315c5210c55 0x40402085570192 0x18aa3dfc745020a 0x8a423b47c187ce) (w 0x1f0e0e581328453 0x1dc41c883bd0e99 0x77c35f474d82fe 0x19f417e851b09ee)) (q (w 0x23c11946bf8a42 0x1a4c0f8813a8f8b 0x1f263d682510f8f 0x17e0d586cd00bd) (w 0x63e1e587ad031d 0x1492087c437021d 0x93c3aa41ab881a 0x1c9c007822e8f97))))) (q (q (q (q (w 0x1b4a05ac7ad016a 0x2d4155472786de 0x4b415540b5850e 0xa143d547cd850e) (w 0x1f3e04886368f57 0x19323d9c0950f65 0x25431b464d812a 0x1f3e09487ce8fa3)) (q (w 0x1702085c1570215 0xf1c11447d3886e 0xf7e21583de8453 0x9923eac3350bc1) (w 0x1141334265808a 0x98e022826284cf 0x179225ec0450979 0xedc3c945e5808a))) (q (q (w 0x17f614a85fc876f 0x1652343c0450d0d 0xa542374595808a 0x9d61dd827488df) (w 0x17ea28fc0450a3d 0x11421045fb808a 0x183e09b860e8843 0x1dda1ddc3bb0b5d)) (q (w 0xf1c21645af8532 0x138609384e0885b 0x1cc239fc2970e7d 0xa543ba4731808a) (w 0xa5e14b84e48eeb 0x1e221d9c3b30bc5 0xa641db44e5808a 0x178e022869c876f)))) (q (q (q (w 0x141213ac29904e9 0xa9c0fa82310212 0xd1415986c68213 0x1a8a159c2f30672) (w 0x1b342f3433981a2 0x25406884e68a0b 0xa9c04a82330a0a 0x1416206859089cf)) (q (w 0xe8c22286ff08a1 0x1ca412185130bfe 0xa0433785270cfa 0x16222f3c437008a) (w 0xc9c2bf85910cd6 0x109c18d82b7077e 0x13b429183d507a6 0x16742c784450a22))) (q (q (w 0x8cc0ef813d02ae 0x14dc04882a70462 0x18a42c984370252 0xc7a048c1270b0e) (w 0x107421d8439048a 0x1afa18fc4450896 0xf560228281081a 0x16441e386830b45)) (q (w 0xc7c1f2859d07aa 0x1cf429385010a26 0x2440848579008a 0x48c2a881af0b2e) (w 0x18a42a281290a6e 0x1e32048c587024e 0x6bc29b8597006e 0x46412781310213)))))) (q (q (q (q (q (w 0xf4195869687ab 0xfac082835d06be 0x1704222807b076e 0x148428886290a8a) (w 0x149c26b845908fa 0x17d423e83d5076f 0x10dc08c852908b2 0x1d142c3855f0b26)) (q (w 0x37c228444b8122 0x1aa2276c40d0d62 0xd3c1384523819e 0x15e419081f50e96) (w 0x183405b835d0a2a 0x16ac28c84d90162 0x4bc29b434f8aa2 0x1ec2d8834f006e))) (q (q (w 0x1d1408c862f0a8a 0x112c048855f0b0e 0x7d405b8578869f 0x1dc23882310206) (w 0xdc28ac5b10b56 0x4c409685370aa2 0x4642af834f049e 0x24622580910e8a)) (q (w 0x422069c0d30729 0x14a42d585f508e2 0x12e21a7c7450abe 0x13542bf829300ee) (w 0x169c1ad8511057a 0x164c2c38589064e 0x21c12786368527 0x21e19c82930c5e)))) (q (q (q (w 0x1704317824f0c75 0x10dc0438579008a 0x2c426d40878b26 0x8dc32d86a30a22) (w 0x1a9430842938216 0x10dc04885450526 0xa4e2c38589064e 0xce4149824f0215)) (q (w 0x244043858f0b26 0x21c367858e8217 0x1622043c10b0122 0x3bc2d5410b8842) (w 0x157c317854500f6 0x3be04387450b0e 0x149c284873b084d 0x164c2c48327086e))) (q (q (w 0xa4e12787450b0e 0xce62c986110e51 0x3be043829301dd 0x46c2ce80b50aa1) (w 0xedc2228237023e 0x161c317854508aa 0x1c12149c5210a22 0x15440ba835b850e)) (q (w 0xd3c01b811d0372 0x157c0d785370b2e 0xede3a285290bea 0xaac14182510275) (w 0x93c1db87ab0e22 0x164c2af84370526 0x3bc04387450122 0xede08d86768527))))) (q (q (q (q (w 0x1cbc29282f90749 0x9141f5835d064a 0x179c222807b0486 0x1444317854508aa) (w 0x15e429384d70a42 0xaaa192c593086e 0x7ec0eec1dd0512 0x4740dd8551027a)) (q (w 0x14dc2cb8109006e 0x1cec2594109835e 0x7ee140811d816e 0x3dc02c808b014d) (w 0x1bd411683e080b3 0x2bc053818f05ae 0x10fc00e85910432 0xe6c1d383a90d62))) (q (q (w 0x7ec2a8806f00b2 0xaac0ec81db0276 0x93c2c98579035e 0x4d43d88480803b) (w 0x193c08e855080b3 0x102c206859100b2 0x42400e827708a2 0x15e421b8325049e)) (q (w 0x11c42c385930abe 0x14a42d5851b0bea 0x1d1404881af0a42 0xa4c0778383010e) (w 0xd7c250859c803b 0x9443178545063e 0x149c280851109ae 0x1dc022873d0a42)))) (q (q (q (w 0x14dc36482330af2 0x7240ed816d02c6 0x24412682ab0b0e 0xc742dc4059803a) (w 0x1292043c3ed07d6 0x10343a385ed0bd6 0x2be15286de8117 0x19f414c85ef0abd)) (q (w 0x164420683f909ee 0xaac2fc8733077a 0x7d42eb8175015e 0x1d34227858e815f) (w 0x1cf42808045081a 0x47615287c681df 0xc6c15b87b70afd 0x1c6c2c783bd07a2))) (q (q (w 0x6a40cf8537095e 0x3bc2c8811d03b2 0x16f40d781c9054a 0x3be00e85790e7a) (w 0xf9c114808b0b21 0x18bc0ca862b0b3a 0xaac11b824f0d3e 0x140427c851b01de)) (q (w 0x15e4022873d0a42 0x7420f8091015e 0x1674315405980b2 0x183c09d408b8c5e) (w 0x2be14e82850506 0x2bc2bc80450d7d 0x2be13b8591081a 0x1bdc2e082510c5d))))))))) (q (q (q (q (q (q (q (q (w 0x163c22783d10576 0x5d408b83bd078e 0x16f4280804506a6 0x3be0ad81350e7a) (w 0x90c0d987a308c5 0x1c7c03d808b03d6 0x17cc20f821b0a8a 0x1142d584710cfa)) (q (w 0x1f242af81cb02b6 0xa3407785970f9e 0x9dc0d78137026a 0x15e402284590b0e) (w 0x16414e80af0dbe 0x6b408b407b803a 0xbbc02f863e81df 0x77c30984bd0b12))) (q (q (w 0x19f42f986930f8e 0x162202fc579008a 0x17c2a8411d897a 0x2bc36f807b0c9e) (w 0x74048829d053e 0x54c368401d80b2 0x17e022857880b3 0x1ee2c987d30b1d)) (q (w 0x157a000c00103d1 0x1c4a048c5370f52 0x43c2c840af806e 0xcec3a2410f8b26) (w 0x63e08d855082b7 0x164c21b859d0b65 0xf242048440833f 0x42c2a841a983ea)))) (q (q (q (w 0x5043bf410b8b26 0x1314156846909d2 0x144418b84470876 0x14841bc83770b7a) (w 0x15fc3e081950e7a 0x163c09d85450b3a 0xddc334819a8283 0x656122824306f2)) (q (w 0x165c29b80af0abd 0x2be08c812f0246 0x15e4140851d021d 0x9343cb410f8aa2) (w 0x184416f85c48367 0x103425884f30736 0x157c2c88281016e 0x9920f4c5510af2))) (q (q (w 0x1b0a0f5c281016e 0x45406885e10baa 0x17920fac0950222 0xf7c11a41fb8936) (w 0x1b0c0ab82d10c2a 0x2543e881150bc2 0x34c27186908433 0x77c2f140d3866a)) (q (w 0x10d4378842f0b12 0x149c2398513088e 0x16442af859d08b2 0x98a114c3c90af2) (w 0x702116c27702ea 0x4f410a41938326 0x93c1b58233056e 0x4f423a408f811e))))) (q (q (q (q (w 0x91600e8566846b 0x6542a2425189ce 0x17fc2808131032b 0x1ec33e8529069e) (w 0x164c0cf859d086e 0xa4e15381190e8a 0x1eca128c2510ace 0x1d942bf429f854e)) (q (w 0xf342c8849f09da 0x17fc2d58471086e 0x1aea15dc5930cfa 0x40a18bc6d70642) (w 0x13ac2bf80410166 0xc5c1de83c1093e 0x11c42a882bb07e6 0x157c1a785ab025e))) (q (q (w 0x164c21b829f0e8a 0x9441e782a70232 0xa9c36f8567048a 0x8dc0ad819e8167) (w 0x23e047819482b7 0xdbc2ff84f10a02 0x1ec33e85270a52 0x56c3e88745033e)) (q (w 0x163c2c9859d086e 0x9140598567032b 0xa7e048834e84a3 0xa7e14f87ab0f79) (w 0x2d42a2811f069d 0x2d62af829f0f96 0x2d411b87270891 0x7d43a285270a26)))) (q (q (q (w 0x9140598593086e 0x6a2059c56704a2 0x91433280b30d42 0x1dcc32040b38166) (w 0x2bc149810b021e 0x741e5815b032a 0x116423985ab09be 0x15e4022867d0bfe)) (q (w 0x7aa05ac0b30ace 0x15142a883b70bb6 0x157c1a783d5025e 0x17d408c82a70d9e) (w 0x11cc2d584710e7a 0x159c2bc804508b2 0x8dc04b82308217 0x78c1d186ff088e))) (q (q (w 0x7ac394845103be 0x11cc21b85510502 0x144c33e85ff08b2 0x15e402285930a4e) (w 0x104304857e821f 0x8cc09e81bb0066 0xa2415581c9012e 0x17d408487ad0276)) (q (w 0x1142d584710e7a 0x16ea084c1b30af2 0x43c08482370e4e 0x2d408586cf0abe) (w 0x11400e8593086e 0x2d605985670af2 0x19340ef83350239 0x42615380950462)))))) (q (q (q (q (q (w 0x77c03b87b90afd 0x14540f586770082 0x2bc2a881090abe 0x2d400e8119054e) (w 0x116423985ab08e2 0x2cc2b38579008a 0x8dc25587c0815f 0x25604a87d1022a)) (q (w 0x11cc2a8873b03d5 0x157c2bc804508b2 0x4f43e285448213 0xd3c01b81bb023e) (w 0x42e2af85370b2e 0x42c3d6814d0f8d 0x11439e85f50212 0xf42084c5670af2))) (q (q (w 0x167c0a0410b856e 0x1f04114836f07e6 0x8dc124824f049a 0x163c05780950212) (w 0x159c2bc8045003a 0x25605a841f0166 0x15fc0f584790f15 0x25c11886db03be)) (q (w 0x34c2a285890236 0x7a42a883c70eaa 0x2bc10c855f0af2 0x159c00e8095016a) (w 0x1eb431f40af8166 0x53c3da81f10276 0x2bc04b82330462 0x159c00e8095016a)))) (q (q (q (w 0xb4430a83e0812f 0x25404b86d302ae 0x8ba00ec567003a 0x5440e881d303de) (w 0x742e8801d0bbe 0x25e0c3813a812b 0xa94126829d0e92 0x25600e80950492)) (q (w 0x11403d85d30c5d 0xa3c18540af8af2 0x74057876702a2 0xdbc04740af812a) (w 0x164c03d819f086e 0x148428d84ff0b3a 0x163c022852709e2 0xc2a03dc0950af2))) (q (q (w 0x1ec277876703e2 0x109203dc01d015e 0x164c02284370c6a 0xef418581f10af2) (w 0x8bc260872103be 0x25400e807b02a6 0x177c38481c480f7 0x1f04045836f02a2)) (q (w 0xa9411b801d0b1e 0x15e4022807b049e 0x1dc42c8408b812a 0x7041de81750312) (w 0x4ec045815300b2 0x924152824d0af2 0x16600e809500f6 0x156203dc36f0e6d))))) (q (q (q (q (w 0xeaa045c5630766 0xd24054408f89c6 0x2be190845a812b 0x138c348863d0a55) (w 0x2d6049865e8167 0x1172042c0850971 0x69c018404d809a 0x1d2018c05d00c2)) (q (w 0x34e05480ad0422 0x426006800906d5 0x43e04e80c90711 0x46e2a2811f0abd) (w 0x27402287950a1d 0xabc15883aa823b 0x51424c81bc8283 0xbfc047414d813a))) (q (q (w 0x472047c2f1078e 0x2fc08e414f8192 0x2c43b5411d8502 0x137434583210712) (w 0x157c04e80450cfa 0xe6c3458321021e 0x11433e84dd075a 0x157a0a8c589013a)) (q (w 0x13741d9414f829e 0x224088867d0162 0x114091809d0702 0x19620a9c5910afe) (w 0xe6c0a9855f0b5a 0x1644170834b008a 0xeb42c4809d0afe 0x4420a9c1510282)))) (q (q (q (w 0x138404486ad0d66 0xe40904111813a 0x11fc3be8675020e 0xef41f4848308c6) (w 0x9fc17183210d22 0x32432c810f04f6 0x13c4088855f029e 0x16ac29384dd08e2)) (q (w 0x15fc2c7856f0cfa 0x16404c80450b12 0x35c1c0812d013a 0xeb40a08153011e) (w 0x23e0a8834b0736 0x2662c4878b0abd 0x164206bc2c90bb9 0x10d425f410f870e))) (q (q (w 0x19f40d5838709ee 0x25a088c09d05c2 0x1e413a409783e6 0x9cc04b82708243) (w 0x4460888590812f 0x53e168815507c5 0x38c138842b0bc1 0x74c0b3816f0556)) (q (w 0x5540a783e107e2 0x5462bc828705a2 0x4462bf839b0221 0xdb41a5808d0701) (w 0x8ac08841538d16 0x1db404785790cca 0xeb40a081510af2 0x1f32088c589011e))))))) (q (q (q (q (q (q (w 0x43c2bf415184aa 0x1db41e4874f092a 0xeb4047839b0af2 0xf2427186910642) (w 0x1a2a087c5890222 0x15e2088c3450696 0xbec301408f811e 0x4441d5415785fe)) (q (w 0x55e047810f02ae 0x17a40038365014d 0x1a2c21881530702 0x38c07383890642) (w 0xa1c1cd82710162 0x6e2071c09d0222 0x54402e81c90076 0x54c1c08007025a))) (q (q (w 0x10ac09d868b0bc2 0x2cc20b840502ea 0xc0417f81110eda 0x17d407181f305f6) (w 0x159c33e852909ba 0xeac04e876d0456 0x23c08781410222 0x55c00e8157075a)) (q (w 0x19c200ec589013a 0x27402c405d813a 0x23e04e810080b3 0x40a059c09d0209) (w 0x27408340e3813a 0x40604e838a81cf 0xd7a081c09d0711 0x2741b04105813a)))) (q (q (q (w 0x43e04e835c820f 0xc22088c09d0719 0x2742d84151813a 0x55e04e866e82a7) (w 0x1a220adc09d0ced 0x2742dd4167813a 0x67e04e8458832b 0x19f20d3c09d0a4d)) (q (w 0x2742d541a9813a 0x78e04e85288367 0x14620f4c09d0d0d 0x2742df41ef813a) (w 0x7d604e85c083e3 0x12ca10cc09d0a49 0x2743b84229813a 0x8be04e83468457))) (q (q (w 0xfd2118c09d05f9 0x2743bd4233813a 0x92604e8390848b 0x147a126c09d0bf9) (w 0x2743cc424f813a 0xa3e04e87c084a3 0xce20d5c09d0355 0x2743154293813a)) (q (w 0xa9e04e87be853f 0x1e42158c09d0ce9 0x137c0d9409d813a 0xb2626c81048577) (w 0xb8e01983130075 0x13d201cc0390165 0xe6c32342f18012 0xbfe05b80e285fb))))) (q (q (q (q (w 0x39c180c4710365 0xc5e2ff81a88613 0x3c607880a100c5 0x19aa18ec17f03d1) (w 0x73c2cc42d785ae 0xbf218fc0f90e8a 0xc9c02e42fd84ee 0xce61938110864b)) (q (w 0x15a219dc03701c5 0xd1e2ca857b049a 0x4721a4c3270205 0xe84119411d8742) (w 0xd2e26c81068467 0xc9c18ac3150351 0xd4e02080e6869f 0x4440738307020d))) (q (q (w 0xd7e32e81e286bb 0x9ca031c0eb00c5 0x7441ab40eb850e 0x13e40f14361830e) (w 0x10343a8868086cb 0xc4c17482c48703 0xb841af42c58622 0xba60c8826e85c3)) (q (w 0x6ca18cc3190e31 0xd7e15e82c98592 0x6ca1c3c4370431 0xd941fe438989b2) (w 0xe2e347819e86cb 0xcb20f4c1e703d1 0xe360828107067a 0x69a1c8c2d3057d)))) (q (q (q (w 0x166c2c743a38e2a 0xc5e18b8646874b 0xed21d5c2cb0b0d 0x104418443ad8602) (w 0x1f4082430981f2 0x13ec00985c6820b 0x17c028870b0436 0x15bc285857f0abe)) (q (w 0x16424a401380b2 0x4e00980f90437 0xd5a1dac0370abd 0x95415543b784da) (w 0x2721e8c13103b6 0xa542e7409d8532 0xbfe02282fe8533 0xa9a06bc2af01ad))) (q (q (w 0x11415842a781f2 0x53614a814c8563 0x188a066c0cd0d45 0xcd428b42cf859e) (w 0x1b2c16886e287ab 0xe3e13f838e87bf 0xe8a1f4c0bf0aa1 0xe962c78593074a)) (q (w 0x15b20c7c18f0a89 0x59a1fac54300f2 0x157c2a2824100f2 0x9dc09680f287fb) (w 0x15f40648574880b 0xff42b744098ab2 0x6260c483568817 0x15bc2a2807903dd)))))) (q (q (q (q (q (w 0x164428282e0882f 0x1582170c5890afe 0x1d0c2af44218dca 0x47c01c8536884f) (w 0x47e06a80f28073 0xe661cb84570731 0xddc1bc82430831 0x15c404185608487)) (q (w 0xde61b7829e86ef 0x106615e808308dd 0x152a15dc2bb0765 0x153c2bb80b90e72) (w 0x5840ae83d28767 0xcc41bd836882c3 0x189c38b86c0887f 0x15ca222c3c7058e))) (q (q (w 0xb5c15a43438686 0x123c0c242d78b6a 0x112618080e2830b 0x1c32225c2830f39) (w 0x1e0412744558506 0x10dc21044578452 0xbee17d868c8843 0x1a9a0d2c2eb0349)) (q (w 0xd343454459859a 0x1176007850c869b 0xf7624b815507b9 0x5c616e817107e1) (w 0x100a16ec3ab0625 0x1e143ab40ef81de 0xc4e0bf85e50532 0x12143c2814d0785)))) (q (q (q (w 0x72c0e684630266 0x4ce0bf87470626 0x4a189c1d70c7d 0x17c27d81290dfa) (w 0x15fa02fc21b00b2 0x23a10dc5910576 0x1ada15dc0450ede 0x49c04243ab8252)) (q (w 0x7bc03281108807 0x1960d984df0186 0x1732078c12b01e1 0x1292007c00f0012) (w 0x4ae20e844f07da 0x412234c2410449 0x2041ae410586ea 0x58c1f040818652))) (q (q (w 0x1e8408a432982da 0xdd6269838c86bb 0x5d41cb82fd04e5 0x103433983f905be) (w 0x36c06c86e084e7 0xbf621b838081b7 0xe5e207817b07f1 0xc52114c2810451)) (q (w 0x79c3958251070a 0x5fc1224385886e 0x7840f28132881f 0x103c24d84f903ce) (w 0x1bb2099c19f03c6 0x10cc2c9446f856e 0xf5e23783d68867 0x1122237c0b10d51))))) (q (q (q (q (w 0x104c10c44498082 0x30c0404219873e 0x1a5421e842c8103 0x79c0da838a885b) (w 0x164a14ac29503d2 0xcd42c9438b8c0e 0x7ce0f98592866b 0x164a217c42f0b25)) (q (w 0xf1c2c944318862 0xf3620f83cc878f 0x7e2215c42b0b25 0xcc42c941f9883e) (w 0xcce19985928663 0xf2a21ec64b0b25 0x1a542c943cb883e 0xd9e20f836688f3))) (q (q (w 0xe4a23fc5c30b25 0x8342c94393883e 0x12062968592841b 0x164a241c41f0d89) (w 0x11dc2c944858d6a 0x1106220859288ef 0x164a24ac7070b25 0x19442c943af875e)) (q (w 0xcde19b85928933 0xbc2149c41f0525 0x742c942f1883e 0x12862e28592803b) (w 0x164a04bc0970b25 0x107c281411d823a 0xace20f82b2894b 0x164a255c41f0da9)))) (q (q (q (w 0x8cc2c9447b88f6 0xe9620f83a48467 0x164a1ccc41f0731 0x112c2c9441f888a) (w 0x112e22a8592888b 0x164a1eac3d50b25 0xd342c9443f887e 0x11563ea8592869b)) (q (w 0x1902216c42d0b25 0x12c04981150e46 0xa4e02f8292895f 0xe84140822f04cd) (w 0xefc3b140bf817e 0x35407a422f83c6 0x3d61f3866281ab 0xc72133c1e702cd))) (q (q (w 0xabc33044b383ce 0xe261c483b0855f 0x9321d8c1df0861 0xfa42c444bd806e) (w 0xa5614a830887d3 0x12fe1e087410849 0x7e21d8c4350761 0x3ce13880f30416)) (q (w 0x55a170c05f05c1 0x87418a44c18482 0xc9c1c4843702ae 0x29a18ac53f0a86) (w 0xd2c0d940198032 0x154c39283128697 0x164241404b8096 0x1316206822e8627)))))))) (q (q (q (q (q (q (q (w 0x54a25ec1cf0979 0x135618180130dce 0x40e30883b30205 0xece29881330a75) (w 0x15ba26dc1e70af1 0xc5602f83150982 0x8c41ac827904f9 0x12cc0f380bd0176)) (q (w 0x1f423440bb827e 0x15fc02486fc84f3 0x11b41ae847484fb 0x15bc2bc8045034e) (w 0x44385404580b2 0x1624308821b0972 0x16427d80cb01a2 0xd4402240118162))) (q (q (w 0x17c413e40118022 0x4600881130022 0x89409e8653038d 0x13dc257858700fa) (w 0x14140d381a908da 0x49c2a280590ade 0xc0c00980510022 0x190400840138b22)) (q (w 0x141c2b740118026 0x1514186801100b2 0x4402c856f0482 0x1b94368858e8023) (w 0x54a009c3cd086e 0x71c0eb80330236 0xef421740458382 0x4c022817507f2)))) (q (q (q (w 0x13dc112813d0a0a 0x69c0d4851308da 0x84c103854500f2 0x157c2b7841104a6) (w 0x8dc02c85910022 0xef40fb84768027 0x7040ba818707f2 0x1102028c1d100b2)) (q (w 0xd5c0ba83f9077a 0x14409e822103be 0x11b428281d1046e 0x4ec0d484f7034e) (w 0x15bc00884110026 0x15e2028c59100b2 0x1b441b0813d0802 0xf3421b86e50b1e))) (q (q (w 0x69c289846d00a2 0x4420880130276 0x4e11b80590ade 0x54c184846f031d) (w 0x77c22980518822 0x151403c84110816 0x4402c856f0abe 0x4c0b2825502d2)) (q (w 0x8aa009c01305aa 0xaac12d81c90256 0x10d410b838f0702 0x17ac27f842f0882) (w 0xde2065c7510a36 0x161c318836b07da 0xc2403b8083043a 0x7040e183d90066))))) (q (q (q (q (w 0x107404385368257 0x10e409581c903ae 0x96c0bd82610702 0x19cc1fc802702ea) (w 0x157c06583bd0792 0x17ac0d484f709fe 0x15bc20887510a36 0x16400985790a0a)) (q (w 0x18fa013c5910022 0x75c227858f059e 0x1d4427f80878392 0x32e02c856f0822) (w 0x4ec0ba814b0791 0xa2414582630882 0x154406582ab04ee 0x11cc2af802703d6))) (q (q (w 0x14142b78411033e 0x4402c80130af2 0x1bac04382aa804f 0x1d4427f8505004e) (w 0x15bc00884110026 0x1bbc151402780b2 0x7cc18582ab04d6 0xfe41de86d0810f)) (q (w 0x163c2258175037e 0x74c0e8844f0276 0xedc13940cb8392 0xc5c2208611077a) (w 0xaac13b8283050e 0x141401380870196 0x13dc3a8851b09fe 0x4420880130352)))) (q (q (q (w 0x9e2c880590ade 0x1cfc04184430591 0x127c15b813d0b0e 0xf9431f83db0da2) (w 0x75c227841d0b1e 0x9dc15581c903a6 0x13fc01383cd05fa 0x14140d3875108da)) (q (w 0x15bc20885910026 0x4e008855f00b2 0x16dc07180b1012d 0x1a342bf863f060a) (w 0x13dc26283fb05be 0x6cc0d4817508e2 0xa8415487690a0a 0x1642b784110b1e))) (q (q (w 0x4c08c80110abe 0xef42c240278b22 0x5d40d484f707f2 0x104415487690a0a) (w 0x4c00880590ade 0xff2013c0270b22 0x2dc2a8812d03ce 0x4642c3808303de)) (q (w 0x1642b784110026 0x442af80270af2 0x21c2ec838c810f 0xe42bf870109a6) (w 0x1544096812f0a8a 0x136405b80c10066 0x7bc158815308e2 0x10442c380830366)))))) (q (q (q (q (q (w 0x4642af80590ade 0x4400980270af2 0xef428283f68073 0x16421e820d05be) (w 0xefc1cb40878b22 0x8f411c814708c6 0x21c0f38731044e 0x151415d845f0916)) (q (w 0x3042c48551025a 0xac40ad80b1018a 0x46402c856f03de 0x11b40d984710af2) (w 0x16440d484f7034e 0x15e40f38228810f 0x83405f8588812f 0xcc30483c9012e))) (q (q (w 0x4b42a880b705fe 0x146c04380790a8a 0x1d4423884df08e6 0x1642b781b3033e) (w 0x6bc2bc85910232 0x157c02c856f0822 0xe40088013004e 0x4c42fd8536812f)) (q (w 0x21c23880790a8a 0x15e402c856f0366 0x9c01c80970afe 0x1642b78411035e) (w 0x4600980110abe 0x4c42a880b7082d 0x4e08c8059025e 0xcf403484fd0659)))) (q (q (q (w 0x7c15e835f0696 0x1dca013c15303de 0x31c0714039878e 0x12ec2c34069807e) (w 0x11fa043c2b70596 0xdb204bc2d1083e 0x1b0c16886e30856 0x32e02f83a2817f)) (q (w 0x6a2095c05f0601 0x9dc131414b80be 0x70411682aa82b7 0x5ee02f875082d3) (w 0x9e20d4c05f0649 0x6520dfc05f028a 0x17c0dd419580be 0x6e602f81b88377))) (q (q (w 0x6f20dbc05f036d 0x17c04741bd80be 0x2ce02f80b2811f 0x39a071c05f01c5) (w 0x17c11140e780be 0x88e02f822483ef 0x89a110c05f0441 0x17c0a9422580be)) (q (w 0x55e02f815682a7 0x67a0b3c05f02cd 0x17c0d3419f80be 0x6ce02f81b2834f) (w 0x7ba0f1c05f03c5 0x17c0f841ef80be 0x7d602f81f483e3 0x922113c05f0775))))) (q (q (q (q (w 0x17c147422b80be 0x6ae02f81aa845b 0x17211cc05f053d 0x17c1c3405d80be) (w 0x92602f8364847b 0x102a12dc05f0749 0x17c1d6426b80be 0x9f602f841684e7)) (q (w 0xcea10dc05f0435 0x17c032428f80be 0x4ce02f813280cb 0x86214fc05f0709) (w 0x17c224421980be 0x20602f80808543 0x1312151c05f05f9 0x17c1a542a980be))) (q (q (w 0x99e02f82668577 0xd4a164c05f0711 0x17c11742cb80be 0xb5602f83b2845f) (w 0x11213cc05f04f1 0x17c009404580be 0x9e02f80268027 0xd3a034c05f00d1)) (q (w 0x12b4111405f80be 0xec40b342fd833e 0x63c2af4195832a 0x97e12f81b8831f) (w 0xee216ac2d50a5d 0xbfe29b855f006e 0xc06116844d0429 0xc1633185bd03c5)))) (q (q (q (w 0x996131802304c9 0x11aa185c3c708ed 0x12b40cf430d878e 0xc9605881e8862f) (w 0xb5a196c1df0865 0x882157c59f055e 0x24c25c42d7828a 0xd2e25682248677)) (q (w 0x95e02c82570f59 0x84e10982070861 0x25a1a7c2cf0acd 0x2d437e435185e2) (w 0x46419d857f06a7 0x5dc0be863286af 0x55c04d826686b3 0xd760eb85b68137))) (q (q (w 0x84c19883350055 0x4ec14482ab0422 0x440eb853304ae 0x84412082668423) (w 0x1e4299857906ba 0x63c2af801103ae 0x1642b781190236 0x88a108c3570a8a)) (q (w 0xc2c256821381ba 0x9042bc809b033e 0x1884213409b8ade 0x9c405883090066) (w 0xd5c2af80790136 0x15bc2a282110ace 0x4ec103828900b2 0x4cc2bc409b84ae))))))) (q (q (q (q (q (q (w 0x81c04d859105d2 0x95c09d82890556 0x159c02c856f0232 0x26e1ab855f0422) (w 0x1922103c3c70425 0x15e2109c2ab0f5a 0x9ac09981df05d2 0x16442af856700b2)) (q (w 0x157a12bc135053a 0x1eec2bc85910266 0xd5c02c856f04ae 0x95e04d82110ace) (w 0x79c25682070881 0x9ac0cf824103be 0x81e2af807900b2 0xa2606e834b033d))) (q (q (w 0xd5c10882070acd 0x4dc02c856f0a8a 0x95c04d87bb0af2 0x81e06e82fc826f) (w 0xa7602c826708f6 0x14406e84b7084d 0x9ac25681df0446 0x59414e8579033e)) (q (w 0x95c09b823702de 0x15bc2af80790136 0x159c1ab854500b2 0xd9c1f840518422) (w 0x37416883e10bee 0x67c2568223027a 0x148c0ef826a8137 0x157c03c80590136)))) (q (q (q (w 0x88a04dc5450482 0x163c06e82990952 0x112c0ba8191012e 0x72402c82410136) (w 0x159c09d855f00f2 0x26e0ec81db0a8a 0x4de2b38059040d 0x25c0b2c1330b21)) (q (w 0x159c2bc8267026e 0x157c03c82410abe 0xd5c10880510136 0x63c02c856f0a8a) (w 0x117c264405186ae 0xd5c028811a8137 0xa542ab830880a3 0x5be3be8308826f))) (q (q (w 0x2b407680e901e1 0x95404680a701ca 0x1440ed83d10036 0xa406a40e98232) (w 0x28c08440d58276 0x193a014c02901ee 0x3a409d40ed81d2 0x46407682ab04a6)) (q (w 0xea401440f180a2 0x35e00b80d70dba 0x3b4155805101e2 0xd1401540ed8232) (w 0xa6a015c11f06d2 0xae01585a5014a 0xac04f806301a9 0x14404682ab04a6))))) (q (q (q (q (w 0x193c07680e90232 0xbc436e402b81d2 0x740144063802e 0x18c00b85cb0dba) (w 0x4ec06b82870f9a 0xac3e6828704a6 0x76074811900a2 0x19fa014c1d90275)) (q (w 0x94c037802b811a 0x7407481190052 0x2541b4401d80a2 0xb42d2402981a6) (w 0x46404680170052 0xf4409d81d900a2 0x1cc2014c051003a 0x1622016c15700f6))) (q (q (w 0x88a031c3350206 0x1be0a2830100ee 0x2b203dc6eb0881 0x1d40154095811a) (w 0x46400d809506f6 0x7409d805104aa 0x15e405b8250812b 0x15bc04a82850aa2)) (q (w 0xa413b801d00b2 0x62414640958abe 0x163a04fc1d70022 0x1ec052c59d0de6) (w 0x69c2c884f10716 0x6840d6813308ae 0x2dc13b80590ade 0x159c2af85510af2)))) (q (q (q (w 0x740148095013e 0x1ee014801d051a 0xe6c30882df0941 0x164428284b109e6) (w 0x1d4053409f8aa2 0x95400d808d087e 0xa1409d811900a2 0x254014801d00f6)) (q (w 0x10c419a85888037 0x2dc0a582510466 0x15bc2af85510af2 0x18a014c27700b2) (w 0x10b405240638642 0x13c40ba8063022e 0x69c22b824f09be 0x15e409c809f0366))) (q (q (w 0x85c104802880c7 0x18c2b381d70556 0x94c02c856f0232 0xa0405b80510036) (w 0x742a8855f0af2 0x15e405b828104a2 0x1642b785510abe 0x1e0c212401d803a)) (q (w 0x182421340298eea 0x9bc0ba81b90066 0x18c105802a80c7 0xae0cf849b0ace) (w 0xa6412d81750e35 0xf2c2c7859d01ba 0x7240cf849b0056 0x374115402b8ace)))))) (q (q (q (q (q (w 0x112c1748175012e 0x75c2b3802b03e6 0x7414182ab0392 0x46400d813904a6) (w 0x6e02880590ade 0x4fc231876f02dd 0x6e40dd817d02ee 0x77200ec19f0936)) (q (w 0x14400d809104a6 0x189431f402b8232 0x4ea015c01b0056 0x66046870f0032) (w 0x2a4003c00706d5 0x23400c802f0b4a 0x244028811901ee 0x62017c02b0036))) (q (q (w 0x6c048802f0516 0x6608c80510056 0xb3417d85a506d5 0x14400c863f011a) (w 0xb1c15a40198036 0x18e0468050805f 0x14408c80070159 0x9ec102400780c6)) (q (w 0x69c11d81e10876 0x762af8579003a 0x14c1a382eb0f0d 0x6ec09e801507c2) (w 0x18fa029c19f0936 0x163a03ac01b059a 0x56400a8033049a 0x15bc255826f017e)))) (q (q (q (w 0x724145806300b2 0x4ec0e885670f4a 0x1ee00d802b0122 0x1d403d82e300a5) (w 0x2842d2806300b2 0x724003837d07e2 0x46415581d10ace 0xac00c813b0516)) (q (w 0xae028801b0122 0x157c29b80370039 0x1b42cb80590ade 0x760d780190036) (w 0xee019816b0075 0x9342c784b70c2d 0x5b40b1803b0a6e 0x24400e87cd0392))) (q (q (w 0x14403180590ade 0x133200ec02b0036 0xb6424b835107fe 0x2440b981c1038a) (w 0x1f3407281490326 0x742b381d30556 0xdf4050802b026a 0x14400c8119000e)) (q (w 0x1e031801b0122 0x1c051807506d5 0x1e03180510032 0x16442bc81fb033d) (w 0x2d425c863e8033 0x14400381190112 0xdac1b1836c800f 0x118426782e68037))))) (q (q (q (q (w 0xae38081ee803b 0xee30084870581 0x12b401982350449 0x7ba028c19f02a6) (w 0x79c11240538186 0x57c0ae81b680c7 0x1d61b0856680db 0x162203dc1870acd)) (q (w 0xc1c33940898592 0x27e0e88188812b 0xc22050c5a10b11 0x122c22f803f018a) (w 0x1cc4112823f028e 0x28e0cf84ad03ce 0x13aa031c08300c5 0x2a61e280a588ce))) (q (q (w 0x163205fc4670631 0x25c2c340c38266 0x1b9c18440d38106 0x1df423140d5810e) (w 0xb4c1b8803a81af 0x11f416582bb0592 0x137c08882f7033e 0xee0d483270366)) (q (w 0x3960c18465091d 0x159a074c3330619 0x4f41f140ed881e 0x12642c340f180c6) (w 0xac03f846681ef 0x40e13082248057 0x1622084c0330c31 0x2bc1ca411f8436)))) (q (q (q (w 0x8f4228839b04ba 0x3da057c0b1086e 0xad207bc0770106 0x172415a41338c16) (w 0x9400e4135887e 0x4d200ec15105ea 0x18b200dc01b0586 0xdcc1914025809e)) (q (w 0x4d601980e6809f 0xfc035846706e9 0x136423880e7020e 0x134426b838c807f) (w 0x304380801d09a6 0x161c15e80fb01fa 0xac42c4401d800e 0x3ee05081ee80d7))) (q (q (w 0x264083c0110acd 0x6cc23880d301f2 0x2662bc80fb0afe 0x264069c0590add) (w 0x28e06080a28133 0x3e40f782a70812 0x420a8c1b308e2 0x1e2c2b3818307e6)) (q (w 0x9440cc81b308e2 0x9cc0108461091a 0x15fc06481e900fe 0x2641e781510b12) (w 0x26602c856f0af2 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2140065535520911015946),(3,1761313),(7,129205167054999),(8,1917103),(9,88520417304607),(12,1053944570607689742),(13,71032324934640404693893234),(14,2312457169237779553775042599051291),(18,129207314800815),(19,282281462117727569246406565910),(20,503669412980869863688796451468990805827628),(21,15089702394911145582602),(22,93699684065904603773206583),(23,1040449725651321031),(24,7526992243785515253896),(28,71032915284523648158122098),(29,284757040001736896694077046806),(31,71282163691516434097740894920224489494),(34,52896777248809497403842582),(37,15503581343),(38,13892837530),(39,3357708289616300834826),(40,579412159892778200177200848918),(41,409845160357314579),(44,183),(46,50583642456090),(47,522480784801194034),(49,93695994163116321102151711),(50,409868250168680467),(52,10551947481160811274251),(53,981817156507525142),(54,1360118426701742121),(55,108210298805165559550238767),(58,12550774830),(61,102815948431406),(64,856757880895007686586643243027),(66,113810192195737),(67,8523328116583991533599),(68,981847946591658006),(69,856725236946700783730016108570),(71,1288047087694594070),(72,86871888756769),(74,13355924648407215955983),(75,129208120172658),(76,8523377660034759786527),(77,21944745994),(78,10551893420373096783894),(79,15772016813),(80,119859249930267),(81,2332729668066418217242907600183318),(82,23823794186),(84,513468638280433674),(87,114861604440355864226258971),(89,1288047087694561294),(90,118208238706833),(93,34760565182894980355907613),(95,46184790114314),(97,70730203633228349832552479),(101,57181517660198),(102,120407261962397),(105,54),(106,69823103431138356452605974),(107,16624648679265192862998538),(109,1711431082534215707),(110,126456051392551),(113,1288047087694594062),(114,3910916933401425625098),(115,1288046537603203086),(116,71032915284526946693070962),(117,102815746990234),(118,6419948855250337021983),(119,129207784415402),(120,6288118973741781913952178510684191),(121,544750443698991235197847158899),(122,1612351895698726950),(123,8080367521303252688919),(125,981886975495888918),(128,1558296054712582170),(129,93693927983656080322551830),(130,1540278906014588953),(131,1916974),(132,15503843343),(133,196825936879714),(134,1414162722278776874),(135,1540279456911474710),(136,1558295504352788506),(139,129207784276138),(141,86871620321313),(142,62678270173213),(143,1053962173397303322),(144,2914833287466285522969),(146,10671562897),(149,287),(153,968390482010407054),(154,1288108110589935638),(155,4178636939803671142434021946114070),(160,14832845001),(165,416),(166,463901001343385614),(167,127008761372847),(169,17594266599438),(171,7718240312),(173,1414234190802993194),(176,1612345298024603689),(178,1053874752089088031),(179,30790016974870),(180,777481961752963220729441509426),(184,1908873),(189,413),(194,14905446625006609326090),(202,7748145969697802084374),(205,940945655312424625848357388345),(206,124523344187269095199424524),(207,432),(210,8670987641972487307438),(211,420),(212,517964540790104090),(213,7785504860),(217,428),(220,1360113478899417102),(221,1360113478899384334),(222,1360112928808026126),(223,11437445244293988343833),(241,424),(244,517946396431958042),(245,1414162721943052317),(247,17594266632214),(248,517972787932479526),(249,102816485367922),(250,7785472088),(251,1396146674501828630),(252,100067639189619),(262,8338914727845095194738),(263,102816753819818),(265,6789194545029247639697),(266,196819494158374),(268,7785373773),(272,1396146674501828646),(273,1396146674501730326),(274,1396146124410372118),(275,355801964828901393),(276,32438948700186),(277,26391433527334),(278,6912933944),(279,517973337956999210),(280,481918149437308975),(284,6980042808),(286,7718404188),(289,400862152103395353),(290,2176963526168177623071),(291,2103172047373022330904),(292,58830449360938),(293,4206118886174890352650),(294,463901001410535438),(295,32989308600346),(296,517946946456313882),(303,91276150149420264703877134),(305,1414163272303001642),(306,1414163272303001611),(308,1612398074918617126),(309,100066162573362),(313,409860003831472142),(314,355810211233259542),(316,1396163716931960857),(318,819738697212878874),(324,8486321959278500765718),(327,10551749296938616569873),(328,12618554848791562485782),(329,119857237352508),(330,34758794277445106609111062),(331,11437373169657520209951),(332,11142297321521979711530),(335,517963988953686071),(336,355810211233259546),(337,7718395964),(340,63229100089386),(342,222656742391880),(343,1058466323385409688),(345,8634062632476034154611),(348,26297235985448724523532298),(349,47834259308566),(354,1040451924674601102),(356,517963990832963606),(357,10551893420373029634070),(359,15503843503),(362,70729023347899136326623248),(363,11437445227251558137903),(366,127007485706326),(368,128657491869738),(370,32039633624114613744893962),(372,8633923006042299809964),(377,1053962723422486682),(383,86444025922139456998334496),(386,517972787999858726),(388,247715023680618510),(391,113813011087375),(393,102815746965619),(394,8043600154840147886167),(395,311),(398,481917599077490714),(399,1360112928807968785),(402,698121168120897578),(404,127006882013353),(406,124258907734067),(410,120410953375858),(411,1017933376915914866),(412,12765664862997775466522),(413,118211392831647),(417,8634112154473641828406),(420,12765664863547799822362),(422,124259244064882),(423,15503843374),(425,118208238706767),(426,10201014327),(428,2176950013719759618066),(429,120409073991837),(443,8486322015906839584791),(447,14564376781),(456,1468222412562219079),(457,8670987648570161225843),(460,986405979695562867),(468,121510733349021),(469,10671571089),(471,986407080079573106),(474,86864572850191),(476,10551929453568162258958),(483,129208120270962),(485,15436898419),(486,15705333875),(488,103365435662481),(490,1040451924875460722),(491,108206498447123605403295782),(494,15503999151),(495,127008761372831),(500,119857236893723),(506,8043600154838469697559),(512,11437499272096421175334),(513,13892837529),(514,8117274542246364086333),(515,8670987648569556943002),(519,3947868974391784497183),(524,257522661221303457866307723295),(528,13872987458213014601758),(531,113260301246479),(533,124808731189362),(542,986406529451376754),(544,124256894992498),(546,102816485163122),(549,102816485294194),(554,120410952818802),(556,14430101663),(557,203417369329714),(558,15503999127),(559,26373931018),(561,213308745809960),(562,27179237386),(563,27447672842),(566,3449143),(568,3514655),(569,3547451),(572,1058472920253874290),(574,3547423),(576,1058472919716937842),(577,842273197286178931),(578,1058472920589369458),(580,8633787858466026315806),(584,10551929453568162258970),(585,842274846889312426),(586,120411020517490),(587,15503999119),(588,986406526230118514),(589,3547439),(590,168778524885032),(591,127008761372879),(593,11585037195888474431514),(594,113257550340174),(595,711652307833905182),(597,6936818044912748806259),(598,3547447),(601,4243233054552609906714),(602,1058470171944501402),(606,463901001343295505),(607,67133519155187911042231414372339908647),(609,1058466873409683661),(611,1053945129088696474),(618,932353976664580118),(620,3514711),(621,102262299353139),(623,3514715),(626,11585037196439035723823),(632,3449191),(635,3416427),(636,3481963),(642,1917037),(643,88521356812343),(644,3449203),(657,120409074057373),(690,15772377295),(705,128656685768782),(709,8486484158686758821927),(715,11678122033),(718,1884265),(719,14497276111),(722,119311441690777),(723,206715971493976),(724,8486484160886587252763),(727,6288294709540321106910483858055195),(731,96768768680081),(734,3481959),(740,129206509478030),(741,14430101649),(742,1058448728514674830),(754,11142315338119512449038),(762,3481903),(767,3416445),(770,1058466322848465038),(772,127008023109774),(774,119857236664347),(776,14631010397),(780,15503843470),(781,129207784538314),(782,203417369460786),(783,13355929156955920621615),(784,14430101646),(786,14430101679),(790,129207314800782),(791,14362542169),(792,2176963526717732093962),(793,234211372563578890),(796,129207314268238),(799,1687696),(800,13825745055),(801,96216797241383),(802,1058466323049865370),(803,208914390679612),(810,118211594494102),(811,118211594543306),(819,102815948423322),(822,120410617782426),(825,199018786078794),(828,1040449725517127830),(829,120410416455822),(834,15571149026),(843,3763487111394866905098),(844,127008761307302),(845,15503999183),(852,102816283861146),(853,1612380482799722594),(855,972895731106177177),(856,208914927673436),(860,127008023134361),(862,108202698242195238399959087),(864,127008761258150),(865,127008090284182),(872,127008760987814),(876,65288783422205408773849233),(878,53199119357155448965939336),(882,206715971493944),(884,127006881923177),(892,1058448728716075162),(893,96218408689806),(896,224854087557147),(897,102816485294234),(903,12416549017),(910,711647909250457630),(918,127005338452137),(919,113643307179340436815118376),(922,8486430115490425069607),(929,113252852031503),(937,129207784399023),(940,127008761307311),(941,224853953536044),(942,1058470720894754958),(943,15503843473),(944,101166882226237),(951,213858971279387),(953,8670987648569691291822),(954,1396146124410445865),(956,2176950012070290776091),(958,1751930493697449994),(962,1823983689688825871),(967,15827698258649094021146),(973,8154384206473894936712),(975,111829881506892948957519927),(978,98967926169768),(979,108203104088588605979025455),(981,842274296999182481),(983,6383294111765278867592),(993,1819482840048721960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x130c00880ed0b21 0xda432a83a90b4a 0x116c0f583210aa2 0x1dc041858703ce) (w 0x27405140ed8af2 0x142423980ed03de 0x69c0cf826b08e2 0x1642bc81e70366)) (q (w 0x27604c83cf01f2 0xda41b5832f005d 0x10941de814e805f 0x14242ba81e7094a) (w 0x5f405240a3834e 0x103c12284250782 0x69c28481e7094a 0x161c0518567014b))) (q (q (w 0x15d41e7808300fe 0x2940a340a3813a 0x30411f845f0916 0x7bc0b38225003e) (w 0x69c23680a302a6 0xf3c04e857503ce 0x20c1ea8586813b 0x26604c809d00ee)) (q (w 0x44051c3c707b9 0x29413a8566814b 0x2662bf8099013a 0x2762bc85050c3d) (w 0x108a04cc09901a5 0x142424f83bd086e 0x161c33c8321034e 0x264076c0770106)))) (q (q (q (w 0x135207dc0fb028f 0x136c0284087810e 0x2640a980330c5a 0x1012028c14701f6) (w 0x9ac2a883a700e2 0x79c05b82c50462 0x3e402c85790b22 0x7bc01980b10c5a)) (q (w 0x51c07d809902a6 0x14606980510ace 0x16441e1817f0491 0x1c0431682df09d6) (w 0xee424880330622 0xf3c05285670256 0x161c02880d30132 0xd540ca40718af2))) (q (q (w 0x167c1b780d3011a 0x14419a867900ee 0x8e2028c0710132 0x1aa038c13d0dd2) (w 0x34c2c3808300a2 0x9cc2c4406b8af2 0x14403586090066 0xba028c5790132)) (q (w 0xdfc242402f8b4a 0x18c09e869880d7 0x161c0d3846d079a 0x164028856f000e) (w 0xc9c2c440998af2 0x29604182b70576 0x80c32283590649 0x109409f83210656))))) (q (q (q (q (w 0x11b428480630852 0x20c0f381a702ce 0x15bc00385870af2 0x14402c8773077a) (w 0x3c204cc0990ace 0x1c2c381a708da 0x3c602c80510ade 0x3c41de879f0b11)) (q (w 0x1c2c381a70a12 0x15e402c80510ade 0x161c02c856f014a 0xb3c04c8051000e) (w 0x126c1ac81b88133 0x56c15540a5833e 0x1092078c1c90362 0x179405283c10406))) (q (q (w 0x4fc38084eb01e2 0x126c239823700c6 0x3f4060846d0a12 0x4dc0d3819f02ce) (w 0x4641e780f903ce 0x161c02c856f0106 0x15e404c8051000e 0x1b441de861c8133)) (q (w 0x18c09e816903a6 0x11b42848473046e 0x79c0d3819f02ce 0x1642b780830232) (w 0x1442bc80070b0e 0x12fa04cc0990ace 0x1c040bb846509d6 0x139413282630182)))) (q (q (q (w 0x69c28481e704a2 0x97a052c19f08e6 0x3c4052829501fa 0x67c239849b0232) (w 0x79c0418167046e 0x161c0d3846d00c6 0x29602c856f000e 0x159c07e85970031)) (q (w 0x30401b83088183 0x3e42b3803905aa 0xb3c00385870106 0x164028856f0ebe) (w 0x32406140398132 0x13a41e1809c8183 0xf3c18e81e50f0a 0x20c184814b09ee))) (q (q (w 0x30e11b8296813b 0x161c2c880c10139 0x13a04ec56f000e 0x16240808111073e) (w 0x69424082df01aa 0xf41e381b309be 0x2842b380830612 0x1642b78567013a)) (q (w 0x26402880070b0e 0x13e00880398072 0xe402783c70eb1 0x5942b340398132) (w 0x6f2027c0590ade 0x1b0409e822504c2 0x3f425a82ed056a 0x69c23680830162)))))) (q (q (q (q (q (w 0x1c2c3819f0936 0x3062138308813b 0x159c04180f9013a 0x15bc0038587078e) (w 0x13c01c805101d2 0x30204ec0590132 0x15bc04180f90142 0x144003858700b2)) (q (w 0xe604e85670072 0x89411b813d02d1 0x11cc0d3846d02ce 0x8dc3b04051833e) (w 0x28c0088038813b 0xe62bc80990072 0x15bc052814500c5 0x26602c80070b0e))) (q (q (w 0x28e0e681cb0c61 0x18a027c011009d 0x69c23681e90c86 0x29604183090066) (w 0x100206ac0390b1d 0x1dbc23182370286 0x4bc13b827f0556 0x18fc086826303ae)) (q (w 0x12d408b82ef02ea 0x79c05b85510162 0x27c1e580590ade 0x67c23981a708da) (w 0x2341ff8044813f 0x83424c843d00ee 0x18e2022c05901f2 0x20c1dc80270066)))) (q (q (q (w 0xf4c09e80450b0e 0x167438084eb078a 0x69c23884f1013e 0x1642b780a10366) (w 0x2c402783f30072 0x392013c0d50192 0x7a403f80210332 0x42c1b6402184a2)) (q (w 0x841068335077a 0x13c403b858701c6 0x69c0f7808308e2 0x1642b7858f0366) (w 0x13c0d783f30072 0x842b74045804e 0x6cc0f7847101c6 0x6bc02783f300b2))) (q (q (w 0xf143554021804e 0xac29b84eb0df6 0x69c2788069044e 0x6cc23880e30066) (w 0x15fa015c0590ade 0x20c2c3802b0c4a 0x15bc2c785890b3a 0x164022802103de)) (q (w 0x9c02783f30072 0x9d439a82248043 0x72407782aa804f 0x5d411b8131049a) (w 0x100429a80ff07ea 0x162c25e82250b5e 0x159c02c80c90b52 0x67c24d81a708da))))) (q (q (q (q (w 0xae0f380390796 0x11613080a30531 0xcc31680270b02 0x31407b815304ea) (w 0x126c0d3846d0162 0x8ec3bc4027833e 0x9840bb81cd0442 0x11b407f814d049a)) (q (w 0xe42c585a9034e 0x892034c0c900b2 0x16a42c58069008a 0x11b402c80c9018a) (w 0xe40cf849b034e 0x169436c8212808b 0x5d412684070392 0xac2d780ff0aa2))) (q (q (w 0x126c02780b1016e 0x12f429b8013033e 0x100411b83cb0b1e 0xa2403c854500ee) (w 0x374031858703ce 0x69c23680590ace 0x1dd423140138072 0xf410081770efa)) (q (w 0x4c071825103d2 0x11c40f384010512 0x3740d3846d0366 0x16401c80210ace) (w 0x16401380448027 0x6c2c340278072 0x9f42bf80770066 0xa840f780e30922)))) (q (q (q (w 0x6cc2388013004e 0x842b3804f00b2 0x532009c0590ade 0x18fa00dc1450206) (w 0x159c02881d70726 0x4641e581e70132 0x11b42b785870106 0x8602c8007034e)) (q (w 0xfcc00e80250afd 0x75c028401d8706 0xaf418d803f0a6e 0xcc31c81b30106) (w 0x20c08c801d0612 0x163c1c1856f0b0e 0x6a00ec059000e 0x1c2c3808301fa))) (q (q (w 0x2a413486048037 0xc24019803d084e 0xa2406e81e50036 0x13c4010801d0ace) (w 0x3e42c781a708da 0x20c01c804f07e6 0x4c2b780070b0e 0x284052401b80b2)) (q (w 0x15bc2c380990ace 0x1c0d3846d0036 0x88a00ec0590026 0x5d409e824f013a) (w 0x69c23681c3038a 0x75c02b85368043 0x1642b781190042 0x58431840218066))))))) (q (q (q (q (q (q (w 0x88c11580a902ee 0x37401e80a303ca 0x13c401085670512 0x69c00e830908da) (w 0xfcc00d858f0142 0x161c0418039009e 0x164009856f000e 0x1fc04d82be8027)) (q (w 0x7fc125401b8106 0x4e0098578803b 0x514112801d0445 0x73424e401d803e) (w 0x53412681ed032e 0x61200fc0fd00ce 0x934011819708ca 0x8603f80ff029a))) (q (q (w 0x12b4047801d0165 0x1ba42c7401d88fa 0x4f41168239056e 0x151413c8241020a) (w 0xcec04285870c5e 0x67c26c84ad0abe 0x1642b780130366 0x96009855e8047)) (q (w 0x151439786af0b0d 0x8ec11f82410336 0x111c190833d06de 0x167421b845b03ea) (w 0x14242bc858f03ce 0x69c27f85110a36 0x1bea013c02502f6 0x8a2015c63f0092)))) (q (q (q (w 0x3342328551017a 0x13a41ef85870656 0x116c21283bd0782 0x79c0d38509086e) (w 0xfcc009855f0af2 0xb201cc027079e 0x161c1e084eb0eb6 0x17c212827f0642)) (q (w 0xf3c21b829f08b6 0x14240cf84ad03ce 0xfcc2bc8589034e 0x2ba013c039004e) (w 0x5fc25982e10a0a 0x14242bc80110ace 0x8c0bd81a70a36 0xaa013c0270b22))) (q (q (w 0x1af410a8567027a 0x16741a98587057a 0x69c278858f0afe 0x452015c0250046) (w 0xac1e3845d092e 0x18fa013c025004e 0x2c4251402b824a 0x67c2a8811308e6)) (q (w 0xb842bc80cd0086 0x159c18d817f0a6e 0x157c2bc80110afe 0x9c2c880230026) (w 0x167a011c0590ade 0x18bc0ab402786de 0xb609382af0a0e 0x79c01683e90451))))) (q (q (q (q (w 0x9409185790aa2 0x2ec115402d8046 0x442b3859702fe 0x4a409185790aa2) (w 0x8c0168591004a 0x8c3208024805b 0x24c1d74025805a 0xdbc317811d0b12)) (q (w 0x49c2bc858f045a 0x157c28381230aa2 0x1f4087402d8026 0x11e42c3862f0642) (w 0x13642c480e9041a 0xb41e381b3023a 0x49c2a2857900b2 0x4c2af81230aa2))) (q (q (w 0x18ca012c0250046 0x4fc0f081e5033a 0x8ac1188055006a 0x15e40bf817b0032) (w 0x14dc2a885050502 0x4a409185670b2e 0x16442af85790022 0x460118013004a)) (q (w 0x159a009c0270c5d 0x6342b3401983ae 0x960aa85668047 0x159a013c1490acd) (w 0x6bc0c8402d8382 0xe60e38566806b 0x159a01fc1d30acd 0x17342b3404383aa)))) (q (q (q (w 0x1262498566808b 0x159a027c1af098d 0x6bc17440518df2 0x15e2db856680ab) (w 0x159a02fc7530acd 0x12c2b3400f801e 0x18e0d785968097 0x161a033c72d0acd)) (q (w 0x440694069800e 0x1c615b80708023 0xe6203ec1450195 0x5c4342408585de) (w 0x1c4082408f878e 0x67c256824104f2 0x42038c1b309b2 0xf2c02f409384b2))) (q (q (w 0x9c01640998022 0x1d4225813b007e 0x9e04c80110046 0xb62c78505045d) (w 0x41a01fc35b0021 0xb42c84027804e 0x2660f98010805b 0x4204dc2830021)) (q (w 0x8c008409d8316 0x27e06780108047 0x42050c0d10021 0x9bc00840a3850e) (w 0x2a61388010814b 0x4203dc07b0021 0x9b400840af850a 0x2de18980108167)))))) (q (q (q (q (q (w 0x4205dc6670021 0x83c0084045808a 0x1260248010817b 0x42062c7ab0021) (w 0x12ac008404f809e 0x14602880108193 0x42065c0eb0021 0x15400840cd8d52)) (q (w 0x1d603a801080ab 0x42067c4830021 0x112c00840d1888a 0x6049800081a7) (w 0x4202fc05f0021 0x3c00840d58a46 0x3963818010801f 0x82008c0f30021))) (q (q (w 0x24c00e40218126 0x7e049801e803b 0xd32021c04300ad 0xaa42b84057866a) (w 0x17e02f81068127 0x29a074c0330c41 0x3e011800f017a 0x112049c0930ae5)) (q (w 0x4ea001c003000a 0x4ea002c07b0086 0x20c15d40438176 0x161c2c4856f064e) (w 0x17e1e6805e808b 0x17a028c051020d 0x1431f407b8046 0x9c03d8099069e)))) (q (q (q (w 0x1ee067800580a2 0x4ea053c0050175 0x14404c80a700ce 0x16013800500f6) (w 0x1dc07180330029 0x560d981ef08e2 0xfc2011c023020d 0x542af40518652)) (q (w 0x940018039001a 0x8c00280b1004e 0x1d404d813a800b 0x16002805e801b) (w 0x82c08d8003001d 0x3415580a50032 0x19c03a813b0092 0x140118119004e))) (q (q (w 0x1d409d400380be 0xc013806701a6 0x47a001c0590046 0xe8404540058c1a) (w 0x9a006c55d0a92 0xa4a001c0030096 0x159406680a904ee 0x2bc01a400f83f2)) (q (w 0xc0fc800f0152 0x15bc213814c801f 0x3c0ba80030b1e 0x6d4112400f819e) (w 0x54c01080e2802b 0x1b43c287c28033 0x78c2fa814d0456 0x11c400c4021828a))))) (q (q (q (q (w 0x1fc01040198366 0x11b40a28221044a 0xbe41564021834e 0x8f427483eb067e) (w 0x72c20a83c1083a 0x10dc22d8029084a 0x1424236817b09fe 0x7f40108023834e)) (q (w 0x2a40ba81df0abe 0xc007809b01ca 0x5d4072402187e6 0x10541218246804b) (w 0x1b419e819b0826 0xf9c22d86e503ea 0x5d40ef8027886e 0x7f404d80e50152))) (q (q (w 0x5ec28d851109fe 0x69c28481e30bea 0xc00780210ae2 0x84012802c8043) (w 0x514115400f801e 0x78c2fa81b88043 0x60409f80d6804b 0x940dd815302f2)) (q (w 0x2aa014c1e30bea 0x94c09885a500e6 0x14e42a385c90266 0xb4c00d402d8b02) (w 0x3a425281f5042a 0x1e42c3802d028a 0xa840f185bd0922 0xcc0f78077051e)))) (q (q (q (w 0x6cc23880e3007a 0x6e001800f0162 0xb7c0328001004d 0x45c2b6861b02ea) (w 0x15c42b585650b92 0x38c019803d0036 0x3c05883cb0542 0x6cc23881fd0272)) (q (w 0x5ec28d851109fe 0x69c28481e30bea 0x852000c55f0006 0x132c25285a70722) (w 0x163c0a280e908ce 0xa84248807f0b0e 0x78c2de817b0a22 0x11c4071803d03de))) (q (q (w 0xc00780b10366 0x322013c56f0037 0x129c210402d81de 0x8409d871d07a2) (w 0x15840ba80b3013a 0x1554016817b0a22 0xf2c0018001004e 0x106c1264001801e)) (q (w 0x78c2de85630f4e 0xc00d85610002 0x19cc16f830f0043 0xadc24481e309f2) (w 0x514000856303e2 0x9e001801b0ac2 0x9c2ac80950041 0x7c424481e309f2)))))))) (q (q (q (q (q (q (q (w 0x15840a280010ac6 0xf5a00dc0030036 0x13c40498673036a 0xd0c0a584f7034e) (w 0x15ac01985730ae2 0x6c2aa82a101c6 0x4058819f08fa 0xb72000c003001e)) (q (w 0x6e0cf847d0922 0x862c3808302a5 0x55c11d821d0045 0x54c03b86c306de) (w 0x8400183f3079e 0xa010c55f0002 0x862af80210e86 0xc840de821f08b5))) (q (q (w 0xbc05b866d02ea 0x69c284819f0936 0x1e42a280770006 0x6041ce80be8047) (w 0x164417085890d62 0x1fc0bd851b0046 0x11c407180b102a6 0xee42c380030366)) (q (w 0x42011c1b308e2 0x37c13b854d025a 0x150411e84510736 0x2c40118583094a) (w 0x11c40a980e300f2 0x109c0bd851b0366 0x157c00180210002 0x8e07681528043)))) (q (q (q (w 0x9e2cf836f010d 0x162416980530d2d 0x9c2c38089008a 0xf3c00d80ff0c5a) (w 0x8c01e80330606 0x9e00080030042 0xb7c0ef801507f5 0xcc0018311009e)) (q (w 0x52c27b819f095a 0x3fc2c880b1081a 0x8c01380330036 0x15bc2af80010042) (w 0xffc1cc400180b2 0x8941d4813d0d82 0xfc05181df0022 0x1c08c809f01aa))) (q (q (w 0x36c16540158ade 0x5400dc5510afe 0x6cc238856f0106 0x5ec28d819f095a) (w 0x56001800100d2 0x31c1b882190571 0xa4421b803b0102 0x20c022857f0b12)) (q (w 0x137c26c84710ade 0x8600380690366 0xc1e78001002a 0x6c04f82b2802b) (w 0x11c42b78083000e 0x540bd851b0366 0x56001800100d2 0x400a83cf0041))))) (q (q (q (q (w 0x1d0c18440158006 0x4034856f0106 0x5400780b10006 0x384358401580b2) (w 0xcc31685910546 0x5ec28d80db0612 0x1642b780830aa2 0x6e00a800100d2)) (q (w 0x27c00080070109 0x1b0400586188043 0x441d48021079a 0x46400d809f0146) (w 0x6e00a80590002 0x164406e80f50b1d 0x15940d384f100b2 0x6e00a80030036))) (q (q (w 0x18442a880b90351 0xf82010c0690b12 0x8dc09e82ab00a2 0x77c0a08167044a) (w 0x15bc08c80cd0022 0x67c25680a300b2 0x2c408483088023 0x1642b780830022)) (q (w 0x5402282b700d2 0x6c003802100b2 0x37418240118002 0xe7c172858f0b3a) (w 0xd2419c82d30682 0x137c02285890592 0xc2401e80070366 0x1a402c856f0106)))) (q (q (q (w 0x4402c800f0162 0xc0c00080030036 0xc52000c55f002a 0x18fa007c5870c5e) (w 0x2d2008c0010756 0x400ac63f0252 0x6c015800e8037 0x16400080110142)) (q (w 0x6e00084590023 0x86008804d0001 0x2842018059001d 0x4008801b0042) (w 0x3e00e819e8003 0x1512008c3350cad 0xc5c0df401b80f2 0xc09085448043))) (q (q (w 0x157c02c856f0afe 0x41e3869a8047 0x4c03c8086804f 0x15bc2af85450046) (w 0xbbc008401380b2 0x6c00e40118002 0x4001819f0b1e 0x3c001401b8026)) (q (w 0x1bc2ad400f8002 0x84120846d09e2 0x6c29e8561034e 0x1642b780130006) (w 0x6e00080968027 0x4c00a84590025 0x5603885448027 0x76009862f0b0e)))))) (q (q (q (q (q (w 0x862a280210b1d 0xc0098587003a 0x760ed80608027 0x4e02c80130add) (w 0x1a4003862f0029 0x8402c80130ade 0x4c2b780690006 0x424a401380b2)) (q (w 0x163c041800e802b 0xa94030400f8ade 0x23c0098131015a 0x125c31f80218002) (w 0xf1c00d806b08ba 0xcd435c40238002 0x16a015c0130002 0x2ec21581a3092e))) (q (q (w 0xc000804f05e6 0x76400980170262 0x4ec24b801c805b 0x13c179802d0856) (w 0x4c4000800301a2 0x157a00ec013002e 0x5d405281df052e 0x10342b783bd07f2)) (q (w 0x52c27b81a708da 0xac02c85870b22 0x31411b80af0046 0x182016c0130262) (w 0x4c40ec802d092e 0x4d2016c013002e 0x76c2af80610106 0xb401a80d30276)))) (q (q (q (w 0x2c42b781b308e2 0xac2c38017003a 0x402c80130262 0x7631f80030046) (w 0x5c2d2879b0985 0x419a801508aa 0xfba00ac0130262 0x240b980ad05b6)) (q (w 0x76c03080130016 0x4c400b870f0276 0xb5c1bb40098026 0x67c0b384ad0017) (w 0x27411b80a503be 0x4c400180af018a 0x8e02c856f0026 0x5d40e484270371))) (q (q (w 0x126c04d80d30556 0x8c0cf870f0012 0x4c09880030002 0x5600a8587003a) (w 0x8dc0ef800b03ed 0xc09c80c50882 0x16400981310002 0x2401a80d28017)) (q (w 0x15bc0cf84ad0016 0xf2402b85870006 0x16400a8001003a 0x125c01040098c7e) (w 0xf1c00d806b08ba 0x642c7400b8002 0xc2bf80410006 0x2c2b7855f07e6))))) (q (q (q (q (w 0x2e4060401580b2 0x6603485890106 0xc2420c81ff003d 0x1042c7859d0512) (w 0x1a400080030106 0x15fc2af80590ade 0x2e31f800b002a 0x2c2af86110009)) (q (w 0x34c02140058012 0xb8415081750162 0x1405183d10afe 0x157c00980010006) (w 0x32002c0090016 0x191c2a880d90032 0x137c2b785910c22 0x140a585ff0366))) (q (q (w 0x24005800300b2 0x77c06180c48013 0x406880a90276 0x2e00983d10262) (w 0x2c05882cb0afd 0x11c42b780690106 0x140cf84ad0366 0x24051800300b2)) (q (w 0x4a002c63f0abe 0x1631f8005024a 0x15c1e4808d0cf1 0x4c00083350022) (w 0x2e3af80048013 0x1b72006c5650009 0xd43d28017008e 0x35401f83d10132)))) (q (q (q (w 0x4c400080030146 0x19ec01840118026 0x340088017008e 0x360098131000a) (w 0x157a008c5cb0009 0x442c38059001e 0xef4196400b8016 0x17403e82890642)) (q (w 0x16242ce860d0106 0x1a4000855f0b1e 0xc30880590ade 0x3400580050ebe) (w 0xcdc3ae8054801f 0x1ebc09d809901a6 0x28c1e88017008e 0x340058007001e))) (q (q (w 0x4c00080030262 0xbfc2b74001800a 0x400181b308e2 0x1400480590b0e) (w 0xa421d81aa800f 0xcc2af856f00c6 0x184400080590c12 0x1c01385910006)) (q (w 0x18343c74009800a 0x161c0d9855f0ade 0x1e00380590012 0x73c06e83b50375) (w 0x40cf85370936 0x1e02c80070006 0x38c004c0b10195 0xdc012847102ea))))))) (q (q (w 0x157c29b80630366 0x1e00380010006 0xc7c07381750011 0x157c29b8083006e) (w 0x6cc0cf84710936 0x2442b780690006 0x100c00380590002 0x13000a)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h40 h48 h55 h59 h61 h67 h95 h96 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u56 := (R (R (R Z4137 u48 48) u112 112) u120 120)
  have u60 := (R (R (R Z4139 u48 48) u112 112) u124 124)
  have u62 := (R (R (R Z4140 u48 48) u112 112) u126 126)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R u18 Z1299 18),(R (R Z2747 u119 119) u125 125),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33)⟩,⟨Z525,(R u62 Z1510 62),Z3488,Z525⟩,⟨Z747,(R u98 Z1949 98),Z3829,Z747⟩,⟨Z1039,(R (R Z2275 u112 112) u124 124),Z4108,Z1039⟩⟩,⟨⟨(R u1 Z206 1),(R Z1363 u59 59),Z2922,(R u1 Z206 1)⟩,⟨Z606,(R u128 (R u96 Z1648 96) 128),Z3560,Z606⟩,⟨(R (R Z803 u32 32) u48 48),Z2064,Z3880,(R (R Z803 u32 32) u48 48)⟩,⟨(R u82 Z1107 82),(R u62 Z2339 62),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨Z320,(R u60 Z1404 60),(R (R (R Z3017 u114 114) u124 124) u126 126),Z320⟩,⟨Z630,(R (R Z1769 u3 3) u33 33),Z3635,Z630⟩,⟨Z924,(R u34 Z2128 34),Z3928,Z924⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z404 u104 104),Z1464,Z3321,(R Z404 u104 104)⟩,⟨Z687,Z1866,Z3745,Z687⟩,⟨(R u18 Z985 18),(R Z2196 u59 59),Z3975,(R u18 Z985 18)⟩,⟨Z1236,(R (R Z2645 u119 119) u123 123),Z1236,Z1236⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u82 Z1319 82),(R (R Z2752 u119 119) u125 125),(R u67 (R u65 Z125 65) 67)⟩,⟨Z545,(R u96 Z1538 96),Z3496,Z545⟩,⟨Z751,(R Z1984 u55 55),Z3837,Z751⟩,⟨Z1053,(R Z2299 u61 61),(R (R Z4124 u48 48) u112 112),Z1053⟩⟩,⟨⟨Z287,Z1369,(R (R Z2938 u59 59) u61 61),Z287⟩,⟨Z613,(R u128 (R u96 Z1652 96) 128),Z3575,Z613⟩,⟨(R u96 Z811 96),Z2077,Z3884,(R u96 Z811 96)⟩,⟨(R u82 Z1115 82),Z2364,(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨Z334,(R u96 Z1421 96),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z334⟩,⟨Z634,(R u67 Z1781 67),Z3644,Z634⟩,⟨(R u67 Z949 67),(R u98 Z2152 98),Z3940,(R u67 Z949 67)⟩,⟨Z1182,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1182,Z1182⟩⟩,⟨⟨(R u1 Z424 1),(R Z1473 u61 61),Z3328,(R u1 Z424 1)⟩,⟨Z714,Z1880,Z3773,Z714⟩,⟨(R u82 Z1007 82),(R (R Z2219 u111 111) u123 123),Z4034,(R u82 Z1007 82)⟩,⟨(R Z1256 u17 17),(R u60 Z2656 60),(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u82 Z1328 82),(R u62 Z2762 62),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u67 Z555 67),(R u63 Z1568 63),Z3527,(R u67 Z555 67)⟩,⟨(R (R Z773 u95 95) u111 111),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3858,(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2320,(R (R Z4136 u48 48) u112 112),(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1390 u95 95) u123 123),(R (R Z2961 u123 123) u125 125),(R (R Z298 u66 66) u69 69)⟩,⟨Z618,(R u98 Z1736 98),Z3589,Z618⟩,⟨(R u96 Z820 96),Z2093,Z3902,(R u96 Z820 96)⟩,⟨Z1130,(R u63 Z2394 63),Z1130,Z1130⟩⟩,⟨⟨Z346,Z1428,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z346⟩,⟨Z660,(R u67 Z1792 67),Z3683,Z660⟩,⟨(R u67 Z960 67),(R u98 Z2161 98),(R (R Z3952 u48 48) u112 112),(R u67 Z960 67)⟩,⟨(R u96 Z1210 96),(R (R Z2615 u55 55) u59 59),(R u96 Z1210 96),(R u96 Z1210 96)⟩⟩,⟨⟨Z498,(R (R Z1496 u95 95) u125 125),Z3337,Z498⟩,⟨Z719,(R (R Z1900 u69 69) u97 97),Z3787,Z719⟩,⟨(R u82 Z1012 82),(R u60 Z2226 60),Z4044,(R u82 Z1012 82)⟩,⟨Z1265,(R (R (R Z2699 u114 114) u120 120) u124 124),Z1265,Z1265⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z1337,(R (R (R Z2805 u114 114) u120 120) u126 126),(R u67 Z175 67)⟩,⟨Z565,(R u63 Z1573 63),Z3540,Z565⟩,⟨Z777,(R u56 (R u40 Z2017 40) 56),Z3868,Z777⟩,⟨(R u18 Z1081 18),(R (R Z2328 u111 111) u125 125),(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩,⟨⟨Z309,Z1397,(R u62 (R u60 Z2977 60) 62),Z309⟩,⟨Z622,Z1751,Z3596,Z622⟩,⟨(R u82 Z910 82),(R (R Z2114 u73 73) u97 97),Z3912,(R u82 Z910 82)⟩,⟨(R Z1153 u55 55),(R u63 Z2401 63),(R Z1153 u55 55),(R Z1153 u55 55)⟩⟩,⟨⟨Z391,Z1447,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z391⟩,⟨Z674,(R u98 Z1828 98),Z3722,Z674⟩,⟨(R Z965 u81 81),Z2188,Z3969,(R Z965 u81 81)⟩,⟨(R u96 Z1222 96),Z2636,(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨Z518,Z1506,Z3462,Z518⟩,⟨Z724,(R u40 (R u34 Z1916 34) 40),Z3806,Z724⟩,⟨Z1027,(R u60 Z2243 60),(R (R Z4056 u48 48) u112 112),Z1027⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2722 u55 55) u61 61),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u18 Z1303 18),(R (R Z2748 u119 119) u125 125),(R u67 (R u65 Z115 65) 67)⟩,⟨Z531,(R u96 Z1527 96),Z3489,Z531⟩,⟨Z748,Z1958,Z3830,Z748⟩,⟨(R Z1046 u17 17),Z2276,Z4109,(R Z1046 u17 17)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1364 u59 59),(R (R Z2933 u59 59) u61 61),(R u1 Z211 1)⟩,⟨Z607,(R u96 Z1649 96),Z3566,Z607⟩,⟨(R u96 Z806 96),Z2065,Z3881,(R u96 Z806 96)⟩,⟨(R u82 Z1108 82),(R u62 Z2348 62),(R u82 Z1108 82),(R u82 Z1108 82)⟩⟩,⟨⟨(R u67 Z331 67),(R u60 Z1410 60),(R u60 Z3091 60),(R u67 Z331 67)⟩,⟨Z631,Z1777,Z3639,Z631⟩,⟨Z926,(R u98 Z2145 98),Z3930,Z926⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z405 u104 104),(R Z1469 u61 61),Z3323,(R Z405 u104 104)⟩,⟨Z701,Z1867,Z3756,Z701⟩,⟨(R u82 Z997 82),Z2198,Z3976,(R u82 Z997 82)⟩,⟨Z1242,(R (R Z2646 u119 119) u123 123),Z1242,Z1242⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u82 Z1322 82),Z2753,(R u67 (R u65 Z126 65) 67)⟩,⟨(R u67 Z546 67),(R u96 Z1540 96),Z3500,(R u67 Z546 67)⟩,⟨Z752,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3839,Z752⟩,⟨Z1058,(R Z2300 u61 61),Z4127,Z1058⟩⟩,⟨⟨Z288,Z1370,Z2958,Z288⟩,⟨Z614,(R u96 (R Z1653 u95 95) 96),Z3577,Z614⟩,⟨Z814,Z2080,Z3885,Z814⟩,⟨(R u82 Z1119 82),(R (R Z2376 u112 112) u126 126),(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨(R u67 Z343 67),Z1423,(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u67 Z343 67)⟩,⟨Z647,Z1789,Z3651,Z647⟩,⟨Z950,(R u98 Z2154 98),Z3945,Z950⟩,⟨(R u56 Z1186 56),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u56 Z1186 56),(R u56 Z1186 56)⟩⟩,⟨⟨(R u1 Z426 1),Z1478,Z3331,(R u1 Z426 1)⟩,⟨Z715,Z1881,Z3774,Z715⟩,⟨(R u82 Z1008 82),(R (R Z2221 u111 111) u123 123),Z4038,(R u82 Z1008 82)⟩,⟨(R Z1259 u17 17),(R u60 (R u56 Z2664 56) 60),(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u82 Z1329 82),(R u62 (R u56 Z2767 56) 62),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u67 Z556 67),(R u63 Z1569 63),Z3536,(R u67 Z556 67)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3860,(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2323 u111 111) u125 125),(R (R Z4138 u48 48) u112 112),(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z300,(R (R Z1392 u95 95) u123 123),(R (R Z2964 u123 123) u125 125),Z300⟩,⟨Z619,(R u98 Z1739 98),Z3591,Z619⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2096,Z3906,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1132,(R u63 Z2396 63),Z1132,Z1132⟩⟩,⟨⟨(R Z350 u69 69),(R u96 Z1432 96),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R Z350 u69 69)⟩,⟨(R (R Z665 u69 69) u73 73),(R u34 Z1801 34),Z3706,(R (R Z665 u69 69) u73 73)⟩,⟨Z961,Z2171,Z3963,Z961⟩,⟨(R u96 Z1213 96),(R (R Z2616 u55 55) u59 59),(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩,⟨⟨Z501,(R (R Z1497 u95 95) u125 125),Z3339,Z501⟩,⟨Z720,(R (R Z1901 u69 69) u97 97),Z3789,Z720⟩,⟨Z1021,(R u60 Z2231 60),Z4045,Z1021⟩,⟨Z1268,Z2700,Z1268,Z1268⟩⟩⟩,⟨⟨⟨Z184,Z1341,(R u56 (R u40 Z2878 40) 56),Z184⟩,⟨Z572,(R u96 Z1644 96),Z3543,Z572⟩,⟨Z778,(R u56 (R u40 Z2021 40) 56),Z3873,Z778⟩,⟨(R u18 Z1087 18),Z2329,(R u18 Z1087 18),(R u18 Z1087 18)⟩⟩,⟨⟨Z310,(R u60 Z1398 60),(R u62 (R u60 Z2978 60) 62),Z310⟩,⟨Z624,Z1754,Z3613,Z624⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2115 u73 73) u97 97),Z3913,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1154 u55 55),(R u63 Z2402 63),(R Z1154 u55 55),(R Z1154 u55 55)⟩⟩,⟨⟨Z400,Z1452,Z3317,Z400⟩,⟨Z675,(R u98 Z1839 98),Z3733,Z675⟩,⟨Z970,(R Z2191 u59 59),Z3970,Z970⟩,⟨(R u96 Z1225 96),(R (R Z2641 u119 119) u123 123),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨Z519,(R u62 Z1507 62),Z3465,Z519⟩,⟨Z725,(R u98 Z1936 98),Z3809,Z725⟩,⟨Z1032,Z2253,Z4059,Z1032⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z2724 u55 55) u61 61),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1311,(R (R Z2750 u119 119) u125 125),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u67 Z543 67),(R u96 Z1528 96),Z3493,(R u67 Z543 67)⟩,⟨Z749,(R u40 Z1962 40),Z3833,Z749⟩,⟨(R Z1048 u17 17),Z2283,Z4111,(R Z1048 u17 17)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1366 u59 59),(R (R Z2934 u59 59) u61 61),(R u1 Z212 1)⟩,⟨Z611,(R u128 (R u96 Z1650 96) 128),Z3572,Z611⟩,⟨Z808,Z2067,Z3882,Z808⟩,⟨(R u82 Z1109 82),(R Z2351 u48 48),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u67 Z332 67),(R u60 Z1414 60),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R u67 Z332 67)⟩,⟨Z632,Z1778,Z3641,Z632⟩,⟨Z935,(R u98 Z2148 98),(R (R Z3931 u48 48) u112 112),Z935⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z421 1),(R Z1470 u61 61),Z3325,(R u1 Z421 1)⟩,⟨Z703,(R Z1875 u33 33),Z3763,Z703⟩,⟨(R u82 Z998 82),Z2205,Z4017,(R u82 Z998 82)⟩,⟨Z1247,Z2647,Z1247,Z1247⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u82 Z1323 82),(R u62 (R u56 Z2755 56) 62),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u67 Z547 67),(R Z1551 u126 126),Z3521,(R u67 Z547 67)⟩,⟨Z755,(R (R Z2006 u104 104) u111 111),Z3841,Z755⟩,⟨Z1064,(R Z2302 u61 61),Z4128,Z1064⟩⟩,⟨⟨Z289,Z1381,(R (R Z2959 u123 123) u125 125),Z289⟩,⟨Z616,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3579,Z616⟩,⟨(R u96 Z815 96),(R Z2089 u33 33),Z3886,(R u96 Z815 96)⟩,⟨(R u82 Z1120 82),(R (R Z2378 u112 112) u126 126),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R u67 Z344 67),(R u96 Z1425 96),(R u62 Z3195 62),(R u67 Z344 67)⟩,⟨Z648,(R u67 Z1790 67),Z3661,Z648⟩,⟨(R u67 Z951 67),(R u98 Z2157 98),Z3949,(R u67 Z951 67)⟩,⟨(R u56 Z1189 56),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨Z459,Z1481,Z3333,Z459⟩,⟨Z716,Z1886,Z3784,Z716⟩,⟨(R u82 Z1009 82),(R (R Z2222 u111 111) u123 123),Z4040,(R u82 Z1009 82)⟩,⟨(R Z1260 u17 17),(R u60 (R u56 Z2665 56) 60),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R u82 Z1331 82),(R u62 (R u56 Z2768 56) 62),(R u67 Z139 67)⟩,⟨Z557,(R u63 Z1571 63),Z3538,Z557⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2010 u111 111) u119 119),Z3861,(R (R Z775 u95 95) u111 111)⟩,⟨Z1076,(R (R Z2325 u111 111) u125 125),Z4153,Z1076⟩⟩,⟨⟨Z303,(R (R Z1393 u95 95) u123 123),Z2965,Z303⟩,⟨Z620,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3593,Z620⟩,⟨(R u82 Z906 82),Z2102,Z3908,(R u82 Z906 82)⟩,⟨Z1141,(R u63 Z2398 63),Z1141,Z1141⟩⟩,⟨⟨(R u40 Z357 40),(R u96 Z1437 96),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u40 Z357 40)⟩,⟨(R (R Z670 u69 69) u73 73),(R u40 (R u34 Z1810 34) 40),Z3716,(R (R Z670 u69 69) u73 73)⟩,⟨(R u67 Z962 67),Z2177,Z3964,(R u67 Z962 67)⟩,⟨Z1214,(R (R Z2619 u55 55) u59 59),Z1214,Z1214⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z1499 u95 95) u125 125),Z3341,(R (R Z510 u66 66) u73 73)⟩,⟨Z721,(R u40 (R u34 Z1906 34) 40),Z3801,Z721⟩,⟨Z1023,(R u60 Z2233 60),Z4053,Z1023⟩,⟨Z1274,Z2710,Z1274,Z1274⟩⟩⟩,⟨⟨⟨Z185,Z1344,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z185⟩,⟨Z588,(R u128 (R u96 Z1645 96) 128),Z3553,Z588⟩,⟨Z779,(R u56 (R u40 Z2027 40) 56),Z3874,Z779⟩,⟨Z1100,(R u62 Z2335 62),Z1100,Z1100⟩⟩,⟨⟨Z314,Z1402,Z3001,Z314⟩,⟨Z626,Z1763,Z3620,Z626⟩,⟨Z917,(R u34 Z2119 34),Z3919,Z917⟩,⟨(R Z1155 u55 55),Z2488,(R Z1155 u55 55),(R Z1155 u55 55)⟩⟩,⟨⟨(R Z401 u104 104),Z1453,Z3318,(R Z401 u104 104)⟩,⟨Z678,(R u98 Z1841 98),Z3735,Z678⟩,⟨(R u18 Z972 18),(R Z2193 u59 59),Z3971,(R u18 Z972 18)⟩,⟨(R Z1231 u120 120),(R (R Z2642 u119 119) u123 123),(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩,⟨⟨Z522,Z1508,Z3467,Z522⟩,⟨Z726,(R u98 Z1937 98),Z3823,Z726⟩,⟨Z1037,Z2258,Z4104,Z1037⟩,⟨Z1288,(R (R Z2726 u55 55) u61 61),Z1288,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u82 Z1316 82),(R Z2751 u125 125),(R u67 (R u65 Z118 65) 67)⟩,⟨Z544,(R u96 Z1529 96),Z3495,Z544⟩,⟨Z750,Z1971,Z3835,Z750⟩,⟨Z1051,(R Z2297 u61 61),(R (R Z4115 u48 48) u112 112),Z1051⟩⟩,⟨⟨(R u1 Z213 1),(R Z1367 u59 59),(R (R Z2935 u59 59) u61 61),(R u1 Z213 1)⟩,⟨Z612,(R u128 (R u96 Z1651 96) 128),Z3574,Z612⟩,⟨(R u96 Z809 96),Z2076,Z3883,(R u96 Z809 96)⟩,⟨(R u82 Z1114 82),Z2362,(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨(R u67 Z333 67),(R Z1415 u32 32),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R u67 Z333 67)⟩,⟨Z633,Z1780,Z3642,Z633⟩,⟨(R (R Z940 u3 3) u17 17),(R u98 Z2151 98),Z3934,(R (R Z940 u3 3) u17 17)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2525,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z423 1),(R Z1471 u61 61),Z3327,(R u1 Z423 1)⟩,⟨Z704,(R Z1877 u33 33),Z3765,Z704⟩,⟨(R u82 Z1000 82),(R (R Z2217 u111 111) u123 123),(R (R Z4025 u48 48) u112 112),(R u82 Z1000 82)⟩,⟨Z1248,(R u60 (R u56 Z2652 56) 60),Z1248,Z1248⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u82 Z1325 82),(R u56 Z2757 56),(R u67 (R u65 Z128 65) 67)⟩,⟨Z548,(R u63 Z1566 63),Z3524,Z548⟩,⟨Z761,(R (R Z2007 u104 104) u119 119),Z3854,Z761⟩,⟨(R (R Z1070 u69 69) u81 81),Z2307,(R (R Z4135 u48 48) u112 112),(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z293,(R (R Z1389 u95 95) u123 123),(R (R Z2960 u123 123) u125 125),Z293⟩,⟨Z617,(R u98 Z1735 98),Z3582,Z617⟩,⟨(R u96 Z817 96),Z2091,Z3897,(R u96 Z817 96)⟩,⟨Z1129,(R (R Z2379 u112 112) u126 126),Z1129,Z1129⟩⟩,⟨⟨(R u67 Z345 67),(R u96 Z1426 96),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u67 Z345 67)⟩,⟨Z654,(R u67 Z1791 67),Z3665,Z654⟩,⟨Z952,(R u98 Z2160 98),Z3951,Z952⟩,⟨(R u56 Z1192 56),Z2594,(R u56 Z1192 56),(R u56 Z1192 56)⟩⟩,⟨⟨Z497,(R (R Z1495 u95 95) u125 125),Z3335,Z497⟩,⟨Z718,Z1892,Z3786,Z718⟩,⟨(R u82 Z1011 82),Z2223,(R (R Z4041 u48 48) u112 112),(R u82 Z1011 82)⟩,⟨Z1262,(R (R (R Z2694 u114 114) u120 120) u124 124),Z1262,Z1262⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u82 Z1332 82),Z2789,(R u67 Z172 67)⟩,⟨(R u67 Z558 67),(R u63 Z1572 63),Z3539,(R u67 Z558 67)⟩,⟨(R (R Z776 u95 95) u111 111),(R u56 (R u40 Z2014 40) 56),Z3866,(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z1077 18),(R (R Z2326 u111 111) u125 125),(R u18 Z1077 18),(R u18 Z1077 18)⟩⟩,⟨⟨Z308,Z1394,(R u62 (R u60 Z2966 60) 62),Z308⟩,⟨Z621,Z1746,Z3594,Z621⟩,⟨(R u82 Z907 82),(R (R Z2112 u73 73) u97 97),(R (R Z3909 u48 48) u112 112),(R u82 Z907 82)⟩,⟨(R Z1151 u55 55),(R u63 Z2399 63),(R Z1151 u55 55),(R Z1151 u55 55)⟩⟩,⟨⟨(R u40 Z362 40),(R Z1444 u124 124),(R u63 Z3246 63),(R u40 Z362 40)⟩,⟨Z671,(R u98 Z1827 98),Z3719,Z671⟩,⟨(R u67 Z963 67),Z2183,Z3965,(R u67 Z963 67)⟩,⟨(R u96 Z1216 96),(R (R Z2620 u55 55) u59 59),(R u96 Z1216 96),(R u96 Z1216 96)⟩⟩,⟨⟨Z512,Z1500,Z3439,Z512⟩,⟨Z723,(R u34 Z1910 34),Z3803,Z723⟩,⟨Z1025,(R u60 Z2239 60),Z4055,Z1025⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2721 u55 55) u61 61),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1355,Z2912,(R u1 Z205 1)⟩,⟨Z605,(R u128 (R u96 Z1647 96) 128),Z3559,Z605⟩,⟨Z782,(R u56 (R u40 Z2030 40) 56),Z3875,Z782⟩,⟨(R u82 Z1103 82),(R u62 Z2337 62),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨Z315,(R u60 Z1403 60),(R (R (R Z3012 u114 114) u124 124) u126 126),Z315⟩,⟨Z628,(R (R Z1768 u3 3) u33 33),Z3632,Z628⟩,⟨Z922,(R u34 Z2122 34),Z3923,Z922⟩,⟨Z1156,Z2499,Z1156,Z1156⟩⟩,⟨⟨(R Z403 u104 104),Z1455,Z3319,(R Z403 u104 104)⟩,⟨Z681,Z1852,Z3739,Z681⟩,⟨(R u18 Z981 18),(R Z2195 u59 59),(R (R Z3972 u48 48) u112 112),(R u18 Z981 18)⟩,⟨Z1235,(R Z2644 u123 123),Z1235,Z1235⟩⟩,⟨⟨Z524,(R u62 Z1509 62),Z3472,Z524⟩,⟨Z735,(R u98 Z1948 98),Z3826,Z735⟩,⟨Z1038,(R (R Z2270 u112 112) u124 124),(R (R Z4105 u48 48) u112 112),Z1038⟩,⟨(R u18 Z1290 18),Z2745,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
