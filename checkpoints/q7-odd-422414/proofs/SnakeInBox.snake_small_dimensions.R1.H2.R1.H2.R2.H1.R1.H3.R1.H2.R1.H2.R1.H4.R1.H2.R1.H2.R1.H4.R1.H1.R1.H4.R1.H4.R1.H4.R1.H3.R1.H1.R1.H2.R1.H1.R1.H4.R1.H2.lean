import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2076497 : Store4 := (node (node (node (node (node (lf 90119) (lf 35737416622097) (lf 136903762026649) (lf 3162443)) (node (lf 17043571204103) (lf 136901614297241) (lf 1044962122311188646) (lf 83572547584016)) (node (lf 100615582834823) (lf 1679561) (lf 66528306159701) (lf 827422)) (node (lf 56628540153895) (lf 1712209) (lf 3424537) (lf 126456722931776))) (node (node (lf 4764803079) (lf 16308953267) (lf 53332555817037) (lf 3490139)) (node (lf 10035389090457605750792) (lf 103366643826858) (lf 59930565173323) (lf 133050571571216)) (node (lf 1269787) (lf 7047094345) (lf 1135043461982863572) (lf 16241279011)) (node (lf 7046832169) (lf 102157552558725185994768402) (lf 3227941) (lf 15705071722))) (node (node (lf 13745036271623) (lf 2007189) (lf 139103053652125) (lf 3309929)) (node (lf 14161191059) (lf 139101174472891) (lf 16980484331) (lf 126454038577176)) (node (lf 85772310036618) (lf 50032947060747) (lf 1711436585663037500) (lf 138550143057966)) (node (lf 128655344099466) (lf 6241820693) (lf 3326259) (lf 827482))) (node (node (lf 5033517067) (lf 35737953558569) (lf 860261) (lf 3342709)) (node (lf 1237015) (lf 106115490054320) (lf 15570960560) (lf 10469810204)) (node (lf 157232243326990) (lf 7315496973) (lf 3326211) (lf 13087752250)) (node (lf 3154468903) (lf 1777753) (lf 3408193) (lf 16912449637)))) (node (node (node (lf 548875) (lf 11879702673) (lf 136354006204568) (lf 3162451)) (node (lf 9961448974183116652550) (lf 136902151184537) (lf 66527500755017) (lf 95667175669776)) (node (lf 100065692762246) (lf 1630279) (lf 13724936101522781798484) (lf 16643981342)) (node (lf 100617059360903) (lf 1712333) (lf 3326235) (lf 138551351017536))) (node (node (lf 2617434119) (lf 102816619585683) (lf 68725718605901) (lf 3318163)) (node (lf 1204243) (lf 1548349) (lf 13355929156955920744490) (lf 10200793112)) (node (lf 50029859676187) (lf 7047028745) (lf 1693419988130267192) (lf 102266258800686)) (node (lf 89464347826477860678582280) (lf 133055135768770) (lf 3162407) (lf 16644595832))) (node (node (lf 9740205152083120300038) (lf 11437233557518980268054) (lf 1585320401323098192) (lf 3309933)) (node (lf 12013756563) (lf 12953559197) (lf 138554371817676) (lf 138548666662936)) (node (lf 10478164998020038606860) (lf 15772246155) (lf 139104597410012) (lf 13087719478)) (node (lf 7315234859) (lf 16443416787) (lf 3506487) (lf 16643981402))) (node (node (lf 11476787339) (lf 66524279136297) (lf 7047274595) (lf 3424633)) (node (lf 30238650343447) (lf 680003) (lf 1666395641519816754) (lf 136349911810076)) (node (lf 12953297041) (lf 14832771277) (lf 3514795) (lf 12483076154)) (node (lf 97318524510375) (lf 53332287348809) (lf 3522881) (lf 138553901154406)))) (node (node (node (lf 1597575) (lf 32439284424723) (lf 51133398212635) (lf 3408215)) (node (lf 9731956871) (lf 1414163272303001642) (lf 15638257865) (lf 9664225296)) (node (lf 10330573028832560988168) (lf 15503794375) (lf 16712114419) (lf 12482723875)) (node (lf 100067236438150) (lf 1712273) (lf 3359007) (lf 1597530))) (node (node (lf 10134610055) (lf 1515699) (lf 68725987057741) (lf 3490145)) (node (lf 5570207763) (lf 68723570860077) (lf 129207851638955) (lf 102264782405656)) (node (lf 50029859659795) (lf 14564335817) (lf 136904835801273) (lf 11677646894)) (node (lf 90068884478223274941366282) (lf 5973385299) (lf 3309867) (lf 786518))) (node (node (lf 1138699) (lf 1396146124410372118) (lf 1585320401323098192) (lf 3309935)) (node (lf 1220629) (lf 1135012671898730652) (lf 201217742258222) (lf 100066027552796)) (node (lf 14832345243) (lf 6241755211) (lf 1139544861982818492) (lf 12214640694)) (node (lf 4094009357) (lf 14564368533) (lf 3359035) (lf 15704342624))) (node (node (lf 13624500363) (lf 66524816023577) (lf 6913024039) (lf 3187075)) (node (lf 30238650327059) (lf 1728707) (lf 134706483716275) (lf 12214255646)) (node (lf 12886179984) (lf 15906480269) (lf 3244301) (lf 136351925076026)) (node (lf 96768768688294) (lf 48934106505241) (lf 3227973) (lf 136355683172466)))) (node (node (node (lf 106662426919046) (lf 11289920813158002606098) (lf 1558296054712582170) (lf 3293529)) (node (lf 783705509597364358) (lf 103916399648939) (lf 1925227) (lf 9664462864)) (node (lf 12416393353) (lf 1646665) (lf 139104933028053) (lf 737315)) (node (lf 3825541159) (lf 63228026200147) (lf 3490079) (lf 1597541))) (node (node (lf 13355901063) (lf 1548473) (lf 68725718491165) (lf 3195235)) (node (lf 3422773267) (lf 68723570745373) (lf 129207784521898) (lf 10201251864)) (node (lf 85231410240267290920763402) (lf 15638012041) (lf 136904768684216) (lf 126455514972206)) (node (lf 129205167022219) (lf 6241853525) (lf 3522863) (lf 16241279062))) (node (node (lf 1812062219) (lf 101167352135830) (lf 128658297348290) (lf 3424627)) (node (lf 1243039678521843730) (lf 175926223011888) (lf 15638077617) (lf 13087506460)) (node (lf 17044242358287) (lf 7315529805) (lf 3195139) (lf 136351656640566)) (node (lf 3288719403) (lf 1540279456911474758) (lf 3522875) (lf 15435874405))) (node (node (lf 112159850864778) (lf 12416639129) (lf 128108608413863) (lf 3416479)) (node (lf 47830836371463) (lf 630857) (lf 134156727763122) (lf 1597470)) (node (lf 417827) (lf 1663175) (lf 3178773) (lf 12885606464)) (node (lf 96218677297294) (lf 66526963769417) (lf 3162439) (lf 96218677297294))))) (node (node (node (node (lf 155655) (lf 35737416605713) (lf 136903761928345) (lf 3342667)) (node (lf 25840603766799) (lf 12953526425) (lf 127558852591782) (lf 85771570872336)) (node (lf 83573018345606) (lf 1745097) (lf 68727329415253) (lf 15435874334)) (node (lf 30239724199943) (lf 53331750395921) (lf 3490073) (lf 128655746220096))) (node (node (lf 1543626759) (lf 12550824083) (lf 68725987057755) (lf 3539291)) (node (lf 11879456905) (lf 103366643826842) (lf 7181459531) (lf 136349106503696)) (node (lf 17044376608787) (lf 5436416009) (lf 2039929) (lf 16643981347)) (node (lf 3825541129) (lf 102158438002440724053245970) (lf 3260709) (lf 16241279043))) (node (node (lf 22541666230281) (lf 1098981675520901268) (lf 121510263619740) (lf 3391851)) (node (lf 10403111059) (lf 12685107357) (lf 15906726093) (lf 128653061865496)) (node (lf 1286173) (lf 58829979607051) (lf 1711436585662906428) (lf 102266795671606)) (node (lf 1053944579064422538) (lf 7852433429) (lf 3359031) (lf 15435874394))) (node (node (lf 11476770955) (lf 35737953558553) (lf 893029) (lf 3252619)) (node (lf 17044108140563) (lf 1597507) (lf 1990771) (lf 126454307012636)) (node (lf 1288046537603203086) (lf 14832738507) (lf 3350935) (lf 12482953274)) (node (lf 3154468879) (lf 53332287348821) (lf 3440961) (lf 128658296356966)))) (node (node (node (lf 9518817198302440800262) (lf 12953460881) (lf 136354006106264) (lf 3277139)) (node (lf 96216999387275) (lf 1531963) (lf 66527500754985) (lf 100065222246416)) (node (lf 1253401) (lf 56630687899719) (lf 13724936103172250566740) (lf 16912449566)) (node (lf 127005875364007) (lf 14027432081) (lf 3391773) (lf 704579))) (node (node (lf 4764917767) (lf 133603213631667) (lf 68725718605853) (lf 3375457)) (node (lf 1543675923) (lf 35738222026797) (lf 130307900334283) (lf 10200834072)) (node (lf 50029725442067) (lf 14027399367) (lf 1693419988130136120) (lf 105564793733166)) (node (lf 1400875) (lf 116562394103954) (lf 3309863) (lf 16912449603))) (node (node (lf 110511187370119) (lf 1396146674501828646) (lf 193520556802136) (lf 3162479)) (node (lf 14161240211) (lf 16980123837) (lf 876647) (lf 10469228572)) (node (lf 10478164998020038557708) (lf 1053954476615417994) (lf 139104597409980) (lf 12214517814)) (node (lf 4094042157) (lf 14295916693) (lf 3522871) (lf 16912449626))) (node (node (lf 13624270987) (lf 66524279136281) (lf 7047274567) (lf 3449251)) (node (lf 47830836387863) (lf 811075) (lf 1666395641519685682) (lf 138548935098396)) (node (lf 12953264273) (lf 15906513101) (lf 3547567) (lf 126456320278586)) (node (lf 97318524510351) (lf 66526963769431) (lf 3547567) (lf 133056611369066)))) (node (node (node (lf 1204363) (lf 63225878470707) (lf 1558296054712647754) (lf 3424599)) (node (lf 11745239183) (lf 1414163272303001626) (lf 136904835915977) (lf 13087408144)) (node (lf 10330573028832560971784) (lf 13490512007) (lf 139104664576213) (lf 12885426211)) (node (lf 126455515504774) (lf 14027399313) (lf 3408159) (lf 786499))) (node (node (lf 11208351879) (lf 1548467) (lf 53332555702301) (lf 3514795)) (node (lf 1812127763) (lf 68723570860061) (lf 129758144512202) (lf 105563317338136)) (node (lf 32437673615371) (lf 15638077641) (lf 136905574121688) (lf 11677679662)) (node (lf 102816082649227) (lf 6241820755) (lf 3326251) (lf 827478))) (node (node (lf 1006739467) (lf 101717107957911) (lf 1859683) (lf 3482023)) (node (lf 15944596496403) (lf 1581121) (lf 15906709713) (lf 102265050841116)) (node (lf 12684861581) (lf 7315497035) (lf 1139544861982818492) (lf 126456051843126)) (node (lf 7315365933) (lf 16443482325) (lf 3391803) (lf 16241279072))) (node (node (lf 7453250302387237781643) (lf 66524279021593) (lf 6912794663) (lf 3219847)) (node (lf 47830836371475) (lf 1859779) (lf 133605898215603) (lf 12482723870)) (node (lf 12886147216) (lf 1712331) (lf 3211535) (lf 138550948364346)) (node (lf 792729753094504590) (lf 66526426882073) (lf 3260741) (lf 138554706460786)))) (node (node (node (lf 1105927) (lf 11289920815357025861650) (lf 1558295504352788506) (lf 3359067)) (node (lf 1187857) (lf 103916399648923) (lf 7315742819) (lf 9664503824)) (node (lf 14563877001) (lf 5436416071) (lf 16980582645) (lf 786467)) (node (lf 7046766631) (lf 63228026216531) (lf 3522847) (lf 15435874371))) (node (node (lf 13356032135) (lf 1515669) (lf 105181121517887267174711324) (lf 3342691)) (node (lf 5570256915) (lf 11658900734477227884572) (lf 1941613) (lf 10201284632)) (node (lf 85232590957988797898440714) (lf 8560262142083443769480) (lf 2072701) (lf 128654538260526)) (node (lf 102266259726474) (lf 7852466261) (lf 3162419) (lf 16643981398))) (node (node (lf 2885804043) (lf 101167352037526) (lf 133056343859394) (lf 3506547)) (node (lf 86321931657363) (lf 175926222979120) (lf 15839592656) (lf 10469687324)) (node (lf 1288046537603203086) (lf 5436448781) (lf 3227907) (lf 138550679928886)) (node (lf 26941189316623) (lf 1540279456911474710) (lf 3277117) (lf 15704342629))) (node (node (lf 112160656171146) (lf 16711622839) (lf 127008828350631) (lf 3506557)) (node (lf 47832447049751) (lf 11953940565911115726914) (lf 133605831098546) (lf 704542)) (node (lf 811043) (lf 1663119) (lf 3277077) (lf 12885639232)) (node (lf 1450033) (lf 53332287234073) (lf 3211591) (lf 1450033))))) (node (node (node (node (lf 548871) (lf 35737416572945) (lf 136354006204616) (lf 3211601)) (node (lf 25840603750411) (lf 16711688377) (lf 127008761233574) (lf 9663922192)) (node (lf 100065759912082) (lf 1745101) (lf 68727597867093) (lf 15704342558)) (node (lf 56628540203047) (lf 53331750363153) (lf 3522841) (lf 133053792796736))) (node (node (lf 2617368583) (lf 16308986035) (lf 53332555816989) (lf 3244381)) (node (lf 14027202705) (lf 103366643761306) (lf 7181459499) (lf 138548129792016)) (node (lf 17044376608779) (lf 7047159881) (lf 66528305946681) (lf 16912449571)) (node (lf 7046897705) (lf 102158438020455122562727954) (lf 3309861) (lf 16241942642))) (node (node (lf 40133852274697) (lf 1499191) (lf 138553297895580) (lf 3457387)) (node (lf 12013723795) (lf 16980091067) (lf 139104127639757) (lf 133051108442136)) (node (lf 51131384569883) (lf 12175328511995280900106) (lf 1711436585126035516) (lf 105565330604086)) (node (lf 3288703019) (lf 14564368595) (lf 3408183) (lf 15704342618))) (node (node (lf 13624254603) (lf 66524816023607) (lf 958565) (lf 3375481)) (node (lf 47830433718291) (lf 581699) (lf 64329148424243) (lf 128653330300956)) (node (lf 10537345169) (lf 15906480331) (lf 3449251) (lf 12482986042)) (node (lf 3154436111) (lf 66526426882133) (lf 3473729) (lf 133056342933606)))) (node (node (node (lf 1138823) (lf 105564995960976) (lf 51133398278219) (lf 3342675)) (node (lf 9731956875) (lf 33539064487963) (lf 13282128667113555558440) (lf 102264245534736)) (node (lf 10330573011789929414664) (lf 56630687883271) (lf 139104933028083) (lf 11677319203)) (node (lf 127005338427527) (lf 1712329) (lf 3490077) (lf 1597526))) (node (node (lf 4765048839) (lf 133602945163411) (lf 68725987057749) (lf 3408225)) (node (lf 1812111379) (lf 35738222026781) (lf 130307900334251) (lf 95667712540696)) (node (lf 50031738724379) (lf 14564270279) (lf 1693419987324829752) (lf 11677491246)) (node (lf 32438747488267) (lf 133055068520594) (lf 3457321) (lf 16913031292))) (node (node (lf 109960827576454) (lf 1396146674501828630) (lf 193520556802128) (lf 3211631)) (node (lf 14161436819) (lf 139101174472861) (lf 876591) (lf 10469269532)) (node (lf 10537361557) (lf 1679437) (lf 139104597278908) (lf 12214550582)) (node (lf 3288702989) (lf 14832836821) (lf 3211577) (lf 827488))) (node (node (lf 11476885643) (lf 35737953443865) (lf 7047274535) (lf 3506553)) (node (lf 47830433718279) (lf 1630403) (lf 1666395090623021106) (lf 286750)) (node (lf 10470228112) (lf 14027432077) (lf 3383707) (lf 128655343566906)) (node (lf 97318524477583) (lf 53332287348761) (lf 3178821) (lf 136355146301546)))) (node (node (node (lf 1597579) (lf 63225610002451) (lf 12765561280206010400794) (lf 3490135)) (node (lf 11745222795) (lf 1414163272302936090) (lf 16712016073) (lf 9664380944)) (node (lf 12416393367) (lf 15503777927) (lf 16980549875) (lf 548899)) (node (lf 126456052375686) (lf 1728595) (lf 3440927) (lf 1597536))) (node (node (lf 13355835527) (lf 1466517) (lf 68725987057693) (lf 3539297)) (node (lf 3422740499) (lf 68723839311917) (lf 129758144512170) (lf 10201096216)) (node (lf 50029859659787) (lf 15638143177) (lf 136905574121656) (lf 11677728814)) (node (lf 129205167055019) (lf 7852433491) (lf 3457327) (lf 15435874390))) (node (node (lf 1812045835) (lf 100617327796375) (lf 106993846205060452603936802) (lf 3359091)) (node (lf 46731190542357) (lf 1441187618913452080) (lf 15906709681) (lf 105563585773596)) (node (lf 14832607389) (lf 5167996941) (lf 3162371) (lf 128655075131446)) (node (lf 7315234829) (lf 9003002018649834406036) (lf 3473723) (lf 16643981408))) (node (node (lf 42333143965709) (lf 11511308769138242289688) (lf 128108608643271) (lf 3375485)) (node (lf 47832446984211) (lf 598083) (lf 134156727894226) (lf 12885426206)) (node (lf 319523) (lf 1712327) (lf 3244303) (lf 12885450816)) (node (lf 96768768688270) (lf 66526963769429) (lf 3293509) (lf 138555109113976)))) (node (node (node (lf 1006706695) (lf 12550856883) (lf 1810525) (lf 3391835)) (node (lf 44533509398543) (lf 103916399583387) (lf 7315742795) (lf 126453501706256)) (node (lf 14564139161) (lf 5973286983) (lf 16712114389) (lf 15435874339)) (node (lf 3825606697) (lf 50033618214931) (lf 3178789) (lf 15436636262))) (node (node (lf 7305658333200028598407) (lf 2007225) (lf 105181121531399715324264476) (lf 3178857)) (node (lf 5570453523) (lf 12953559227) (lf 68726792233005) (lf 10201333784)) (node (lf 102814874558611) (lf 1663051) (lf 68727329235005) (lf 133052584837166)) (node (lf 128655344124075) (lf 5973385237) (lf 3277107) (lf 16912449622))) (node (node (lf 5033287691) (lf 100617260679318) (lf 133056612294850) (lf 3539315)) (node (lf 10268876947) (lf 12953559225) (lf 15839592624) (lf 10469720092)) (node (lf 157232243359766) (lf 7315628109) (lf 3260675) (lf 105565599039546)) (node (lf 3288719399) (lf 1540279456911376406) (lf 3350935) (lf 16241279077))) (node (node (lf 1171471) (lf 106115288719513) (lf 127558852821190) (lf 3539325)) (node (lf 47832446984199) (lf 1679555) (lf 2007157) (lf 737310)) (node (lf 1315106069726691362) (lf 1630351) (lf 3326229) (lf 12885688384)) (node (lf 35737416622125) (lf 66526963769369) (lf 3293511) (lf 35737416622125))))) (node (node (node (node (lf 155659) (lf 12953460911) (lf 119311240331416) (lf 3244369)) (node (lf 25840603750407) (lf 16711622809) (lf 1908841) (lf 9663963152)) (node (lf 100065759912070) (lf 116561924391106) (lf 13724918087124272316500) (lf 16241279006)) (node (lf 88859811084653856798556166) (lf 1513254010118275088) (lf 3244315) (lf 136352327729216))) (node (node (lf 4764852231) (lf 16308920467) (lf 68725718605909) (lf 3342685)) (node (lf 7674638247921714299016) (lf 102816283967642) (lf 7181262891) (lf 85772107743256)) (node (lf 32437673631771) (lf 5973286921) (lf 1693419988130267224) (lf 100067235512366)) (node (lf 7046766601) (lf 133604958691475) (lf 3326245) (lf 16643981379))) (node (node (lf 40134926016521) (lf 31339772796951) (lf 138553297830044) (lf 3244397)) (node (lf 14161207443) (lf 139100906021021) (lf 16980484301) (lf 136349643374616)) (node (lf 10478164998020038606868) (lf 15772262603) (lf 139104127525053) (lf 12214362166)) (node (lf 4094009387) (lf 14832804051) (lf 3424567) (lf 16241279066))) (node (node (lf 10403045515) (lf 31339772715033) (lf 1892455) (lf 3408249)) (node (lf 17044108140551) (lf 614467) (lf 1666395641519816786) (lf 133051376877596)) (node (lf 12953297049) (lf 13758980237) (lf 3482023) (lf 12483035194)) (node (lf 11142049619144025096206) (lf 48934106603545) (lf 3506497) (lf 136354877866086)))) (node (node (node (lf 1204359) (lf 1466419) (lf 51133398278171) (lf 3359063)) (node (lf 96216999387271) (lf 11584825526706189451290) (lf 16712016103) (lf 105562780467216)) (node (lf 10330573028832560988180) (lf 12027736542807803314182) (lf 136905641320661) (lf 12214255651)) (node (lf 127005875298439) (lf 14027399313) (lf 3522845) (lf 737347))) (node (node (lf 11208302727) (lf 133603213598867) (lf 53332555767837) (lf 3440993)) (node (lf 3422724115) (lf 68723839311931) (lf 130307900137643) (lf 100065759117336)) (node (lf 32437673615379) (lf 15638012103) (lf 136905641238745) (lf 13087653934)) (node (lf 58827831894059) (lf 1744981) (lf 3244331) (lf 737366))) (node (node (lf 109961364447366) (lf 1396146674501730326) (lf 193520556769360) (lf 3285391)) (node (lf 7748434236364146507923) (lf 16980091037) (lf 843823) (lf 95667980976156)) (node (lf 12684861595) (lf 5436448843) (lf 139104060407996) (lf 12214599734)) (node (lf 7315267629) (lf 16443449557) (lf 3277113) (lf 15435874400))) (node (node (lf 13624369291) (lf 66524816023593) (lf 6913024071) (lf 3539321)) (node (lf 47832447000599) (lf 1663171) (lf 134706483716307) (lf 11677319198)) (node (lf 12886179992) (lf 15906611405) (lf 3260681) (lf 133053390143546)) (node (lf 96218744414351) (lf 66526426882121) (lf 3195205) (lf 138554169589866)))) (node (node (node (lf 1597587) (lf 11289668611578869858322) (lf 1558296054712647706) (lf 3539287)) (node (lf 11745222791) (lf 1414162721943142426) (lf 136355080093896) (lf 9664413712)) (node (lf 14563877015) (lf 1035937878814244998) (lf 16443662549) (lf 704547)) (node (lf 3288670247) (lf 50033618231379) (lf 3473695) (lf 827459))) (node (node (lf 11208417415) (lf 2007219) (lf 68725718556701) (lf 3162467)) (node (lf 5570224147) (lf 68723839311901) (lf 129758144315562) (lf 13087473688)) (node (lf 50031738740763) (lf 14564270217) (lf 136905573990584) (lf 11677769774)) (node (lf 129204361715851) (lf 5704933397) (lf 3506479) (lf 15704342614))) (node (node (lf 2885787659) (lf 101167352135846) (lf 133606435250403) (lf 3391859)) (node (lf 1243039678253408274) (lf 175926223011896) (lf 15906513073) (lf 10469531676)) (node (lf 8117414155484147122316) (lf 6241787981) (lf 3187075) (lf 133053121708086)) (node (lf 1433647) (lf 48934106587159) (lf 3506491) (lf 16912449632))) (node (node (lf 9887797121270329483274) (lf 12953526455) (lf 128108608643239) (lf 3391869)) (node (lf 30238650327047) (lf 630851) (lf 134156727894194) (lf 548894)) (node (lf 352291) (lf 1712271) (lf 3457297) (lf 13087801408)) (node (lf 96768768655502) (lf 53332287332377) (lf 3342661) (lf 96768768655502)))) (node (node (node (lf 2617319431) (lf 12282388627) (lf 53332555817045) (lf 3440987)) (node (lf 10035389090457605750796) (lf 102816351084699) (lf 7315742763) (lf 128652524994576)) (node (lf 7969822186296669536392) (lf 5973352521) (lf 16980549845) (lf 15704342563)) (node (lf 3288670217) (lf 63227757748243) (lf 3195173) (lf 15704342595))) (node (node (lf 1122313) (lf 2007229) (lf 139103053717661) (lf 3211625)) (node (lf 10403094675) (lf 106115557187741) (lf 13429720636300764741676) (lf 10201374744)) (node (lf 102814874558603) (lf 58829979623499) (lf 1711436585663037532) (lf 136351119769646)) (node (lf 128654538793098) (lf 7852499029) (lf 3309875) (lf 786522))) (node (node (lf 5033385995) (lf 1515577) (lf 827491) (lf 3309941)) (node (lf 10537345173) (lf 12953559217) (lf 15839396016) (lf 10469769244)) (node (lf 157232243359758) (lf 6241755149) (lf 3293443) (lf 12482797626)) (node (lf 3288719375) (lf 1540278906820018198) (lf 3375425) (lf 16643981413))) (node (node (lf 17043571204107) (lf 136902151184567) (lf 127558852821158) (lf 3383707)) (node (lf 100615582834835) (lf 1745091) (lf 68727597867123) (lf 786462)) (node (lf 1368103) (lf 114362766901390) (lf 3375385) (lf 12885729344)) (node (lf 35737416622121) (lf 103972048106303450790821912) (lf 3342663) (lf 35737416622121))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16423fbc331060d 0x1fee2ef87f98cfe 0x19fc2ef47fd82ba 0x200609b815c8fff) (w 0x200e3e487090ee2 0x17a2402c0c30545 0x201e16d85e98ad6 0x166416d85690bcd)) (q (w 0x202e09082a29013 0x178c406c66b0cd1 0xb6c408c529101f 0x205609b87669027) (w 0x18ba40bc45708f9 0x206e33488198cd6 0x18aa40ec52b089e 0x19fc332481f8ff2))) (q (q (w 0x208e33f862a9043 0x1742412c81f089d 0xa5431585d18cfe 0x17d431485a4904f) (w 0x572414c2fb02fa 0x20ae09b8825904a 0x12ca410c8210b85 0x20be177882d85e6)) (q (w 0xc1a418c25f04b1 0x113a1c7c38b071e 0x15ac2cd48338c56 0x20d609b815f0b37) (w 0x96241bc1b503f1 0x62412d48398456 0x13bc259483b8202 0x20fe11582a0907b)))) (q (q (q (w 0x1b72420c0fb1001 0x1bca421c2d7055a 0x962422c6ef036a 0x4dc0af484781c2) (w 0x212e11780189093 0x16742ddc6710b75 0x92a426c17d0432 0x11e424b484f84ca)) (q (w 0xabc16a4851865e 0x21561c4830690a7 0x215e0fa806b096d 0x582405c2a91015) (w 0x17442ef485981d2 0x58242ec29110b7 0x130426d485f8b2a 0x218e0c5847e90c3))) (q (q (w 0x1cac3a28781091e 0x219e26084b290cb 0x21a616c87fb02c1 0x62435c2c70545) (w 0x18cc318486d8f1a 0x1134438c5e710df 0x15962b285c690e7 0x178243ac81f0899)) (q (w 0xb6443bc6770cf2 0x186e33f861a90f3 0x15a42eb487b8c56 0x174e33c85d290fb) (w 0x21f4310487f8b26 0x22063c8801890fb 0x220e3b2813d027e 0x62442c61b0ce9))))) (q (q (q (q (w 0x1ddc00c48878f5a 0x222e3ca80189113 0xb62446c7610031 0x159c2da488f90e2) (w 0x16d633f85c28acf 0x177a448c80f0a55 0x225612788938b6a 0x172244bc20f0525)) (q (w 0x166412788998ad2 0x227633586129137 0x22861ee889f8b2a 0x1994451c67f0c1d) (w 0x229e2b28594914b 0x22a62cc889904a1 0x62455c0c30211 0x15ac2dc48ad8e92))) (q (q (w 0x1d2c13287ba8b73 0x62c12e48af8ef2 0x1d2c1f587589163 0x228c31548b38e9e) (w 0x19da45bc3dd116b 0x15a42cc48b98cf2 0x16663ff860e8ad3 0x1d3c3be82650fa9)) (q (w 0x1734339859e8fff 0xaf43b145cd82fa 0x22f62f682fa9177 0x169a45fc4cf0919) (w 0x7e22b1c17d0ac6 0x7e22d3c1b3012a 0x183c1ee48c180ce 0x231628685369187)))) (q (q (q (w 0x231e151806d0541 0x232639a81b31115 0xb82465c1b5096d 0x174c2e248cd840e) (w 0x234622b84b4919f 0x1844469c6790c39 0x13ea46bc41711ab 0x123c3f448d988ae)) (q (w 0x185c2cd815a91b7 0x23761cd841682b7 0x1ed246fc2070e81 0x19ac42f48e1891e) (w 0xbb418b45c78b8e 0x238e450816090bf 0x7e2472c18b0905 0xe6c3e148e78316))) (q (q (w 0x1baa475c7e511d3 0x1b8a476c2af055a 0x1dba477c76b055a 0x7e2478c6e7055a) (w 0x169c00c48f38366 0x12122d3c6f90de6 0x58247ac2ed05e6 0x230415248f79012)) (q (w 0x1cbc00c48c18366 0x1b7c09487be91f3 0x2540d981f491f7 0x1374199849691fb) (w 0x87415048ff89be 0x3fc11482589203 0xcc419a84e09207 0x1cc41f5873e920b)))))) (q (q (q (q (q (w 0x1cd426687d0920f 0x1f5c21587be9213 0x124419d490b8dbe 0xa8c3b3433b871a) (w 0x243e10082da921b 0x195232cc66b0cb1 0x12ec26e49118cfe 0x245643b82d69227)) (q (w 0xa8a228c81b08a1 0x199a48bc2310472 0x177c16b49199172 0x247642d82929237) (w 0x167448fc6710aa9 0x14a2490c17d0016 0x14042954923890e 0x24961fe852a8a03))) (q (q (w 0xa8a493c4ff0e11 0x19e432b49298552 0x24ae0fd84de8caf 0x83c2b6865509d1) (w 0x249c385456d8bbe 0x155c2aa800a8cab 0x93c410852c8aaf 0x24b60e081f8924f)) (q (w 0xa8c2ef82a905ad 0x98c13286c6925f 0x216e42d82949263 0x24ce39382650e55) (w 0xa5a49ac38d060d 0x15ac2ec49378426 0x176625d85448ad7 0x1144492c26b1249)))) (q (q (q (w 0x174433a445187fa 0x24ee21a853e9273 0x1ae034806b0971 0x12d249ec26505b5) (w 0x6d40fa493f8982 0x13f4154854c9283 0x251626085489287 0x1ea24a3c2650de9)) (q (w 0x9324a4c77704ca 0x15324a5c2d71126 0x13f42a6494d846e 0x233c148494f883a) (w 0x19163298644919f 0x25462a7823f0a91 0x190a4a9c2130525 0x13f42a546438cf2))) (q (q (w 0x255e24884da92ab 0x18224acc4bb09b5 0x256e2f686098ce2 0x14aa4aec2fb0742) (w 0x19c4300495f89fa 0x2586243852c8c03 0xb042a6496389c2 0x259e0bf824e92cb)) (q (w 0x11f24b4c26b0f0d 0xacc36a496b8622 0x25be24b84da92db 0xc1a4b8c4bb1255) (w 0x8f429c4973878e 0xfcc29549758a66 0x624bcc4ff12ef 0x247c2f6497b8d6e))))) (q (q (q (q (w 0x97248fc2fb0016 0x8ac153497d8456 0x26061e7854892ff 0x260e3d7812d0db5) (w 0x111a447c88f0895 0x962222c445060a 0x111e11582a30472 0x1a2a4c2c3d309e9)) (q (w 0x1d024c3c7270106 0x227c1ed49898a9a 0x263640f844a9317 0x3ac0ae498f82ba) (w 0x264e15982949323 0x9624cac22b09f5 0x19e42c94997843e 0x10c13981109333))) (q (q (w 0x267622b84f49337 0x9324cfc87f0529 0xadc16b45c78b8e 0x224644882d69343) (w 0x113a4d1c48f09c1 0x269e1ee89a5916a 0x200430ec9990c39 0xe1a4ccc1370832)) (q (w 0x1554302800b0102 0x17b42f786710ce6 0x15561a7805d05f6 0x26a61ce8397123d) (w 0x14b40fd848709c1 0x26b613889ab85b6 0x26be11b823f0541 0x22824d8c12702b9)))) (q (q (q (w 0x26ce4c880eb07da 0x112a4dac4230831 0x26e620b89b790f6 0x188427386330cb5) (w 0x15842ee86029377 0x1ca24dec00b068a 0x8ac27b49bf8456 0x270e28b84f49383)) (q (w 0x226430a49c588ae 0x271e15187289133 0x9324e4c20f0499 0x27360ae89cb914e) (w 0x14da4e7c4c10e81 0x206422549d18462 0x1f41bf46138c26 0x172423982509033))) (q (q (w 0x274e07d86310c66 0x273e2258423139d 0xf6c4eac89f02c1 0x2286450815c93af) (w 0xff422549d981f6 0x19fc31589ce93b7 0x241c2c8c8010b22 0x1ccc377873501f6)) (q (w 0x18b422549cf8e62 0x14fc33bc6770cf2 0x164439449dd8846 0xb1c36745918dde) (w 0x108c212874113bf 0x274c33f88c293c3 0x27844c448c38c56 0x230c22589898846))))))) (q (q (q (q (q (q (w 0x3ac2c8822b0e4e 0x1ce410787330dde 0x10041e687350d5a 0x13e439889d107c2) (w 0x27743a049d38a1e 0x13e24f0c4fd0a26 0x12ec4f089e38442 0x10744c449e58e66)) (q (w 0x3ec461844a9313 0x13e410789891187 0x1c9c4e7872913c2 0x1bbc39a890713ca) (w 0x1ce425d87310e66 0x17de2fb82fa9313 0x112a4e7c12102b9 0x274c4c449e1883a))) (q (q (w 0x20043944989938a 0x112c41185c2938b 0x208e07485c3849a 0x170a4e9c8770a89) (w 0x1132499c7271266 0x59c22249e58702 0x27a6269853293cf 0x268230ac6330c29)) (q (w 0x172a4f5c6350bd2 0x27ac22545cb8bd6 0x27b6159829293d7 0x57a4f7c5cb04a1) (w 0xc5c1bf49f1903e 0x96401b8192862f 0x130c18349f384ae 0x2626397898913eb)))) (q (q (q (w 0x57243dc87b0899 0x19c42f649f781f6 0x1c9a2f6c2fb0c6e 0x18a432f49f9888e) (w 0x27ee17d85090bea 0x18bc4fec89d07b5 0x3ac150859093ff 0x13dc35684ad07da)) (q (w 0x14dc4e88239050e 0x1cc439983c9078a 0x262439784c3060e 0x27e22c8c7350dde) (w 0x183c1ed80e101f6 0x4dc31587290cfe 0x241c4dc844b0242 0x1bbc39a84230b22))) (q (q (w 0x13043a08733072a 0x9622c8c9890e62 0x88427b460f818e 0x17c417d467f8a22) (w 0x26264db84128be3 0x20ca4fcc3150909 0x8fc15148338702 0x280e24785329403)) (q (w 0x12da502c50d0a91 0xa5a503c1ab067a 0x150a504c729026e 0x14444f14a0b89fa) (w 0x283609b841893c7 0x13ea2fac5f505f5 0xb5a507c4f5046e 0xa642a54a1184e2))))) (q (q (q (q (w 0x8cc2a54a1389f2 0x25ba50ac50d09f2 0xf844e84a178712 0x13e4393820f1186) (w 0x1cc4377851113c6 0x28543a084230e72 0xa0441c4a158b22 0x285650a87349433)) (q (w 0x4dc09489df0e51 0x164450a8a1693bf 0xbea50bc72f060e 0x285c399495b92b6) (w 0x18863198620942f 0x1cca50dc0fb0499 0x18bc2254a15942a 0x14ac334866b0846))) (q (q (w 0x1c9c1158a088cd3 0x282610784231186 0xaa44ef828f0e51 0x28243a0854b1426) (w 0x113c31886330bae 0xe041b984b70356 0x1bbc39a890712de 0x1ce427c820f0e66)) (q (w 0x145c3988591142a 0xaa4170428f942e 0x282615f82a28c63 0xc1a509c48709b9) (w 0xa5c3944a15868e 0x28762438526942f 0xa3c50fc457141d 0x288624784da851f)))) (q (q (q (w 0x288e12c803704ad 0x116a512c27f0a6d 0xbc41d5445b85e6 0xea617883a88757) (w 0xd2a1d6c2f10759 0x5dc0d8434b85de 0x6c6230848c82ef 0xd12246c4650a11)) (q (w 0x1194285434585ce 0x141e23285068a13 0x86210dc1790435 0x5e410b421982f2) (w 0x12fe23184be842f 0xe821d2c2e90749 0xba41d143a185d2 0x61e0ba81868747))) (q (q (w 0x1152187c2e5061d 0x118445f445582f6 0xcee188833a8a17 0x26f2426c1791099) (w 0xba44d448bf85ce 0x157e2af800a9353 0x2a2b0c5610015 0x156c00545598ab2)) (q (w 0x2e2ae800a8ab7 0x5f22aec59d02f9 0x16840be459d8b3e 0x16862d1817c8b3f) (w 0x6a20bec5a502f9 0x17bc17d41a98b5a 0xbee2f982fa8b47 0x13422d2c64d09a1)))))) (q (q (q (q (q (w 0x192c26845ad8ca2 0x162e33c858a89a3 0x15da2c0c66b0b01 0x194c0d445778ca6) (w 0x160e31985828353 0x16122c6c6330b19 0x17ac2c745858bd6 0x17ae33886368b1f)) (q (w 0x16a22f7c6710bf1 0x19c426845a98ce2 0x17ce339863889a3 0x16722acc6730ab1) (w 0x19cc2d1459d8ce6 0x156e331855a8b47 0x17c22cfc6630b3d 0x193c2b745f18cc6))) (q (q (w 0x2e327800a8adf 0xbea2d0c64f0b41 0x18a42fe42fb8c9e 0x17f631486188bf3) (w 0x17d22afc6290abd 0x17742be45f58c52 0x16262ee85888afb 0x17022d9c5dd0b65)) (q (w 0x17742b045c18bba 0x117c17584548ac3 0x1776179845888ab 0x6230cc2f30031) (w 0x1e6400c462985c6 0x18de37c80188c67 0x6231cc79d0031 0x1b6400c464b8f4a)))) (q (q (q (w 0x193e3d480188c9b 0x62328c7a10031 0xf942fa46538d26 0x174c149466387de) (w 0x19c609689ec8cd7 0x2642339c59b1001 0xab416b4679826e 0xeac06684f68d27)) (q (w 0x122424588288db3 0x122e03681be8913 0x57a3ccc5e905b1 0x157c2df49bd8c3a) (w 0x14ac45283da8b7f 0x289e265873893db 0x164a331c66302f9 0x2034296466b8cd6))) (q (q (w 0x28ae09489f69453 0x25ba516c6cf0dde 0xf1c4c24a2f898e 0x13dc1e484fa930b) (w 0x28ce26484da9463 0x158a51ac61d0835 0x221420c4a37856a 0x10ac0968a398a8a)) (q (w 0x274c16c4a3b8566 0x28fe06383aa947b 0x1512520c5610c75 0x7ec16c4a438552) (w 0xb6c407852c948b 0x137c26d81fb090e 0x29261ca84f8948f 0x28f2418c20f1061))))) (q (q (q (q (w 0x136c27084bb03f6 0xfcc4fe4a3d891e 0xb042a749fd8b2a 0x18c612f86309497) (w 0xb5a526c0fb11ed 0x221420b4a4f8bd2 0x105c46a83da94a3 0x294e1cd83f301d6)) (q (w 0x105a4f6c0ef13d9 0x12ec26f4a558c3a 0x29442a14a578a8a 0x139c250853e94a3) (w 0x105a250c8b90826 0x29662a1867109ca 0x150a52dc7fb05ad 0x21e42a14a5d89ca))) (q (q (w 0x297e163854c90f3 0xf6a4fec0eb13f9 0xcc00c4a6181de 0x211e107884694c7) (w 0x139a4f6c26b13d9 0x17d43204a6589fa 0xfcc07589d694cf 0x29ae07583da94d3)) (q (w 0x199416b89430a55 0x29b630b88a30bd2 0x29be25f85f50c91 0x18fc0d84a7183a6) (w 0x11bc273459d8b3a 0x14aa53ac3d914e7 0x26b253bc24d09ca 0x16543fc880d0bbe)))) (q (q (q (w 0x29ee10784e894f3 0x14da53ec12113ed 0x4b452c4a7f89fa 0x10ac20b4a598856) (w 0x8fc2a74a818252 0x26ee4dd84129507 0x12ca542c48709b5 0x21bc2274a8786c6)) (q (w 0x223c3954a898bce 0xaa426f81fb0596 0x131c2a4854b06d2 0x256e4ad83a29517) (w 0x13bc4b783691289 0x6940d84a8d88ae 0x10fc2208306951f 0x277c367854f1523))) (q (q (w 0x104a549c72f0252 0x115c1ca84b3067a 0xf344c04a95851e 0x150c0e984be9303) (w 0x191c25f4a978a7e 0x14fc2438958897f 0x8dc15146478a4e 0x2a6e2f684549533)) (q (w 0x13a254ec395082d 0xcac26d4a9f88aa 0xccc26e432b865e 0xb6c395432f89be) (w 0x2a8e437844a9543 0x149a552c4570965 0x145427b4aa7891a 0xf7405b83a49553)))))))) (q (q (q (q (q (q (q (w 0x2a3c2954aab87b2 0x91c10b4a8f8a4e 0x17c4312843a848f 0x15040e782d8955b) (w 0x184c1ec4aaf856a 0x2ace33b85429563 0xb5c55ac8710895 0x17d43248a96956f)) (q (w 0x157c2d581868c93 0x27fe4ff844a952f 0x112a55cc2ad111d 0x20f44a24abb886a) (w 0x97c4b0483d8982 0xa9c11982a4957b 0x2b0643a815c957f 0x2b0e198833510c1))) (q (q (w 0x8ac393826b0499 0x177c16d4ac5841e 0x2b2609f82a4958f 0xc2423e4acb8372) (w 0x2b3e1548542959b 0x2b4618084911465 0x191e45c880d0c8d 0x2a02569c45509cd)) (q (w 0x254256ac59311a6 0x8ac12b4ad7898e 0x20e612f883895b3 0xb642a281fb1225) (w 0x18d431685e91172 0x244e51e8381089a 0x5da51ec4fd0a69 0x123c48945af8b5e)))) (q (q (q (w 0x2b6e01d81909227 0x11f256ec4c70a91 0x96a56dc47f15b6 0x14da56fc25d0462) (w 0x130c2594ae187c2 0x2b9624a830695c7 0xc1a573c49308f9 0xf6a574c4030802)) (q (w 0x123c4ba49a5934a 0xf341b487f695d7 0x2bb624a89748fef 0xb5a577c2890a71) (w 0xabc16c4af1855e 0x146c13d853495e7 0x2bde162854c95eb 0x3ac4d34af98a36))) (q (q (w 0xcce199897495f7 0x14da57ec22904b9 0x2c0628e8aff84f6 0xb0c581c21d0545) (w 0x299622a8a64960b 0x12ca583c48710c1 0x3640864b0988b6 0x2c2e157888e821b)) (q (w 0x150a57fc51115fd 0xabc4894b0d922a 0x2c461988ad0961f 0x10942a682cf0d9d) (w 0xaa45274b13883a 0x2c56074815c949f 0xa8a58bc2810a6d 0x89427c4b198456))))) (q (q (q (q (w 0xe044ac4b1b8a22 0x18ac33a84490a7e 0x1b6427a44498846 0x256611589f28db3) (w 0x1ce252cc2b314b1 0x2c7639d84cb091e 0xc3a58fc4c715d1 0x158445f85ff05f2)) (q (w 0x105c015805f0166 0x2ce1ed83d90826 0xd120cbc1971051 0x64a17cc8bd0c02) (w 0x14641834193891e 0x97c1448aa08bff 0x280c2f98a648c03 0x158a532c4670b4a))) (q (q (w 0xb5c16d82b5040a 0xe1c12f82890e56 0x168c27e86050a6e 0x1cb439b86490bee) (w 0xa1c29b46498e1a 0x2c8629f84fd1543 0x1264226864906b2 0x29861f68a608c93)) (q (w 0x2c8e29c828115b5 0x2802592c05f05f1 0x59c5164b27846e 0xf64015830e945b) (w 0xe6c0594b2987b6 0x112650e84488167 0x191e31686470c5d 0xd642264a1d8896)))) (q (q (q (w 0x2b0c4c084049657 0x19942244b2d8982 0x228c4888a748893 0x29d61cd84ff0892) (w 0x169448885f315a5 0xe6c27f8a750892 0xcf42338b088b4b 0x29d61a38ae28be7)) (q (w 0x2b4e0e680531241 0x112a571c4ff0a85 0x168c2fd481b9036 0x2cc61818442965f) (w 0x932599c81b1249 0x3ec0b04b3589ca 0x2c2619e8b08966f 0xe6c05985f30825))) (q (q (w 0x17ce30d88a30932 0x141a54ac5911529 0x13e259cc5f50cbe 0x120a59dc801137e) (w 0xeec59c4b3d890e 0x259c2414b3f8a7e 0xf7429a830904be 0x1ab420380ef0a1e)) (q (w 0x13f45674b418e62 0x24d61c48934959f 0xc1c1c684951465 0x2d164c688489687) (w 0x280a5a3c5110a65 0x26041834b498a22 0x18d25a5c4c11586 0xf1c1474b4d900e)))))) (q (q (q (q (q (w 0x11644c24b4f928a 0x27a41838a05169e 0x1254501872f0712 0x10124f4c50d0a66) (w 0xa5a5a7c301060a 0x2c25385bd0432 0x4dc07c807f0832 0x2dc4dc4b519092)) (q (w 0x210409b880116a2 0x26fe4df8726816f 0x115c4b5c49112d5 0x2d4e18483dc96a3) (w 0x2ca5aac81b0a59 0x112c31588a30c36 0x26f64de84168167 0x2c27685bd042d))) (q (q (w 0xf6c015846f01f6 0x18ac451891107b2 0x2cc0988135026e 0x12641cd89b90896) (w 0x12cc25d8b2096af 0x186c45c8413067a 0x22fa590c62b0c5a 0x3cc09a8b59869e)) (q (w 0x5840af841301f2 0x19225adc7f90c36 0x1552324c5df0cea 0x2d6c20984170262) (w 0x113432485558c36 0x1cdc575845b1642 0xfa41f183ed0d5a 0x1cb43868b5707c2)))) (q (q (q (w 0x1cf4398839b0932 0x1cd437787330e82 0x1ce456683d88c93 0x18ac2658b1d1146) (w 0x2b3639d839b0896 0x289c591c48f1645 0xf845adc3ed0d5a 0x192439d845d159a)) (q (w 0x1ccc39e87350e5e 0x128c27346498e62 0x169430d89110826 0x1cfc48384ff0892) (w 0xe6c3a087350c92 0x112639887330e7a 0x1ca22d2cb511529 0x13f440084f9044a))) (q (q (w 0x12ec356853f01d6 0x12545a384db0806 0x18d42cd828f071a 0x1ab2324c62d1172) (w 0x3ac39487271432 0xf6c09b80e101f6 0x228c32483951372 0x28663a0844b0c56)) (q (w 0x290a54ac4571645 0xbe439482a306a6 0x48409a813709e6 0xe5420984171642) (w 0x18b4324861b1172 0x126439687370c56 0x192653a830689e7 0x180429b850f09de))))) (q (q (q (q (w 0x137c0fd85550bbe 0x12541478591072a 0x13cc2268381168e 0xfa41f183ed0d5a) (w 0x1cbc24c8a1907c2 0x1d04386872d0e6e 0x143c59d872689df 0x1ab42038b4101d6)) (q (w 0x28f429f44f38e62 0x136c0fd84bb0c02 0x10045a183891346 0x13ca2aac7410e5e) (w 0x2c442aa8407078a 0x18d42e5859b0bd2 0x18b445c862b1146 0x132c39c8b1d0896))) (q (q (w 0x1ccc22484ef0e76 0x2d2439a87310dde 0x13bc39d84cb0e72 0x1cc437787330892) (w 0x2d2439c44f38e6a 0x13cc1f0873b0996 0x1ccc377873109de 0x16ba277c7350892)) (q (w 0x3e402e81c70ab6 0x200420c82970526 0x8ac3948849026e 0x13e410788c30e4e) (w 0xa3c1c6864709fa 0x1c343968395073a 0x126431a856b0b36 0x18ac30d85a50e72)))) (q (q (q (w 0x20e429644f38896 0x3ec23587290e4e 0xf6c1ec813701c2 0x169439c84f31372) (w 0x2034315861b1146 0x24ca279c44b0c5e 0x8ac39380fb145a 0x155610781370e52)) (q (w 0x16461518acf09f1 0x155435680eb1589 0x48409b87290b22 0x8ac05b87288b23) (w 0x13f42ba84f90112 0x1c9c07c853f0ab6 0x57c0ae8343093a 0xe742c8841913ee))) (q (q (w 0x138c386872d072a 0x18d42b585cb0b36 0x18b445c862b0c36 0x8ac49440b78896) (w 0x127439487270a8a 0x104c090813701f6 0x1cec05b89b907b6 0x228c30d88b909e6)) (q (w 0x241c225862b0c5a 0x1cc439a84ef0e7e 0x112439987410dde 0x112c2f9862a816f) (w 0x104c5328b088893 0x126439e861b1222 0x29d42ff853689df 0x12540fd845b0c02))))))) (q (q (q (q (q (q (w 0xe0443084df091e 0x13bc2ef862b089a 0x1ab448384c10e5e 0x130422483e107da) (w 0x1cf41cd870d0e5a 0x83c27644ef8e62 0x1ca420982a30946 0x277c09b861b1222)) (q (w 0x112c4dc862b0242 0x16462fa865e89e7 0x13cc1f08b5b120d 0xe6c277873b08ba) (w 0x1bbc398872f0e7a 0xeac14744ef8e66 0x9645618981045a 0x1ab407082810a6e))) (q (q (w 0x27dc4c8815d0e4e 0x1cc4286854b13be 0x110a279c4c10e66 0x13f44a2854b059e) (w 0xe3443084870a4e 0x169626083010606 0x12cc41e8a8d12e5 0x2a4c1ca8415067a)) (q (w 0x13cc39f85a5051e 0x18bc2cd861b101a 0x1cbc22586350c56 0x13bc26087330dde) (w 0x1802147c0b70e6a 0x14dc3fc81fb0bbe 0x143427986ad09be 0xf8448383ed13d2)))) (q (q (q (w 0x1bbc39884c1051e 0xa3e39a80b709de 0x3ac4118801137d 0x29241ed4415841e) (w 0x2ba435680eb082a 0x14cc29a8a8b04be 0x18ac58e859b1146 0x1434397844b0c6a)) (q (w 0xf8458e8532882b 0x271220ac50d082a 0x285a279c0eb158a 0x106439384a70456) (w 0x13cc356855513ee 0x4dc4e344f3841e 0x257a2aac12113be 0xe5412c84f904be))) (q (q (w 0x57420b872701c2 0x2034279855513ee 0x166c2e5856b0c36 0x112c31a862b0c5e) (w 0x1cec20a873f120e 0x1cc439a84ef051e 0x2de05b87330dde 0x27e2147c1bb0971)) (q (w 0xc542414415831e 0x1cca279c18f09df 0x2dc39a87410846 0x169615482d88aab) (w 0x12cc25a83490375 0x17ce30a865a8b5f 0x153a2ffc4fd09d5 0x1b3c20e84c1059e))))) (q (q (q (q (w 0x1ccc39a80b7084a 0x147c18346018aaa 0x1244356cb130c8f 0xc44356470d8e5e) (w 0x107456b870d08fa 0x1ccc39a80b70aaa 0x289c397860108ba 0x2b9a300c6010e76)) (q (w 0x28144b746ad8622 0x2c4a386c307098e 0x2dc2aa86010a2a 0x209205bc7330e6a) (w 0xe6c1ed45558702 0x1ca61cd83d88c03 0xa8a397c4ff1121 0xe6c4eb47339096))) (q (q (w 0x23541ef473781d6 0x21f414a47398826 0x208e07581608e77 0x153241cc51b0a6d) (w 0x1fdc299483d8a36 0x3a42e348c38a92 0x24ce28a854c9253 0x136a4afc5150a95)) (q (w 0x15224b9c30706de 0x26fe26384db0a5e 0xe6c4e2ca5513ed 0x277e21a8ab2938f) (w 0x1e24f4c45709ed 0x4b420b436786ce 0xdc0638018942f 0x7dc0c684589433)))) (q (q (q (w 0x13fc43c4459836a 0x1d6c16386d090f3 0x2c2a513c423084a 0x6dc25b4a2d8846) (w 0xd6c1de8828947b 0x5240a3819d039a 0x27ae21a89ea9487 0x223a532c4f90ead)) (q (w 0x1d62545c2b7086a 0x6d41534a8d84e2 0x2b0e03680189527 0x21ce211887315e5) (w 0x12e2562c5d9096d 0x6ac0fa4acd88ae 0x35a573c295159f 0x2bca584c5570af2))) (q (q (w 0x13fc53249d393a6 0x9c455b4a6589fa 0x133c3a94b0b87fa 0x4bc09985609627) (w 0x7f40ff855c963b 0xabc42d8af29643 0x4c409a855e90b7 0x2d062128ab89677)) (q (w 0x2d0e0fe81ff02f9 0x13e25a3c4230e99 0x153400982330756 0x7b41bf85150696) (w 0x1d2423e848308ba 0x132c393875310c2 0x21843aa8905099a 0xcb419a83030602)))))) (q (q (q (q (q (w 0x2d1c3ad8b518662 0x7b40c84b47883a 0x120c2708b5b8066 0x11243a64b5d8ea6) (w 0x2d741bf84ab0e96 0x1c3c3a388170eae 0x11f45a3833107c2 0x11263a9832d066a)) (q (w 0xa9430d8a0d0e85 0xd2c225806f0c56 0x7a42a3837f067a 0x1bc43a68b5103da) (w 0xf8451984e109b6 0xcc419683350602 0x1d542668727168e 0xcb419a84830892))) (q (q (w 0xcf440c44498ea6 0xa9409089b502be 0x1d0c2cd861b036a 0xaa415786350c56) (w 0x81c3a2888f0896 0x1384378874d03f6 0x1d5439388610eb6 0x2d1c22484cb099e)) (q (w 0xcc4196833507c2 0x132c5ae44498e9e 0xd941bf45478eaa 0x123c2a384db06cb) (w 0x1d542658753169e 0x8cc2a68a328a8f 0xd2c03881f908ee 0x89c4564b4786f6)))) (q (q (q (w 0x2d1c1bf8097012a 0x133439384f909ea 0x2d1e3aa84cb0ea6 0x287627f84231439) (w 0x4dc5a8c4251371 0xb1416787430da2 0x1d6450e875b0a9a 0x11741cd847d091e)) (q (w 0xf3c1e28b470eae 0x1d342a38307079a 0x1d4c378874f0e96 0xf843a487550996) (w 0x2d5c3a545478892 0x1d1c3a784230de2 0x1d5c2a383e10e1e 0x2a1c4a24b478e9a))) (q (q (w 0x2cb4247852f08b6 0x1d6c43084c11696 0x2a1e2a38749168e 0x2d1e1e783c509e9) (w 0x28345aec2250e85 0x108c225862b0c36 0xf3c1e2875b09f2 0xcf41a383071696)) (q (w 0x1d3c22483e10e92 0x2d143a14b5f8de2 0x13e43ad884b0846 0xc141e783c51696) (w 0x12da5a2c3e10e92 0xc1c26184df03d6 0x1f404a8097168a 0x1bc43a78b5f06fe))))) (q (q (q (q (w 0x1d243a984cf0e4e 0x2a1c3a685470892 0x115c5a38648968b 0x1d245438b4516bf) (w 0x2ca2a3c5470892 0x23c0fb4a878846 0x1ce0db8072811f 0x1d6a5a2c1b50549)) (q (w 0x1d1c4a2874b150e 0x2a1e23384990e1e 0x6d446584d703e9 0x83c0bb829696c3) (w 0x16c42a284f90562 0xe6c2af83530eae 0x1fc04080f3117e 0x21244008a0d082e))) (q (q (w 0x22e45b08743026e 0x18b42cd856b0c36 0x108c22786350c56 0xe444a2868b0eb6) (w 0x1c3c3a384cf0e4e 0x2d1a2d8c4990702 0x2d2c3ad4b6388ae 0x2d8c543875696cb)) (q (w 0xddc3a585b10ea6 0xf841e783c506e6 0x1bc43a485470fee 0x1d2442a45b18e9e) (w 0x16c62d885470892 0x21561cd898b1001 0x13e22d8c5b10e99 0x11f422e898b8466)))) (q (q (q (w 0x26042a684d30e92 0xf3c26587530fee 0x11241c48307078a 0x16c43aa85470e92) (w 0x1d6427f8526950f 0x117423e8487091e 0x132c3a987490eae 0x129c14b4b678eaa)) (q (w 0x7da5b4c137141a 0x2d725b5c47709b2 0x2d9c27c820f16d2 0xe2418383c5079e) (w 0x108c2b587490892 0x18bc4068a870eb6 0x113c31a862b0c36 0x1d542a3874f0702))) (q (q (w 0x151e37883e10b62 0x1d322d8cb6b0905 0xf141d545478a8e 0x2d760ca81f8950f) (w 0x1ca415487990c2d 0x2d1c51987570a9a 0xf8418283cd079e 0x1d0a3ccc5470612)) (q (w 0x14d421189af161e 0x101c26382870eb6 0x136c3cc8307080a 0x11ec23c87450972) (w 0x7d40fc81fb040e 0x1d2c2a384490e92 0x216c3ad447b8e9e 0x81c26387998e8a))))))))) (q (q (q (q (q (q (q (q (w 0x123c4d184db03f6 0x11243a48307080a 0x2da65a3875696cf 0x1d6c5198a1d08ea) (w 0x2dae182854707c2 0x10345a384530951 0xf64394844b0eae 0x175c322861510de)) (q (w 0x12ec15482950baa 0x1d645b589810a9a 0x2d9c1e683cf0802 0x1d0c09b89b30d5e) (w 0x6ac0db81b30eaa 0x1d3418483e108f6 0x342248375062e 0x151c3a580950e92))) (q (q (w 0x151c1bc874f0de2 0x1d6c56b8b4a881b 0x1d5c059841d0846 0xf8438787470e92) (w 0x1d343a78b5f0eaa 0x13343aa84490e92 0x1c9c26787530e96 0x1104386440d881a)) (q (w 0x2d0442d86d10eb6 0x1d143a7874d026e 0x1d0c0d581fb040e 0x232c25b84df0de2) (w 0x29d41c484c308b6 0x1d243a984cf0e4e 0x136a220c347060a 0x29d41c484c308ea)))) (q (q (q (w 0x16662cc8af288f7 0x1756394839b11ad 0xf84224847b0881 0x108c5ab44418a8e) (w 0xf8438787470e9e 0x2d943a587570e9a 0x2c2a23dc7490882 0x11ec3784645855e)) (q (w 0x1c36211844a88f7 0x6740e780bd1099 0xa4c4dc854505ae 0x108c09b82af15e6) (w 0x15144b882d891af 0x14c4296875892e3 0x151415482e104be 0x138426f84870976))) (q (q (w 0x7e2298c3e1040e 0xa8442580350076 0x25c43a182a9036a 0x1d24298874511ae) (w 0x108c27185470ea2 0x22e431a856b0bd2 0x1c34317880d0c5a 0x10342a3837507c2)) (q (w 0x133c3938b4b0eb6 0x1d3423d8b630ea6 0x11043a48449060e 0x1012220c74f0de2) (w 0x1fdc183836f1442 0x1d4c2248749079a 0x11ee22087550996 0x1b44298c2cf0a99))))) (q (q (q (q (w 0x235e21184250eb6 0x18ac451872916d1 0x138423a88d70896 0xc241f082d903f6) (w 0x1d5426587530e96 0x11ec3a685470882 0xa4c3a148d7879e 0x103c27c820f045e)) (q (w 0x1ca41ec844b0eae 0x179c2e888a310de 0xf843a788d70bbe 0xc54456874b0612) (w 0x11043aa84cb0ea6 0xf3c3a6840d0a8e 0x1d242248307078a 0x11e41be81f691af))) (q (q (w 0x13224b8c20709c2 0xc1c1e7847b0a9a 0x260622087490892 0x90c50e82270ead) (w 0x291c2a9825f0eb6 0x235c3a782a91302 0x1d3418a88ad07c2 0xc1c1e783d108f6)) (q (w 0x25c43a287490892 0x133439384cb0ea6 0x151c20684410eaa 0x151a2a9c759169e) (w 0x8e44c048d786ea 0x2884263851b0a6a 0x154c2658753091e 0x25c6220875511ae)))) (q (q (q (w 0x1d0c368813d02ad 0x2c3c15482b701ba 0x11242118913080e 0x11ec3a6840d115a) (w 0xc143ad8547062a 0x28844b88a3306e2 0x123c27082070e8a 0x235c2a984cb0ea6)) (q (w 0x11043aa84cd0e4e 0x103607588e281bb 0x7da06ec0dd0e9d 0x108c29f44418412) (w 0x11ee157872e8893 0xf622a3c3c5147d 0x102a2a9c41b11aa 0x2a9a204c4090606))) (q (q (w 0x8bc151440b8b22 0x89428884f68b23 0xa9406482a08e4f 0x238e247848291af) (w 0x13a24b8c12902bd 0x5fc49349818426 0x287623e8485090e 0xb6a4a5c2631295)) (q (w 0x31400c4895912a 0x2b5e4068528954f 0x96a5a7c1b3157d 0x98c44a4b578316) (w 0x2d7e0c88484912b 0x2d9610083910d2d 0x2d9e10083910d31 0x110a5b4c3350905)))))) (q (q (q (q (q (w 0x15342a58b6b86de 0x13aa5b6c4f70536 0x84c1254b6f8426 0xbac22f892096e3) (w 0x177c2da824a88bf 0x156c2b8807696e7 0xcc01a848480ef 0x203427f8528806b)) (q (w 0x2dd61008af28ae3 0x1f4a48cc9190a81 0x123c23f4b7789f2 0x2da61888b6896f3) (w 0x27d25bdc2b51051 0x34c0a34905920a 0x125426d40d38256 0x2d1c28686d88257))) (q (q (w 0x27d628684f713a2 0x1b625bec0fb07b5 0x274427b4b7f968e 0x171a5bfcb7f13a3) (w 0x235c31b4b8181f6 0x7d40f8803300ce 0x7c40338a629707 0xe6c4dc4a6383ea)) (q (w 0xa9446b8a62970b 0x246648c8528970f 0x6245c4c10104b9 0x13841b584c89717) (w 0x206c2954b8d89ba 0x2e3e22b84849037 0x12125c8c2390541 0xf1c1d54b938612)))) (q (q (q (w 0x2e461188b90972b 0x2e5e21184250dd5 0x2e663b384250da5 0x13725cdc4250da1) (w 0x108c3ad4b9d8982 0x1b7421a87ca973f 0x14342a54b97972e 0x184e30986009743)) (q (w 0x12e22ecc8b90bb1 0x13f45244ba3836a 0x2e9627c87849493 0x13e2485cb971215) (w 0x7da5d3c5910196 0x2dcc16a4ba9831a 0xc401b81f696e7 0x95c5d6caa71757))) (q (q (w 0xda42214baf84b6 0x1bba5d8c3d31522 0x63c0c48703099e 0x2dc0c587029767) (w 0xa8a5dac4cd0996 0x8dc11f89af00da 0x7dc03481c0976f 0x91e05a82469773)) (q (w 0x25125ddc2c105c1 0x153a541c4c11506 0x13725d8c54b1762 0xb142a54bbd891e) (w 0x1c0a5e0c51b177f 0xf345e1ca030996 0x245a5e2c7050886 0x2a445e24bc78916))))) (q (q (q (q (w 0x146c37c84e1092a 0x2f042608af906de 0x1be43fb8bc2978b 0x1bd45a6844a9787) (w 0x14d41f0825f050a 0x2d3620e851b0a66 0x2f140fd84d50dfe 0x2f0426087051786)) (q (w 0x1c125e1c51b15f2 0x146c2994bc58996 0xc7c1f6895a9793 0x112c109835b01aa) (w 0x34c0a48147089a 0x162c4378293142e 0x17842f385d10c36 0xab409682d70bbe))) (q (q (w 0x107454886fd0d96 0x1aa437886ff0a9a 0xa14143827b0dea 0x1bdc37c825f0472) (w 0x34e24a851b0e02 0x2f1206ac4c10a95 0x34c29b4bcb928a 0x2f0c379851b1792)) (q (w 0x1c0c2978bca81a7 0x24ac5a04bcb891e 0x131c2a582cb0dea 0xf3437e86cb060e) (w 0x1bfc5e58a910fee 0x1bcc37c84950a5e 0x14be06983e11786 0x1bfc27081fb1699)))) (q (q (q (w 0x14bc06986f90fee 0x153411c853481a7 0x34e29780d30a36 0x1c0a297c1fb100d) (w 0x108c37e4807891e 0x205a5e1c44b169b 0x19225e5c335065a 0xc4422b86f916c6)) (q (w 0x1be42878648979b 0xc445e68a0308ae 0xf941f78b24979b 0x186c1ec8413082e) (w 0x10ac29f86751146 0x32c37e81570d96 0xe5437d87010dee 0x30436c84fd047e))) (q (q (w 0x13143858a0f0756 0x2a9425d836f06e2 0x1264182834d068e 0x2ac2060c70908ae) (w 0x1c2c37f842307d6 0x18dc1a48aa50982 0x1bec1ca83a70dfa 0x1c2406083071386)) (q (w 0x1be418a8311179a 0x27b2060c30908ae 0x1244183436f87e6 0x28c44f6c4c31387) (w 0x6dc5528b5f0442 0x115c37c800d00e2 0x18da558c0c1102e 0x13dc0dd80cd031a))))))) (q (q (q (q (q (q (w 0x2c96288872709ea 0x89431b818d0375 0x2f3627a84f7019a 0x1be45e6851713d9) (w 0x30440b8457090a 0x108c37f4bcf9562 0xfac37f4bd18826 0x2f4430f880d0a4e)) (q (w 0x1c2c1ca86fd0df6 0x1c2427e8515141e 0x115c2428b25179a 0x2ac40608817090e) (w 0x2ac65e78aa5067a 0x24fa592c41d0a9d 0x28725e6c4571562 0x1aa41f5826b01de))) (q (q (w 0xdc017811f0dfe 0x1bec378848516be 0x1940378156979f 0x1b2c5e7818d0c6e) (w 0x8d437986fd1476 0x88411282330462 0x1c244c28b631462 0x2f34385848f13da)) (q (w 0x30440b84850df2 0x12d425d84b9067a 0x28c211ac4571562 0x205c37c89ed044e) (w 0x115c55884b50182 0x14e438440c1846a 0x1ce211ac3e107d6 0x241c39a4a3b8736)))) (q (q (q (w 0x1d641f986ae920f 0x2f3613f85389563 0x2f3e1f583f30d79 0x2f3c36383ed0fa9) (w 0x1ec41fe86b897a3 0x2f465e887bb17a7 0x1b0a5eac23704ad 0x1f4a5ebc7d107da)) (q (w 0x7c25ecc6c507da 0x6dc42b4bdb80d2 0x2f6e5ed81f690af 0x1c1a5eec37100f1) (w 0x2f863818bdf8182 0x2e3429a83cf1209 0x17cc27649058a72 0xa8a2f9c39b0c02))) (q (q (w 0x6cc5534be38446 0x180a5f2c2a3054a 0x9a429645b38b66 0x180e0da89ae84d3) (w 0x34410784fd0485 0x22e40a382930a86 0x346159858b0ba6 0x2f9e1808305080d)) (q (w 0x286222ec2f308b9 0x1941b34a1985e2 0xd9e5e78bd280cb 0x117a095c38d0255) (w 0xba44ad417b82f6 0x256e2328b3888bf 0xbe257dc3ed15f5 0x118424442f985ce))))) (q (q (q (q (w 0x41400781068913 0x41e1178ba6820b 0x222117c01108b1 0x2b7a22cc55b0aea) (w 0xadc58645758312 0xec23c81949673 0x12bc03881c088f3 0x2e9e5dc81f0895f)) (q (w 0x13225dcc27705c1 0x5fc0fb4bcf8602 0x23fa5f4c07d17a7 0xc412d4beb8316) (w 0x2f3e5e7849697db 0x2fbe243830911c9 0x6ea4c2c9850db1 0x23464688aa500e2))) (q (q (w 0x14d25f8c48f0a69 0x25431b4bf3847e 0x8dc12c4bf5812e 0x18043d84bf78a6a) (w 0x2fee3e98bf98f7e 0x1ee45fec4ff0f79 0x136c1b88a3297ff 0x300e54187889803)) (q (w 0x2e0e0da8b830549 0x150a602c0c30281 0x13a442ca81110a 0xe440b64c078672) (w 0x302e1b8807a9813 0xa8a606c093014d 0x13045254c0f8916 0x304e25684dc9823)))) (q (q (q (w 0x176a60ac4fd15ad 0x13fc3ac45db8b42 0x50260cc757182f 0x306e46b82a500de) (w 0x2e1a60ec0eb0c01 0x48c2b04c1f836a 0x20ec31b4125824a 0x282c29b4c219206)) (q (w 0x8240fa4c239172 0x309e10e82a6984b 0x30a612c80c3054d 0x96a615c3e11799) (w 0xdc12c4c2d8072 0x962617c22b15b2 0x30ce01b8c31843a 0x152a61ac3f30c01))) (q (q (w 0xcc5f64c3789aa 0xc4e189837e97db 0x95a614c2291851 0x30ee0c48c39843a) (w 0x95a5e7cbcf1719 0x228c3004c3d8316 0x310621a86fe987f 0x292620b8a490a85)) (q (w 0x310e38380c10e09 0x9ac1f980ef124d 0x3116109824c924f 0xa8a623c2850a69) (w 0x28044e04c49858a 0x31362478ada9897 0x68c19383e31051 0x113c226835f03a2)))))) (q (q (q (q (q (w 0x27c05082d905b6 0x1fe42bb85df0c56 0x87c12b40a18b2e 0x133c26687e28347) (w 0xc9e09386dc83a3 0x14d21afc15f1092 0xb842a587e389aa 0x14d2627c2cb0a36)) (q (w 0x4dc1934c518a1a 0x314e265876a864f 0x152a62ac285189d 0x24a43a54c578582) (w 0x3a435c4c598d72 0x7040fa4c5b81f6 0x1b2a62ec00d0066 0x1b4a62fc12d026e))) (q (q (w 0x3ac3b14c618252 0x1d2a631c6b10de6 0x316e62d86af01d6 0x1382632c0831091) (w 0x80416c4c678722 0x93a634c77d0d32 0x49c58a4c6b81f6 0x31be2cd8b3698db)) (q (w 0x832638c26305ad 0x84c1c9874f11ca 0x124419789570656 0xd8c2218a9109d2) (w 0x2a0c25b845308b6 0x1f4c3ca84c1127e 0x8dc27e82a10ece 0xcae28a851f047e)))) (q (q (q (w 0x136c1a484770965 0xcac26089350376 0x27cc12b87950a3e 0x242432d823d046e) (w 0x12d423b84da8657 0x31a40d584bb0722 0x1f5c15782950a82 0x1bfc3df81370656)) (q (w 0x95c39a84fd1212 0x179c11e823713e6 0x1d9c3be867b0bae 0x2edc40280188657) (w 0x95c12c8037047e 0xcac1b1c237047a 0x30ac5fd432b8f2a 0xbe2615c511091e))) (q (q (w 0xf9420b841b06a2 0x1f4c5fd839b07de 0x31a63df87b10f9a 0x31a428b8a3f143d) (w 0x79c0d68c2b0faa 0x133410586990106 0x1654469889d1212 0x1efc09b88010b26)) (q (w 0xcac17081fb0dfe 0x27cc39a823f0b6e 0x964070825702fe 0xd8c3b3823d046e) (w 0x20043df41ad8f2a 0x96407086ff0657 0x6b42b48237047a 0x6b63ca83630ece))))) (q (q (q (q (w 0x1b7c47d8ad502b9 0x29022dbc7bf02ce 0x21c0428455042a 0x139c27584cf099a) (w 0x187c2cd865902c6 0xc742f64a418c46 0x48409b890c863b 0x93a2f6c7bf0dfe)) (q (w 0x174c2b2829503c2 0x270a486c5930b2a 0x1f3c22b8adb14ea 0x1cd43ca8909099e) (w 0xc724e1c1ad0a2e 0x2fec1ef84550772 0x195c44e835109ce 0x165452084170836))) (q (q (w 0x3ec4fb839b0b26 0x133c26687b10f7e 0x1e4c4e187d30bda 0x8dc27e871b0f9a) (w 0x8fc0d6874f0e6a 0x20c47b41ad8dfe 0xe6c5b7431d8402 0x133c46687348bdb)) (q (w 0x290646689089387 0x2dbe290893510c1 0x86428385c10cc1 0x2b8627e8ae09857) (w 0x283a634c5430896 0x2212507c2f305e2 0x13e2442c2b70856 0x1cec20c4c738456)))) (q (q (q (w 0x68401089208e77 0xb6c08883dd0a5a 0x17a42c288a3101a 0xaac31a862b0c5e) (w 0x18ba63acb0b0896 0xd5c087844f0b02 0x189c2bc843b01b2 0x4bc09b8b1d0aae)) (q (w 0x15fa21dc1270266 0x9c08881610ff2 0xf741d9843b0042 0x10743e58a6d07b6) (w 0x1e3c38c80eb18ea 0x4bc09981370f82 0xe9458e860c8877 0x5841ed83dd004e))) (q (q (w 0xb5c2ef87f91146 0x10ec21682af0e5e 0x1f04099812f18ea 0x3ac09b87190f1e) (w 0xd9c09b87af0f7e 0x364089443b8216 0x155c2fb85790646 0xa54227805b0ac2)) (q (w 0x17442c0886f02be 0x1094210841f0ff2 0x2c2c2ef85e30bce 0x189e07380e305ae) (w 0x31d620e823d0a99 0x31de2f3886f0896 0x2c842b982050111 0x1742ab85590aba)))))))) (q (q (q (q (q (q (q (w 0x57c50680e301ce 0x18ac2cd861b02ba 0xb6c63a844b0c6a 0xabc15587bd18ee) (w 0x1ecc3c5825f0552 0x189c3fe4c758e2e 0x1ec43d78c7505ae 0xd9c3c587b30e2e)) (q (w 0x189e12f843b0216 0x12438d83831049 0x15ec2b785a105f6 0xba415682ab01b2) (w 0xf0c19480210162 0xb5c16d84610342 0x44408783db07ba 0x22742ef852d0a56))) (q (q (w 0x16543fc880d0b02 0x10ec31380eb1322 0x126085825f06ce 0x1eba058c4cd0e61) (w 0x20c0af443b884a 0x189e04186fa8adf 0x151263ac42d0be9 0x133c39844bd897a)) (q (w 0x10c421685f698ef 0x31d62188c7498f3 0x96a595cb2b0a7d 0x6344fc4c7b8202) (w 0x31f645782d693f3 0x2f8a63fc1650d29 0x4f44364c81827a 0x321627487b89907)))) (q (q (q (w 0x2602643c0c31525 0xb524c0c7b917fe 0x24542a0487790ee 0x16a62d48186922b) (w 0x7d2644c0290aba 0x1ae0358c8b836e 0x7d2646c1670db5 0x29ec1504c8f812a)) (q (w 0x133c3da4a7b9222 0x324e26587b49923 0x25c4964c958f6e 0x326604a886c992f) (w 0x326e5f6818903ed 0x158c3038205070d 0x29ba303c5f70be2 0xec41a7831f039e))) (q (q (w 0x105c226844b0a8a 0x1744310886f0cea 0x216c14a873b0bae 0x32761578423026e) (w 0x1ecc3c58c9f8f5e 0x155a650c7790356 0x4dc3d74ca38266 0x329e2e88295194b)) (q (w 0x246e3bc88af1236 0x3dc127802502c1 0x16d42e88295163a 0xfe42ef8c790ff2) (w 0x22bc44882d7161a 0x1c5c3d9878b0f76 0x32a63bc82af0e96 0x1ec225fc59f097d))))) (q (q (q (q (w 0x246a2cfc6fb1942 0x246e3bc81ab055e 0x328623388e11719 0x2c441e28287080d) (w 0x14ec48d8bf11406 0x12642ee86fb0932 0x1d8c2cf84f709f2 0x6ac2888ca89237)) (q (w 0x1bec48d87b109fa 0xabc63e491b8ec6 0x7a423f4b118ef2 0x1ed44708ca118fb) (w 0x2c4424c853b0996 0x84c14885d10bbe 0x126448d87b908ba 0xabc3a581ab0b3e))) (q (q (w 0x26d22cfc7630ef2 0x246e19e87af026e 0x1514588c4230f5d 0x246c25b84bb1943) (w 0x177c2f0861b1172 0x32a63d882af05ae 0x32ae3bc88af0df6 0x32b62618347096d)) (q (w 0x14dc29c850f15c9 0x98c35c8cad15d2 0x1bec3c68ca904be 0x1de43a58cab0f6e) (w 0x246c3d8450f8f6e 0x4dc14985d70c42 0xabc22d84b90f5e 0x18ea572c7b90426)))) (q (q (q (w 0x26040148455163a 0x24444278c450526 0x1c5c3c585b50ba2 0x1ee410982af0a76) (w 0xc941ae8a6e8053 0x2b8c2a081cf0772 0x19d4429852b0a52 0x2ffc01485df0cca)) (q (w 0x1ecc3c587bb115e 0x1ee43bc82af0a76 0x2c4448940298e96 0x1ec44c0c2af0773) (w 0x1de457284670052 0x143c37d874b0f6e 0xabc24f8ca68a1f 0x178445c82af1942))) (q (q (w 0x1ec43bc82af05ae 0x26064c087b4893f 0xabc16b849f0bbd 0x14445f8449f8ef2) (w 0x127c12f88af15cb 0x143c37d84cb0f6a 0x183428183a0893f 0x4dc58e84e909da)) (q (w 0xa4c07880f7094a 0x17444888c450522 0xabc16b85df0b6a 0xee43d843a18426) (w 0x1c5c3c583a1115e 0x1d2c3dc8779055e 0x167c287849f1926 0xe8a1d0c6fb0ec6)))))) (q (q (q (q (q (w 0x106420d860d084e 0x3dc02d84a70ac2 0x2004424829501e2 0x4dc3fc85d10c36) (w 0x127e21189128773 0x129627d8a310755 0x164a281c17f04a1 0xddc42484df0bb2)) (q (w 0x1745ac450f80fa 0x212422680f101ee 0x175c2b4886f1002 0x7d40d582950e76) (w 0x1ec410384230a1e 0x4dc38b87b50996 0x167e18f845e8a1f 0xe0c20b85430776))) (q (q (w 0x1a54211844b089a 0x8443d980930f62 0x234c45c862b0526 0x21242c987f90ba6) (w 0x1ebc09b84e300fa 0x13f452845d98df6 0x1cee27d84f7072a 0xe04528c47709c1)) (q (w 0x18ac103844d03ee 0x1cec22b87b70772 0x138c38b878b0846 0x143c2ec87b1026e) (w 0x12e21dcc6fb0f5e 0xee43b1450f836e 0x20021dcc3a10e96 0x2cfa2ecc423131a)))) (q (q (q (w 0xfdc1c188b914de 0x2b042c9836707f6 0x1ae462d88010bb2 0x108c0b481670d2a) (w 0x1e2c3da84cb0f62 0x167a1fdc1370f66 0x112c226834f0762 0x234c31589b5082e)) (q (w 0x21b42c987f90152 0x1f404a80971092 0x167e21181370f66 0x1cee400816718b5) (w 0xe5420b86230b36 0x2e325acc13709f6 0x81c0fb8c9388ee 0x108c2cf8b5908ae))) (q (q (w 0xfec271853b0f62 0x1b6c37d84e30f5e 0x1d8c1dc82b30562 0x234c52443b98742) (w 0x1f45674a499172 0x7da567c15f052a 0x15ac5674b5980fa 0x127445f4ca18b36)) (q (w 0x3c407b805d069e 0x21244da844d0a8a 0x188443786751002 0xa4c2eb85d10ad2) (w 0xbe2653c423026e 0x129c1a78399063e 0x105c225844d00c2 0x234c3158297136a))))) (q (q (q (q (w 0x1cec2c987f90ba6 0x108c65382b30db6 0x1d2c10987170f66 0x1ebc3b187b1026e) (w 0x9ac40e44a78f72 0x129c37d4ca997a2 0xe861d083b9094f 0x58e14a887f02c5)) (q (w 0xee628882850a6d 0x2382655c42b0f5d 0x32941494caf8996 0x32c616c85df0ba2) (w 0x1eba659c2630499 0x1d2c653c717194e 0xabc1d0820f196b 0x32de3d887630ef2))) (q (q (w 0x1d2c35c8c5b1295 0x32de65b86fa9297 0x2ac011831f123d 0x150c1ad80530786) (w 0x57c0ae844b089a 0x21bc33a8149028e 0x175c2e8858d0ad2 0xacc09384350526)) (q (w 0x17d424e85ac8047 0xd9c23388b9167e 0x2b041a7831f07ee 0x26642ec83fb0b26) (w 0x1ebc09b873b0846 0x1ae40eb87b30f16 0xac437d816718b6 0x1c5c01186db196a)))) (q (q (q (w 0x138c37d878b0f66 0x4dc2118ac087f7 0xe8410783fa8e77 0x32dc2538cb70ec6) (w 0x8c446643a18f62 0x117c20b43fb8466 0x1eec1fa8383026e 0x223c22687af0632)) (q (w 0x90c20e8a91050e 0x1ecc28a80df0a9a 0x59434a84e30f1a 0x179c43785df0c36) (w 0x7ec16787b105b2 0x1fe42e88ace894f 0x177c652cca5159f 0x14dc58f8ba0996b))) (q (q (w 0xb5c12f88af0a1a 0xb3c65a87790f1a 0x4bc108891c996b 0x32d40fd84a705b2) (w 0x1ed2253c7790e96 0x4643db84cb0676 0x90c2608a91023a 0x145406f854d0a96)) (q (w 0xdf424241198f1a 0xaa408c4cb583ee 0xe843de8763094e 0x26c0b841198df6) (w 0x16c2ac85730112 0x57c14a80f101ee 0x177c3fc85d11362 0x1d2c38b878b05b2))))))) (q (q (q (q (q (q (w 0x49c3bc82ad03ae 0x4640fd86fb0db6 0x10744df40898ec6 0x1ec4227844b0702) (w 0x143429b83e115d2 0x18ac16b825f115e 0x1de43c68acf0bbe 0x15660198194894f)) (q (w 0xab41d084a70f79 0x46436d81270ef2 0x22604487630df6 0x1fe408cc8010f5d) (w 0x7ec13182db0bbe 0x1ef2253c6fb0e96 0x117a2b9c3a1059e 0x934225821107ee))) (q (q (w 0x234c2b2862b082e 0x164c2ca87f9069e 0x4dc40089991582 0x107454887af0632) (w 0x1e343d985150a9a 0x1ec42b984e30ec6 0x98c62d83a10f7a 0x1bec3a587790d72)) (q (w 0x296c63642118112 0x31c21fbc2ad04c6 0x117e58a87f90bbe 0x1ae410883f70db5) (w 0x1de43a587630112 0xb3c49940898df6 0x84c65887788423 0x1bec0fd874b0f72)))) (q (q (q (w 0x14261da850887ef 0x15ce154854d0f79 0x3114236819b1911 0x1eec4578529109e) (w 0x1ee410987170f66 0x66e3bc82ab0e96 0x11c43da88e108fd 0x57a567c45302fe)) (q (w 0x5ec099829700b6 0x94413080f101ee 0x13a40cd8acf16e2 0x2444406857309fa) (w 0x178c3fc85b50ba2 0x1d2c3dc82130bbe 0x22ba0bdc7790556 0x75c0bd82db107a))) (q (q (w 0x1de415481fb0f7a 0x14c20bdc3f70df6 0xb5c457819b8a36 0x1ef43b18ca50bbe) (w 0x13821fbc7790742 0xc1c3da8491071a 0x13043db851f0996 0xe843de878d098e)) (q (w 0x1ef4298c54d0a9e 0xfdc15485738742 0x32265748538959f 0xe843b1817b159d) (w 0x14da567c0890df6 0x2c7e3c68549163e 0x1ef428d83a10f7a 0xb5c12f88af0742))))) (q (q (q (q (w 0x84c14985d10bbe 0xab4093874b0f72 0x32963b187790db6 0x2b3e04486fb159e) (w 0x49c36d821102f5 0xb642ef85d10526 0x1bec3bc87bd03f6 0x22bc2868b1e82f7)) (q (w 0x17442ef82d704be 0x1b6c65281270526 0x1ef43b1817b07ee 0x83c37d87790742) (w 0x8cc4a6417b959e 0x5ec154894c87ef 0x5ee1d087bd159e 0x83c10980890f71))) (q (q (w 0x1bea044c74b0ec6 0x19ac636494b9296 0x316c253466b824e 0x14c43bc86b90df6) (w 0x1d8c0bd894b0552 0x2243bc83a10f7a 0xec41a7891e82f7 0x3c407b805d094f)) (q (w 0x283420b844b089a 0x188443788011092 0x4dc14985d70ad2 0x2a443d783190f62) (w 0x1e3438b87b30f16 0x2472298c41d0df6 0x14c2ab491d824e 0x26c40af80f101ee)))) (q (q (q (w 0x7342ae894b824e 0x175c2c685690292 0xb6416b82610526 0x1d2c38b87b30f16) (w 0x2474093841d0ef2 0x1bec3a585310db6 0x3dc02d84a68a63 0x105c225844d01e2)) (q (w 0x5740af8297141a 0x1fe42e8861b10de 0x129e09b85df0bce 0x17414b887d1419) (w 0x3c407b855700b6 0x16e09b815d02be 0x105c225839907fd 0x164c3fc88d30c56))) (q (q (w 0x17f446287b900b6 0x984201855d02fa 0x1e2c12f88af04ca 0x42c3a587170f66) (w 0x1763bc81370632 0x16c2ae820518fd 0x16e38b87b30f16 0x11341d8834f0c0d)) (q (w 0x18ac50684170896 0x16c2c987f911a6 0x4dc253805d05b6 0x2a443d783190f62) (w 0x14c415582ad0db6 0x1e3438b87b30f16 0x107437d87790e96 0xaac1d8819680b7)))))) (q (q (q (q (w 0xd3c20b82490896 0x15943158c7105b6 0x1fe42538ac111a6 0x20044cc85930b2a) (w 0x1ebc18c87b1026e 0x1c5c3d9878b1522 0x176131841d0f1a 0x17436d82ad0cd5)) (q (w 0x5ec02d86b918b6 0x1ef43a587630112 0x16e37d87790742 0x153202ec4fd1289) (w 0x279426f40898a1a 0x18d42cd811882f7 0x107462d8bd10896 0x84c3dc41198f62))) (q (q (w 0x15cc16587bc832f 0x9261d0805b040e 0x464165828305c1 0x1ef402d8249040e) (w 0x315437d87630742 0x16e02d83a10f7a 0x252c1ad831f1179 0x524225844d077a)) (q (w 0x16342b4886f028e 0x6ac64f4119824e 0xa448d84570972 0x133c30d87b70f6a) (w 0x22bc16b85df099a 0x1de415787b30f16 0x92622b8c4c8053 0x288218cc4cf1301)))) (w 0x150422784bb0702 0x2fc429c84fd07c2 0x1adc7b511c2 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14794586003383372562438),(17,2535548817783202240660741470543901),(20,5030513005691436766544981234409503),(26,127008760782983),(36,6825840278565533507609),(45,102266796630102),(46,139103993299061),(50,13624279181),(53,1058470169058599051),(57,71031845175179849388621963),(59,1541626551262151097847801211600902),(68,1139547611231649980),(71,792729752825897095),(80,390660774542793824806364689481318728343566),(88,11677818966),(89,19109802627395240610011181250073083938),(91,1425454),(96,133606435250206),(104,1032498819066493856497111638042),(105,16980582430),(106,139104597401788),(110,14564114486),(130,12215058583),(131,1099011912359174291),(134,5679758058523620459257734663127048),(140,583941158953899247222492563707475964190749),(146,123615100178952994481725446),(149,16712040649),(173,1544751716363321358),(177,18136064199188363872485390),(187,10994736874783114616842),(189,1585396823018446940),(190,1819509227992186914),(195,10847144907794660253702),(201,1121524411998199942),(203,1089918392783527987),(205,139104932823197),(209,101167352037523),(212,128452205509049651562856456),(214,16443097184),(216,1621353597059530792),(232,15705358383),(264,139104530170013),(267,1378133375436873746),(268,1378164161762451474),(269,1378164162030886930),(279,68613440138143526198296711),(282,8560117965864955469854),(291,1378133375638200343),(292,9187573052624927637678),(308,13872496536165005320233),(327,8670987639222433071242),(380,32040223946946570214768650),(381,14794739153262386675778),(391,1468229558448218118),(393,936859786657513607),(395,69520909383212929630978182),(396,75260244393925540730855471),(398,2398328957001978265617),(403,85765866643483),(405,1288082273945772054),(407,15839338672),(409,136903694885065),(413,127008090169480),(418,1486246156249423882),(421,128656552321162),(429,7708187234437712904649310737186876),(431,1288115259294605326),(433,134703195054263),(434,1067467474655035534),(435,10201538649),(439,4464634531228745654297),(455,116562259886225),(465,12470512451469814947858),(466,12470512453668838203410),(468,16242082003),(469,14228807826),(470,16242073746),(476,136905506881729),(507,16980345011),(509,12953477295),(516,16644776088),(517,511805285337479959051515661745160391819330),(518,3247018808625449869326),(522,127008761110663),(541,53332555776029),(544,96218408689806),(546,16913244316),(547,1094477526070411414),(548,14020088509751603503195),(552,36574286124867379909812249),(554,194620672491619),(556,163421989087055435124835434502),(557,16242229475),(558,16242262243),(559,2398346975798534291481),(572,128106460790951),(573,37783396492985339442847800),(580,299613227610234533880162254882),(581,128654538793115),(582,1675407238955417684),(591,75264155229776005781004348),(592,69293514628534381390676508779802746962),(594,133605830836370),(599,130305752514731),(606,14020088496555383291949),(607,32947139744644018567708706),(616,213862125977646),(631,127558852329607),(633,127558852468871),(640,13872496542212319518776),(641,1396207697397170198),(643,1675405039932162132),(644,1675407239156768851),(645,1621353595046060072),(647,1058470170803429515),(663,238056146214968),(675,14564352151),(681,27506309415048039130251290),(682,7711175920355039723542),(683,14351864145614343323654),(684,126456052375695),(685,14647012050793696149510),(686,1747451633954258978),(687,14942159955973048975366),(688,15089733908562725388294),(689,1842027226129039394),(690,3449143),(691,3481903),(692,3514655),(693,3547451),(694,1445753894462185570),(695,1288055334031802385),(696,15532721526545035624504),(698,100617059221639),(699,3481873),(702,3350805),(704,3449113),(705,3514649),(706,3547417),(708,3350811),(709,3416349),(711,3547421),(712,1094478076094660755),(716,1544803396027375664),(717,3547423),(718,31738066351074600693334050),(719,3549775769273416100454555017764895),(720,1805998429110075426),(721,14499591248083033849922),(722,175934544551984),(723,6457108103609828458526),(724,14352026281799475060742),(726,222108463185966),(727,1062978719843827886),(728,69823841845915484492710030),(729,2711851),(730,3383607),(731,58336316063095148284993558),(732,3547439),(733,3186995),(735,11326598117525976858630),(736,3350835),(737,29319845722911877269700630),(739,2066283061724846407694),(741,3547447),(742,1409681661901471778),(744,3383611),(745,3416379),(746,34760011924706101771681818),(748,37782510941183409924595734),(749,1427696060410953762),(750,15705358563),(756,3547457),(757,3187043),(758,111829918476942290041921591),(759,3187015),(760,14647165200672710262850),(761,34760233285634986286137366),(762,14942313105852063088706),(763,15052993570294320398402),(764,3318087),(767,1666466560019677234),(768,12618090910408166268950),(769,134705946517679),(772,3187027),(775,950360688727310483),(777,34760196396652087829258262),(778,3514711),(780,124804368777350),(781,3383643),(782,2842911),(784,3514715),(787,47282154250255),(788,80273610948675),(792,106114683740217),(793,80273610948709),(795,80273610948638),(796,1035908187906162790),(801,3416427),(802,37783396411922745173434393),(803,1139545409590984898),(804,1058470171474723010),(805,1089951383434608754),(806,702641815480746012),(807,1116972981198831736),(808,1053922586415644778),(809,657604719695413264),(810,1135043453391888414),(811,3416435),(812,3449203),(817,2454419176951518759556780346638370),(820,37783396497493888617611320),(824,11585118278274758623261),(825,1950108670390165526),(827,209463475404888),(828,10551947485560669724697),(831,136905506963639),(841,1441187618846343197),(854,136904701657289),(876,134156727894228),(902,1585335794821455960),(915,136905506963643),(916,12618090910408166268998),(919,37783396492985339442855992),(921,73449401725068866288173190),(923,34759975017706601956188174),(924,27808651550416138681237526),(925,37782510941179011878084630),(972,623979814954053745647871672346),(1009,1121530463540150449),(1019,121510599205058),(1020,3383583),(1021,2629919),(1022,176473696845846),(1023,1116998272918749241),(1024,1288079525166702614),(1025,1288165845353037846),(1026,846779546229465235),(1027,136904834859038),(1028,157784281120816),(1029,102816283074587),(1030,3449209),(1031,3088705),(1032,1445722008624889912),(1033,4464634540573453647920),(1034,837722313356206107),(1035,1094503917638443206),(1036,114362766901263),(1037,4464634536726975152184),(1038,4464634536726706651192),(1039,2892063),(1040,3088695),(1041,1288077324264349710),(1042,3579064711049407315990),(1043,1589803657770385434),(1044,247613398103517356856353030178),(1045,29319808829436924258410518),(1046,129758144315587),(1047,15839617219),(1048,100615380738099),(1049,226513421869144),(1050,1950108670390165518),(1051,1058448728514674830),(1052,139104932790456),(1053,828762948495417479),(1054,139104932823228),(1055,1094478076094898346),(1056,10551947485560669921311),(1057,11806618818198368641080),(1058,1058439924568932382),(1059,101167351095319),(1060,1288079525166702606),(1061,8965991420966902775942),(1062,34458075451054093767082002),(1063,11437526296992653131814),(1064,136355079839911),(1065,11806479192865622130736),(1066,34759975017706603835285526),(1067,1062978716488294539),(1068,1288059732078305294),(1069,4611978784841981575194),(1070,1445688469694595114),(1071,126457260597382),(1072,139103993397456),(1073,1044962122311065775),(1074,75263971064079190686351406),(1075,139103993348298),(1076,2398346971950243561486),(1077,1139513522008596634),(1078,80273610948694),(1079,3514721),(1080,2892097),(1081,37782510941179012280967216),(1082,157786428899408),(1083,1715907196183052336),(1084,37783396492987538466111536),(1085,190771777732688),(1086,2842939),(1087,2580767),(1088,80273610948698),(1089,707150362641645626),(1090,37783211917454912755327005),(1091,1134987379708313724),(1092,864771402066083904),(1093,80273610948704),(1094,837749804301860922),(1095,3579082729848245289008),(1096,4464634531777360658488),(1097,2629943),(1098,2398324453952576495638),(1099,1414228693312036890),(1100,2810167),(1101,1292563883072208918),(1102,3449175),(1103,2810143),(1104,3247018808625449877526),(1105,3383639),(1106,3088727),(1107,2547999),(1108,1292563332980850710),(1109,100065961238662),(1110,819735405792378934),(1111,1116998272918667321),(1112,1040432131183337622),(1113,136351656386614),(1114,2892119),(1115,1589819052812451862),(1116,3416445),(1117,106115556360250),(1118,14315123807345938333762),(1119,32039338462675541940060166),(1120,846779546028261515),(1121,76473745668182069678317762),(1122,1139547611231617208),(1123,103366643826827),(1124,6899852479376994861102),(1125,1062978718233223343),(1126,106115490054319),(1127,1400652473420890154),(1128,8966180598543021457582),(1129,3416411),(1130,2842967),(1131,103366643761299),(1132,1094503917571162290),(1133,1135044010932404326),(1134,12765664863547799822362),(1135,1135013220848730158),(1136,136904834859094),(1137,136904701427878),(1138,1044962120432017583),(1139,1040432130981970062),(1140,1035891143059628115),(1141,1089997560506671187),(1142,1134992872366907451),(1143,8486340029205837258813),(1144,8929061886975671803965),(1145,842269348726947979),(1146,15503745190),(1147,2398328957551734079502),(1148,783706608773414958),(1149,85768349671451),(1150,102816149790859),(1151,136355281420464),(1152,103366643867818),(1153,842274297670213779),(1154,76171514181751013419450544),(1155,136351119515694),(1156,15704899680),(1157,16912711773),(1158,710595718614070529746301829142),(1159,1441187618644942865),(1160,3383667),(1161,75264155229776005848113212),(1162,4612208495362153349176),(1163,12550873242),(1164,37783396497499936803749944),(1165,104579573337762635197145119),(1167,2028448957264014187361744988487686),(1168,247607956756593337525648572422),(1169,1693481561117065272),(1170,13872496542762679066649),(1171,4464580488031405129753),(1172,2066283061724846432270),(1173,15839395889),(1174,8633913992245169733770),(1175,15200959387733858983992),(1176,1116976274834137143),(1177,139104530170044),(1178,14228791490),(1179,11585073224686030372890),(1180,3121467),(1181,14020088509751603503133),(1182,1441218405574565936),(1183,139103993348266),(1184,1058448728581857422),(1185,139102985822269),(1186,139104597401820),(1187,864757652734271518),(1188,1116999922856960055),(1191,139100838338653),(1192,16980476124),(1193,11585073225236054728730),(1194,139104060145781),(1195,129757875929289),(1196,8966153550553824026798),(1197,36272091640008665385730114),(1198,2028463815567242959403672777801746),(1199,139104530301116),(1200,1693481561116835896),(1201,13872888388917220016184),(1202,1139544860908855483),(1203,1396207697464320022),(1204,9150449786876590481433),(1205,15503999177),(1206,7084252354570109820987),(1207,1117022465396703432),(1208,1288079523287638030),(1209,8560284662281073656002),(1210,16712007896),(1211,13872496542762007986201),(1212,113643639274792352479641625),(1213,684627416971264024),(1214,1094477526070509718),(1215,1094477526070542490),(1217,85767678812187),(1218,134156727894237),(1219,6715398548333900587023),(1220,3579082731499056414794),(1221,134156727763133),(1222,157786428899416),(1223,3579082729845963309078),(1224,1288077324264357913),(1225,11585118260681431556122),(1226,1094498968359362743),(1227,101167351906451),(1228,3394610777814538117142),(1229,84629271881429188815798289),(1230,1099011915513651410),(1231,1292566082363932698),(1232,1441220604597829661),(1233,136904701509808),(1234,3579064714901121007638),(1235,3579064714900986707990),(1236,2028466291749516060052333485178886),(1237,113650833896797565388070968),(1238,113650833896797565388070937),(1239,16443203754),(1240,1288061931101593622),(1241,3579060201952221806617),(1242,12765709902292852490266),(1243,190771777732696),(1244,3579082731499056414746),(1245,35063091961364546388115530),(1246,3394610782210705539086),(1247,9335174018565091754189),(1248,1099011914909311159),(1249,869298094524391520),(1250,27808651550416137405849626),(1251,34760011924705549868064794),(1252,1396214294534086678),(1253,1292563883072307222),(1254,2066283061724846440470),(1255,157240564899862),(1256,1121530463943147736),(1257,37782916774043986845720624),(1258,188568324718606),(1259,3247018815222519611406),(1260,3247018808627060531226),(1261,1585333595798208537),(1262,4612208495364301086808),(1263,4612208489316382900253),(1264,193528878342232),(1265,136905506832567),(1267,138553297739929),(1268,1099011915513651378),(1269,4612122915974116999197),(1270,8744815164959368052930),(1271,1950088878576943126),(1272,194065882890254),(1273,1035929081647349934),(1274,139104933011682),(1275,1288077325875011610),(1276,127008761045127),(1277,307044495029306091031447011394),(1278,10588976081698453446681),(1279,3579082729849721864214),(1280,134702725218458),(1281,136905574113496),(1282,1139547611231781084),(1283,129758143275051),(1284,869297544366366874),(1285,1711502556964552764),(1286,12765561280205473407007),(1287,1990851),(1288,1441218405574606873),(1289,15839133801),(1290,1058462474289348802),(1291,12765561280206010277917),(1292,116009685147786),(1293,11437373169657520209951),(1294,571996609764109550677930729494),(1295,133606435250386),(1296,136905037242576),(1297,101167352135815),(1298,1121530462130938039),(1299,57128644878783260614418486),(1300,1896081970556502072),(1301,10551947485560401289245),(1302,37782510941183410327478320),(1303,9335169520462418518216),(1304,133605831123122),(1305,1135035764528775372),(1306,1292583126337929242),(1307,123617277192009961460531234),(1308,37782916774058281436413978),(1309,34760011924705551143452694),(1310,1062978718233125003),(1311,14228807831),(1312,1053948428294750304),(1313,25942769225122153660684405521167855167062856146970),(1314,175933739245628),(1315,8707800018039761018936),(1316,1032515441575152628765896966170),(1317,1139540462862344379),(1318,26296534905579585715560462),(1319,238056951521336),(1320,1040456322452422823),(1321,299616249518986732073845473305),(1322,1292583676697788442),(1323,14020462341507164897340),(1324,940939013525403965817992208413),(1325,157784281153592),(1326,114852565067372739238002739),(1327,1139544860908806301),(1328,12618009843415447429145),(1329,7158129430352400441490),(1330,63475320946320323218677814),(1331,13318999627365622546498),(1332,4464503924087350042638),(1333,12617969311018800898073),(1334,103674724075314193145274424),(1335,269902968788159846498022473772),(1336,269902968788159846498022473789),(1337,13651113095330674655303),(1338,15772434637),(1339,7626953570371634206016490371997718),(1340,10589367913558135283737),(1341,124828527693248773672034402),(1342,1288114711418036255),(1343,136903694680181),(1344,12765709898993713274909),(1345,16980467932),(1346,15839395945),(1347,14564352146),(1348,176478126538832),(1349,4612122915974116933661),(1350,9150404751430072582169),(1351,113652309244507546731610184),(1352,1139532215182966941),(1353,1058448728716075162),(1354,75264598447103409489559705),(1355,2068969201561778894192116961984518),(1356,134702792401050),(1357,262474119626695508612178575426),(1358,1558361475721682970),(1359,111838699131638170830815282),(1360,136905573990553),(1361,235851754471512),(1362,1094504467595583690),(1363,873796744135131270),(1364,139104530219186),(1365,846853145309220565352855535686),(1366,2515266406971510306941989988876316),(1367,14020966716627279683629),(1368,9150404799260976144438),(1369,4612208489316651565116),(1370,176478126571608),(1371,3579082729848245289016),(1372,29319845722916825340444701),(1373,1585335794821431325),(1374,1693481565412073560),(1375,12550750362),(1376,3579082725447916797974),(1377,873792346357121158),(1378,114856623742925006692909116),(1379,226503757856816),(1380,846779545692643467),(1381,1058449279075721355),(1382,1094503917571096746),(1384,1135035764461666505),(1385,2028404383261169895528399909265414),(1386,10588994098295986184221),(1387,1896081971361939512),(1388,1094477526137757862),(1389,1044962122311057582),(1390,139104597278925),(1391,12282282134),(1392,136901546647641),(1393,14020088512500852293692),(1394,136905507004600),(1395,94907170881870340119027738),(1396,1121515617918664857),(1397,16711999704),(1398,16711876809),(1399,1121523865061171353),(1400,1441220604597854264),(1401,1441220604597854256),(1402,139104932921527),(1403,139104597278907),(1404,139104932823227),(1405,3579060207452397232153),(1406,842273746773524627),(1407,136905506881719),(1408,136903694917815),(1409,103366643867802),(1410,102816619405466),(1411,139103993200745),(1412,207993875130454222513822056454),(1413,4464548965583463874585),(1414,4612208486566060326968),(1415,75264155229776005848113211),(1416,68725987057750),(1417,126456051449903),(1418,1288059732078313497),(1419,1121530462130856089),(1420,1094478076094898330),(1421,136905506832571),(1422,123615100291544634567647238),(1424,14315123796898765725730),(1425,9187519004480590168217),(1426,139104060145757),(1427,16443203738),(1428,103375185313602399407587400),(1429,114860939934231394727460941),(1430,139104865837273),(1431,12064621030353373036610),(1432,121509726724252),(1433,36574286124867380446683161),(1434,93696068076206599713513494),(1435,1288077325875011598),(1436,4612208486566060294173),(1437,122407096840658888262115334),(1438,127006881923177),(1439,517249969341432039186687935647780430217282),(1440,29319808829428677921341469),(1441,14905419607257471377442),(1442,1058449279075868826),(1443,133605831155925),(1444,136905507004632),(1445,1139539912905294018),(1446,68725987057694),(1447,102816082509963),(1448,3579078226249758515226),(1449,1540340479873966102),(1450,4464580493531446706232),(1451,1040432681274695830),(1452,96768768655375),(1453,100067437764751),(1454,8486322025257252274310),(1455,8523413684433464967302),(1456,8670911078028834889870),(1457,1094503917571219669),(1458,941301804506161199),(1459,941305103041044527),(1460,127008157278374),(1461,130306960687260),(1462,626471413319534461378024931483),(1463,74962440810703444522991810),(1464,11437499272096421175334),(1465,19647258430258388293517350),(1466,11806479192865622056977),(1467,1098993769745629280),(1468,136904701657254),(1469,20771215883096574528309364107185029154),(1470,12617969311018801094687),(1471,136905574211810),(1472,3209985700644520189966),(1473,8670816494189584703518),(1474,34760196396652087829258266),(1475,7158183480145401471146),(1476,824256599484997767),(1477,824256600088977543),(1478,138554170474672),(1479,1094503917571063974),(1480,12550873258),(1481,127008760971335),(1482,14832787602),(1483,138548934877277),(1484,837755298839748666),(1485,6715317457704702402614),(1486,139103993397424),(1487,9297978721614351261750),(1488,1139547611231781052),(1489,1058470170803527855),(1490,9002956969457071571008),(1491,1053944579198673062),(1492,1040428282691043463),(1493,96768768532615),(1494,7158142941701373878410),(1495,58639691477384140665700490),(1496,9335115465721481019580),(1497,100616522227742),(1498,100616521998366),(1499,16443203723),(1500,106115490046128),(1501,1139516821147680944),(1502,136905037242544),(1503,139104597409979),(1504,139104932954299),(1505,1585335794821431326),(1506,15704317982),(1507,1053945129558458539),(1508,139104932921560),(1509,1094503917571219657),(1510,1121523865061171383),(1511,9298276036165035147440),(1512,16644243545),(1513,96768768458791),(1514,134702523932838),(1515,1053925882802675799),(1516,1089954680358510679),(1517,96768768655499),(1518,130301792723082),(1519,129208119345182),(1520,129200267509790),(1521,103366643630227),(1522,58639839069350577686372486),(1523,14564303000),(1524,96768767614991),(1525,9150648010689123573927),(1526,101167351849095),(1527,1040432130981437511),(1528,136905574113464),(1529,136904768463032),(1530,96217066496030),(1531,1121523862913605782),(1532,1540294300922478614),(1533,1540364119910842390),(1534,1134973634403524694),(1535,1135040155125456982),(1536,1135035764528775309),(1537,1058466871597039680),(1538,85772310077578),(1539,128103306305670),(1540,14027030680),(1541,130302598029450),(1542,7674638264414590042248),(1543,8633923006042299809963),(1544,1139539913106530491),(1545,1058473471016042667),(1546,1896150141418405944),(1547,9150404784419448447030),(1548,9150675031733708955702),(1549,914334090999971996),(1550,103367400738063698075312153),(1551,8670843516337842946223),(1552,56524071293057988377526302),(1553,126039704146252481790967868),(1554,96218677125262),(1555,102816619511962),(1556,842274297670353043),(1557,36272091640008663909163026),(1558,896317493198766215),(1559,1094477526137757831),(1560,102816686727318),(1561,842274297670328455),(1562,103367622207080622914215958),(1563,1139544861781229745),(1564,102816686727334),(1565,842274297670393991),(1566,1040432681274720431),(1567,15237528568874922598422),(1568,68725718106141),(1569,127001244287006),(1570,11437499272096421175318),(1571,136905574121665),(1572,139100771729562),(1573,8966135536155247394970),(1574,1121523315976356014),(1575,139104932602040),(1576,1139547611231748280),(1577,126456320319546),(1578,16980582593),(1579,1139544861982597307),(1580,55011732990004392787959822),(1581,100065758928919),(1582,8633913992795529732231),(1583,85768014356507),(1584,6862891406993494630427),(1585,102264782405655),(1586,10551947470166701629457),(1587,15570698385),(1588,940940824516322376055488479292),(1589,11437373169657520111647),(1591,1950106471098474510),(1592,1441187618913443865),(1593,1099011913835569335),(1594,122408351372412926619615298),(1595,11677786198),(1596,123315045737123898500644930),(1597,828762947891437703),(1598,8560329705971848175787),(1600,103366643654803),(1601,6899789433930282745942),(1602,13651680549433143640114),(1603,8670811985642087702675),(1604,9187523495984113320089),(1605,1058442681200525451),(1606,106113140441116),(1607,96768768688267),(1608,15435743279),(1609,9298212982471246872743),(1610,15705358422),(1611,8633913992245169700999),(1612,788210208736329814),(1613,828762948562706567),(1614,20771337617174625256993328191460687903),(1615,20771337617174625072525887454365171743),(1616,130872714015360478022459418),(1617,963137300016918435382201303046),(1619,309514329445580952577237205023),(1620,614064203131328508984774025241),(1621,68725718564893),(1622,15772262570),(1623,136904834900054),(1625,11437274089915626496022),(1626,1040455770549117094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076497,get4 s2076497 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076497 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x113c27e83e11405 0x138425d83810a82 0xe663da88e1177a 0x1e3447089051779) (w 0xc6401443a18f6a 0x1ef43bc87310f62 0xa602d87630df6 0x175a18cc48718cd)) (q (w 0x10d414a81198232 0x233c12543bd824e 0x316c2ec87ae87ff 0x1b6c253c16717a2) (w 0x1c5c3d9878b077a 0x14c63d887bd0e96 0x1d8a2b9c80d1245 0x1eba298c0290a62))) (q (q (w 0x163648d8623106a 0x84c0118c8d18b1 0x1e2c2c68acd0f72 0x1ec43a587170f66) (w 0x1d8c29881ab03c6 0x13343db87bd0052 0x16c39884cf0f6a 0x59c1de86da8a63)) (q (w 0x1ec438b87b30f16 0x1ae401487630f7a 0x1eec37d853104d6 0x65c01143bd8e96) (w 0x59c2c686db159a 0x78c38b87b30f16 0x9ac35c83bd0356 0xa43b1874b0a62)))) (q (q (q (w 0x1edc3de87b10df6 0x1cc426787b5099a 0x1ef20cbc7bb00b6 0x2b6a1dec7b1094e) (w 0x129e22b88d109aa 0x65c15983bd0db5 0x1bec01487bd0ec6 0xef61058c66832f)) (q (w 0x1ee41098ca70f79 0x13343db87b50492 0x14c639884cf0e96 0x195c31d84fd153d) (w 0x97c2c9856317e2 0x1ae462c885904ce 0x1cc404182b102ce 0xef434a80230db6))) (q (q (w 0x9243dc82130f62 0x1ef43a587b70f6a 0x14c43c587b30e2e 0x1334267819711c2) (w 0xa402d87310ec6 0x319a014c7b10df6 0x4bc651419791c2 0x14c6211854284cf)) (q (w 0x11522ecc61b1369 0x31da2fec55d0bd6 0x1304468460780b6 0x1cc426687b70c77) (w 0xffa335c02900b6 0x1ee41098b7303b2 0x1cc43a587630cd6 0x19ac3da43ff80b6))))) (q (q (q (q (w 0x78442e82d4906b 0x20d43dc821303ba 0x1cc43a5876307fe 0x1de445787b500b6) (w 0x146449a43ff8c0e 0x130451088c310bb 0x230e3da878d11c2 0x1154274850909d9)) (q (w 0x15742b185eb0cc2 0x230c3db445584c2 0x16c3988509899a 0x115c4fa45eb8052) (w 0x181c2f583fe9187 0x1cc4267883487ff 0x12445b745eb80b6 0x153c2a5843f1522))) (q (q (w 0x1e3426687b70982 0x133c3da85eb106b 0xaa4014805b0e62 0x1d8c1ff82ad0db6) (w 0x13343db43ff8ef2 0x233e26785088bd7 0xa402d873107fe 0x2476166883487ff)) (q (w 0x1bec4c1811912a5 0x1b6c165854f083a 0x1edc3dc84c1123a 0x1ecc3c584cd0cd6) (w 0x1cc43a587630e2e 0x1ec41ff802900b6 0x16c39884cf0f6a 0x21c042855e8233)))) (q (q (q (w 0xa462a8118923b 0x11d41bf411987fe 0xd1c034c1bb00d2 0x24d42218cad14ea) (w 0x153c2a583d316de 0x19ac41a87b70982 0x16c398878d099a 0x46608c82a90052)) (q (w 0x1ed20ddc5130a99 0x142208cc6070232 0x46402d87310c0e 0x130426f40298052) (w 0x46662d86fa80b7 0xffe21181371491 0x7dc0fd81ab10b5 0xffa284c18b11ce))) (q (q (w 0x7ec16c85e10442 0x1e2c64e81ab03ea 0x1ec43b182af0f66 0x138c2cf84990052) (w 0x1ed2289c7630f62 0x144c3db84cb0a12 0x1d8c3d781370b3e 0xa43d886fb09c6)) (q (w 0x78c2c68acc8a13 0x1ed426687b70356 0x1e2c2668c9f099e 0x142439887630f66) (w 0x14263de87b10df6 0x21e433e81fb1941 0xabc211813715c6 0x1ee43b187b10f5e)))))) (q (q (q (q (q (w 0x76443c45138f76 0x13341578423193a 0x1e2c28987310f5e 0x1eec3b187b10f66) (w 0x1ef428486fb0f72 0x4dc44b83fe8a13 0x16360b286b88a27 0x256a0bdc4bb02f5)) (q (w 0x15142a183590776 0x28b42f0831f1172 0x108c15782d910e6 0x5ee0bd85448777) (w 0xa5414880b91099 0x20405a88be8523 0x1514149835900c2 0x32744248801141a))) (q (q (w 0x1ebc211813710e6 0x1fe42e8861b1172 0xb6434a85df0bc2 0x1ecc3c581fb0412) (w 0x1ef415787b10e2e 0x2b1205ac4990ec6 0x6ac311867d1236 0x108c09b8c9d1942)) (q (w 0x1ec43d9878b0f5e 0x1ef405a8499055e 0xd6a05ac7310ec6 0x179c45c886f0996) (w 0x7ec16c827b0bc2 0x1d8c3de82af0f62 0xe622cfc0290a12 0x179c45c886f0996)))) (q (q (q (w 0xe6615787b10bc2 0xb5c12f84cb0741 0x2d43db859f0732 0x14243b187bd055e) (w 0x2f6c5d640b58df6 0xe660c58b5704ae 0x14242cfc27b0051 0xd6a335c7790c0f)) (q (w 0x22e4437866b099e 0x7ec16c85e10bce 0x1d8c3de82af0f62 0xd6e3bc80b50a12) (w 0xd6c30384cf0741 0x2d63bc80b50a12 0x1d8c02482790d71 0x12637d87bb0052))) (q (q (w 0x174440088470525 0x4dc16c85df0ff2 0x1304154895e86b7 0x2fac42b8bae8743) (w 0x181e1ad87ae8a13 0xe8601487630742 0x181e01486070ec5 0x95c22d81e9127d)) (q (w 0xaa42a58237187a 0x14240fd83a10c0e 0xe86014878d0982 0x8cc22e8c3710c5) (w 0xe6412b8221046e 0x1edc26587b50316 0xa43c680490742 0x8e42a540498df6))))) (q (q (q (q (w 0xf1c51f43a1847a 0x88428a84f904b2 0x2d402487788a13 0xf8455c86da8093) (w 0x125429b841d1522 0x7ec57a851b1506 0x181e01487630f1a 0x964070843b1581)) (q (w 0x21b436d821f024e 0x2ebc5d88189059e 0x16c42b832f0702 0x1d8c3c684c10c0e) (w 0x2bd221dc59f0052 0x10ec3db8029195e 0x1de43d880490df6 0x3fc4364049816a))) (q (q (w 0x22419a8a908877 0x1cc22cfc8c518a2 0x181e64880498092 0x19ae22b82211551) (w 0x186c14a8a070831 0xab416c85df0ba2 0x2a443d789830db6 0x255a423c41d0f1a)) (q (w 0x7ec10688470726 0x209a1c9c4c10ef2 0x1134154898303b2 0xe045d88a91108e) (w 0x10741c9805b065e 0x1ec43b1878d1506 0x130402481d70ef2 0x1242f58607016a)))) (q (q (q (w 0x8cc11c82568093 0x65e0cb86948727 0x3192303c8cf0e61 0x1372413c423131a) (w 0x75403b44dd920a 0x38c073836100ae 0x26c40a482950a8a 0x166c2c7856b1172)) (q (w 0x49c15986350c5a 0x123c10389f280af 0x213c3ab407784fe 0x99416b40e78f0a) (w 0x211e100888e86c3 0x22b2426c2650da1 0x132c3a9818d0446 0xa8c107884f0eaa))) (q (q (w 0x6d40fb817f0586 0x18d42e581f50366 0x16fc10d48578896 0x16409880810b7f) (w 0x27dc59b82510c02 0x1dec3a2887981f6 0x166c38987750dea 0x18ac45186350b96)) (q (w 0x5fc1458857112f 0x1c2242bc44b03ee 0x1c8c3e4875910f2 0x172c45188570f4e) (w 0x112c31a862b0b36 0x215e0fb817f0516 0x2cdc227809d05b5 0x16d42b4886f0bbe))))))) (q (q (q (q (q (q (w 0x1bf41328c6b0b92 0x2df204ec77b0e9a 0x15a430a89f7081e 0x1c2c1328c6b0b92) (w 0x27421187890eb6 0x22fe21187c890f3 0x215c43c89058fea 0x14aa42bc1f702fe)) (q (w 0x246e33282d70a7a 0x3745d5802f023d 0x8bc27d4923915a 0x248c4fb86370e0e) (w 0x6cc4dc83950736 0x21e422586350b36 0x1f9a117c17f013a 0x248e32784cb031a))) (q (q (w 0x4f40a6822f0fda 0x7dc42b8121053e 0x8be0fa81b3036a 0x1f9c0c682230c9d) (w 0x4f4491494b8996 0x1fb4161894b0546 0x6d40d9822f07d6 0x8be0b881f703ea)) (q (w 0x112c31688b914ad 0x248c1548be29247 0x30040ab4923915a 0xaa424380db1706) (w 0x2cdc16b852d17ea 0x23f403e892304ca 0x166c2f4809706ee 0x112c317880d0c6a)))) (q (q (q (w 0x1bd459b87449247 0x112c31a859b1246 0x83c497492380fa 0x99459b8b810ff2) (w 0x1dec3a686fd125f 0x248e03e89230846 0xaa42438b831719 0x252e13282d70a5a)) (q (w 0x1e243ad892f0e15 0x112a491c07d1246 0x2cdc3fc862b117e 0x22fe3fa87590e12) (w 0x2cdc497c4231319 0x221c44188ad129b 0x4fc09e809717ea 0x1f414588bf1246))) (q (q (w 0xaa45ee81569247 0x36c26f84bb0a8a 0xddc04b84230c9e 0x5f206dc7c911fa) (w 0xb5c16c82610406 0x158c10280a09303 0x31e463a8981056a 0x1fe431585df089a)) (q (w 0x4f43274981966e 0x22e447e809701b6 0x1fd43848b370b26 0x1f449183eb1166) (w 0x1d5a06dc171045e 0x2cc1518983844a 0x211c26684cf0552 0x1d1c3a687450846))))) (q (q (q (q (w 0x2cdc5e149e58e1e 0x177c2f387f910de 0x24f6100893c93eb 0x24f437a894d0ef5) (w 0x27c4225494d93ea 0x1bc44f284230242 0x1bc4041894d0e9a 0x108c55a893c93cb)) (q (w 0x253404186fd0dea 0x29324f2c9e5129b 0x27c610082650106 0x27943c4875b0e16) (w 0x1c2404188be93cb 0x9845bd49e593ca 0x260447b88690706 0x8040418a0781f6))) (q (q (w 0x1c8c3c387f50e12 0xf8c45987a70fbe 0x2dc4f283eb07d2 0xe6c27540db81b6) (w 0x8943ab8c19147f 0xaa448882a3041e 0x108c225888f0c56 0x2482526c74d03f6)) (q (w 0xb6c0af826f00fe 0xad41ce85e90b36 0x112c44789b90c6a 0x22b43a6801b0846) (w 0x2934090813f027a 0x1c3c3a387450de2 0x4ea526c1fb0ea2 0x27dc5be85890176)))) (q (q (q (w 0x1e3c37e85f700fe 0xefc2188423070a 0x14ac225844f08c2 0x228c406886f0a5a) (w 0x178c2f389f50ff2 0x162613282db0bbe 0x120c0c3848704d1 0x11cc2af87810b56)) (q (w 0x1fc04081310612 0x5fc59b89f707ba 0x225c2cd88a3101a 0x112c31a862b0c5e) (w 0x1bd43bd80fb0846 0x29342c487130eea 0x75c0fd81430516 0x112c20787ca830f))) (q (q (w 0x228c43789f716fa 0xb6c2ef85e70ff2 0x1e243ad870b04ca 0x4c407c892084d3) (w 0x57c0b0826f026a 0xad42f4859b05b6 0x108c22588470c6a 0x1bc43a685898106)) (q (w 0x1d4438787470e8a 0x9a40c380b7129a 0x2cec0be418783f6 0xb6c4fb826102fb) (w 0x18d415a85e90b36 0x1f24211844b111e 0x1d6438488bf0102 0x1f7c39187870fea)))))) (q (q (q (q (q (w 0x61e0fd81870f4e 0x27dc13082b502f9 0x17a42cd82db05b2 0x4c44e242698c6a) (w 0xe0c2fb89a90ac2 0x1f242118269089a 0x1c24503807f0102 0x1f7c39187870fea)) (q (w 0xfa41f188b30f4e 0x36c0fd818707d6 0x38461840db82e2 0x30ec44045ab82c2) (w 0x1fe4315844b0846 0x16ae48188fd0b56 0x6ac423c17f03cd 0x48407082a504b6))) (q (q (w 0xb640af81610552 0x16e62f485b90b36 0x21a401584cf061d 0x149c27f853d1556) (w 0x168c243860b0bf6 0x1f043c784e105f6 0x10b42118381070a 0x19bc225844f0862)) (q (w 0x8042dc86170c6a 0x3082015c5ab016e 0x2cc5f0460b91fa 0x271626684cf0e0a) (w 0x1bf4211860b016e 0x19424fac6ed0dee 0x6d4328c6390996 0x7dc0fa81890316)))) (q (q (q (w 0x1f404180b711fa 0xae48189f50056 0x964059822b0f09 0x2dc07084cd099e) (w 0x1dd438985ab02c2 0x108c22586350b36 0x62444449f58ef6 0x20c39588fd03ee)) (q (w 0x1bd448189f500fa 0x8042dc402b8056 0x193a2d5c5ab016e 0x1cfc47e81f70312) (w 0x18d42d5807d0106 0x240c3e484230896 0xae01587870e12 0x6cc2d5c13f184d))) (q (q (w 0x326c4fac8870e7f 0x2ca423784ec949b 0xe6c3008729048e 0x22f420585ef0b76) (w 0x121c3e5852d083e 0xe041c2835709c2 0x1974337844b089e 0x8042dc86170c6a)) (q (w 0x1c2c52680b70106 0x1eac3f087890fea 0xae481828b0056 0x95c44181e9184d) (w 0x112c211821d1716 0x6cc56442478516 0x404300864a949b 0x8ac0f4825b01c2))))) (q (q (q (q (w 0x2a7e48182a3054a 0x96c11581890c95 0x105c070839b04b2 0x108c54f812102ba) (w 0x293461088811206 0x186c161883b1206 0x18d4315859b1146 0x240c41d89f5048e)) (q (w 0x1bf421189c4848f 0x8324e2c6f70dda 0x193a015c02b048e 0x27d664d82478e7e) (w 0x105c266805f05f1 0x12ec59f839b0826 0x11341c0838309be 0xf8c1f487c90846))) (q (q (w 0x188c1f587df0f4e 0x20c2dc867d0c6a 0x1c244fa80b70402 0x20ec12349f587d6) (w 0x1fd44fa820d1206 0x240c01583eb0f0e 0x112a015c17101b6 0x14ac16b80db8a7a)) (q (w 0x20342ef862b048f 0x91a4fac5950ff2 0x16d443785df0cca 0x2fa463542478b92) (w 0x1cbc10d4a9f966e 0xa8c00582a90b7a 0x164012820f0172 0x27dc635824d0242)))) (q (q (q (w 0x91c34280fb166e 0xa2c345826513ea 0x1a3c35286870d22 0x1cfc3294aa987d6) (w 0x8ac22b84a48e7f 0x1a7c34e80b30d42 0x1a5c21184cd099e 0x1a2634486870d22)) (q (w 0x1a24481883b0e7d 0xfac554890302e2 0xae01586a50d46 0x13e438389f70ead) (w 0x21e44dc83950736 0x31aa04ec9f5013a 0x1d6438489f7114e 0xa7c0bf823d013a))) (q (q (w 0x215c0fa81f70242 0x61c4f280b71246 0x814414409d84be 0x260450383830406) (w 0x17242b489f68d13 0xa8c39fcc6b0242 0x7dc161817f0462 0x1e9c34448a784be)) (q (w 0x29f2344c7230fbe 0xb6c2ef89170ff2 0x241a4c0c25f03f6 0x1f44c08083114e) (w 0xf8c45987090d12 0x27604e83eb07d2 0x7dc42b817f0e7d 0x26044f287411246)))))))) (q (q (q (q (q (q (q (w 0x1fd43ad870b07d6 0x112a04ec25f013a 0x7dc0bf889710f2 0x25340c3872b1246) (w 0x1e243c3874507d6 0xac1458171013a 0x1cfe55486a2813b 0x25c0fc409d813a)) (q (w 0xac13c809c8e83 0x112c0a282d68057 0x15a443785df13ee 0x1d3204ec5c90b6a) (w 0x8fc27c83951502 0x112c315861b0546 0x2b4a0a2c225086a 0x5740a480f901e6))) (q (q (w 0x1d5c0a2812102be 0x166c2c788b915c6 0x2a2c22586350c5a 0x1b443788435056e) (w 0x9bc3a8870f0e8e 0x1d5a2c7c3eb04ca 0x1b4415b81450e5e 0x5141048a9e828b)) (q (w 0x29f41f5824713ea 0x27d44f586cb0da2 0x26aa0a2c3eb0b1e 0x1fe41c0880d0bbe) (w 0x163e0ae88250b2a 0x3ec2c781290f95 0x1d6c375870b04ca 0x5161f5814510af)))) (q (q (q (w 0x5ea43cca2b0f91 0x164c3fc88b90c56 0x1ba421a870910f2 0x1fd415b87f502ca) (w 0x5940a286e90eb2 0x51601582090056 0x18d42cd8a2b0ef5 0x1d141f584350896)) (q (w 0x1bd43c487870daa 0x137c60580a682f7 0x295a44bc3910122 0x7ec31688b90722) (w 0x10d415b8a8b0896 0x4ea453c3eb0da2 0x58209dc55b0b0e 0x27d41238c6b03ca))) (q (q (w 0xfac453826501f6 0x1b2c13289ea914f 0x229e1f588a70de2 0x247242bc3eb10ae) (w 0x166c59b89f70246 0x2a2c22586351686 0xd642a24907886a 0xb642268b430bea)) (q (w 0x1fe445c85df0c56 0xfa41f188790b26 0x1c2421a82b7120e 0x1c8c3fa86e90eb2) (w 0x2dc42b87a70fbe 0xac0b2817b028a 0x215e0458c24828b 0x247632689078366))))) (q (q (q (q (w 0x248e56c8bdb0c95 0x8fc2ee89c10c95 0xa9c15181b50366 0xa7c0fa49ab843a) (w 0x57c070807d04b2 0x26ac305812102ba 0x22e457189230316 0x7ec31a862d0b36)) (q (w 0x10d415b8a8b0896 0x182e41d8903123a 0xa84154890b111d 0x22c0fa81fb043a) (w 0xfac30588870366 0x273a305c83b1206 0xa9c3fc891d81c2 0xb6410e85df04b2))) (q (q (w 0x6cc04581f503f6 0x1ba4384864f056e 0x240c41d860b0fea 0x312c0dc8c928c17) (w 0x30bc4ac82a70032 0x1b9c1158ad9141e 0xaa4581492395c6 0x112c31688b91246)) (q (w 0x1b9a491c9031216 0x96411586dd170a 0x18d42cd815d01c2 0x48448589598896) (w 0x2ec49049ab87d6 0x21c0ac83db04de 0x16e445182db010a 0x18d431582b50bd2)))) (q (q (q (w 0xfac2258959111e 0x242c36686e10dae 0x1b2c4d5892303f6 0x5661f5860b016e) (w 0x13e439087dd1241 0x21c091839505d2 0x5840ae83db010a 0x96415180e1047e)) (q (w 0x18dc0dc87049247 0x96415389230202 0x2d0a491c903043a 0x1f743d1855f8abe) (w 0x3cc12c822b0e42 0x574042808701c2 0x248c09089c502be 0x228c45c8ae3099a))) (q (q (w 0x18d4315862d0b36 0x2a2c22581ff03fa 0x2dc0ac8435056e 0x31ca0acc3eb0c16) (w 0x48c2af4923872a 0x5744478085010e 0xa8c07082a902c2 0x18d42cd821d04b2)) (q (w 0x1f843d580b70896 0x242c38586eb0e4a 0x21e0ac83eb0c16 0x8ac3e58b850fe5) (w 0x166c0ae80e104b2 0x484485844b0c6a 0xfac0ac870b010e 0x6e426687ec810f)))))) (q (q (q (q (q (w 0x96415381010032 0x1f9a0acc7a91206 0x8740ac455f899e 0x594043860b016e) (w 0x1f24524859282b3 0x8ac12c80e102ba 0x132c3f649598242 0x295e0ef815e9357)) (q (w 0x188c2f4859b05b2 0x1fc43e4839b1502 0xadc0ac812112b2 0x1fd43748709086a) (w 0x59430580b7010e 0x2b8c1ca8ba4810f 0x38411f82a907b6 0x5663c482590546))) (q (q (w 0x126c0d284690bf9 0x14ac27485270572 0x1e1427f8ae31276 0x1c4c3bf820f0456) (w 0x18b445c862b1222 0x10d4225862f101a 0x96448e815888d3 0x228c31a859b08d2)) (q (w 0x112c31688b90c56 0x1e2436a843507d6 0x51404386f50f0e 0x2a7a043c02b02ca) (w 0x229c36886cf1302 0x27ac36589f5048e 0x51613c825f07d6 0x31cc1ca8a810ef5)))) (q (q (q (w 0x14ac27e84ff0f0a 0x18ac317861b101a 0x1b540bd84350896 0xfac12f81450dea) (w 0x5660908916828b 0xfac12f80fb0b1e 0x9e43ad417b8f12 0x5160a2870b02f6)) (q (w 0x1fe413c88790eb1 0x1ba438489a10bbe 0x97c0a287870fea 0xae0158165010e) (w 0x228c27c839516f9 0x22443e985df09fa 0xa8c154872f05ae 0xb0c15140878dfe))) (q (q (w 0x8140be87be828b 0x27dc16b82db056a 0x16d404085690bbe 0x1f341268b810b92) (w 0x1bfc07d87930e36 0x5f6107814482f7 0x7da0bdc7d702f6 0x5fc05b81fb012e)) (q (w 0x177c635893d05b6 0x222c2ca87f90aca 0x48409f813d13ee 0x1f543a787ff02f6) (w 0x1efa0bdc77d0dfe 0x91e48884eb0736 0xb641ae81cf0cc5 0xd762ef86750a82))))) (q (q (q (q (w 0x20c27585b90cb9 0x1cd427f839b0402 0x30bc41d820f0fa6 0x1efc13c810104b2) (w 0x2c1409f813d1116 0x1f543be86ff02f6 0x5c401586990fae 0x17dc21c8ae288d3)) (q (w 0x16f41f283ef0436 0x494107800b010e 0x16401281210246 0x2cdc4fb8c6b049a) (w 0x17843fc85b51172 0x1ffc07d89a10bbe 0x1c6c3e6828b0e9e 0xadc37f87d50f26))) (q (q (w 0x2e3eb877d0dbe 0x640d981b91211 0x1e5415382590202 0x284c29340879206) (w 0x9bc0fd84bb06ba 0x268416c85430a82 0x91c2ef86650cea 0x83c11587d309fe)) (q (w 0x1c6c3e68087048f 0x1df436f82b70f26 0x1f4a043c2790fae 0x1efc571835d9492) (w 0x5742c988b91216 0x4843eb825901c2 0x1e4c38d87cd048e 0x91e3eb86df056e)))) (q (q (q (w 0x51c28280531611 0x162c15b8b0d0292 0x42c48589a10bc2 0x1f5c09087930e36) (w 0x57c07c80f30dbe 0x26842ef87f902ba 0x21c090824704be 0x59436f86ff0016)) (q (w 0x1df43ea87d708d2 0x22e4634402b8056 0x14e3fc862b0b26 0x21e17282e907bd) (w 0x5fc0ed81f7016d 0x16fa0edc1fb00fa 0x1a5a123c1790172 0x8943e343e58106))) (q (q (w 0x228c5a9837e87df 0x21a42ef807d08d3 0x25c5d4454185b2 0x150407d80dc8b1f) (w 0xf841b8836d1256 0x14dc032806300f2 0x37c11b82a502ae 0xac0b281450586)) (q (w 0x1a5c3e08a068a83 0x5d418d842d0846 0x21c1ee844b089e 0x159444e862b04a2) (w 0x3ec59b85950ff2 0x4ec1cf84ea8b7b 0x108c29e83ef0f1e 0x944225805902ea))))))) (q (q (q (q (q (q (w 0x172c32b862b13ee 0x185c30888a30b36 0x1f41bf830907ba 0x6400d892b0b7a) (w 0xf8417e837106da 0x14dc032806300f2 0x37c11b822302ae 0x5940a1802b0516)) (q (w 0x3ec15482a5041e 0x14da031c541028a 0xe7e06e8371846e 0x18e015814500c6) (w 0xfa41f183830bed 0xe1463c43ef889a 0x2da2a0c44b089e 0x5fc0fd81dd03e2))) (q (q (w 0x31e459585f68b7f 0x220a2fec3e907c6 0x108c184807d007a 0x46c22583dd0b7a) (w 0x5fc2df83e1022e 0xa7c11b82510a6e 0x3ec0b2828b041e 0x18ac2ca889d0aca)) (q (w 0x16f609089f70ff2 0x816130820505b5 0x8142b185fd0a81 0x182e34b87c10e32) (w 0x118c331c49d14dd 0x14fc1a783e907c6 0x108c4da844b089a 0x13f4305caaf0c16)))) (q (q (q (w 0x5340b285bd0486 0x164c45c88d3029e 0x21c3fc862b0bbe 0x4844fb8595113a) (w 0xe5c33145bd81f6 0x22e44da84170a7e 0x164c1c1838511a6 0x1b3e211815d1582)) (q (w 0x14a448c4cf016d 0x108c0ae86cf056a 0x170410b84ea8d9f 0xf8c30f85f70cb2) (w 0xd344dc841707d2 0x14743ab83070736 0x3cc08f804b0a22 0x14dc27e86cf01c2))) (q (q (w 0x1d34008842301ba 0x1d443a3868b115a 0x4fc09e814d0b7a 0x59414580630242) (w 0xf844dc404b8056 0x8dc38385370736 0x28dc2fe4063844a 0x18ac33a82050a86)) (q (w 0x105c311861b0bd2 0x1444383839b1372 0x108c031824309fa 0x4840a6814f0dfa) (w 0x1a1438086f70dda 0x2da031c6f102ca 0x132c4034217899a 0x271442287050b7b))))) (q (q (q (q (w 0x8dc29b853507c2 0xb0c15282a30b83 0x12c015828b00c6 0x3ec4e589f68097) (w 0xe6c4ad860a80c7 0x177c3158417010e 0xe0c46988b9113a 0x2b042c985950ff2)) (q (w 0xf8c1f480fb13ee 0xa1c025460b8846 0x176c15d404b8056 0x176e597830e8577) (w 0xd341c2841f08e6 0x2ba4412844b07ba 0x441b8834d87c2 0x1eac10782510036))) (q (q (w 0x22742b280fb0fc2 0x27dc3fc862b0b2a 0x2a6a453c75b0242 0xf8c210846f0946) (w 0x106c27383df07d2 0x1fcc1cd8601082e 0x229c12184fd0a22 0x234c07d87e10f56)) (q (w 0x165444e85930cae 0x229e3ad812113ee 0xb6c16b82030575 0x177c10288a704be) (w 0x27dc44387cb0ff2 0x4fc09e814d029e 0x1f840a1828b0242 0x1c2c0b286a50e4a)))) (q (q (q (w 0x16fc16c414d8eb6 0x1fe42b285df04a2 0x103c1a642038b2a 0x2df41ee844b005a) (w 0x159444e862b04a2 0xf8407d85950ff2 0x94423888da8577 0x2df42f986170b96)) (q (w 0x14dc29a839b07c2 0x83c11282370fe6 0x1f2c0a2870b01f6 0xac025814d0eb6) (w 0x1f0a025c02b050e 0x13f4367414d899e 0x194c44186290c66 0x38408b81010a6e))) (q (q (w 0x48409f821d04b2 0xa0448181650516 0xd36025802b160a 0x18dc0808bb304b5) (w 0xd345828903027e 0xd36015804b0502 0x63c238c4cf0fd1 0x40441d825b016e)) (q (w 0xa04481813f110e 0x17ce04188688b7f 0x12c1a685bf1609 0x3240a0404b8056) (w 0x16fe2cd89f6869b 0x2ba41c58bf1062d 0x1bc11b85370806 0xd34006801500ce)))))) (q (q (q (q (q (w 0x1be015804b02e2 0xe6c4428ae11371 0x27dc36887570e9a 0x271c36e434d80a6) (w 0xd3415b86d10dce 0x18ce0658a868c53 0xaa429b834d1636 0xd3609082a1135e)) (q (w 0x5040658b1b0c51 0x484485834d00da 0x1be025802b00de 0xd362d18605070d) (w 0x1f843d58419069e 0x1f2c04d8121070f 0x194e46e87f28c0b 0x112c1f483e30c09))) (q (q (w 0x234c07d890b1582 0x27dc3fc862b0b26 0x5c403781210eb6 0x1be01582870096) (w 0x1c1404988451849 0x1c0c26784cb016e 0xa2c62082b71226 0x1b3e38586058d96)) (q (w 0x12c015817100de 0x229e288853680df 0x1fe4315844b07c2 0x18a648589f70c52) (w 0x14dc1ca83e113fd 0x247607d85111636 0x244c371492b9216 0x98451b493b899e)))) (q (q (q (w 0x19d412685430bfa 0x196c48885cb10de 0x28022fec4eb0cba 0x14dc27e85fd041e) (w 0x1b741cd861307c2 0x1b5c37086cd0dce 0x18d40ed89ee8dc3 0x14dc1f0844b111e)) (q (w 0x2df24acc20f046e 0x228c45c825114ba 0x18ac31681db0b96 0xf84225888f0c6a) (w 0x2564151823f0a6e 0x4a402987c7166e 0x24ac07d86e1056e 0x2df2314c90b0c52))) (q (q (w 0x1bc31446e19146 0x2a8a314c02b0096 0x150c442867b07ae 0x57406e853709fa) (w 0xadc029874d0252 0xac31486d1086a 0xf5e01582870096 0x14e427e83e113bd)) (q (w 0x244c38146298a6a 0x82444b467b899e 0x2d3c29b80190236 0x46e37c82370446) (w 0x8fc38285bd0a69 0x46c15382a3036a 0xadc0b8867b016e 0x1bc025802b0d96))))) (q (q (q (q (w 0x46e015828707ae 0x20da2dec4350d95 0x16f408d489782fe 0x194a08dc04b07ae) (w 0x28ac2c9822511a6 0xaa415187cb0252 0xedc1f4838687af 0x18ac0a384170896)) (q (w 0x164c3fc858b11a6 0x1f2c0948a2b1582 0x5c404d83d701f6 0x51e485870b0dd6) (w 0x1d6a1c3c98d166d 0x12c037811b028e 0x14dc32c85fe80df 0x26e420b83e10c3e))) (q (q (w 0x83c373811b8736 0xadc150883f0dba 0x24ec22c41478552 0x17821ebc6d70d9a) (w 0x2a2c16c83e11846 0x309405b83d703be 0x5740af80f901e6 0x19c036814700a6)) (q (w 0x484485814100a2 0x181414089030136 0x45c57f406782e2 0x3ce140822b04b2) (w 0x96411f81170a6d 0x8740a3c2810546 0x133c46d406780ce 0x26e405b83e10a72)))) (q (q (q (w 0x1f2c0a0839b120e 0x240c11587f30242 0x1b444343d78502 0x240c12c82a10202) (w 0xf5e48583d688b3 0x45c14e89af0a6d 0x19c140825908b2 0xa76033817107ae)) (q (w 0x1f2c08dc1290235 0x1c2c485820f0dd6 0x3cc3f981470502 0x12c0378067053a) (w 0x2c6c3c2404b8056 0x234c20b83950736 0x5743bd85930846 0x85c3c140678242))) (q (q (w 0x3ce48e874480df 0x184c14ec3e106e1 0x1dec079878507af 0xa1c3a286f501f6) (w 0x1166211877a81e7 0x19c0a2878901e6 0x1e2437a874501f6 0x20a2079c17100cf)) (q (w 0xe5c1a7819907d2 0x1064128844b0572 0x159431580531502 0x16543fc825f11a6) (w 0x28ac56080630b26 0x1dec07d84350252 0x1dd4389877f041e 0x198a15cc7890daa))))))))) (q (q (q (q (q (q (q (q (w 0x17fe59f8a4903a6 0xe6c1a783e90f0a 0x2a0420c844b072e 0x1fe446988b90c56) (w 0x4a45158ac10b26 0x3ec21a87750efe 0x1b5429182b90ef6 0x1d1403386f50f12)) (q (w 0x2222033c04b0056 0x45c0808537176e 0x874140890304b2 0x12e02580670056) (w 0xd041a184bf0a7d 0xe5c1cd85570a0e 0x157420b8419073a 0x1f3c18a8b8e80cf))) (q (q (w 0xae639a8909099e 0x1d0415c8a3f0fa5 0x19840bf80670a7a 0x159451b82b504a2) (w 0x6c46986571172 0x164c2ca82610406 0x574031888b0f7e 0x48409f813d053e)) (q (w 0x3ec3c9871b0f9a 0x140a033c20f0dfe 0x13f45f842b98aca 0x133c32b87cf09d6) (w 0x2cdc2e3859304be 0x1f3a1a0c0fb0106 0x1f441bf84cb062a 0x6d4032807906da)))) (q (q (q (w 0x37c04b82a502ae 0x2d3c111888b0586 0x1f4c1cd8341016e 0x1bfc34c87bf044a) (w 0x148c033820f0e9e 0xc5447140658e9e 0x133c0f387cf02fe 0x13ba033c2010106)) (q (w 0x132c3e7848f031a 0x19c05b81b50fa2 0xa842cb81ab0ace 0x4f40a7815d1116) (w 0x17ca033c121027e 0x19c0a240798402 0x5c407d80650dfe 0x1f5c3be802b0dfe))) (q (q (w 0x19602586990e9e 0xa9c0f8820f0a05 0x1f3c5058bf080cf 0x164c267825f1172) (w 0x1efc47d8a2b00c6 0x55e36f87d71216 0x2a040f3c39b0fa5 0xd0e2c988d31492)) (q (w 0x23ec0ab8a2b041e 0x1b7c3eb890b0f7e 0x151424e87d082af 0x234c45c81b50832) (w 0x23ec51585930406 0x1b7c15b890b0f7e 0x55c05b80fb0fae 0x80e3eb86df056e))))) (q (q (q (q (w 0x1efc47d83431455 0xd0e36f87d71216 0x1b7c15b8203041e 0x59437f82038fae) (w 0x1df4015874f00ca 0x2fc43e740658096 0xe6c27584cf09fa 0x1974107822b0fa6)) (q (w 0x4fc080888a86db 0x874481814504b2 0x19401582810096 0x77c4b8414582e2) (w 0x13be2f4859b05b2 0xdb63df82b706da 0x2dc41d89071115 0xa0448187d706da))) (q (q (w 0x22e4485854286db 0x57429b859309fa 0x51c07081170242 0x1bfc140836d04b2) (w 0x1df40b286df056e 0xac02581450fae 0x184c3f2402b80ca 0x14dc5f883e10f86)) (q (w 0x2dc2678289046e 0x1d3408d87568097 0x89402580fb0da2 0x1fa2025c289041e) (w 0x133c032c7ef0492 0x12a0a2c7f3099a 0xae42ca404b9216 0xa6c0a0815d1182)))) (q (q (q (w 0x51e10781210192 0xae615282df03e9 0xae615c82991199 0x7ac15242df80fa) (w 0x2cdc02982a905c2 0x3ec0a382b900fa 0xae61448167073e 0x1f2c08d82250fe5)) (q (w 0x242c15c820f0dd6 0x12e14481670096 0x2da08dc0b30e0d 0xa744e282b9919a) (w 0xa24025870b057a 0xf941f583868097 0x2634515429d8f92 0xe6c3f8436d87d6))) (q (q (w 0xfac3748a81044a 0x1fe4469862b0896 0x20c341439f8b26 0x1fd2281ca2b166e) (w 0x18ac22583eb073e 0xa74281839f8ff2 0x207c4b845079216 0x1b444c3874d0896)) (q (w 0x2dc283853d9166 0xb7c63745079216 0x1f241f5844b0c6a 0xb7e16f8b368b8f) (w 0xb7a2f9c3eb0895 0x51c48585c7073e 0x51e0b3828301f6 0x4a44dc839b1305)))))) (q (q (q (q (q (w 0x51c45986d10e9a 0x5ac0b3890b0a0e 0x271437741478096 0x1c2c38483eb07f6) (w 0x2bba025c04b028e 0x1f0c225848f07c2 0x2cdc3fc84cf0c56 0x26418b414787ca)) (q (w 0x125419e800f002e 0x1b44da8141091e 0xaa415182a10242 0x164c469828900a6) (w 0xf84577844d0702 0x2663fc862b0896 0x133c1f08aef11b6 0x140c3fc862b0896))) (q (q (w 0x25c20a3c0b7028e 0x261c3a680998132 0x242c0a386d10eb6 0xb7e15e82a2828f) (w 0x171e4fb839f8242 0xa24302c2bd1199 0x59c0b5804b028e 0x47c19c804c828f)) (q (w 0x8d400780c3017e 0xae44e2814107c2 0xaf415182a100da 0x59c14481470e16) (w 0x1fc20a3c04b02d6 0x2a041ca839b11b2 0x1fb43f387f50dd2 0x112c26684cf07d6)))) (q (q (q (w 0x164c3fc88d30c56 0x242c29e829d0a06 0x14141d242b9816e 0x18341548ae30a86) (w 0x48409181250546 0x2cdc4fb83db0102 0x18b42cd88a31172 0xfac22586350c56)) (q (w 0x1b7434b87190f1e 0x1fc2091c0fb0f92 0xe0c4da839b0bfe 0x1ba435181291502) (w 0xfac1f483e30fbe 0x18ac043844d0896 0x1fe446988b9113a 0x171c1d2c5930b2a))) (q (q (w 0x12fa091c0fb0246 0x6940e9849d06a6 0x14ac293853f0a86 0x20341ca89b514ca) (w 0x18bc4dc861b1172 0x112c094862b0c5a 0x22cc36887590e9a 0x242c09187510e1e)) (q (w 0x1d6c1b687ca8247 0x242c09187f50dd6 0x81c55e8b8c8247 0x271405b8845119a) (w 0xfac225862f101a 0xaf438485bd0542 0x12c0a381230e16 0x12e0b581670516))))) (q (q (q (q (w 0x28945db814105bd 0x240c0b38259022e 0x12c091c21d04fa 0x4a45c241478056) (w 0x1a0c34b86a107d6 0xe940ae41a58d46 0xfac37487c90252 0x166c1cf815c85bf)) (q (w 0x38416f844b0c6a 0xb7e10e890b04b2 0xfac1a9c129131d 0xb7c37587f50f96) (w 0x87412c80e11216 0x9f40b58167028e 0x2b0a0a3c02b0096 0x96415182a10202))) (q (q (w 0x51c15e86f9043a 0xac025827d1206 0xe6c11287d28097 0x28ac2c988d31502) (w 0x1d3c36f87d70f7e 0x23643e941478dfe 0x270c1ca839b0f9e 0xd0c1548a410b6e)) (q (w 0x1d3c07d87d70f7e 0x59c02581470dfe 0x51e01582830056 0x40444582bd118d) (w 0x87413e890304b2 0xae015804b028e 0x12e1f0838701b9 0x51e04182370a6e)))) (q (q (q (w 0x2ec0ba8473152d 0x21c1ee808100fe 0x2cdc4fb825116fa 0x166c2e588a3040a) (w 0x3ec31a862b0bd2 0xdc41f080dd0896 0x51e20e820f028e 0xe6c1f08a7f0bf9)) (q (w 0x89435086970c26 0x1a6c3438691041e 0x51c20e868b01f6 0x10741eb87f2828f) (w 0x1d6c07d87cb044a 0x3ce01580f3028e 0x247a0a3c1db166d 0x113409881758706))) (q (q (w 0x1c8c3e482690c16 0xfa41f187a70fbe 0x8bc0fd818707d6 0x5c403e808100fe) (w 0x1a2203fc02b083a 0x99445f83e907c6 0x1dea03fc07f1702 0x1e1c3c283eb0c26)) (q (w 0x22fc51b83ee830f 0x18ac3d387df0e46 0x2e043fc826504c2 0x2dc0418079166e) (w 0x107407d818700fe 0x126c3aa407f8056 0x22e40da84e90a7e 0x18ac31680b71222))))))) (q (q (q (q (q (q (w 0x22cc60c844b13ca 0x1074112807f0eae 0x5540a882a5041e 0x1fe079802b02e2) (w 0x3ec1f582650b85 0x8163c4875b0fea 0x112c117c3eb0f91 0x3cc03f820484c3)) (q (w 0x1cfc015841d041e 0x594222407f81e6 0x2fc203fc02b00fe 0xa2c2e040f3846e) (w 0x5540a882a50e16 0x594367420582e2 0x1fc37a802b040a 0x7ec4a580b6840b))) (q (q (w 0x59416d8685129a 0x18bc36585e9101a 0x99422589eb0c6a 0x1bc4102870907d6) (w 0x107403f870b0dea 0x544151407f8056 0x9a6222820582aa 0x9a203fc02b00fe)) (q (w 0x874015807f0462 0xb7e266878280ff 0x279c015807f04d1 0x3cc3e7407f8056) (w 0x1594128818506db 0x1cd40418b370b2a 0xdb21b8c0fb041e 0xdc40da87d10996)))) (q (q (q (w 0x5940a882a50d32 0xac03f86ff02aa 0x1bfc101877c82ab 0x245c0aa420380fe) (w 0x556015820302a2 0x1fc0aa821d0e9d 0x5ec0b2869882ab 0x55410e807f0016)) (q (w 0xac4f3802b04d2 0xf3419a84068017 0x184a015c5370a6a 0x2fc43e1407f8846) (w 0x24c454686ae82ab 0x24c44b486b282f7 0x9a62118b548407 0xdb662d80ef0d51))) (q (q (w 0x5821b8c48f0a71 0x17a42cd82db03be 0xb6a1c3c44b0c6a 0x54457c439f83be) (w 0xf5e28d8aa0874b 0x11161f083ef8016 0x1434628847516d9 0x1bf421285d50e0e)) (q (w 0xc2406e89d90d96 0x2ba41c5831706fe 0x4740068015011a 0x5c460d84030802) (w 0x3241d283ef0282 0x2c090829f0536 0xa7e26081be8537 0x2be45e08a91002a))))) (q (q (q (q (w 0xb1c15283d70806 0x2245b58ba08717 0x2be45b58bc0874b 0xe2c00583d70802) (w 0xa6e222829b0016 0xe2e51584251319 0x167c3e9839b0681 0x1a640418b8104be)) (q (w 0x83c00582c702ca 0x2fea1a0c74f0f2a 0x22741eb83e1044a 0xd0436f8a2b0b2a) (w 0x1bfc3df874f01f6 0xa6e00580b70536 0xa84463829f0a9d 0x285214fc2c7040a))) (q (q (w 0xf5a1a0c4b305de 0x2cc3ab43ef87c2 0x27dc38787470e9a 0x112c23386350b36) (w 0x153c1a0841d08b6 0x11160df8499098a 0x3ec4fb889f0c01 0x11143df874f0fa6)) (q (w 0x100c2008ae9074a 0x5c09082a107ae 0x34c15188c70282 0xa6c14f83ef058a) (w 0x133c403429b8016 0xfbe10e829a874b 0xfbc12c811707ad 0xa6e005829b0502)))) (q (q (q (w 0x3212079c0f30f69 0x114c27884fd1222 0x243c5918a030bbe 0x1ed4079825f023a) (w 0x1a5405b820f099e 0x127c3da411d82ca 0x1b6c15b87b1099e 0x1de43d787bd07df)) (q (w 0x1de405b811d119e 0x159c423411d8536 0x57c18a85970906 0x48409e81ab0032) (w 0xaa415182a1118e 0x133c47087b51226 0x59434a82010106 0x1ebc21186fb0f1a))) (q (q (w 0x1ebc3bc87b107de 0x47414d80b70f7a 0x1b7208ec29b0c0e 0x9341f2809d02ca) (w 0xfac13280fb1702 0x1bf43e4874d0ef6 0x9940418b808537 0x291a1f7c7e70d3a)) (q (w 0x1304552844586e6 0x1a8c34f83eb04ca 0x153c4ab8a9088eb 0x1fb405084c10702) (w 0x25243d387df0e46 0x20c47b816104ca 0x13341f784750402 0x2c921f7c0fb099e)))))) (q (q (q (q (q (w 0x1a7c1f586130982 0x13aa23ac6a30d42 0x195c260839b12aa 0x9942c987ed0fe2) (w 0x80404188f702c2 0x3ec26683ef08ea 0x8dc2a5449b858e 0x13343aa849f8982)) (q (w 0x83c05b849b058e 0x13162fd830e8937 0xe5c1c183850bb5 0xf742278183030a) (w 0x2274315825107b6 0x2cdc2ca87f90aca 0x1d141f5808301f6 0x1dfc3ba87870d1e))) (q (q (w 0x60e10780b70936 0x21bc295894f0895 0x24f42f185e7101a 0x1c2434283eb04ca) (w 0xb1c0c186f50de2 0x83c14d800b02ca 0x1ba20c1c0b7023a 0x177c51582db04ca)) (q (w 0x9442e485b50ad2 0x126e07d81df03ca 0xe6c19e8aa50fe1 0x4a4275c4170832) (w 0x1f9c46984c1084a 0x9942c987ed0dd2 0x133424d8b81166e 0x13c6107849b899e)))) (q (q (q (w 0x1d5407384c11549 0x7941cd833d0ea6 0x105c20c84cf099a 0x18ac30d86350b96) (w 0x18d42cd89710896 0x1b4421281290896 0x83c27888b30eb2 0x13c61f5838a81cf)) (q (w 0x39c3c386d50e8a 0x14b40fd831881cf 0x18bc2f4880d05b6 0x994212844b0c6a) (w 0x1bc438486cb07d6 0x60c0b880e70dea 0x2c08e80b70536 0x13043e240e7841e))) (q (q (w 0x97c4874183899a 0xa6e10085e90b72 0x1fb218cc183016d 0x159e26685038982) (w 0x2ca22cbc4c10d3d 0x18fc2f785a305d2 0x149c54784610c7a 0x107c1c2854d09fa)) (q (w 0x112c227841d0842 0xa6c30b86350cde 0x133c26685970106 0x13043c1459f87d6) (w 0x130438245b9899a 0xd2425b45bd899a 0x170e21280b28b83 0x1fac372879f0e3e))))) (q (q (q (q (w 0x140c1f584c10b8f 0x39e10e80e68bb7 0x9942fdc391148d 0x1dec0c183eb0bfb) (w 0x13aa2ffc7c90e9a 0x1094094859311a6 0x140c3f387ed10f2 0x13ae3ac87090dd2)) (q (w 0x3ec1328425070d 0xe1e1f587550dca 0x181e26685bd0982 0x1d4a1c3c3870e09) (w 0x3c5af45fd8bfa 0x115c55284a506f2 0x1d5c2e186d08c1b 0x994306870f0e8e))) (q (q (w 0x181c1c38a470bfa 0x133c26684eb07d6 0x61a1c3c0b70722 0x1e0c07d84250c1a) (w 0x1b543a285b90f02 0x13342ff83870dea 0xb6a0c3c0b7099e 0x51e2f4859b028e)) (q (w 0xf7429683091679 0x1f0c0a386170cde 0x274635817f030a 0x1b7407d83eb04ca) (w 0x1bf43e4874d0ef6 0xa7c0c38170813b 0x51e073800b023a 0x81416383190a9d)))) (q (q (q (w 0x22040dc84b4853f 0x240c12b8a2308ee 0xe4443085fb04be 0x13340c187c30f8a) (w 0x6e42e04319899e 0xa7c18c81708373 0x2dc3e4877b07d6 0x51c073800b023a)) (q (w 0x159c2cf85bc853f 0x814163854f0b72 0x2da102c0b702ca 0xd8c2a543198ace) (w 0x1ea418c8387858a 0xe541b184f88633 0x1e8421281291372 0x176c26084eb8dca))) (q (q (w 0x2dc26784cd0b7a 0x170613c82588b3f 0x167a1a9c42506a5 0x13ac2e3459f87d6) (w 0x13ae05b84cd099e 0x170408080ff0c99 0xd4c07085c08b87 0xfac27581b90b86)) (q (w 0x6e437c83868373 0xa7c10283190b3e 0x2c08e80e7028e 0x31ac0ee82da81cf) (w 0x1fe42b285df028f 0x59436f8a2b0b2a 0x1ffc07d831d0d32 0x24220dcc77d0e9e)))))))) (q (q (q (q (w 0x6e41c382058982 0x39c3ca86ff0f7e 0x39e08e80b70016 0x4d41fa83f902e9) (w 0x21bc0af844b089a 0x179c07b80f10ff2 0x20c49e831d0bbe 0x2ffc1128a4882eb)) (q (w 0xadc4d08b0d0bc2 0x1a540b286db0252 0x1e2c3a588af02ea 0x1eec3bc87170f66) (w 0x270214fc7bd0846 0xc6627e8bff08ae 0x150c29f82b514dd 0x13343da87b70632))) (q (q (w 0x1ef43d9878b099e 0x11341fa83f90706 0xa6c31a867d0896 0xa6e3de84230106) (w 0xc642a184ef0cf9 0x133c26687b50f6e 0x1a540b286db056e 0x1ef4211829f0536)) (q (w 0x247a14dc7bb0ef2 0x57c295813507f2 0x15343fc880d09fa 0x108420f80f701e2) (w 0xb1c2ef85e3083a 0x20c49e8175063a 0x1ecc3c5869502e2 0x1bec3bc87b10e2e)))) (w 0x2eb 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,138551015710807),(17,2535548817783202240660741470543901),(20,12483739734),(21,1121530462466408600),(26,127008760782983),(36,12886425686),(37,65590940765836210233139214),(41,86749614864629408065093692),(43,58654720843010786032086032033536745488),(45,139103993200816),(46,139103993299061),(49,3209985700644520189978),(50,623997044398040039836141568102),(51,767579348133044891700750114838),(52,576949882148828622187618746539),(53,1058470169058599051),(55,128655746777152),(57,71031845175179849388621963),(59,9187527993535688491185),(60,2398346971400487747601),(63,37783175050993312446734358),(67,188022327369750),(68,1139547611231649980),(71,792729752825897095),(76,1526509995531505182917726362783511102966019064671255109646),(78,614076294640207576254852554799),(80,390660774542793824806364689481318728343566),(88,11677818966),(89,19109802627395240610011181250073083938),(90,138551351525462),(91,1425454),(96,133606435250206),(104,1032498819066493856497111638042),(105,16980582430),(106,139104597401788),(109,12987070842172886155325),(110,14564114486),(115,864793944470528087),(121,1121497474298331222),(130,12215058583),(131,1099011912359174291),(134,5679758058523620459257734663127048),(140,100065759379479),(141,329410945519458550516605897375936955039774),(142,1121501872882303129),(145,1121502422638190745),(146,123615100178952994481725446),(149,16712040649),(157,1825580289944514897476308764278790),(162,76171513934021143378673711),(163,792375320103689743287737245727),(166,15435776047),(170,1121530459982708826),(171,5111783761411434197890453756829727),(172,12550873115),(173,1544751716363321358),(177,18136064199188363872485390),(186,42040730052374966088064586302735441967),(187,10994736874783114616842),(189,1116992773347090489),(190,102814874550323),(193,139104126451759),(195,42041865879703657873051130735799050327),(201,1121524411998199942),(203,1121493071084306448),(205,139104932823197),(209,101167352037523),(210,5030636791838048453355482888003600),(212,128452205509049651562856456),(214,16443097184),(216,1621353597059530792),(220,5030513005692469779712260000047135),(221,1139544311153205436),(232,15705358383),(237,3288653839),(243,1089923892489412691),(257,1116998270905163831),(258,139104127139936),(264,139104530170013),(267,1425515),(268,1378164161762451474),(269,1378164162030886930),(279,1116946039942357079),(282,8560117965864955469854),(291,34456821090471478885957638),(292,9187573052624927637678),(304,12987624773931600920663),(307,117570471193471488694116358),(308,37783396443450693089165368),(327,8670987639222433071242),(328,6368958896100940945218756199923752),(333,41875712380232053623528656544859545631),(334,5030394137756774186594208221356063),(348,41875712355470533529755910742846660639),(349,214781643635078099170003968542898780590976560514981905),(367,128655745876015),(380,32040223946946570214768650),(381,14794739153262386675778),(391,1468229558448218118),(393,936859786657513607),(395,69520909383212929630978182),(398,2398328957001978265617),(403,85765866643483),(405,1288082273945772054),(407,15839338672),(409,136903694885065),(413,127008090169480),(416,1062978719844040904),(417,623975582754621053941823496223),(418,1486246156249423882),(421,128656552321162),(422,30226244908203468663570448),(425,3579078226246335963158),(429,455617246170867498827846647839),(430,8458205549159870315165983231672346),(431,1288115259294605326),(432,1441218405574606903),(433,134703195054263),(434,1067467474655035534),(435,10201538649),(438,819738700904062999),(439,4464634531228745654297),(440,136904701575352),(451,1139540461117464759),(453,29319808829440772280672285),(455,116562259886225),(457,12685074598),(460,8523269561548874842287),(463,1441187618644942863),(464,16980476089),(465,12470512451469814947858),(466,136904834408478),(468,16242082003),(469,14228807826),(470,16242073746),(476,136905506881729),(477,2535598340523852231490467669696560),(478,15570837649),(491,139104932790425),(498,648567827518971919),(503,189339732078476379126973263851520482283671670445432863),(507,16980345011),(509,12953477295),(511,8458366497383650357368226083987487),(516,16644776088),(517,511805285337479959051515661745160391819330),(518,3247018808625449869326),(522,127008761110663),(541,6752197464743073595478),(544,96218408689806),(546,8707777500041624166456),(547,1094477526070411414),(548,14020088509751603503195),(552,36574286124867379909812249),(554,33798608172834084806772845579824859166915435003938),(556,864759854442192960),(557,16242229475),(558,16242262243),(559,2398346975798534291481),(564,124829265630550321422589974),(568,138553901154351),(570,344406966300667690480711319087889189617680),(572,128106460790951),(573,37783396492985339442847800),(580,299613227610234533880162254882),(581,128654538793115),(582,1675407238955417684),(589,344406964556155143460549493114774642614303),(591,139103993036979),(592,69293514628534381390676508779802746962),(594,133605830836370),(595,73450914551737146571890862),(599,130305752514731),(606,14020088496555383291949),(607,32947139744644018567708706),(610,1765467133854670854),(616,213862125977646),(622,9298280537013198717104),(632,36573585121568230725640221),(633,127558852468871),(640,13872496542212319518776),(641,1139547061072363626),(643,343045835717436563726154467341310028865567),(644,1139544311220076727),(645,1621353595046060072),(647,1058470170803429515),(649,8458542304514273450104985848602655),(663,238056146214968),(664,14020088509750865256508),(670,5030488244473943329518026909728799),(672,1010265462141132823407404531729),(675,14564352151),(681,27506309415048039130251290),(682,7711175920355039723542),(683,14351864145614343323654),(684,126456052375695),(685,14647012050793696149510),(686,1747451633954258978),(687,136354877866031),(688,15089733908562725388294),(689,1842027226129039394),(690,3449143),(691,1139547061072363567),(692,3514655),(693,3547451),(694,1445753894462185570),(695,1288055334031802385),(696,15532721526545035624504),(697,1896143544348737592),(698,100617059221639),(699,3481873),(702,3350805),(704,3449113),(705,3514649),(706,3547417),(708,93547158510479406325004745381055144379267519898443793),(709,3416349),(710,86321394270232),(711,127005405601927),(712,1094478076094660755),(715,1139541007517171728),(716,1544803396027375664),(717,3547423),(718,31738066351074600693334050),(720,1805998429110075426),(721,14499591248083033849922),(722,175934544551984),(723,6457108103609828458526),(724,14352026281799475060742),(725,842273747042017419),(726,222108463185966),(727,1062978719843827886),(728,69823841845915484492710030),(729,2711851),(730,3383607),(731,58336316063095148284993558),(732,1139541010738053167),(733,3186995),(734,139104126099486),(735,1950106471098474522),(736,100617260572822),(739,4908922527174107934698546253201495),(741,3547447),(742,1409681661901471778),(744,3383611),(745,3416379),(746,34760011924706101771681818),(748,15237573608169932406810),(750,15705358563),(756,3547457),(757,15704178735),(758,111829918476942290041921591),(759,3187015),(760,14647165200672710262850),(761,1585333595798208599),(762,14942313105852063088706),(763,15052993570294320398402),(764,3318087),(768,12618090910408166268950),(769,134705946517679),(770,106115422945455),(772,3187027),(773,1605823815418052891259584667974495270785466385),(774,73450951463264431512109230),(775,950360688727310483),(777,34760196396652087829258262),(778,3514711),(780,124804368777350),(781,3383643),(782,2842911),(784,3514715),(787,47282154250255),(788,75264192388991924780367901),(792,106114683740217),(793,14564352155),(795,80273610948638),(796,1035908187906162790),(797,9335147005214604083374),(801,3416427),(802,37783396411922745173434393),(803,1139545409590984898),(804,1058470171474723010),(805,1089951383434608754),(806,702641815480746012),(807,1116972981198831736),(808,1053968766440915078),(810,1135043453391888414),(811,3416435),(812,3449203),(820,37783396497493888617611320),(821,1139544312159985847),(824,11585118278274758623261),(825,1950108670390165526),(827,209463475404888),(828,10551947485560669724697),(829,616531922075065051264999350302),(831,136905506963639),(841,1441187618846343197),(854,136904701657289),(876,134156727894228),(880,15237406969485557424159),(902,1585335794821455960),(915,136905506963643),(916,12618090910408166268998),(919,37783396492985339442855992),(921,73449401725068866288173190),(923,34759975017706601956188174),(924,27808651550416138681237526),(925,37782510941179011878084630),(928,96218677297287),(972,623979814954053745647871672346),(1009,1121530463540150449),(1019,121510599205058),(1020,3383583),(1021,2629919),(1022,176473696845846),(1023,1116998272918749241),(1024,1288079525166702614),(1025,1288165845353037846),(1026,846779546229465235),(1028,157784281120816),(1029,102816283074587),(1030,3449209),(1031,3088705),(1032,1445722008624889912),(1033,4464634540573453647920),(1034,837722313356206107),(1035,1094503917638443206),(1036,114362766901263),(1037,4464634536726975152184),(1038,4464634536726706651192),(1039,2892063),(1040,3088695),(1041,1288077324264349710),(1042,3579064711049407315990),(1043,309514329630174494103362068497),(1044,247613398103517356856353030178),(1045,29319808829436924258410518),(1046,129758144315587),(1047,15839617219),(1048,100615380738099),(1049,226513421869144),(1050,626472622208483092661764014127),(1051,1058448728514674830),(1052,139104932790456),(1053,828762948495417479),(1054,139104932823228),(1055,1094478076094898346),(1056,10551947485560669921311),(1057,11806618818198368641080),(1060,1288079525166702606),(1061,8965991420966902775942),(1062,6715317470896962609180),(1063,11437526296992653131814),(1064,136355079839911),(1065,11806479192865622130736),(1066,34759975017706603835285526),(1067,96218677125259),(1068,1288059732078305294),(1069,4611978784841981575194),(1070,1139547611365777602),(1071,126457260597382),(1072,139103993397456),(1073,1044962122311065775),(1074,75263971064079190686351406),(1075,139103993348298),(1076,2398346971950243561486),(1077,1139513522008596634),(1078,80273610948694),(1079,3514721),(1080,2892097),(1081,37782510941179012280967216),(1082,157786428899408),(1083,1715907196183052336),(1085,190771777732688),(1086,2842939),(1087,2580767),(1088,80273610948698),(1089,707150362641645626),(1090,37783211917454912755327005),(1091,1134987379708313724),(1092,864771402066083904),(1093,80273610948704),(1094,837749804301860922),(1095,3579082729848245289008),(1096,1425511),(1097,2629943),(1098,2398324453952576495638),(1099,1058448728514478119),(1100,2810167),(1101,1292563883072208918),(1102,3449175),(1103,2810143),(1104,3247018808625449877526),(1105,3383639),(1106,3088727),(1107,136905506881720),(1108,1292563332980850710),(1109,100065961238662),(1110,819735405792378934),(1111,1116998272918667321),(1112,1040432131183337622),(1113,136351656386614),(1114,2892119),(1115,1589819052812451862),(1116,3416445),(1117,106115556360250),(1118,14315123807345938333762),(1121,1139547611231772903),(1122,1139547611231617208),(1123,103366643826827),(1124,6899852479376994861102),(1125,1062978718233223343),(1126,106115490054319),(1128,8966180598543021457582),(1129,3416411),(1130,2842967),(1131,103366643761299),(1133,1135044010932404326),(1134,12765664863547799822362),(1135,1135013220848730158),(1136,136904834859094),(1138,1044962120432017583),(1139,1040432130981970062),(1140,1035891143059628115),(1141,1089997560506671187),(1142,1134992872366907451),(1143,8486340029205837258813),(1144,8929061886975671803965),(1145,842269348726947979),(1146,15503745190),(1148,783706608773414958),(1149,85768349671451),(1150,102816149790859),(1151,136355281420464),(1152,103366643867818),(1153,842274297670213779),(1154,1135043453593067613),(1156,15704899680),(1157,16912711773),(1158,710595718614070529746301829142),(1159,1441187618644942865),(1160,3383667),(1161,75264155229776005848113212),(1162,4612208495362153349176),(1163,12550873242),(1164,37783396497499936803749944),(1165,1020159311048953521966351392824),(1167,2028448957264014187361744988487686),(1168,247607956756593337525648572422),(1169,1099011912292032595),(1170,13872496542762679066649),(1171,4464580488031405129753),(1172,2066283061724846432270),(1174,8633913992245169733770),(1175,1292601819042373720),(1177,139104530170044),(1178,14228791490),(1179,11585073224686030372890),(1180,3121467),(1182,11806461178466844139537),(1183,139103993348266),(1184,1058448728581857422),(1185,139102985822269),(1186,139104597401820),(1187,864757652734271518),(1188,1116999922856960055),(1190,3894532165484527174524028871630865),(1192,16980476124),(1193,11585073225236054728730),(1195,129757875929289),(1198,2028463815567242959403672777801746),(1199,139104530301116),(1200,1693481561116835896),(1201,13872888388917220016184),(1202,1139544860908855483),(1203,1396207697464320022),(1205,15503999177),(1206,7084252354570109820987),(1207,1117022465396703432),(1208,1288079523287638030),(1209,8560284662281073656002),(1210,16712007896),(1211,13872496542762007986201),(1212,113643639274792352479641625),(1213,684627416971264024),(1214,1094477526070509718),(1215,1094477526070542490),(1218,134156727894237),(1219,6715398548333900587023),(1220,3579082731499056414794),(1221,134156727763133),(1222,157786428899416),(1224,1288077324264357913),(1225,11585118260681431556122),(1226,1094498968359362743),(1227,101167351906451),(1228,3394610777814538117142),(1229,84629271881429188815798289),(1230,1099011915513651410),(1231,1292566082363932698),(1232,1441220604597829661),(1233,136904701509808),(1234,3579064714901121007638),(1235,3579064714900986707990),(1236,2028466291749516060052333485178886),(1237,136355146301543),(1238,113650833896797565388070937),(1239,16443203754),(1240,1288061931101593622),(1241,3579060201952221806617),(1242,12765709902292852490266),(1243,190771777732696),(1244,3579082731499056414746),(1245,35063091961364546388115530),(1246,3394610782210705539086),(1247,9335174018565091754189),(1250,4612122915975593320478),(1252,1396214294534086678),(1254,2066283061724846440470),(1255,157240564899862),(1256,1121530463943147736),(1257,37782916774043986845720624),(1258,188568324718606),(1259,3247018815222519611406),(1260,3247018808627060531226),(1261,1585333595798208537),(1262,4612208495364301086808),(1264,193528878342232),(1265,136905506832567),(1268,1099011915513651378),(1269,4612122915974116999197),(1270,8744815164959368052930),(1272,36573216069575573500059665),(1273,1035929081647349934),(1275,1288077325875011610),(1276,127008761045127),(1277,307044495029306091031447011394),(1278,10588976081698453446681),(1281,136905574113496),(1282,1139547611231781084),(1284,869297544366366874),(1286,12765561280205473407007),(1287,1990851),(1288,1441218405574606873),(1291,12765561280206010277917),(1292,116009685147786),(1293,11437373169657520209951),(1294,571996609764109550677930729494),(1295,133606435250386),(1296,136905037242576),(1297,101167352135815),(1298,1121530462130938039),(1299,57128644878783260614418486),(1300,1896081970556502072),(1301,10551947485560401289245),(1302,37782510941183410327478320),(1303,9335169520462418518216),(1304,133605831123122),(1305,1135035764528775372),(1306,1292583126337929242),(1308,37782916774058281436413978),(1309,34760011924705551143452694),(1310,1062978718233125003),(1311,13651113095329869389874),(1313,25942769225122153660684405521167855167062856146970),(1314,175933739245628),(1315,8707800018039761018936),(1316,1032515441575152628765896966170),(1317,1139540462862344379),(1318,846779546028187787),(1319,238056951521336),(1320,1040456322452422823),(1321,299616249518986732073845473305),(1322,1292583676697788442),(1323,1288056434617212954),(1324,940939013525403965817992208413),(1325,157784281153592),(1327,1139544860908806301),(1328,12618009843415447429145),(1329,7158129430352400441490),(1331,13318999627365622546498),(1332,4464503924087350042638),(1333,12617969311018800898073),(1334,103674724075314193145274424),(1335,269902968788159846498022473772),(1336,269902968788159846498022473789),(1337,13651113095330674655303),(1338,15772434637),(1339,7626953570371634206016490371997718),(1340,10589367913558135283737),(1341,124828527693248773672034402),(1343,136903694680181),(1344,12765709898993713274909),(1345,16980467932),(1346,15839395945),(1347,14564352146),(1348,176478126538832),(1349,4612122915974116933661),(1352,1139532215182966941),(1353,1058448728716075162),(1354,75264598447103409489559705),(1356,134702792401050),(1358,1558361475721682970),(1363,873796744135131270),(1366,2515266406971510306941989988876316),(1368,9150404799260976144438),(1369,4612208489316651565116),(1371,3579082729848245289016),(1372,29319845722916825340444701),(1373,1585335794821431325),(1375,12550750362),(1376,3579082725447916797974),(1379,226503757856816),(1381,1058449279075721355),(1384,1135035764461666505),(1386,10588994098295986184221),(1387,1896081971361939512),(1388,1094477526137757862),(1389,1044962122311057582),(1390,139104597278925),(1391,12282282134),(1393,14020088512500852293692),(1394,136905507004600),(1395,94907170881870340119027738),(1396,1121515617918664857),(1397,16711999704),(1398,16711876809),(1399,1121523865061171353),(1400,1441220604597854264),(1401,1441220604597854256),(1402,139104932921527),(1403,139104597278907),(1404,139104932823227),(1405,3579060207452397232153),(1406,842273746773524627),(1407,136905506881719),(1408,136903694917815),(1410,102816619405466),(1411,139103993200745),(1413,4464548965583463874585),(1414,4612208486566060326968),(1415,75264155229776005848113211),(1416,68725987057750),(1417,126456051449903),(1418,1288059732078313497),(1419,1121530462130856089),(1420,1094478076094898330),(1421,136905506832571),(1422,123615100291544634567647238),(1424,14315123796898765725730),(1426,139104060145757),(1427,16443203738),(1428,103375185313602399407587400),(1430,139104865837273),(1432,121509726724252),(1433,36574286124867380446683161),(1434,93696068076206599713513494),(1435,1288077325875011598),(1436,4612208486566060294173),(1437,122407096840658888262115334),(1439,517249969341432039186687935647780430217282),(1440,29319808829428677921341469),(1441,14905419607257471377442),(1442,1058449279075868826),(1443,133605831155925),(1444,136905507004632),(1445,1139539912905294018),(1446,68725987057694),(1447,102816082509963),(1448,3579078226249758515226),(1451,1040432681274695830),(1452,96768768655375),(1453,100067437764751),(1454,8486322025257252274310),(1455,8523413684433464967302),(1456,8670911078028834889870),(1457,1094503917571219669),(1458,941301804506161199),(1459,941305103041044527),(1460,127008157278374),(1464,11437499272096421175334),(1466,11806479192865622056977),(1467,1098993769745629280),(1468,136904701657254),(1470,12617969311018801094687),(1471,136905574211810),(1472,3209985700644520189966),(1474,34760196396652087829258266),(1475,7158183480145401471146),(1476,824256599484997767),(1477,824256600088977543),(1478,138554170474672),(1479,1094503917571063974),(1480,12550873258),(1481,127008760971335),(1482,14832787602),(1483,138548934877277),(1484,837755298839748666),(1485,6715317457704702402614),(1486,139103993397424),(1487,9297978721614351261750),(1489,1058470170803527855),(1491,1053944579198673062),(1493,96768768532615),(1496,9335115465721481019580),(1497,100616522227742),(1498,100616521998366),(1499,16443203723),(1500,106115490046128),(1501,1139516821147680944),(1502,136905037242544),(1503,139104597409979),(1506,15704317982),(1507,1053945129558458539),(1508,139104932921560),(1509,1094503917571219657),(1510,1121523865061171383),(1511,9298276036165035147440),(1512,16644243545),(1513,96768768458791),(1514,134702523932838),(1515,1053925882802675799),(1516,1089954680358510679),(1517,96768768655499),(1519,129208119345182),(1521,103366643630227),(1522,58639839069350577686372486),(1523,14564303000),(1526,101167351849095),(1527,1040432130981437511),(1528,136905574113464),(1529,136904768463032),(1531,1121523862913605782),(1532,1540294300922478614),(1533,1540364119910842390),(1534,1134973634403524694),(1535,1135040155125456982),(1537,1058466871597039680),(1538,85772310077578),(1539,128103306305670),(1540,14027030680),(1541,130302598029450),(1542,7674638264414590042248),(1543,8633923006042299809963),(1544,1139539913106530491),(1545,1058473471016042667),(1546,1896150141418405944),(1547,9150404784419448447030),(1550,103367400738063698075312153),(1551,8670843516337842946223),(1556,842274297670353043),(1557,36272091640008663909163026),(1558,896317493198766215),(1559,1094477526137757831),(1560,102816686727318),(1561,842274297670328455),(1562,103367622207080622914215958),(1564,102816686727334),(1566,1040432681274720431),(1567,15237528568874922598422),(1569,127001244287006),(1570,11437499272096421175318),(1571,136905574121665),(1572,139100771729562),(1574,1121523315976356014),(1575,139104932602040),(1577,126456320319546),(1578,16980582593),(1579,1139544861982597307),(1581,100065758928919),(1582,8633913992795529732231),(1583,85768014356507),(1584,6862891406993494630427),(1585,102264782405655),(1586,10551947470166701629457),(1587,15570698385),(1589,11437373169657520111647),(1592,1441187618913443865),(1593,1099011913835569335),(1595,11677786198),(1596,123315045737123898500644930),(1597,828762947891437703),(1598,8560329705971848175787),(1600,103366643654803),(1601,6899789433930282745942),(1603,8670811985642087702675),(1604,9187523495984113320089),(1605,1058442681200525451),(1607,96768768688267),(1608,15435743279),(1609,9298212982471246872743),(1610,15705358422),(1611,8633913992245169700999),(1612,788210208736329814),(1613,828762948562706567),(1614,20771337617174625256993328191460687903),(1620,614064203131328508984774025241),(1621,68725718564893),(1622,15772262570),(1625,11437274089915626496022),(1626,1040455770549117094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076497 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb142f18c150a95 0x16c24381fb05b6 0x1edc1c884c110c2 0x1d2c4578175099a) (w 0x1bec14d87bb0ef2 0x47407387b10f5e 0x13041c34175816e 0x5d43c684cd0f6e)) (q (w 0x1ec43d786fb0536 0x39e05b811d01ce 0x1f9a08ecc0f0541 0x108c34b41759356) (w 0x2d34385429b8d4a 0xad61618a98853f 0x17da18cc7c11559 0x17021c3c433085e))) (q (q (w 0x3274352442f843a 0x78c348869b0d1a 0x10ce266808307ca 0x13ae15780fb00f1) (w 0x1d943a686970f96 0x1dac124876c89df 0x1f6417982ba8b3f 0x14dc34e87530f36)) (q (w 0xa1c11b8bf116fe 0x1334267859f1092 0x13e215dc20f016e 0x234c20b83950a22) (w 0xaec09b88490b26 0x2dc26684cf0b3e 0xaec21180648577 0x10cc26684cf09de)))) (q (q (q (w 0x182c4134065816e 0x1a843ab87f3026e 0x14e22cfc4ef0ede 0x3ec247831d04be) (w 0x170e3a1876b0d1a 0x170c09b8a551091 0x1152025c4cf0096 0xc7403c86570556)) (q (w 0x212407d82130b26 0x1f843b987250eb6 0xe6c025829b0846 0x148c21980650b3e) (w 0x2dc26684cf09de 0x1a6427587668097 0x12c032c7d70e9e 0x282025c0e7016e))) (q (q (w 0x80451084558702 0xf940c187c3166e 0x1f0438c878f0d2e 0x24da275c4cf0e9a) (w 0x230c2c986a10ba6 0x1a7434f8801026e 0x20c0f180fb0d1a 0x167e26684cf130e)) (q (w 0xf843b7889d0c01 0x2cdc2e188c30b2a 0x1d0c3b5876d01f6 0x2dc2cf82ba8b87) (w 0x1e845748a028577 0x28144a284c703a2 0x133428682bb083a 0x115443042bb816e))))) (q (q (q (q (w 0x1f943f58201091e 0x1a8439087a30fba 0x9440f0829688ab 0x176e07d821303c3) (w 0x11542ed80dd07ad 0x16542e985650576 0x170c09b88490b26 0x133c26684eb0b3e)) (q (w 0x2ec215dc049016e 0xaa43e78a210256 0x3ec03c84cf040a 0xaec3ca874f0d32) (w 0x39c024804b016e 0xa7c157867a8097 0x1bcc03cc0d30e16 0x39c05b804b0dfe))) (q (q (w 0x1f2c58787c28097 0xaee05b84cf0eca 0x1b4c3b582b71225 0x76416c44558ee6) (w 0x1fe42e985df052a 0x78c64e44eb8b26 0x57c3a887470eb6 0x23b409b84eb13ee)) (q (w 0x133c26682bb08aa 0xadc0ab4455816e 0x11543eb874f0dbe 0x55e02480b71216) (w 0xe4422ac4c11441 0x170e3b5876d0b3f 0x60c3e183911441 0x230c47845fb899e)))) (q (q (q (w 0xab447785db0dca 0x165427585d30aca 0x133426788410b26 0x167c3aa45fd826e) (w 0x170c2fd85fd0ea6 0x55c05b84cf099a 0x34c38541578092 0x1bcc15684250cf6)) (q (w 0x55c37f86fd0d96 0x39c05b804b02ca 0x1dcc1f5894c8097 0x55e3a187710d1a) (w 0xabc352893d0fe9 0x4dc3fc85df09d6 0x170e07d84ef1002 0x1c2438583eb1389))) (q (q (w 0x1d6c45988268bfb 0x17f427785c30d16 0x1bfa0abc04902ae 0x196024815700ca) (w 0x1a320abc2650639 0x1d0c379877113e2 0x1f240ab869689df 0x183410783ee82af)) (q (w 0x159c3f387ed0fe2 0x51a1f7c4cd099e 0xaa42ed83ef04ca 0x164c2e9813709d6) (w 0x1fe42ef85950aca 0x51e07d81571082 0x113c0abc381148d 0x179c2de886f07df)))))) (q (q (q (q (q (w 0x1a141f58265127a 0x20a20a3c1470e12 0x9bc210841f070a 0x243c225844f0556) (w 0x1fe42ef862b05b2 0x1d64459820118ca 0x1d1c3a686f10d16 0x51e0a387510e1e)) (q (w 0x51c37f81b90f7d 0x2dc0b8806509de 0x19607380490096 0x51e3b884f10da5) (w 0x23b424d820f030d 0x51c09b884109d6 0x243204ec0b7013a 0x1efc47d8841055a))) (q (q (w 0x2743ff87670dbe 0x295a04ec0b701f6 0x2d04156818789d6 0x22cc368874d026e) (w 0x2dc04e874f0e86 0x99455b409d8092 0xab421281b987d6 0x1bfc37886f30dfa)) (q (w 0x12404e86cb0e12 0x39c025806502ca 0x1e0c12487848097 0x13342ed878100cb) (w 0x16542e98565099e 0x1bd409b88410b26 0x1e1204ec7450ef6 0x176c3c0878311a2)))) (q (q (q (w 0x159426784cd0b72 0x1e242c985950ba6 0x253437a81371082 0xfac3ae80b70ef6) (w 0x1d1405b809d0f0e 0x1df4024868f0eba 0x1e1204ec0e70096 0xf843c08783152a)) (q (w 0xe2c26784cd0bb6 0x16542b285930ba6 0x1d143bd812713ee 0xe2c3bd449b8dea) (w 0x126c3c383eb09df 0x59437a87450daa 0x12c3be875d013a 0x12e0738049016e))) (q (q (w 0x27629c811717ed 0xa04267876b091e 0xdcc41689348937 0x2da28cc8610a32) (w 0x126e073804b0936 0x170e267848f0f85 0x170c09b84eb1091 0x27426788db055e)) (q (w 0x27605b82810866 0x165c5f8848f0a31 0x2ef228cc69d0d3e 0x133c0c187c3041a) (w 0x2ba426087a08b87 0xe0420e89bf0a9e 0xaa4315844f0896 0x170c424835b0ff2))))) (q (q (q (q (w 0x80404183d707c2 0x133c266809d0a32 0x12c0738281016e 0x4dc0c3409d8936) (w 0x242c47682bb06b6 0x167c37242bb816e 0xd6a28cc2ad11de 0x17ec09b8519030e)) (q (w 0x2dc26784cd0576 0xa04073809d02ca 0x1c0a04ec49b0096 0x27403c41879886) (w 0x1f3a03cc0b70936 0x2d9c4d1809d899e 0x1f5c157835b03f6 0x288215dc7bf0502))) (q (q (w 0x8143e78bf110ba 0x2dc15d8795099e 0x1e43b3804b0502 0x1e603c86ff01ce) (w 0xaee1f582010b11 0x1b4c4b881df1515 0x166c15d868d02ca 0x1c44211844b0c6a)) (q (w 0xaee1f587690ebe 0x2cc24dc41d1505 0x1dcc31d876f0a33 0x13343b5876d0576) (w 0x1d7c38880b7099e 0x1243b883eb0eca 0x20a215dc07901ce 0x243c225826f083e)))) (q (q (q (w 0x177c31583850706 0xfac42487f90142 0x1c943fa87cb0d4a 0xabc15587ab0fc2) (w 0x1a9464e86968143 0x8040ec86910d36 0xfac2a04589899a 0x1c643c787cb163a)) (q (w 0x57c3e486970f82 0x179c3fc886f1092 0x21a416c80f90bbe 0x28621985890142) (w 0x174430d88b914b1 0x1f243fa83bb0dd2 0xfac2ef85e10f4e 0x23b45cb888f05b2))) (q (q (w 0xd7c19384ea81f3 0x59447680f903be 0x11dc5ce40a18142 0x8dc2d7820d04ae) (w 0x9e407cc2cf0a96 0x133c0c187c30f8a 0x3e434e43bb899a 0x1fb2219c5970d3e)) (q (w 0x133c2b387e701f2 0x1f6c4144567899a 0x153c260879f0e3e 0x1074210841f070a) (w 0xfac137844b089e 0x177c315890f0ace 0xaac2198c650ff2 0x1334267835b0552))))))) (q (q (q (q (q (q (w 0xfac1f7426f816e 0x21bc63286a30b2e 0xb6c2ef85e70ff2 0x2dc266826f04be) (w 0x137c3fc883284df 0x1a8c2cb884907d6 0x9bc0fd820103be 0x28402581710776)) (q (w 0x133402480790576 0x2ae2137c0e7016e 0x1b743e283eb0936 0x2ca1ddc4cd0f92) (w 0x1304478854f083a 0x1ba4372863b07d6 0xab447786d70d9a 0x78c14a43ef8552))) (q (q (w 0x13ac2ef88490ba2 0xeec09b83ef05b2 0xeee05b84cd099e 0x7ec0c18b6509bd) (w 0x4dc1f784ea8307 0xeec0ef835f0306 0x133c266826f02ca 0x12403c82bb0142)) (q (w 0x216a050c0e7016e 0x13ac42481df03c6 0x2b1a0c1c2af026e 0x319407c87f904be) (w 0x1d9c05b869902e2 0xab413c835a81f3 0x1efc07c81650dbe 0x133c3e782050ece)))) (q (q (q (w 0x3e607380b71212 0x3e40fd8b6700b5 0x60c3eb80b71212 0x2dc05087670f7e) (w 0x149a050c04b01ce 0x1c1a07cc46508c2 0x1c0c38280c10a32 0x1bb437e84cf099a)) (q (w 0x17f438483eb0dee 0x1e40738049016e 0x1e605086ff0142 0x288c08b81930a71) (w 0x286140825904ae 0xa5c57481ab1959 0x284247820f0a72 0xa043bb84cf0f02))) (q (q (w 0x174c09b84cd0f06 0x1a3c3bd8c650b26 0x218401187888327 0x2841c8848f041e) (w 0x133c26687810f06 0x1dfc0c981650daa 0x12c05b87750e26 0x39c03c875d0efa)) (q (w 0x107454187828097 0x1e24315844b099a 0x1a3c63288270ff2 0x264c3c440a18efa) (w 0x1e14424863b03c6 0x1e043c1859b0ad6 0x133c26686350736 0x1b54212844b1372))))) (q (q (q (q (w 0x1dec09b80a102ca 0x1e1c1f5875d016e 0x1df407380490096 0x12e03c86f500f2) (w 0x30bc25288c70c31 0x3ec3a640798456 0xd6453840a18f5e 0x11f2073c53f0a86)) (q (w 0x31aa0c9c2f305da 0xad429b41e39126 0x9be112811c840b 0xb6a15dc3e10715) (w 0x4fc64141e383c6 0x34007814086b3 0x1f141f585c68777 0x125429c43ef8fda))) (q (q (w 0xd32219cae9060e 0x112c1d9831b0842 0x3e404383db07ba 0x1fe4406889d0c56) (w 0xfac40088250b2a 0x4f4445434d826e 0x3fc2524465827e 0x161c09c44eb84b2)) (q (w 0x12b44c241398ab6 0x18da2adc54b0a9a 0xa1c453456781fe 0x162621187e88b0f) (w 0x167e13283eb0a59 0x28822e1c84d0dd1 0x108c3e245c78986 0xbbc14745db8fde)))) (q (q (q (w 0x10ca2fdc2f3002a 0x173413a45ff94ea 0x181e28885348b9b 0x171a305c17f1725) (w 0x18362008ae9126a 0x18ee140848f0a72 0x57a31ec00b0f61 0x31543f64653824e)) (q (w 0x21d44b846618fde 0x8fc27b4663884a 0x14242a6467b8466 0x18241d145098a2a) (w 0x39c45e800709fe 0x1e22583b105f2 0x621d1c1670095 0x182612c8a2301fe))) (q (q (w 0x19f605b82b90bf9 0x1d5433084f10dc9 0x59c26687c50e0a 0x12c29d8029016e) (w 0x144c3f544f19212 0x8c2c982130ba6 0x1b9407d82b31362 0x1c143aa876d0fde)) (q (w 0x1e7c3ed871f0f8a 0x19860148167099a 0x58c041816b0d31 0x4dc0b386df0566) (w 0x1efc3eb81af01f6 0x1f443a787670dfe 0x12c05b84f10cc2 0x1a465641638052)))))) (q (q (q (q (q (w 0x1454221845b068e 0x24d443085af02ce 0xb2c2a7854b07a6 0x8d2034c5fb0982) (w 0x27143818289091e 0x1d4a0d7c70b0bfa 0x14dc0aa86e30576 0x8cc33e815597e2)) (q (w 0x59c0d78239047e 0x5ac01480b7099e 0x8d6025816300d2 0x1bfc0b382330685) (w 0xa415482350e9e 0x8d6025816300d2 0x24d421985c708b5 0x55428e85110bfe))) (q (q (w 0x174c2b281e082ab 0x4dc42085930b2a 0x83c07d829d028e 0x6bc0aa82b90a7a) (w 0x133c485802902d6 0x58c2fd80690746 0x12c141804b016e 0x16dc25381e6828f)) (q (w 0x1d3c07d87bf05c2 0x97c486880082ab 0xacc26787cf02aa 0x1f5c47d86df01f6) (w 0x1d3c3b386ff0f7e 0x1a411a83a3028e 0x58c014804b016e 0x12c160826e828f)))) (q (q (q (w 0x31543db83ef028e 0x2dc26684cf02ce 0xc0402641558096 0xeec4558443023e) (w 0xa0c151851f0482 0x1304596849f0a96 0x3154160816b1822 0x5543e8404d82ce)) (q (w 0x12c05b84cd009a 0x2c2f5404d828e 0x55605b8147009a 0x2dc2fe85070571) (w 0x2620b1c04d028e 0x1ebc34a80f30106 0x2c36d86fb0f7a 0x133c0b3890b0512))) (q (q (w 0x51c0b5804d016e 0x1c20c40998096 0x234c45c862b1502 0xe0c1c285930ff2) (w 0x4a4041866312e2 0x1ecc3d787bb0d2a 0x1b6c37d87bd0f16 0x59c485809902c6)) (q (w 0x13402580b702d6 0x13431e81550932 0x231c0a04007828e 0x127c481804d8546) (w 0x9f40b382cb00d2 0x1a41f787b680d3 0x2dc28484cf099a 0x9f40b382cb18aa))))) (q (q (q (q (w 0xd7a04cc04b000e 0x1a448440f3903e 0x1a604c804b000e 0x1c0a04cc5fd0df5) (w 0xe943144147899e 0x2c37982b30132 0x1b2c034870b0df6 0x12c003827d02ce)) (q (w 0x3194159805282ab 0x1b6c3de86950ec6 0x6be2fd863a82c7 0x1b920f0c69d0d3e) (w 0x39a0d7c6e3035e 0x123c46d84fd0fb2 0xe5c1f08aef0a6e 0x106420b844b05ce))) (q (q (w 0x1fe446988b90c56 0x198c4b883850b26 0x78404181af0252 0x5ac0b184cf099a) (w 0x14c1af416384fa 0x1b743e583e50566 0x9f40b581630eca 0x13aa091c1670246)) (q (w 0x1a7c0118457041e 0x1a1c0d2868d0d3a 0x1a0c35286910d36 0x1ba41f5882682c7) (w 0x144a0d2c6eb0da6 0x1fc43fa87710566 0x105c225839b07d6 0x1fe42e988d30c56)))) (q (q (q (w 0x69409489710b26 0x133426781630106 0x22e45ff80e682c7 0x164c1fa83f907fe) (w 0x31944138663041e 0x1eec04180230566 0x1e2c3d986950ec6 0x58c36d87bd0e2e)) (q (w 0x3cc1304163899a 0x58c3b287af07ca 0x1e41548a4881e7 0x133407340798456) (w 0x112c1d8807917fe 0x234c45c862b082e 0x198c2c987f9070a 0x1ef436d812902be))) (q (q (w 0x20c3dd87b30f16 0x240c00586950f5e 0x9f40b5812301e6 0x1c0b3890b02aa) (w 0x1d9a003c0690096 0x83c1ae400b8016 0x234c45c867114b2 0x1a6203cc2b30ba6)) (q (w 0x1e42c9816b18ca 0x23ec48587b10016 0x1efc3eb81670dbe 0x1a405b80070dfe) (w 0xac2a640078096 0x2a441c689568017 0x16e43c087831506 0xd4c36a84cf099a)))))))) (q (q (q (q (q (q (q (w 0x1de43bb80eb07da 0x1c3bd86f50d66 0xecc18c404b83ae 0x113c225838506ae) (w 0x29a40b087f90c56 0x1e3c07583e50d2e 0x1f241a986e880d3 0x231c602825880f3)) (q (w 0x5b2073c21d0546 0x9dc079c2e10416 0x48e0eb80070596 0x27820aac27f189d) (w 0x1fac3fc8a830c56 0x11d4041873702c2 0x1a43e4416381d6 0x2f44284816280d3))) (q (q (w 0x14ec03481d7000e 0x1a60eb800717a2 0x1aec36185190d89 0x2f4403486ab0d6a) (w 0x1a628481d7000e 0x142403488350f69 0x50c26684cf02d2 0x1a60918277059a)) (q (w 0x153c060841d0235 0x16f437687030e0a 0x1a437e86fb0dee 0x75c003815517a2) (w 0x48c16684cd099e 0x9ec41c404b8096 0x306632869480d3 0x108c3de411b8132)))) (q (q (q (w 0x46c3fc862b0896 0x20c346411b8ec6 0xff43fa412382c2 0x319402b41558d92) (w 0x1ef438b878b0db6 0x1c04c87630d72 0x18d42cd890b03ae 0x1b7407589b080af)) (q (w 0x166c37e86bb0eca 0x75c00387af0c6a 0x31944c8868082c7 0x318c09141af826e) (w 0x18fc2854123835e 0x168c61a840b1336 0x1f843fa838501d6 0x108c14d86c90f56))) (q (q (w 0x113c2258357083e 0x20342c0889d0c56 0x26409185950ff2 0x2f440eb80070236) (w 0x1bea08dc1d7000e 0x2712060c7630182 0x48c38586a907da 0x1c31a859b0182)) (q (w 0x8dc03b40c183ae 0x1de1f08a25179a 0x1bec3de8695104e 0x115c4f941238ec6) (w 0x1fcc0d7c67f0442 0x20c26687370bb6 0x108c14f829b0d92 0x48c03b81d70896))))) (q (q (q (q (w 0x75c003811b0182 0x1ebc1f2882280ef 0x18d42cd86fd0d76 0x432060c1d7000e) (w 0xf7418780030082 0x160444e85ef099e 0xe142168595117a 0x112c0b0857d06ae)) (q (w 0xfb40758541089e 0x1f0434b87af07ca 0x1bf43e586bb0f1e 0x50c0b480770182) (w 0x9dc17081d7000e 0x75c003827701e6 0x1b241f687bc8007 0x1de0b480e68083))) (q (q (w 0x4f412c8a230205 0x1bea060cb05043a 0x5b2073c6950ade 0x1dc0eb80070182) (w 0x1b4a001c00304ee 0x15c1a981a5069a 0x2f4403c844b02c6 0x27cc0708bf10132)) (q (w 0x8cc11f890b04b2 0xc0eb80070592 0xe13b8003057a 0x150a02bc3ed0d81) (w 0x1de3de87bb17fe 0x4dc211898d1321 0x1acc3c4877b016a 0x12c00186f50eba)))) (q (q (q (w 0x1de203cc1d7000e 0xc359807907da 0x1e60eb80070096 0x1b542cd89cf1609) (w 0x3ac22583530c6a 0x11643bd877907da 0xc37a86b30f12 0x1e40eb80070096)) (q (w 0x12e28e84068007 0x1cda03cc2d30005 0x227c40040998106 0x306018897c816b) (w 0x3ce3b981370f95 0x20c34b81370d19 0x1ba2086c16102ba 0x1c8c3ef87f50046))) (q (q (w 0x1d9208dc7710f4e 0x265a091c6d30252 0x133c360416381fe 0x26c440086dc834b) (w 0x1ac41f6876283c3 0x8d6249840683cf 0xdb2120c2c31901 0x9ec5fb4261848a)) (q (w 0x9fe062880484df 0x12fa14dc46314dd 0x3e4205429d88c6 0xaee19883328573) (w 0xb943d187290f15 0xcc60968b508633 0x1282199c9351509 0x13d21a1c8d30cae)))))) (q (q (q (q (q (w 0x21c3c5434d85e2 0xdb6114801886bb 0xe8e3b183eb0ecd 0xe963ea811b0e11) (w 0xe62062c0c50205 0x1fa21ccc18b11ea 0x1c121f2c7ef0996 0x132c3f243ef976a)) (q (w 0x2f3c47f43f58fd6 0x1f5c1f587bc87f3 0x102e629876c87ff 0x10ce37184cb0dc9) (w 0x11663e184cb0f89 0xacc23ac1270525 0x12860e880b6893f 0x1dc2253c2cb1771))) (q (q (w 0x10943e444bf8746 0x317c19386fc89d7 0x141e0618be489e3 0x95c284c1e90541) (w 0x22c6454519843a 0x14f62358a288117 0x9c44bd45418b2a 0x54c053456f9112)) (q (w 0x16de1e984f8814f 0x14c621186770a61 0xa8a2dcc4250c25 0x8a4153436d86da) (w 0x15ac57345c7836a 0x17f61568b0a8bf7 0x17fe3c084cb0f05 0x6d425c82ef0031)))) (q (q (q (w 0x28bc18346298b8e 0x1f9231dc3050712 0x334307463d899e 0x183e5e28702819b) (w 0xa4a297c52f0c69 0x179c2eb82d71062 0x19860c48c968c7f 0x462331c1bf1721)) (q (w 0x986127811984c2 0x1d1233bc1b316b9 0x4dc20b42038406 0x1876400861d0cfb) (w 0x164c289c5d30a25 0x1a0e44d815c8cff 0x2cc2197c4c1065d 0x296c4d846858602))) (q (q (w 0x9945234687855a 0x5ec16d46898e9a 0xa6614c84f68d17 0x16da346ca4d0e65) (w 0x89415145b7878e 0x23e0c6808e8d1f 0x1b4348c13d0031 0x186234dc83f1632)) (q (w 0x2934346869f827a 0x2934348868c8d4b 0x4fe09f869e8d1b 0x2e1a348c1b30031) (w 0x1a7e16b81fb0552 0x1652366c0e91129 0x1a7c16d46cf95ae 0x1b8e14188cc8d3f))))) (q (q (q (q (w 0x1b441f46ef8582 0x24e4571406d9632 0x5fc0f947338526 0x58412781fb00fa) (w 0x17a42cd85cb05b6 0x8745c8825883e7 0x1cfe62a87f28e6b 0x1bc21a6c2f30699)) (q (w 0x30b208ccc5b0232 0x227c1ef47ef8076 0x201e11989f2900b 0x7d2414c87d142d) (w 0x31822acc1f10ab2 0x1a52416c15d1002 0x293c31a46278c4e 0x20ce13685629063))) (q (q (w 0x20d613d8bd50a6d 0x20e613d8bd517e1 0x211600680130205 0x247a423ca9102dd) (w 0x247a05dc3b30176 0x2ce2426c3c1015a 0x2a24487485d886a 0x43c056815c90eb)) (q (w 0x121c2cf40ad81c6 0xcdc02740e3901a 0x167e26687ea866f 0x104a39fc73f0fe1) (w 0x62441b48798846 0x224e45183da90fb 0x6244ac6010ef5 0x25da44dc741012a)))) (q (q (q (w 0x227e61a84ff114a 0x104e30888d30825 0x1212453c4fd1245 0xc3be48ab8316) (w 0x94430583de8007 0x2dda305c565113a 0x153245fc3950736 0x146c29b88c18472)) (q (w 0x233e06987089187 0x64a468caf90091 0x72414a48d9891e 0x5ec10141c983a6) (w 0x80e41787a083a7 0x280a471c49509c1 0x211c46148ef8a36 0x211e1eb8bc9092a))) (q (q (w 0x5c00a80110ca1 0x230c260882e9187 0x80a423c8ef108e 0x130432842038996) (w 0x132c3e842038406 0x20b43b247d18f9e 0x20bc5d8482d83c2 0x2e4429b48c38982)) (q (w 0x23de0da869e91df 0x29aa481c3971651 0x16cc0bb490787e6 0x71c0308351068a) (w 0xa5c149867d0836 0x197432d856b0c42 0x2642030c13709da 0x17a42cd82d71016))))))) (q (q (q (q (q (q (w 0x71e11f898a82ef 0xd1615e851905c1 0x1da28cc1291629 0x11dc29a88af10ee) (w 0x16ce3bc845b0316 0x12e425d833d1471 0x48421585b3096a 0x8cc16282a70f7a)) (q (w 0x6d41548b91135e 0x10ae14588bb03f6 0x177c3fc89710df5 0x10ac0fc807d05b2) (w 0x1de40fd81b50552 0x137a215c28b1176 0x8544ae45b38722 0x139c21b8439064a))) (q (q (w 0x1dc397852909d2 0x1ecc3dc8bff0856 0x24443de87bb0f16 0x20342f088b90bbe) (w 0x7ec15482d50bc6 0xc966558b3880ef 0x6a2215ccab0f79 0xa6c2448181008e)) (q (w 0x52403a81d5053a 0xc94282842b0a8a 0x22e403b84570f6a 0x1ef42f085e50b16) (w 0xb0c16282d50db6 0x2a4c15081210552 0x1e2c38b8499036a 0x81c3bc81fb08a6)))) (q (q (q (w 0x11e3dd82090d2a 0x13841c0844d0f61 0x21b41ac8be280eb 0x60611c8bf280ef) (w 0x65e0fd8201032d 0x101a0d4c2850c0d 0x32c1d541d5800e 0xa8c27d8a3105ab)) (q (w 0x1632215c2250cf6 0x1d0221bc6db04c6 0x57c37d4439831a 0x13ee1bd84b88913) (w 0x11fa244c1210911 0x1ec22c6c1f709aa 0xdfa03ac075084a 0x7a403a84d310a2))) (q (q (w 0x1f43d7834b0b1a 0x235c03b84890db6 0x3c00982231892 0x1d626082c5098e) (w 0x21b410781b30541 0x16360bf818d109e 0x181e0fc87411931 0x25c24084d503ed)) (q (w 0x181c0d9886d062a 0x148c16280750b1a 0x147c199852880eb 0x1e34162854b09fa) (w 0x21bc03a85e3101a 0x177c3fc85b50bce 0x152a03ac26505b6 0xa2199c2c5135e))))) (q (q (q (q (w 0x24fa03ac74b00ea 0x1d464a458d836a 0x1bea03ac0290b1a 0x112c31a859b162a) (w 0x259420e87b106ce 0x1ae448b823d0242 0x81c37782c105c2 0xa43a580750ef2)) (q (w 0x21441ba84e080eb 0x134c1628bb08c0f 0xb140f78b868ddf 0x137c263834b06fe) (w 0x181c23e84910dde 0x23f42c6878d196a 0x1d40fd85230052 0x6860d0859c80eb))) (q (q (w 0xa42c680751929 0xcb41e6840680eb 0x146c29a8a03050e 0x3254247847d11a2) (w 0x163403a87bb18aa 0x1b3437d40758052 0xa145c6877903f6 0x14d414386b902fe)) (q (w 0xcb63dd848f08fe 0x8fc11b850909b9 0x1e34014832d047a 0x123c23f80750e96) (w 0x26bc5f8432d8f76 0x1eec19681b51722 0x22bc48c432d8052 0x13545c382a9057a)))) (q (q (q (w 0x148c3c68029090e 0xde423e447f8976 0x11fc01481b50972 0xde601481b5096a) (w 0x1de1618a4d00ed 0xc9603b83250db5 0x81c3bc88af0872 0x1a7a23fc5230052)) (q (w 0x1de44578529101e 0x2e1c5c682bd090e 0x148c014878d08fe 0x11fe3de83790f7a) (w 0x121c24083150649 0xb6c2f1880d0a52 0x81c0f48779115e 0xc96291802903f6))) (q (q (w 0x1de445788111341 0x1b3c24444818a46 0xaf446682a304be 0x1ef4014807d0902) (w 0xa0c08c86828913 0x120415e88cd04be 0x5fc3d786fb0252 0x1dc36d848903ee)) (q (w 0x88c24387bd0e96 0x6cc014858f10da 0x11fc1928029171a 0x1ef41968bff06f2) (w 0x6d464a407780ea 0xc941038558864b 0xc94014432d8052 0x11243d743798ab2)))))) (q (q (q (q (q (w 0x12ec224c8b90f62 0xb6c0da84b50bc2 0x22bc1bc81fb192a 0xa4291832d0ef2) (w 0xcb603b80750f7a 0x12d45c889af0fc5 0xde63dd8c95036a 0xde61bc83250ab1)) (q (w 0xcb619680770052 0x1dc19684ff06f1 0x1ee401480750f7a 0xb6c2b6804680eb) (w 0x7ec1038779115e 0x1de01484530e96 0x22bc36d8cab1619 0xaa415e82c30ef2))) (q (q (w 0x1ef45ff8077170e 0x2fc43dd87b90f1a 0x6d422d8b91135e 0x1de014807508ba) (w 0x6d403b84c10665 0x1d6014807508ba 0x2ec41c7820d065d 0x7ec243881280ef)) (q (w 0x1dc196c4df09b6 0x1e3428d87bb115e 0x153c1e984fd0ef2 0xa416284c10a96) (w 0x5b203bc45d00ea 0x82c6248151000e 0x315c1d08bbb046e 0xa426080771496)))) (q (q (q (w 0x2cca03bc45d00ea 0x1ec400386b917a2 0xcce3d88b110f76 0x1d2c51087bb17fe) (w 0x1dc3de845b00ea 0x19742cd80e686f3 0x82c3dd8bff09d2 0xb845f88121041e)) (q (w 0x2e4415282a1135e 0x1d439887b9095a 0x1dc22e845b08a6 0x32a435c43d38052) (w 0x1ec421a86db02ce 0x484073447f8a46 0x5ac274820f0546 0x18ac35c859b1222))) (q (q (w 0x11fc22684510c6a 0x1ef43dc8bff0f62 0x14740ea44518702 0xaec1428c4706e2) (w 0xde422887bb091e 0x1d4398874b07a6 0xa403b845b08a6 0x24520eac029057a)) (q (w 0xde63de826517fe 0x113420780550275 0x3c407384e7013e 0x24442bb886f01ee) (w 0x17942f3831d0ff2 0x24f437d86270bbe 0xd9c0b286950402 0x1e2c38b87b1103a))))) (q (q (q (q (w 0x1cc43dc80290516 0x1d2c132845300ea 0x1dc5ff81d50ef2 0xe043d8885d0db6) (w 0x1de43a582650f7a 0x15603b8bff03aa 0x2ef426e84ad1721 0x117422d878d091e)) (q (w 0x1d410680770052 0x15cc2f1409f83aa 0x2ffc02a893d09c2 0x83404f87bb115e) (w 0x1d4398874b0d2a 0x27e0ea877900ee 0x39e29484490ccd 0xd9c29540f1890e))) (q (q (w 0x7ec16d85e3101a 0x1b6c0b280f109c2 0xcb425d8379056e 0x1eec4578bff00aa) (w 0x1de403b87bd0e96 0x177a02ac09f03aa 0xadc21b40f194f6 0xde63a582d905b6)) (q (w 0x3c427e8b9117e1 0xe4451084ad06f2 0xa422e84530f72 0x7543bc80770f7a) (w 0x1542478181013e 0x1de402a819708b6 0x1cc422d846703aa 0x134c56d405580ea)))) (q (q (q (w 0x1cc426787b500aa 0x1edc1b984b300ea 0x15403a8731099a 0x2eec5e38b9080ef) (w 0x15403a8ada813f 0x1d439884cf0f6a 0x13f45df8bfe81e3 0x13042f54197865a)) (q (w 0x2ffc07341d58e62 0x12ec0ea80e78f7a 0xa43bc88af032e 0x1eec243807700ea) (w 0x39a0eac0f1091e 0x12ec24787bb090e 0xb8412f807709be 0x39e01480f1057a))) (q (q (w 0x137c07384c1013d 0x27e03b80750052 0xcca073c51f18ad 0x2ffc07387bd091e) (w 0x1354073848f0f76 0x1d407881d5013e 0x17aa073c0290e96 0x1cc404f84d50682)) (q (w 0x3c4248805500ea 0x27b42f5405581ce 0x1543bc88af032e 0xa424787bb01ce) (w 0x1dc03a87310f1a 0x1d43988c9101e2 0x245c260848a80ab 0x2e5203ac3a11722))))))))) (q (q (q (q (q (q (q (q (w 0x14544b284f9020e 0x13e203bc2c1044a 0x27e0838225172a 0xa402a85150a9a) (w 0x58407b812481cf 0xb1407340f182be 0xf1c16a40e78052 0x1ed44f487b681ef)) (q (w 0x13da0cbc4cf099a 0x133c3da84570466 0x23820eac4cd0f6e 0x75402a42d5899e) (w 0xcce15e802883ab 0xd062a2849d0831 0x1ebc48586fb0252 0x177c2f0861b1172))) (q (q (w 0xa621bcc6db0f7a 0x7ec5f885590bba 0xb5c16c825f115e 0x15424c82c306f2) (w 0x75405b82a901ce 0xa6619987790052 0x14dc1f08abb0f61 0xf1e07387bd115e)) (q (w 0x13e41ca841b0f5d 0x2a4c090833d00aa 0x232c2ef861b0052 0x7ec26a823305b2) (w 0xccc3bc82a90ab2 0x2dc14c87b7036a 0x19ea0eac02903aa 0x1edc02a81d508ae)))) (q (q (q (w 0x14b20eac23f0532 0x5742ca880d17a2 0xa0c08c89170242 0xa4170825f0df6) (w 0xa663dd81d5090e 0x1a520cbc19700a9 0x1b6c2f48165127a 0x1d2c29484810cde)) (q (w 0x1de424380e70f7a 0x24a405c821a8667 0x16ec0ee81df0d06 0x91a05cc68b1642) (w 0x9341278059004a 0x1fe42da815d02c2 0x1ecc62d80b90bbe 0xa2c3a5878b0e2e))) (q (q (w 0x1de4014805509c6 0x2e637d86b9115e 0xccc27e8225032d 0x1eec01480550172) (w 0x163c34640b9915e 0x1fe42ef89a10db6 0x7dc03e86fb02be 0x4841fc842b08ee)) (q (w 0x2dc5c3868f036a 0xa643bc88af0172 0x39c3de80550f1a 0xb5405cc1d50052) (w 0x307c2ee8726832f 0x2e42478197016e 0x75401480550f1a 0xa840da85dc8173))))) (q (q (q (q (w 0x31dc1128727032f 0xa402a848f11c2 0x115c215429983aa 0x47426787b505ab) (w 0xa402a81d7044a 0x108c20b433383aa 0x13e41ca87b10f5e 0xcb42ef84fd0c36)) (q (w 0x4843bc88af05b6 0x2dc3478207044a 0x136414c87bb0666 0x75405c81fb09aa) (w 0xa407387bd00aa 0x1b6c15b83788173 0x22bc16d83150d4a 0x1edc3bc80290f1a))) (q (q (w 0x39c3de805508ae 0x2c6c0838a8683ab 0x120c0ea8b490a22 0x7ec05c82a103d2) (w 0x1542158225040e 0xde416c41d58052 0x1edc0ea82a90586 0x39c02a842b08ae)) (q (w 0x81c3bc802903f6 0x19ec0c0804683ab 0x1edc11280b90e96 0x21bc1e3805506f2) (w 0x7ec15482d90bce 0x1b6c11f80e70ef2 0x81c11c80290586 0x11c19282a0808f)))) (q (q (q (w 0xa402a822503aa 0x2c63db80b1008f 0x1543da845715b5 0x133c05880470172) (w 0x2e32023c0470e62 0x133c3da8adb08ae 0x39c05c804703ae 0xddc270405580aa)) (q (w 0x2e45c681b503ea 0x154398804701ce 0x14942f640298052 0x172c07d8b7d188a) (w 0x187c32c889d0c46 0x210c3bd40478736 0xf8c1f485f680ab 0x177c33289ac8163))) (q (q (w 0x39e26587548173 0xfb422788b50c01 0xa66541875a83ab 0x67c00e81cb1241) (w 0x58408882db015a 0x72e4d483d8833f 0xc961c183851179 0xb5a01ac03511cd)) (q (w 0xfcc206419f833e 0xde63fe82d68667 0x104a1e3c39b13f9 0x1bf21e9c7290736) (w 0x104e39483dd0142 0x105e3b882650eb9 0x146202ac0550ec9 0x9dc1a2443795aa)))))) (q (q (q (q (q (w 0x112644c8c44868b 0x2d2c423445187ba 0x1fc4574837088ff 0x97c13182650d8a) (w 0xd2428744818f4a 0x122e0b386e68913 0xfd2259c1690dcd 0x1532274c45b127e)) (q (w 0x40421d4509935e 0x143e4518a608877 0x572101c2030c71 0x149637d87bd125e) (w 0x1e14294c8950ef1 0x15ce02087d68adb 0x1ec22bbc29f0dfd 0x1efc48588fb14a6))) (q (q (w 0x12d22cec7d30faa 0x1e447c45e1836a 0x964463827f1116 0xd1415e821d1446) (w 0xb2c466434584ee 0x19e43e445e584ee 0x112c31a859b0e12 0x189e0ae87088bd7)) (q (w 0x1b1c3dd8bd10bd5 0x1dc43e4842302ce 0x17ae2f287f5068a 0xc7c1c1839705f1) (w 0x266430e83530996 0x1eec07087e71582 0x182412c8c3d00a2 0x46c0b6820f04fa)))) (q (q (q (w 0x4b421187a90fbe 0x1fd43e485eb0dd2 0x1a8c1a287710bca 0x1394615411b8e12) (w 0xcc455980bd076a 0xe945e882b30846 0x1ba4122811b02d6 0x17943fa87c90bd6)) (q (w 0xbe208dc3450ee2 0x132c18f834f0762 0x2b044cc861d06a6 0x96461e80e10f6a) (w 0x1b6c0288023041e 0x1bec3d9878b0e2e 0x8e62f827710da 0x83c11086710dcd))) (q (q (w 0x1c1c1598a4880a3 0x964070815d0d96 0xe6c2cd856b00a2 0x112c4dc86350c5a) (w 0x317c13b802307d6 0x14611085c08047 0xd4c1cd80e10fe6 0x1c2c37587bd1372)) (q (w 0x58c62f802307fe 0x179408d81671076 0x19e4385402384ee 0x1ef422586350b36) (w 0x962096c6c902aa 0x2004070827d87f6 0x112c31a859b04ee 0x46c1b386fb0567))))) (q (q (q (q (w 0x71c38343a58046 0x26e40688a59072a 0x18d42b58c5f0d96 0x18b445c862b0c36) (w 0xb2446640d18896 0xfac15980d10763 0x9dc011812d074a 0x8e05b85e50236)) (q (w 0x242c16488df05c1 0x179413b80230846 0x9dc1d84023816e 0x38441640d1816e) (w 0x9dc1a2822104b2 0x1dbc1cd8762825b 0x3443698a81025a 0x18ac30d86350b36))) (q (q (w 0x8c3b984230896 0x1bcc1a280b70bca 0x8c25f83450046 0xe044b14023868a) (w 0x1ebc41186ba81a3 0x45c604412d8dfa 0xace512820709be 0x1f5c36f88bf1501)) (q (w 0x233425382c9047e 0x1efc3d8820707f6 0xcac2c988d304ee 0xd143b386ff01c2) (w 0x9f2195c27704fa 0x108c30e427d84ee 0xfac55d43a58736 0x18ac55d86dc8763)))) (q (q (q (w 0xfac37e81e10ff2 0x8c3b287af0f96 0xcac0eb83450236 0x81c25382e10592) (w 0x8e13b827d01c2 0x1ec15984d31819 0x101c0b68845060a 0x289424a8117066e)) (q (w 0x326c13e80230302 0x81c170823f0592 0x1e405b402384ee 0x1e4011890880f7) (w 0x6b208bc023016e 0x2dc16580d500f2 0x8c03d40798046 0x16bc26a8bb880f7))) (q (q (w 0x2fc429a845b100e 0x1ec208dc277035e 0x1a640418bd10e6e 0x1af405b8bb90416) (w 0x16720d7c023000e 0x1af43e981af0592 0x46c3df86ff000e 0xd14011807b035a)) (q (w 0x27ca03cc11700f2 0x6b403c822113d2 0x45c13b802300f6 0x1e613d8ae48047) (w 0xfb403dc0ef07b9 0xec01c897c822f 0x30601980c08237 0x6430c82f11329))))))) (q (q (q (q (q (q (w 0x15420f0c27f035f 0x1b40f042778a3e 0x9f644985de83c3 0x159a159c3950dc1) (w 0x3154423432b8202 0x58e13c8162866f 0x682101c0110405 0x315423f41a188c2)) (q (w 0x2ee17480ba868b 0x18ea00ac0150405 0x27dc014420385fa 0x4ec02c8b3685fb) (w 0x11fe24784dc876b 0x206a253ca6d07b5 0x251c378456787d6 0xb5c43885f28b3b))) (q (q (w 0x31aa2d7c6f50dfe 0x7ec5ac41db83b6 0x17ae27e89648bcb 0x11fa304c2cb1265) (w 0x7fc2d0447f91b2 0xabc33f884883ff 0x1b24492875a8b43 0x1a3231dc7d70fea)) (q (w 0x48c0af4659858e 0x1674384435f86be 0x105e20b87428b3b 0x117a32ec26515e1) (w 0x12b42ac4667855e 0x199c3be467989be 0x144428a87f48ccf 0x1a560908a9c8cff)))) (q (q (q (w 0xaf434cc1070099 0x8e434c469f844a 0x1dca34cc225047a 0x1a9647686d3056e) (w 0x7e2367c0b90d91 0x7b452846e19136 0x1bbe15789d283db 0x3fc55381b70dc1)) (q (w 0x1c5e5ab8c3d0316 0xbe42d180010989 0x106c30083df07e2 0x109c21488d3113a) (w 0x200430e85930b2a 0x25143c44001826e 0x6217cc41d0846 0x109e13c81631076))) (q (q (w 0x13163a980fb0e05 0xf361e687f712e5 0x12602480230051 0x15722d1c51116fd) (w 0xb5c0ce8545039e 0x9c4384455d85b2 0x884362472f8d52 0xc7e18f8a428e63)) (q (w 0x158c06b81cd0295 0x35e17d85f70af6 0x2a4418384c70a9d 0x1b40df883e8297) (w 0x7361cd836e80db 0x132196c2650659 0xc9c091474b84fe 0xc9e52a815c8247))))) (q (q (q (q (w 0x254a3b1c3f30171 0x164c2e98c450c62 0x17b2318c5950aca 0x195c2e989531286) (w 0x1aec131877a8f67 0x1fde1dd8abe8fc7 0x1aa23fec0fb0eb1 0x15e2403c70907e6)) (q (w 0x11406c830f0bde 0x16040878111076e 0x5845348595017a 0x1604088404587e6) (w 0x58402285950042 0x9ac1f980e91252 0x2f611e88c0808b 0xb5c226831f0895))) (q (q (w 0x162c2ef862b05b2 0xede15685930ff2 0x6d417982ef0971 0xf6a407c8f71017) (w 0x204645185b5166a 0xdae5de836b1345 0x204e183893511c5 0x22604482391189)) (q (w 0x1bfa0ddc43f0375 0x1a411c74f00c6 0x225c3ae48438ab2 0x2004127884980fa) (w 0x213e2cd85cb10b2 0xe04428cb070f11 0x19bc227870d0a5a 0x1e1c1fe884f0c6a)))) (q (q (q (w 0x1acc3a280e903a6 0x9402c813a909f 0x574056824f188a 0x166c2c285cb10b2) (w 0x13fc55d852b0cde 0x113c1c088610f12 0x3a41fe87130eea 0x93c622884890bb)) (q (w 0x3a42cd85cb10b2 0x14b4243885c9093 0x213c42486350cde 0x74c3a2878707fa) (w 0x21843c448498d66 0x14b427f8850909f 0xe041fe866f124a 0x2176191884c90a3))) (q (q (w 0x43c1278025010a 0x172c42c815d0222 0xd5c428859b0b0a 0x1dd43bf844f0896) (w 0x21607483fd0e26 0x172c42c81e5049d 0x2dc04286350b36 0x1e1c35980e91092)) (q (w 0x2a4a042c1d30e8a 0xa0463d48499096 0xe6c023867c9097 0x2d8c5e58306808f) (w 0x21de0c4844090a3 0x2440118003016e 0xfda449c0231112 0xb7a44ac2570056)))))) (q (q (q (q (q (w 0x4dc20d42df8046 0x225e01180028837 0x222416f8661016d 0x4dc37a42df8046) (w 0x83c5c4489b8046 0x15ac4c882970d66 0x22be0d580230b36 0x22ee20e84231805)) (q (w 0x1e1c1f08aff0f09 0x19f42f9844b0736 0x18d4011877d1176 0x6243a0875d115e) (w 0x188c16f80231112 0x1d743bd86f5115e 0x8c44481890e82 0x8c44d877a85bf))) (q (q (w 0xb7e011875d05be 0xb7c44dc897016d 0x21f604b887c85bf 0x1de416f88891136) (w 0x8c037889b8046 0x117420a85fe80df 0x8ac5c58172915f 0x8c45788bb8046)) (q (w 0x224c16f889b00de 0x1be01187791112 0x1edc38289910d85 0x224e1f583d885bf) (w 0x128212ec21d04b9 0x128612e8189031e 0xdc457c27b1871 0x198c61744a18942)))) (q (q (q (w 0x198e006841508ba 0x288a460c0b703a2 0x30fc2ef48c7843a 0x12941fa8459192a) (w 0x231c12f825305b6 0x17740fd800f01c2 0x6240fb825d17a2 0x94e008800d084e)) (q (w 0x94c20a88bb08b9 0x1bc25088c1012e 0x1bfa129c00d001e 0x1286309839b064e) (w 0xc7634b831d0df9 0x22ee38388250fa5 0x22ec25085250f61 0x4841ea841d063a))) (q (q (w 0x1d41b1823b126a 0x1bc008825f122e 0x2e3c1d680b7001a 0x1024007818f062a) (w 0x94c43e800717a2 0x97407088c70702 0xc5420a84b106fe 0x12da11dc253031e)) (q (w 0x137a18ec37309a6 0xdfc2558023041a 0x974018823b063a 0x63c18a84f310fa) (w 0x13cc247841504a6 0x22bc13d8c328477 0x8346098b90863b 0x8c617822b094a))))) (q (q (q (q (w 0xf56007825310fa 0x1f9438180990d81 0x133c34e87c30f6a 0x12ac18944a197a2) (w 0x129424b88ff071a 0x30411583d5041a 0x1c11d831d0942 0x8c129887d016e)) (q (w 0x53c0a040c1801e 0xdfc258897f107e 0x46c048800f001a 0x8ac25285dd0722) (w 0x30208dc0c1001e 0x3074384423b8722 0x1eec3f887c90d8e 0xe6c483814684a7))) (q (q (w 0x51c45180b8828f 0x2f440a68c910c7a 0x34007806f034a 0x46c05b823b0abe) (w 0x2e4412b40b9800e 0xdfc33184b1043a 0x63c18a84150476 0x21dc06080910172)) (q (w 0x24618e80c10122 0x5ca05cc48f09e5 0x25c0c480230882 0x1c060c1891096) (w 0x133c05c876a8237 0x2bc43fd8800828f 0x1c2c0798990829b 0x88451141898d92)))) (q (q (q (w 0x8ee0c187c2831f 0x51c23884cf1766 0x2e411b802b07ee 0x244006800f00de) (w 0x288c08d80c1016e 0x1f9400086c08627 0x1f6438187c311d6 0xd2c24c84cf0f36)) (q (w 0x101c0a3830508e2 0x14dc44a8535066a 0x12400680b9046e 0x46c06080b70122) (w 0x63c12d80e11446 0x1fbc5f6837f0626 0x63e11d87028003 0x211dc4cf08e2))) (q (q (w 0xfb40d2400184f6 0x1fa212dc09d0092 0x74434e834516ea 0xe441c48147099e) (w 0x27422786350bd2 0x30405b801104b6 0x34007806f0236 0x41c080b90122)) (q (w 0x27600686608003 0x129406580c7088d 0x28f205cc22b132a 0x25433b40c18692) (w 0x27dc365411b801a 0x96e19c8482828f 0x28b20edc1db166d 0x17a448d431383f6)))))))) (q (q (q (q (q (q (w 0x15d218ec6171146 0x21c457843d58202 0x15e02b87ce882b 0x1292220c1b311cd) (w 0x81c4a044978442 0x12de15e86e28943 0x13ce090811902b9 0x25ec45680e9049d)) (q (w 0x193a292c17f031a 0x4f4232897b13b6 0x18ac29281f7012e 0x13cc2ca87f90aca) (w 0x163c31b44f3827a 0x149412f84f28a4b 0x2322279c3f9027a 0x4f427984230b1e))) (q (q (w 0x75c50482a1149a 0x8c25b83fb07f2 0xfee29d82bf119a 0xa2134c3fd04d1) (w 0x9a436284ff0ace 0xfec0b644f38846 0xa1446643fb896e 0xfee1fd8525857a)) (q (w 0x41c2ca85710fa5 0x1f5447d88c9162a 0x75c37f874f0d7a 0x10dc1cd80288abf) (w 0x1d6437487090fe2 0x1a0a279c4f30d8e 0x157c07481f102fe 0x1bfc3a786bd11f6)))) (q (q (q (w 0x8f4047869f09e6 0x121c011828507f2 0x97c1fd816b02d2 0x181429d8b8d05ba) (w 0x7c40c587e6811f 0x204133416b8996 0x193a040c16102ba 0x1c36243fb812a)) (q (w 0x146628c87c689e7 0x9440c28bf10fc9 0x1d5c39e85950aca 0x146437341858046) (w 0x20c2b486a102d2 0x3a412689290b92 0x1a8228cc0230eae 0x6140b080830416))) (q (q (w 0x1fc417080e9046e 0x83c383851904d6 0x8c411987570e7a 0xc5432541858046) (w 0x6160c284f28a33 0x1fc413582690fa5 0x1f94260848f0fe6 0x121c26684cf0fd6)) (q (w 0x1d5c1de820b0b66 0xef63e386c50046 0x13ce39e800702da 0x1c342afcbd90f71) (w 0x28240a88c110fe6 0x13343fc87eb0c56 0x1c1c3e9808310b2 0x1b14011875709e6))))) (q (q (q (q (w 0x1c1de86a10f8e 0x12ca0c2c73d030a 0x1c3dc8bd90716 0x1c1c3e980230eae) (w 0x11439f43bd8f8e 0x2f644d988270716 0x1d5c00386c50f72 0x20c26781370046)) (q (w 0x1f1c3e983bd0d42 0x1cf438381850ede 0x44c05580d8830b 0x68419485050222) (w 0x9a4295857b1342 0x1fcc3f881ff04e2 0x7ec0fe805b1346 0x1f1c39e87dd0e42))) (q (q (w 0x18d42c285e908ce 0x1e14225862f101a 0x14fc3f941a1830a 0x2fc443084bb09fa) (w 0x9c43f8848f1442 0x22e40d082db04be 0x112c31a862d0bd2 0x1fca0d0c1850f0a)) (q (w 0x68420e84231506 0x18f439e859f0f8e 0x1b142af873d0722 0x7f610689a28343) (w 0x6143c282710fe2 0x7fe39e84cf0fca 0x14b41df8a670a15 0x112c0fe87f10a56)))) (q (q (q (w 0x178c2f3880d10de 0xe142af81ff121e 0x1f743d183810706 0x1a840c287850d8a) (w 0x1cf426787e50342 0x9c41fe887483ff 0x113421187c6877b 0xf3c1b843bf8fe6)) (q (w 0x17a4487825f17e2 0xe241a283bf0c6a 0xef43f881fd126a 0x133c3f587e503fe) (w 0x1b1439e87a5099a 0x68435081850f0a 0x3644f5848c83ff 0x17dc2fa857d0cbe))) (q (q (w 0x1fc41e080ab0a56 0x7f422581110226 0xe041c183850abe 0x203402187dd0f46) (w 0x179c43785e30b02 0x1a8426787e5121e 0x1b140d081ff04da 0x10e0c287850e7a)) (q (w 0x1fc41f08337077d 0x21bc02183bd089e 0x7fc136890f0bce 0x1e1439e81a10d42) (w 0x1c3e986c5030a 0x23e103808e8087 0x2ae01b8031106d 0x1e943258aa7190d)))))) (q (q (q (q (w 0x93a089c0430156 0xa1c644418584d6 0x2e444d785348343 0x21fc32941fd836a) (w 0x27dc3dc41ff893e 0xb6410387848707 0x1ea1c2c04303f6 0xff406d407b87e6)) (q (w 0x1fc436287d3124a 0x23343ab82850506 0xaa415787850046 0x174c406862b052a) (w 0x10c2c985950ff2 0x1f40af870681b7 0x9941b587f0877b 0xefe1cc87570902))) (q (q (w 0x36c1c1c3830e0d 0xa7206dc0230eae 0x15141a781cf093a 0x6744da8423089a) (w 0x177c33a87c705ae 0x175c2e8862110de 0x1e1442d82af052a 0x36e39087d301b6)) (q (w 0x16c1c0849b0899 0xa741df83f4853b 0xa7602182d704be 0x8c3ab85690705) (w 0xf061f587b8877f 0x21bc14e83bf0f09 0x17442ef83850fa6 0x36c3f982950bae)))) (q (q (w 0xefe1c18756853b 0x2e9c1fa848d8316 0x1fc224fc04300b6 0xf061f083370782) (w 0x113a197c32f1185 0x12340fb43c18782 0x127c19783f5077a 0xf043e943bd8086)) (q (w 0x147c2a643c18702 0x131c24883071522 0x16c26f84e107ea 0xef43fc862b0782) (w 0xef615487a511e2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16711606407),(1,105565397712943),(3,1425561),(5,9335174031757284933784),(10,139103657549970),(17,1581239),(20,1491030),(21,1121530462466408600),(26,8523413676186657964167),(32,1134990677303369817),(33,16241770610),(34,20106642457449452346289126998009847822),(35,299616249518986732075724759071),(36,1523798),(37,1121531011953918104),(38,846779546229506194),(40,133602944950422),(41,86749614864629408065093692),(42,11806781000567619272760),(43,1035911484024758359),(45,139103993200816),(46,139103993299061),(48,2332739577330310856679650824142879),(49,3209985700644520189978),(50,616563962114571596836415291456),(51,767579348133044891700750114838),(52,139104932790455),(53,1058470169058599051),(54,8966171565502290649262),(55,100615112966208),(57,71031845175179849388621963),(58,139100771786926),(59,139104529948859),(60,136905507004599),(61,12618117929805699014681),(63,37783175050993312446734358),(64,963203791195364248658964037649),(66,5030619471559233034823523358998559),(67,188022327369750),(68,1139547611231650008),(69,1058442681200550027),(71,8633945524040234934363),(72,12550856839),(76,284753715345052492021589286929),(78,1053944579668435079),(79,1099011914573775035),(80,100061598179351),(83,62871116281940435107168392),(85,1058448728514551943),(86,86448526675474818955157523),(88,123314123386405015691821122),(89,19109802627395240610011181250073083938),(90,1544784703926820886),(91,1425454),(92,133605830910135),(93,2028471242300489109506482273075206),(94,16980345017),(96,129758144094347),(98,98416492470406),(102,116010826260627),(104,13872744243490359746616),(105,16980582430),(106,139104597401788),(107,212523165492193876310220733894565086283113293517357074),(109,8928787144304966844442),(110,14564114486),(113,127248039242166956353658935),(115,128655075106870),(120,1012721392766761445256419581966),(121,1135009369000501275),(123,14832787611),(124,206716307021912),(130,12215058583),(131,1099011912359174291),(134,10552375358860546007062),(137,8929282580402326814834),(139,12618009843414642122777),(140,12215058455),(141,1035930730847658123),(142,1053945679448522926),(145,102265050619931),(146,123615100178952994481725446),(149,16712040649),(150,157240364056590),(156,1338782645162543749576811622776838),(157,1825580289944514897476308764278790),(159,1022419930287661190),(162,76171513934021143378673711),(163,10552240219536180346906),(165,9335007374382219100317),(166,37782289463144991978414102),(170,9298275989428407902297),(171,8707408186729768165432),(172,12550873115),(173,1544751716363321358),(177,12282175635),(181,74960153117167739621802091),(186,136355147202680),(187,1072112597870639041122626953241),(189,1116992773347090489),(190,102814874550323),(192,16712007869),(193,4612095881731566329887),(194,11437526291493953937430),(195,62679277158430),(196,10552672619532743835735),(199,8486065279939270631471),(201,15571148995),(203,8486524694388450672815),(205,139104932823197),(207,29233222134314316329596799643072931737703702249482),(208,1121523864255873177),(209,101167352037523),(210,126454038126616),(212,136905507012801),(214,16443097184),(215,8965959893568273334406),(216,1621353597059530792),(220,36573585126071831024336951),(221,1139544310683238557),(227,16309174461),(228,1414190210337841178),(229,465522895143708307142464802077541291606022),(230,36574286205931623916429337),(232,15705358383),(233,1116998272919207993),(234,34760196392146288641253398),(237,93702302949587880501452831),(240,8965964399369407094918),(241,26296534905579585715617823),(243,837753100084912186),(246,8523418193530180657295),(249,1072108970797933207916078424086),(254,1121525515402305711),(255,4611951758295274070030),(257,1139547060603297992),(258,9187451429043555246234),(264,139104530170013),(267,1425515),(268,1378164161762451474),(269,1378164162030886930),(279,1116946039942357079),(282,9187528014428691398808),(285,1135033554297118767),(288,12550643859),(291,34456821090471478885957638),(292,9187573052624927637678),(297,12618689972176029679704),(301,1040442028130091145),(302,102816619479190),(304,11437801064398745690150),(307,117570471193471488694116358),(308,37783396443450693088903193),(311,136904768413846),(315,1139540462862508220),(318,1445703864736694294),(319,103366643605651),(327,8670987639222433071242),(328,6368958896100940945218756199923752),(332,1058466870925951030),(333,32947139672586426409041964),(334,8928737575022251819034),(335,138544975421470),(345,15237960912789815353375),(346,134702725046426),(348,62476231120297846563851675032787419202),(349,16711819465),(362,133606435250363),(367,1288158146489827354),(380,73753145830951484157288512),(381,14794739153262386675778),(382,1288129552677330970),(391,1468229558448218118),(393,53499579640864965908766779),(395,69520909383212929630978182),(396,1540364119575298115),(398,103670001262959567227592760),(399,3166841946426044148030950735741819418986127386),(402,117269494288329120636485649),(403,3394610782210705539094),(405,824242854582894622),(406,8707800018041640067127),(407,1139539912368292016),(408,3579078226249758760989),(409,4464503917490280275982),(411,16980582616),(413,127008090169480),(416,940939006552453628518105317402),(417,1032479775976032704315389599826),(418,1139547610694648002),(421,128656552321162),(422,16376553667),(425,3579078226246335963158),(428,842259452384034902),(429,455617246170867498827846647839),(430,22951780374),(431,1288131758478581774),(432,1441218405574606903),(433,134703195054263),(434,1067467474655035534),(435,10201538649),(437,136904701485232),(438,58639839069354975732777094),(439,4464634531228745654297),(440,136904701575352),(444,2398346976348290105366),(449,1288162541985783834),(450,1441284933544722492),(451,123314123386407213708361757),(453,29319808829440772280672285),(455,116562259886225),(457,12685074598),(460,1040432681274704047),(463,1441187618644942863),(464,16980476089),(465,102262702284858),(466,309519770017737215012013072406),(468,16242082003),(469,14228807826),(470,16242073746),(472,12987070844371909402653),(474,3189129079498663883898924197566310466168438790),(475,47688082829932397457944366957449158682),(476,136905506881729),(477,10470252679),(478,626470806753470595794922348570),(479,1288162546549669914),(480,1585406173297385586),(483,86744892187379471762055193),(486,1044956624149086402),(489,34760011924706101771714630),(490,100617059246215),(491,139104932790425),(498,138554170458236),(503,128655142739998),(506,133056612319346),(507,16980345011),(508,1135043461244567728),(509,9150373270768673931384),(511,138546787590233),(516,16644776088),(517,128658297012282),(518,3247018808625449869326),(521,12618392664777339625542),(522,1589839392301080632),(523,9150449853955188408377),(525,12765556771658043711519),(531,873798944769122442),(533,16309305531),(535,102816619372694),(537,128658296766492),(539,37782289539703984942719001),(540,127005338452103),(541,824242854582894678),(544,8523238035801190285451),(546,8707777500041624166456),(547,1094477526070411414),(548,12654984380961251581974),(552,284752808613717738307371589654),(554,1139547610694869200),(556,15705358426),(557,16242229475),(558,16242262243),(559,2398346975798534291481),(562,842259452384034912),(564,124829265630550321422589974),(568,138553901154351),(570,11584825526706189361181),(572,128106460790951),(573,37783396492985339442847800),(575,1135044010798678192),(576,73148535401244119391477815),(580,129207784300683),(581,1089977222964330524),(587,133605830877330),(589,16980467805),(591,708178175958489125201908744218),(592,1058452027854938254),(594,133605830836370),(595,5131994359914411246737367526473750),(599,130305752514731),(603,106115422871705),(606,14020088496555383291949),(607,136351924822074),(610,1035927976699158551),(616,213862125977646),(622,9298280537013198717104),(628,1139543762068127858),(629,1116958684795871261),(631,475398294783730485647275974685),(632,10469466139),(637,129207784259727),(640,13872496542212319518776),(641,1139547061072363626),(643,58639839069350577485013126),(644,1139531664621789354),(647,15237447501882203758617),(649,1032515439619671655611281924127),(652,8929264572600551555186),(658,136902151200943),(660,12618437700773613142038),(663,194075681103928),(664,4612208489316584456252),(670,15532703502249109282872),(672,10588976090494949449784),(675,14564352151),(681,27506309415048039130251290),(682,7711175920355039723542),(683,14351864145614343323654),(684,1035927981665935530),(685,9335151513212546416811),(686,7870515857365382719099762832277538),(688,15089733908562725388294),(689,1842027226129039394),(690,3449143),(691,4464634536726975143992),(692,3514655),(693,3547451),(694,12618662923086179336214),(695,58034047809302028981575737),(697,138548666663001),(699,16912195614),(704,3449113),(705,3514649),(706,3547417),(707,136905506881689),(708,9298194897145512566875),(709,3416349),(710,1139539913509134511),(711,127005405601927),(712,1094478076094660755),(715,1139541007517171728),(716,1544803396027375664),(717,3547423),(718,1116998272918429726),(720,601676641603635984366515249166),(721,16712098018),(722,175934544551984),(723,6457108103609828458526),(724,14352026281799475060742),(725,842273747042017419),(726,222108463185966),(727,58032903867947036598272030),(728,69823841845915484492710030),(729,15839133841),(730,3383607),(731,133605495578802),(732,34760196392146838866862102),(733,3186995),(734,139104126099486),(735,1950106471098474522),(736,100617260572822),(737,9150404801458388541468),(739,8670811988390866796691),(741,3547447),(742,297135834935421602510680637464),(745,3416379),(746,34760011924706101771681818),(748,15237573608169932406810),(749,1135035756072149085),(750,15705358563),(752,1062978719843836079),(754,96218407903247),(756,3547457),(757,1139531664957333621),(758,111829918476942290041921591),(759,3187015),(760,14647165200672710262850),(761,1585333595798208599),(762,14942313105852063088706),(763,15052993570294320398402),(764,3318087),(765,130872714015405558066536474),(766,36573585126059735993524249),(767,128658297061440),(768,12618090910408166268950),(769,134705946517679),(770,106115422945455),(771,136352797950119),(772,139104530170049),(773,1042415336882693115867868577814),(774,9187537021627945992345),(775,15705358366),(777,34760196396652087829258262),(778,3514711),(780,124804368777350),(781,3383643),(782,3394610782212584628246),(784,3514715),(787,1288165840923082774),(788,581900129672843494267743715462),(792,710635919714376543991970873366),(793,14564352155),(795,80273610948638),(796,1035908187906162790),(797,113648325319781065383968884),(799,129361814882671981649944602),(801,3416427),(802,37783396411922745173434393),(803,1139545409590984898),(804,1058470171474723010),(805,1089951383434608754),(806,702641815480746012),(807,1116972981198831736),(808,1053968766440915078),(810,1135043453391888414),(811,3416435),(812,76473524082046261934661766),(814,11806479223652350386231),(819,475406757559489587491872391193),(820,37783396497493888617611320),(821,1139544312159985847),(824,11585118278274758623261),(825,1950108670390165526),(828,71032878427064847245377711),(829,16309305533),(830,12765561280206010277919),(831,134706482872440),(833,2066283055127776673814),(834,14832705692),(835,2398342472748662759446),(836,71334298022519443156566081),(837,11807033199947460124720),(838,73449401725068867697614982),(839,133603280773274),(840,7158178969948368552070),(841,1441187618846343197),(842,1558361479949549659),(844,133603213648028),(845,73449401725068868234485894),(850,1135009371148263485),(854,136904701657289),(870,2398324453952576544793),(871,1020138762372319218139260452929),(876,134156727894228),(880,873794546387173522),(881,106115489980569),(887,4612172457769041354800),(902,1585335794821455960),(907,581901641088376937585229111430),(915,136905506963643),(916,12618090910408166268998),(919,1116976274834137118),(920,824257148300967960),(921,309521584070553912365539541018),(922,102816619511958),(923,34759975017706601956188174),(924,27808651550416138681237526),(925,37782510941179011878084630),(928,96218677297287),(933,846779546229506199),(945,15201053931985456078873),(972,623979814954053745647871672346),(985,8458391268877788209022059355234330),(1000,15705358432),(1009,864774697379110967),(1019,102815746982023),(1020,3383583),(1021,2629919),(1022,9150404781668655423511),(1023,1116998272918749241),(1024,1288079525166702614),(1025,1288165845353037846),(1026,1292580927314640918),(1027,1116976276444995614),(1028,157784281120816),(1029,129205704024239),(1030,3449209),(1031,11806974655902626881592),(1032,1022573837773095336522956595222),(1033,1121512869139595440),(1034,837722313356206107),(1035,1094503917638443206),(1036,114362766901263),(1037,4464634536726975152184),(1038,4464634536726706651192),(1039,2892063),(1040,3088695),(1041,6715047236227018670106),(1042,3579064711049407315990),(1043,309514329630174494103362068497),(1044,11621863147636018077725),(1045,29319808829436924258410518),(1046,1288131758478581782),(1047,15839617219),(1048,194076486410296),(1049,123616354697175889837572121),(1050,136903694672038),(1051,1058448728514674830),(1052,136904701304998),(1053,828762948495417479),(1054,139104932823228),(1055,1094478076094898346),(1056,10551947485560669921311),(1057,1035927981665894553),(1058,10201784459),(1059,139104932790464),(1060,601709890642776143012215996550),(1062,16617236399593237087901235419493253126),(1063,8671014664119134421056),(1064,8966176092743431454914),(1065,11806479192865622130736),(1066,34759975017706603835285526),(1067,96218677125259),(1068,1288059732078305294),(1069,4611978784841981575194),(1070,136128400686889749762659555718424179056646),(1071,126457260597382),(1072,139103993397456),(1073,1044962122311065775),(1074,75263971064079190686351406),(1075,139103993348298),(1076,2398346971950243561486),(1077,1139513522008596634),(1078,80273610948694),(1079,3514721),(1081,37782510941179012280967216),(1084,12765709902292852555850),(1085,190771777732688),(1087,2580767),(1088,80273610948698),(1089,707150362641645626),(1090,37783211917454912755327005),(1091,1134987379708313724),(1092,864771402066083904),(1093,80273610948704),(1094,837749804301860922),(1095,3579082729848245289008),(1096,1425511),(1097,12618117935304398225478),(1099,12281446447),(1100,2810167),(1101,1058446527545032768),(1102,3449175),(1103,309521584070549423609117614102),(1104,3247018808625449877526),(1105,3383639),(1106,3088727),(1107,1094477526070108243),(1108,1292563332980850710),(1109,1040455772025577647),(1110,819735405792378934),(1112,1040432131183337622),(1113,136351656386614),(1114,2892119),(1115,1589819052812451862),(1116,3416445),(1117,8928737590416823762966),(1118,14315123807345938333762),(1119,9002812801486598889555),(1121,1139539912368390332),(1122,1139547611231617208),(1126,106115490054319),(1127,16979525662),(1129,3416411),(1130,2842967),(1131,103366643761299),(1132,16711999683),(1133,1135044010932404326),(1134,12765664863547799822362),(1138,1044962120432017583),(1139,1040432130981970062),(1140,1035891143059628115),(1143,1121530462130888874),(1144,8929061886975671803965),(1145,842269348726947979),(1146,15503745190),(1147,96722736412686121257410616),(1149,85768349671451),(1150,102816149790859),(1151,136355281420464),(1152,103366643867818),(1153,846849518089044367295929557064),(1154,1135043453593067613),(1155,12618117929806504124441),(1156,15704899680),(1157,16912711773),(1160,3383667),(1163,12550873242),(1170,13872496542762679066649),(1171,4464580488031405129753),(1172,2066283061724846432270),(1174,8633913992245169733770),(1175,1292601819042373720),(1178,14228791490),(1186,139104597401820),(1188,1116999922856960055),(1192,16980476124),(1193,11585073225236054728730),(1195,129757875929289),(1199,139104530301116),(1200,1693481561116835896),(1203,1396207697464320022),(1205,15503999177),(1206,7084252354570109820987),(1207,1117022465396703432),(1210,16712007896),(1211,13872496542762007986201),(1212,113643639274792352479641625),(1213,684627416971264024),(1214,1094477526070509718),(1215,1094477526070542490),(1218,134156727894237),(1219,6715398548333900587023),(1220,3579082731499056414794),(1224,1288077324264357913),(1228,3394610777814538117142),(1230,1099011915513651410),(1231,1292566082363932698),(1233,136904701509808),(1234,3579064714901121007638),(1235,3579064714900986707990),(1238,113650833896797565388070937),(1239,16443203754),(1240,1288061931101593622),(1241,3579060201952221806617),(1242,12765709902292852490266),(1243,190771777732696),(1244,3579082731499056414746),(1245,35063091961364546388115530),(1246,3394610782210705539086),(1247,9335174018565091754189),(1252,1396214294534086678),(1254,2066283061724846440470),(1256,1121530463943147736),(1258,188568324718606),(1259,3247018815222519611406),(1260,3247018808627060531226),(1262,4612208495364301086808),(1264,193528878342232),(1265,136905506832567),(1269,4612122915974116999197),(1275,1288077325875011610),(1276,127008761045127),(1277,307044495029306091031447011394),(1281,136905574113496),(1286,12765561280205473407007),(1287,1990851),(1288,1441218405574606873),(1292,116009685147786),(1293,11437373169657520209951),(1294,571996609764109550677930729494),(1295,133606435250386),(1296,136905037242576),(1299,57128644878783260614418486),(1301,10551947485560401289245),(1302,37782510941183410327478320),(1303,9335169520462418518216),(1305,1135035764528775372),(1306,1292583126337929242),(1309,34760011924705551143452694),(1311,13651113095329869389874),(1314,175933739245628),(1315,8707800018039761018936),(1318,846779546028187787),(1327,1139544860908806301),(1328,12618009843415447429145),(1329,7158129430352400441490),(1332,4464503924087350042638),(1334,103674724075314193145274424),(1337,13651113095330674655303),(1338,15772434637),(1339,7626953570371634206016490371997718),(1340,10589367913558135283737),(1343,136903694680181),(1344,12765709898993713274909),(1345,16980467932),(1347,14564352146),(1349,4612122915974116933661),(1352,1139532215182966941),(1353,1058448728716075162),(1363,873796744135131270),(1366,2515266406971510306941989988876316),(1368,9150404799260976144438),(1369,4612208489316651565116),(1375,12550750362),(1376,3579082725447916797974),(1381,1058449279075721355),(1384,1135035764461666505),(1388,1094477526137757862),(1390,139104597278925),(1391,12282282134),(1396,1121515617918664857),(1397,16711999704),(1398,16711876809),(1400,1441220604597854264),(1401,1441220604597854256),(1402,139104932921527),(1403,139104597278907),(1404,139104932823227),(1405,3579060207452397232153),(1406,842273746773524627),(1407,136905506881719),(1408,136903694917815),(1410,102816619405466),(1411,139103993200745),(1413,4464548965583463874585),(1415,75264155229776005848113211),(1417,126456051449903),(1418,1288059732078313497),(1419,1121530462130856089),(1420,1094478076094898330),(1421,136905506832571),(1422,123615100291544634567647238),(1426,139104060145757),(1427,16443203738),(1435,1288077325875011598),(1437,122407096840658888262115334),(1439,517249969341432039186687935647780430217282),(1441,14905419607257471377442),(1442,1058449279075868826),(1443,133605831155925),(1444,136905507004632),(1445,1139539912905294018),(1447,102816082509963),(1451,1040432681274695830),(1453,100067437764751),(1455,8523413684433464967302),(1456,8670911078028834889870),(1460,127008157278374),(1464,11437499272096421175334),(1468,136904701657254),(1470,12617969311018801094687),(1472,3209985700644520189966),(1474,34760196396652087829258266),(1478,138554170474672),(1479,1094503917571063974),(1480,12550873258),(1482,14832787602),(1483,138548934877277),(1484,837755298839748666),(1485,6715317457704702402614),(1487,9297978721614351261750),(1489,1058470170803527855),(1491,1053944579198673062),(1493,96768768532615),(1499,16443203723),(1501,1139516821147680944),(1512,16644243545),(1513,96768768458791),(1514,134702523932838),(1515,1053925882802675799),(1516,1089954680358510679),(1517,96768768655499),(1519,129208119345182),(1521,103366643630227),(1523,14564303000),(1527,1040432130981437511),(1528,136905574113464),(1532,1540294300922478614),(1533,1540364119910842390),(1534,1134973634403524694),(1539,128103306305670),(1540,14027030680),(1541,130302598029450),(1542,7674638264414590042248),(1544,1139539913106530491),(1547,9150404784419448447030),(1551,8670843516337842946223),(1556,842274297670353043),(1559,1094477526137757831),(1560,102816686727318),(1566,1040432681274720431),(1570,11437499272096421175318),(1572,139100771729562),(1574,1121523315976356014),(1578,16980582593),(1579,1139544861982597307),(1581,100065758928919),(1582,8633913992795529732231),(1585,102264782405655),(1587,15570698385),(1589,11437373169657520111647),(1592,1441187618913443865),(1593,1099011913835569335),(1596,123315045737123898500644930),(1598,8560329705971848175787),(1607,96768768688267),(1609,9298212982471246872743),(1610,15705358422),(1611,8633913992245169700999),(1622,15772262570),(1625,11437274089915626496022),(1626,1040455770549117094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076497 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1654141856504c1 0x16c5d3849f02fe 0x233412f80230eae 0x8c1df42618086) (w 0x1fe431583c0877f 0xef43c28261077e 0x2a4413b42618552 0x1e9426b838d126a)) (q (w 0xcb6196875684ef 0x146c11b8c3d0fe2 0x15441fa84fd047a 0xcb21dec0431506) (w 0xe8427e823704ae 0xfd43f881e901aa 0x2a444ab812b09d2 0x81c3c287a5077a))) (q (q (w 0x1fe41c1432d8086 0x1d5c24082db0bbe 0x131c22e83f510c6 0x9dc19684d50982) (w 0x7ec103878511e2 0x10c14e82a904c2 0x36e06d87f30516 0x10c2408c3d0ead)) (q (w 0x9e438b426184be 0xa76140825884ef 0x4dc37382c30edd 0x88c325432d8252) (w 0x307c15183f50b1e 0xcb402188fd0f4a 0x1f1c09b876f0242 0x1d5c13c8b56865b)))) (q (q (q (w 0x38407580fb0d8a 0x117463e43838086 0x12121decb45054a 0x7a4111845d0a32) (w 0xa941518b4f168a 0x4dc373876f0586 0xcb409080430252 0xb0c5a2432d8f8e)) (q (w 0x4a409b86e70ede 0x48419683f50f8e 0x9940f1432d8086 0x7f43ab817f0fe2) (w 0xdec26a8735106e 0x6d45d185e10226 0x1e140fd87b90912 0x116c1fa8043040e))) (q (q (w 0x1fcc21186ee8227 0x6ac25a84e90976 0x1e14089876f01b6 0xcb402181fb040e) (w 0x1f4c3e383f508b6 0x78e27d81f48227 0x6ac0da80db0edd 0xfd408981e301b7)) (q (w 0x44e196804308b6 0x36e19680db0085 0x7c40f1837703d9 0x44c02180db03ea) (w 0x108418d82b881b7 0x2284412870d083e 0x1fc424383eb0be6 0xefe3d189a309c2))))) (q (q (q (q (w 0x10945ec848b0f09 0xe2456088bb04c2 0x94410783bf0702 0x1fe440685650c56) (w 0x3ec4fb86830b2a 0x32d40bf818b0eae 0x1f1c3dc80db08ba 0x44c19680430fa6)) (q (w 0x1fc4143837081b7 0x9861f08bd907d6 0xc6c192889d1205 0x57445088250b2a) (w 0x1f1c3dc838304c2 0x1f4c2d684d10bf2 0x75c3ee87a30932 0x1a840898467065a))) (q (q (w 0x10e06d80430412 0x13541548b250fe5 0x11f41c2870d0896 0x1fe418485df0c56) (w 0xe0c130815d1142 0x11743e987c70f72 0x36c089832d0086 0x36e11888b08087)) (q (w 0x2e32021c0430e0d 0xcbc02d4113891e 0x10b4192844e80b7 0xabc2f3888f10de) (w 0x62c12e426195e6 0xcb626a855884bb 0x30f2197c301145d 0x8a437043839722)))) (q (q (q (w 0x8c0da818b0eee 0x2112114c1b50706 0x30f4458838384f2 0x56a1c2c0231112) (w 0xfcc3bd856d026e 0x9ec11e878709f2 0x3fc37a87790d66 0x239c03e8385018e)) (q (w 0x30f401182290eba 0x15b20adc8b101c2 0xfcc37a877b016a 0x1e1c4ce87790d66) (w 0x31c07f827b047a 0x1d740ad81b71112 0x22c407080230452 0x3c44d415b987a))) (q (q (w 0x56e10f815b001a 0x56c56f88451135 0x9da0adc10b0316 0x56c35983d50eee) (w 0x21920adc0230e56 0x56c22e8467048a 0xfac45042298046 0x1bd43be813704ef)) (q (w 0xe163c387790ef6 0x1d7456f80e10452 0x117445583090316 0x874011872b02b6) (w 0x641c98506877f 0xf0601187770366 0xf043ae80e10709 0xc241df88b10072)))))) (q (q (q (q (q (w 0x62c0ad845d1156 0x8a611480230e56 0x1cac114809511cd 0xccc37a43858046) (w 0x6407f87790d66 0xc243bb8787070a 0x56c22e80351156 0x1cac11488e700fa)) (q (w 0x119c12288650046 0xd6011815b08ba 0xd406dc0db16ad 0xf7201ac0230e56) (w 0x1e1c1f9852d17de 0x1654406889d00f2 0x3fc12f86b302c2 0x22c461e877901c2))) (q (q (w 0x25437a8889045a 0xd4011872b012e 0x8b61108c3c8453 0x88445883338706) (w 0xe0e011872b006a 0x1bd43bc839514d1 0x1acc1c1892d18e6 0x1e411e82790f0e)) (q (w 0x1cac0c58229045a 0x1e6011803502b6 0x25f448b80c300dd 0xccc03e892d15b2) (w 0x1cac03c818b006a 0x22c203cc02302b6 0x8c39580350442 0xed40ae403580f2)))) (q (q (q (w 0x56e1038b8c80f3 0x10a114c2c304fd 0x108445e427f971e 0x144c0214333883e) (w 0x30240278c0c8707 0x1a14605816d0776 0xa0c48b80bd02a2 0x6cc1d082c105c2)) (q (w 0xb0410382e11722 0x224205ec007009f 0x1d41704151809e 0x1a7203ac2c10416) (w 0x546027807502a2 0x11604180450819 0x50c26787030fce 0x2dc0a8809b02da))) (q (q (w 0x8c0148c5517a2 0x10742f5409b809e 0x2dc04d81a482a3 0x13c05b8b13009e) (w 0xfdc08e409b8046 0x18ac225841d1822 0x1bc44c381610ff2 0xa4558804f0582)) (q (w 0x13c03a8c550046 0x8c08c80230e9e 0x1d60278074823b 0x1bf40e681510c25) (w 0x54635488cf0dfe 0x13f4041859718ad 0x6960e68737099a 0x1160d280450d2d))))) (q (q (q (q (w 0x11435180990f91 0x180404189d4808b 0x54402286bb0d02 0xa40b680b70286) (w 0x26c2338023009e 0x31545e88075023a 0x8c08c80770086 0x1aec1f987c8808b)) (q (w 0x1d61ee83df0736 0x1de35e80ef17f5 0x15fa022c0bd0089 0x6a422e40838b6a) (w 0x266011848f189a 0x1eca04dc63102b9 0x274402140bd883a 0x83c15e82a0823b))) (q (q (w 0x1d642ca85651436 0x97c30241518046 0x23c3e4415182a2 0x1140a887f5036a) (w 0x54638480230052 0x81c3c385a511ad 0x7ec0af87f90bbe 0x57e0fc81f100fa)) (q (w 0x119c0af87350329 0x67406b415f801e 0x106416c82d706aa 0x234c2ef87870292) (w 0x164c3fc81510b16 0x27dc1f683e907c6 0x1f9c45887590716 0x1c8c3ef87a702be)))) (q (q (q (w 0x32406180a90242 0x235c15487bb0e12 0x4f437487d5084a 0xb643c340c98f92) (w 0x83c15082a9057a 0x1fe42b285df04a2 0x48431340d78b2a 0x1f40b087088293)) (q (w 0x1fe40a482a682a3 0x7ec16c82330bbe 0xaf43c382a903ea 0x15940fd806682bf) (w 0x1c242ca80c910d2 0x25404b81510c9e 0xaa43ac815f00fa 0x1fb2033c2bd0f0e))) (q (q (w 0x21a42e381fb02d6 0x25c32787090192 0x2a4a0afc07d012a 0x177c3f687f90292) (w 0x1f9c10e82d90996 0x57c0fa88e703f6 0xaa415e878700ce 0xa920a4c90100cf)) (q (w 0x35c313406780ce 0x4840a4875902fe 0x19c0648a6303f6 0xfec0fc40d78f52) (w 0x19c06480d70e82 0x1cd43fe87ba80cf 0x19e384806701c2 0xb1408340c9836a))))))) (q (q (q (q (q (q (w 0x2cfa06bc7f50cfe 0x35c211870d07d2 0x114c25d84a9067e 0x22e4315848509be) (w 0x164c3fc87e70c86 0x1f7c3d381510996 0x19c0f781eb0356 0x1f541bb87bb09c6)) (q (w 0x25c327837d0f92 0x35e06487ed012a 0x38407d8afd0eb1 0x7bc38487bb01ae) (w 0x25404b864f00ce 0x132c65a87e681af 0x7bc06b845d0fda 0x326064806703d6))) (q (q (w 0x161a06bc4ef0da9 0xfb43c386b307c2 0x1de43a280d707d6 0x2bfc3c340d78efa) (w 0x5263bc83e107d6 0x38407580510d65 0x35c3bd814906a6 0x1bd43be87790daa)) (q (w 0x234c45c834081af 0x241c45389768293 0x8ac0bb86170cde 0x115c2d141518086) (w 0x5ae110804282bf 0x10a0d2c2250085 0x14440214221844e 0x89e28b8042844b)))) (q (q (q (w 0x10a150c5150085 0x13d402142a789ee 0xcfe27c80428583 0x14821a0c4570085) (w 0x138c22e435589c6 0xed62868042870b 0xea21d3c3a70085 0x138c1d643a989c6)) (q (w 0x8ae1158042875b 0x10a1ddc4e308b5 0x205c02143bf93c6 0xfce36c80428783) (w 0x10a1facaff0085 0x1c9c02143fb968e 0x10b62c88042881b 0x10a083c1070085))) (q (q (w 0x20fc0214457985e 0x1176507804288b7 0x10a240cc730085 0x2314021448b9636) (w 0x127e3358042891b 0x10a252c4a50085 0x19ec02142498492 0x12ce2ad80428953)) (q (w 0x10a18cc4e30631 0x1a6c02144cd8d1a 0x13be347804289d3 0x10a279cb490085) (w 0xd3402144f592fe 0xee61dc8042869b 0x10a215c42b0085 0x27c02141a98352))))) (q (q (q (q (w 0x13de58c8042813f 0x10a0e3c1c70085 0x6bc02144f9930a 0x111e2238042835f) (w 0x10a0f0c1e10085 0x182402144fb8cb2 0x84610880428a0b 0x10a283c6990085)) (q (w 0x1684021406d80da 0x6ee0dd80428a17 0x10a24bc4970085 0x138c129450d90a2) (w 0x226044804284a7 0x10a288c8490085 0x138c1de40b98172 0x8b61168042877b))) (q (q (w 0x1da289c5b70085 0x257c021407789c6 0x14562c3804289c7 0x10a028c0510085) (w 0xb5402140d781ae 0x145e50f804285ab 0xb62021c15f0085 0x8f45ea415f838a)) (q (w 0x3154103847e838b 0x13ae27587d48a33 0xa920aac1550fad 0x19c2216c42d0d22) (w 0x17ec31a451f9052 0x1486447844b03f6 0x15460e083f70545 0x153c2a684c70c8d)))) (q (q (q (w 0x8be11787be8ab3 0xfac2f988b50e51 0xf1c4c8455b884a 0x157e022875a878f) (w 0x16cc23c83650991 0x24c0fb839118ce 0x1d9c20b856686cb 0xe2c37944798ee2)) (q (w 0x1b4c3b287670746 0x1ba21d1c2450052 0xf141d444c989d6 0xdbe27f836e8753) (w 0x244416b828d09d9 0x18d431584a30bd2 0x17cc4dc80b31312 0xe12251c3eb0736))) (q (q (w 0x7f41c244eb836a 0x29fc2f641fd88fa 0x23641b583068adb 0xc01a436b880a) (w 0x184c20e84a68ae3 0x21bc22580768aeb 0x2da44ba457d8c2a 0x29843be44938926)) (q (w 0x161e3f182630736 0x14da2c8c9050fa9 0x6b61f083ed035a 0x10e621c84eb13f1) (w 0x1e22275c80b183d 0x40a2cbc6a512da 0x201a2cfc011002e 0xcae31b832b0002)))))) (q (q (q (q (q (w 0x168638585770c89 0x1c2439786f3094e 0x1aa419580010122 0xe5407088450206) (w 0x1bfc37d80230dea 0x95a195c0c7172a 0x25141fb83ef04f2 0x228c315870d0e16)) (q (w 0x1bec38483eb07b6 0xf241958b170dfe 0x1bf45438b950756 0xcae063839501c2) (w 0x168e1ed88a50a59 0x169640081371469 0x1dac0c7894508e1 0x63e05b84cf03a2))) (q (q (w 0x97c16d8bd104f9 0x7dc0fd816b04ae 0x2440188049031e 0xe5407081030002) (w 0xf245ca806f1432 0x63e06383ad0756 0x40430c8aa70949 0x31c17883ad031e)) (q (w 0x1f14415876c831f 0xe0410b890917a2 0x9fc04e834b06fe 0x41d583ad060a) (w 0x40424286190122 0x63c24286190062 0x286419580c701c2 0x54c0a780728203)))) (q (q (q (w 0x5ac24b82430bba 0x1ce0118171045a 0x54e12a85dd0949 0x2945ed808b0732) (w 0xf2c1bf811500e6 0x31c1d683ab0792 0x4044228007012a 0x239c0a981f880e7)) (q (w 0x254039834900e2 0xeb40808845000e 0x1a440034071818e 0x4840b2882d09ea) (w 0x1104003407382ba 0x1ca052c0490117 0xc241ef86170b36 0x217c04680a5072a))) (q (q (w 0xbc41d683ab0606 0x2dc402810c80e7 0x9e4116408d8092 0x2361848395011a) (w 0x1cc046837d0115 0xeac1d6830310be 0xe4081832b01c2 0xbc400c8071018e)) (q (w 0x1c606380710072 0x1d72039c3ff0fe9 0x2692045c5970d4a 0x4744b7408d87d6) (w 0xc41bf84b1095e 0x29601c803704fe 0xf6c22683eb1209 0x16543fc889d0c56))))) (q (q (q (q (w 0x40404688028203 0x1d9c09b885a811b 0x2343df877d0fae 0x2941c084d90a66) (w 0x1d040fd82070356 0x2ac01b80e11756 0x4140148395000e 0xf244a28a870606)) (q (w 0x4241d68b950756 0x10aa046c071018e 0x325c26c84830bba 0xd2c1bf80071756) (w 0xc401c8037001a 0x1bd41c08872801b 0x1d040fd8207014a 0x224405586f31756))) (q (q (w 0x1c0c37f86fd0e16 0x3413f8945011a 0x42401c8037020a 0xeb45ca8a8700e2) (w 0xeac1e483050606 0x16943a1400d818e 0x224431c40318e9a 0xe618283aa806f)) (q (w 0x1e7c38f85db0165 0x3bc0c240718f8a 0x31540898194811b 0x84c15340a58046) (w 0x7d423b807d03fe 0x15a417e40c783e2 0x31c0d582950bae 0xb2411f86df024e)))) (q (q (q (w 0x2e3415e87670466 0x81c37f874f0fae 0x1f4446682a90046 0x1efa063c8cd0596) (w 0x2e9c0bf8683026e 0x1d9c37186bd01d2 0xb7412f82070dfe 0x31e011874f018e)) (q (w 0x23c3df404f809e 0x13e063804f0fae 0x286a063c4fd067d 0x163c266410182fa) (w 0xb6c15481fb0213 0x4042da85df05ae 0x43607d86868203 0xd5c087885d0221))) (q (q (w 0x85c26781868227 0xfc19d4115816e 0x46431a85850222 0x1aa4296848711ca) (w 0x183c188862f101a 0x239413586f0807f 0x183c188803f0922 0x1494379403f8d52)) (q (w 0x107457c8576823b 0x54e1548360824f 0x31c44c8828d1435 0x139c277416584c6) (w 0x297c4fb84fd0242 0x1b5c2cd8657058e 0x185c308875f0f56 0x169420e8423084a)))))))) (q (q (q (q (q (q (q (w 0x1e2c07d8739010e 0xb9437b878f0f26 0x21e17482eb05ce 0x5f605b8263073d) (w 0x16a0c2c2850a31 0xb6c1b081fb0552 0x29d4286418784ca 0xaf4275418f8682)) (q (w 0x7e60f9861683eb 0x7fe17482e70835 0x8ce17482e710f1 0x1dd212ac4cb0f3d) (w 0x13840fd820705b6 0x113c2968381090e 0x228c2f4862b0cca 0xb941f583d90c2e))) (q (q (w 0x228c3b1425785d2 0xa560ff86f684fb 0xa9e17482e51125 0xa9a16ec2170f3d) (w 0x1e4c178c23311aa 0x97c12b42fd8f56 0x1d1c3c982dd045a 0x13cc3d3878b010e)) (q (w 0x95c24f82fc84af 0x1d1c27987a70f16 0x63a12bc78f010e 0x30c20c7c25705c6) (w 0x22c40de806d0472 0x1b40de42fd82d6 0xcfc11e823f045a 0x1d1c0b582fd0a8e)))) (q (q (q (w 0x1b60c78257010e 0x177c30d82330f25 0x7ec5c8875f10a6 0x62c11681f104be) (w 0x21c3a380230eea 0x1b410b87ab0f1e 0x85a036c18f0f3e 0xa8419f85471162)) (q (w 0x127c3cf825702d6 0x1b603680870e8e 0xf841f68b170d69 0xfca0c7c0870e8e) (w 0x9543cd41bd87f6 0xb3c289844284ab 0xa842a4854b02d6 0x1d1c03682550982))) (q (q (w 0x63c1984255810e 0xb1419786d70ebe 0x2b742a583691522 0x1b43c782e905c6) (w 0x131c18087930f16 0xed4101425784aa 0x1b412a830104ae 0xbc411287a680db)) (q (w 0x72a101c78f0f26 0x187c3d3889d031e 0x80c3c9823305e2 0xbdc172806d0f56) (w 0x2400287150f2e 0x163c5878f05ea 0x1e9c35a828106e1 0xf6415383e107da))))) (q (q (q (q (w 0x1d1c17482e50f16 0xab423a4009810e 0x63c11b829c80db 0xa9c07587a70d6a) (w 0x1e3c3c5835d0632 0x1d1c00286f70f26 0x23dc3af418f810e 0x9643c7825f052a)) (q (w 0x1d1c011877505c6 0x195c276820f010e 0x185c30885e911a6 0x1417482eb031e) (w 0x133c39684cb0f3e 0x16343d5418f8f36 0x169451d84230ebe 0x63c070878f0f16))) (q (q (w 0x132c267879f0e5a 0x1bdc17482e705ca 0x141dd879b0f26 0x187c44e8008831f) (w 0x1e4c37b81ff0397 0x7fe3af878f031e 0x1ad457d838108a9 0x1bdc3c982e5000e)) (q (w 0xdb2101c1d7031e 0xb1c09082379596 0x156c1f586d70aa6 0xb9c17282030f4e) (w 0x1e3c3c982e905c6 0x1e2c04387470122 0x8ca0ffc00503fe 0x1e3c0ff87ab0396)))) (q (q (q (w 0x75c16e818f0f26 0x196c30a80088397 0xba4175820f09da 0x160c78793000a) (w 0x166c16d85e502c1 0x185c00441ff8bd2 0x30f4070825f03fe 0x1dd437b80051162)) (q (w 0x1d1c0c587930046 0x63c0e5872d010e 0x1f5c022877c800b 0x1e0410b80648013) (w 0x4dc34181d3099e 0x1acc075875d0ef6 0x2dc00187450ef2 0x108c1c0884e80cb))) (q (q (w 0x123c124861303aa 0x21416a408787da 0x133c3c18781010e 0x3a43be8779042e) (w 0x1acc05b80030e8a 0x22a440040858ef6 0x2143ae80650426 0xc3a280e90ef6)) (q (w 0xe359817f016e 0x1e2415c83b50f0d 0x11ac1cb842105f2 0xf6c225870d0636) (w 0xfb44508529104a 0x203444e862b0ef2 0x20042ff85950ff2 0x143c0877b026e)))))) (q (q (q (q (q (w 0x2161618be280cb 0x25c04a8619027e 0x27dc4978788810f 0x1de43c384e307d6) (w 0x120c24784d50efa 0xa8c2668121062a 0x1ddc0fb81a50586 0x1dec0eb80350e8a)) (q (w 0x4fc161842c806b 0x21c3bb8035031a 0xb0c27740358dea 0x53e0a7845a810f) (w 0xc1a0c7c2c500b5 0x65441b41cb8a3a 0x7de0da8abe832b 0xa2c278899f1059))) (q (q (w 0x8ce4cf815c8407 0x2a1c124c3a7060d 0x6040e38537092a 0x91a12ac2250472) (w 0x27dc59b825100b2 0x95e002859b0b96 0x27ea140c1370465 0xa560028421083e)) (q (w 0x113c296829d8642 0x1f5c0aa863b0896 0x556291810b0fc2 0xa20a2c1d70289) (w 0xb6c2ef85b518d6 0xb7a153c1e503be 0x166c09089b5093a 0xb76315861b0c6a)))) (q (q (q (w 0x62c116825f03fd 0x1db410b8c630de6 0x13dc34a848085bf 0xaa415784fd05be) (w 0x186c31a85450a7e 0xb8e31688b90c56 0xb9627e800d0901 0x13dc22382a90a86)) (q (w 0xb8c31688b905ba 0xb7621180230ae2 0xe6414881d9016d 0x97c0fd819d039e) (w 0xb7c1578af115e6 0x914171846305ba 0x17a401185710846 0x2f420cec6350ad6))) (q (q (w 0x67422583e109e6 0x15c3da419d8846 0xf841fa8bd080af 0x7661f6844e839f) (w 0xa464fb812103ed 0xb6c47b8b43016d 0x14040832485bb 0xb7e157855c8103)) (q (w 0x14aa171c81f0be5 0x21fc03642e79042 0x5242c9406d9362 0x112c38682948293) (w 0xc6c406862b0a56 0x276441285950ff2 0xa72174c0fb13ee 0x14ac296844b0e1a))))) (q (q (q (q (w 0x16543fc880d0c56 0x158214ec15d104a 0x1455642eb800a 0xbd600285f085e3) (w 0x17d217bc00505f5 0x1445e42f9800a 0xbf600285f685f7 0x2cfa180c0050aad)) (q (w 0x1459d4303800a 0x2ce00280b2860b 0xae218cc0051639 0x1409242b9800a) (w 0xa6e002829a824b 0x99a192c00518f1 0x141c34267800a 0x4ee002813a8657))) (q (q (w 0x4e2123c005048d 0x144264139800a 0x3c600280f0865f 0x2c20cfc005033d) (w 0x1418f40b1800a 0xcee00283b6863f 0x1e2130c00504c1 0x141994079800a)) (q (w 0xd7600284a28667 0x13d2002c0050225 0x172c4e44113829e 0x53e27e8635067e) (w 0xce01d803306fd 0x12201dc28b0091 0x8c2b8435986b2 0xda662e8ba686c3)))) (q (q (q (w 0x1ec21b6c6790bb9 0x20144fb407780ee 0x16bc384438781f6 0x9ac00243998b3a) (w 0x85418082fa873f 0x2a1a10ac24d0a02 0xfd41df827b019a 0x22742b98600819b)) (q (w 0x30c31481890b2a 0x30f412c83bb01c2 0x3c009821f02c6 0xeea007c7bd0f96) (w 0x6dc244809511ce 0xeae0c58838874f 0x621d6c3a70199 0x33400783ad0002))) (q (q (w 0x962007c27b0f5a 0x8ae115845703c2 0x28ca1d6c26514ed 0xb6c3c443b591b6) (w 0x97c30b85e9050a 0xf3c3e58bf10e52 0x268c0fd83e10a1a 0x1eb418883070612)) (q (w 0xedc28e8a02876f 0xede3d68311060e 0x1c2c02080e113ad 0x68403e8b5b04de) (w 0x1f2c255839b06fe 0xedc23e84830782 0x236c51089a30fae 0xed623383b50f5a))))))) (q (q (q (q (q (q (w 0x72615881c90a89 0x2b41ee802100f1 0x160c2b486150222 0x860748a1b0b92) (w 0x444056801d0275 0x1084197407980b2 0x112c2278323003a 0x160c4378111021e)) (q (w 0x9344e680590b92 0x12056c0e91252 0x112c227801d026a 0x21bc088815d10b2) (w 0x7607485830ad2 0x4d421084e51371 0x16ec18082f70436 0xf0c06c85790af6))) (q (q (w 0x43c194801f015e 0x85412340af8222 0x4d401284210642 0x57442c844b089e) (w 0x15fc2c287f90c6a 0x2494296824f015e 0x2b400e866d0b92 0x2d7a012c3fd01d2)) (q (w 0x117400c40af836a 0x4ee176848481d3 0x174c14b81370f21 0x18dc07d82510b8a) (w 0x18640d5813b02fe 0x22b407482130032 0x70a09dc245111a 0x4ec02441c3851e)))) (q (q (q (w 0x1d2445581c28277 0xbbc17686190276 0x221431b413b8032 0x219c3d4888709fe) (w 0xe6c177861911b2 0x6bc326886d0f22 0x6fc09d80231112 0x6430c82ed1156)) (q (w 0x37c13c82428387 0x15bc1348794842b 0xd54443821512f6 0xbfc46c88670f52) (w 0x121c30c802305de 0xb0c15188830326 0x22ac0df821d0386 0x641768619035e))) (q (q (w 0xc9a0d7c13b0516 0x134c1bf41c3883a 0x21b210ac2ef05da 0x2eec4a4821b8ace) (w 0x152c1d0841d09fa 0x7a4445821512a2 0x22b40c9848503de 0x219c0df87a9058a)) (q (w 0xbb417781af11b2 0x64e09d86190032 0x1ea44a484ff0435 0x1864215808f11b2) (w 0x2bc5af888b0846 0x4ec00c82ed0c32 0x221c44081af115a 0xde01b80af8326))))) (q (q (q (q (w 0x4dc211887b11b9 0xdfc1c0888110da 0xe6c4de413b9116 0x220443681370846) (w 0x2234445813b00fa 0x543288887036a 0x18dc05782ef05da 0x5607480370032)) (q (w 0x92a01bc38114f1 0xb840f8825f02fe 0x254c14b82a90356 0x2be10985c90bae) (w 0x10742118a830ee5 0xb3c548855881d3 0x1dec09b875c8277 0x884112833e8327))) (q (q (w 0x8f4118833e835f 0x84c2118732837f 0xb3435886c9026e 0x13aa0f8c2a9057e) (w 0x79405b4215857e 0x276048809c8437 0x173c15884bd05ed 0xf8c1f482750b9a)) (q (w 0x9442f9844b0332 0x22e42b2862b188a 0x84c2c985950ff2 0xc6c01380ba8333) (w 0x3ec2288b7d089e 0x18540318b8100b2 0x84c50d85c910de 0xf7418d844e80c7)))) (q (q (q (w 0x2c621883250162 0x53e225814f0acd 0x69c199846d0b51 0x17cc2968323003e) (w 0x18ac3328111011a 0x185c45185850b96 0x9ac077807b134e 0x17a40a9854c80f7)) (q (w 0x113c40e863509fa 0x38406d8118811b 0x9ec1b18536834f 0xa4024878d0443) (w 0x280c2678056848f 0x2dc5e8823d07c2 0xf8419b8bd080af 0x122a020c6bd0082))) (q (q (w 0x18fa07bc91701ee 0xabc30e862101c2 0x79a11ec1370cfa 0x8c359823d0442) (w 0x108c35b8bd107c2 0x1ae41cd80410d7a 0x14da110c6a90d76 0xad45e883e1122e)) (q (w 0x1a9c30e81e70242 0x1ae41cd83270252 0x46402086bd0846 0x88635486bb0442) (w 0x73a102c9170409 0x127414d424b8442 0x174c45c83030392 0x266439d8593069e)))))) (q (q (q (q (q (w 0x1aa408c81371082 0x1ae41f483e30d7e 0xd9c12586af0846 0x88402086bb0d7a) (w 0x14dc0ac83268393 0x5662458225072a 0x108c1f086a90232 0x7240f381cf17a2)) (q (w 0x1af402086bb0442 0x3de07b848c8083 0xf845e883f50051 0x2220e4c04107da) (w 0x98c0bb408981ee 0xee40d2877d0dfe 0x3de3a787b107c2 0x2f441f083ed048d))) (q (q (w 0x2bb432441cf8082 0x6b40c587d10776 0xf8413d8b01106a 0x1ec43ca804117a2) (w 0x2bc4349843c835b 0xbd42b1862504da 0x1fe41a885df05fa 0x3ac2d288010c3a)) (q (w 0x177c0af828083cf 0x20040f387f90556 0x3ac3e6871b0efa 0x195c2b6415f8dfe) (w 0x2004411859304be 0x84c37f81370f62 0xf840af80230e9e 0xe6c1f383f117a2)))) (q (q (q (w 0x10437f80eb0f7e 0x6b20f3c1cf0f62 0x13542f041ad839e 0x1f441dd80b709d6) (w 0x25d41878467099e 0x6c21482fb0bde 0x4842328327070e 0x10dc36f82050586)) (q (w 0x2f441f083370fae 0xe6c1f383f10f9a 0x10437f80eb0f7e 0x1d3c0f387670f62) (w 0x22fa0d6c1cf035a 0x8940af85370462 0xf9c3b387b10772 0x7243df87b107e2))) (q (q (w 0x6b45e883e10082 0x6c265830e82bf 0x6d423285ef17ae 0x15c5c8891705f6) (w 0x185c485842907be 0x3dc0ac83950a6e 0x1f3424583f5044a 0x3ac1f383f10f7e)) (q (w 0x1f5c3d880410dfe 0xf845e8815f0112 0x14da020c1ad0392 0x18202bc917164e) (w 0x23ba044c38708de 0x15a07bc1b50c06 0xd5c17841598242 0x6b630087c882bf))))) (q (q (q (q (w 0x72602483591609 0x73e3de8bfd0cd1 0x2441a981c90db5 0x1ebc3d880490df6) (w 0x1edc12e821683cf 0xaa427e80d5192a 0x1b6c2128b0b1036 0x79c04880e10392)) (q (w 0x9c402487af039e 0x1eec3d880230ef2 0x83c27e8a3e8393 0x1644374886b14be) (w 0x16e44018121083a 0x166c4c886570c26 0x1c2430b861101d6 0x7243ea87c904a6))) (q (q (w 0xe6c2ba41cf8082 0x166c2c2819e83cf 0x18d409982058bd2 0x85a110c1d9104a) (w 0xe143e283091156 0x291c45184c107ba 0x1d9411083810ec6 0x79c38c87c10dfa)) (q (w 0x1d72118c36104e2 0x91e37a806580ca 0x116411084c102ad 0x1c643e086fd0eca) (w 0x8c4123827103ce 0xe0436741578046 0x18040ea889f1146 0x1f2a0eac2710082)))) (q (q (q (w 0x9c40ea876508f6 0xd8403242318082 0x1040ab82310dea 0xfbc24240658046) (w 0xf64184849b070a 0x119c1ae841d14da 0xe6c01186f50dda 0x130422241578dfa)) (q (w 0x55c1dd860f10ce 0x1c2a0abc0230dea 0x1bd4138815708f6 0x194075802318c6) (w 0x19602081c9039e 0xdcc1c88b610419 0x63c2608a4706ee 0xc2430b807482af))) (q (q (w 0x85c0c588ab03fe 0x1040ab83850f8a 0x163444840758046 0x1d41dd84590f86) (w 0x10413881e70dfa 0x2dc1dd858c80eb 0x1d444b83610bfe 0x73c02081c90046)) (q (w 0x1e44c8407580ca 0x19bc2cd8585025a 0x1bf43e5897913d6 0x10413881d50e32) (w 0x1dec03f8788831f 0x7240118075031e 0x19414581cf0082 0x85c57e85a680eb))))))))) (q (q (q (q (q (q (q (q (w 0x244145870507de 0x19542bb881a83ab 0x1bd413881d502ae 0x8c03a80e101d6) (w 0x1940e780410392 0x4d4102861680cb 0x3ac1e3827107b6 0x1efc37f877d0736)) (q (w 0x73c032871b0f9a 0x19602081c90046 0x11410781d30159 0x2004090877110d6) (w 0x166c374859113ee 0x3bc30b838b0c26 0x1c8c3ac82530e12 0xa402087c90fbe))) (q (q (w 0xe043b1407580ca 0x2b662282210b6a 0xc241ba827d0825 0x55c1c28459143a) (w 0x1bf43a680ad0eca 0xa40f387190f82 0xa2c0c740ad85a6 0x1040bd80ad0462)) (q (w 0x1d0a056c1190052 0x184c09b84230abe 0x74c378874d078e 0x63e08c802904d6) (w 0x118401887110049 0xf1c2d18411026e 0xc61cd86130b72 0x15f40ec835700c5)))) (q (q (q (w 0x1d9462285c910de 0xc438c87c10e9a 0x1bcc22486008063 0xc601886f10dfa) (w 0x1d143bf85b90049 0x18e37a877b0e26 0x72639287e10049 0x73e2dc889f0eb6)) (q (w 0x10d44fb8079166d 0x19bc40d859b0b0a 0x1d343e5897909fe 0x73203cc1cf0e32) (w 0x1e437886fd0caa 0xc41458063008a 0x10408c80ad031e 0xc603a80650052))) (q (q (w 0x15fc2cd819f0011 0x204430b87670bbe 0x1dc1b78137026a 0xf1c0e6811904d6) (w 0x1bfc3ea874f0736 0xc438d87cd0f7e 0x2603280290082 0x13a2018c2cb00b5)) (q (w 0x1054386405b858e 0xaac419810e80c7 0x8642bd829301b2 0xd5c2dd82f705fa) (w 0x112c1998397073a 0x2274315831b07b6 0x26cc41285d30b02 0x4dc2c985950ff2))))) (q (q (q (q (w 0x1f7c12287711006 0xd4c01187870e46 0x19638487c901d6 0x111c15482e51565) (w 0x4fc27487f5120a 0x19405c809100b6 0x1c2407583530dd2 0x1963e487a90f76)) (q (w 0xd8437a80eb048d 0x88203ac0490046 0x1c7c3ed8801006e 0x1de1388217022a) (w 0x8b406d800d037d 0x1db4075807680f3 0x10403c8217022a 0x36624f80ad8092))) (q (q (w 0x127c3e28079042d 0x17a450840d981b2 0x230c0ec82a90c6a 0x13045238381071a) (w 0x155453c410f84e2 0x7364008137031f 0x43c307840b01d6 0x43c22c41cf8092)) (q (w 0x10402480d9039e 0x20341ba89ac81b3 0x18d431783c10bd2 0x9c4134870d090e) (w 0x3cc0c78188839f 0x1045ef80eb039e 0x11ac45b41898092 0x1dcc134870d031f)))) (q (q (q (w 0x7342d042058ed6 0x8161388049040a 0x12407585a118c5 0x8140c480ac8433) (w 0x19403a80d90432 0x12056c0410012 0x4cc09683dd004e 0xde453c88a30b02)) (q (w 0xe042ef85e31616 0x1f2c1108af1055e 0x1c643e086fd0eca 0x9c406c8219015a) (w 0x104032804900ea 0xe5424040058012 0x4a440d89b909fa 0x108c58540ad884a))) (q (q (w 0x16c27487bd0552 0x1bec13880ad0db6 0xbcc01187790f5e 0x9c40a840ad8172) (w 0x2c2c15481e081b3 0x1b2c087842503aa 0x4b606c809100b6 0x27ac15484e90d95)) (q (w 0x4b42bb870b1616 0xbcc13880d90dfa 0x2b604880ad0172 0x2dc08981b50bfd) (w 0x2b444b80d706c2 0x240328023000a 0x25841e040058082 0x22842ca8309101a)))))) (q (q (q (q (q (w 0x19607581371002 0x9c43d880ad8dfe 0x1efc011877d0faa 0x20042a088a08227) (w 0x1f3c37f80eb026e 0x1e4484412d8f62 0x1043b3812d0226 0x1df43ea82710012)) (q (w 0x44e00287bf0046 0x2408980d90dfd 0x143be87d50f62 0xd0450e40058046) (w 0x11cc13f87e681b3 0x2764341830902fe 0x44e3e48709026e 0x1a2c0bf81fb174d))) (q (q (w 0x7409b85e70d06 0x44c3f682170e12 0x1c8c3ac877101de 0x2402087c90fbe) (w 0x44e002817b0052 0x1bcc0a8c1430049 0x1d0c38887690746 0x43c0e6870a8313)) (q (w 0x786014818900c6 0x45c2c0802d073d 0x178c5858133049e 0xabc4fb85b51146) (w 0x1f2c53c876315e2 0x1d94110810f0702 0x1c643e086fd0e9a 0xa4089811903c2)))) (q (q (q (w 0x786002817b0082 0x4ec108803f13c1 0x10942fe403f8082 0x1dc385803f0d96) (w 0x10240c48063039a 0x104014811308ba 0x46400481e102f6 0xe7c585403f800a)) (q (w 0x178c016828d0b02 0x594127824d022e 0x27dc2da88a30266 0x8841c08a790ec6) (w 0x1f0437e874d0eca 0x10408c803f0e32 0x44c002817b0052 0x18ac1ca850e807f))) (q (q (w 0x153a03bc44b029e 0x10742c882cd0a06 0x1fe4374862b0896 0x1f2424c880106a6) (w 0x1e1c3b880ef0e12 0x6c2089c0290eb2 0xbe415c864108d6 0x112c38683970842)) (q (w 0x2274315831b07b6 0x1fe44d98825101a 0x1bc440081370b2a 0x9cc3a8874d0e86) (w 0x14f43a941b184d6 0x4dc03285951366 0x1d343a186f11002 0x203407c40658362))))) (q (q (q (q (w 0x200409b8595053a 0x11ac2398926839b 0x1c0c0eb807b03c3 0x7343808bdf022a) (w 0xa403281b10312 0x112c00f839e80f7 0x172c3158111049e 0x185c45181330b0a)) (q (w 0x7e08b89d915f6 0xc2406c81e10f85 0x1f0437e8765003e 0x6c4032807b0e32) (w 0x19601480410232 0x3e44bb83230529 0x1994088844b0e1a 0x185c45185850c56))) (q (q (w 0x1ee0778117134e 0x2402080650225 0x1642032c03f000a 0x18ac225841d0422) (w 0x20041a987f90dd2 0x3e63e487710e12 0x2094103880d01a1 0x200409b82170b2a)) (q (w 0x1d0c3a286f10eaa 0x14142bb40d18e9a 0x6c40c481cd0dea 0x2e9a088c41d0052) (w 0x2874282815b08ee 0x7c10b8309040e 0x1dec3b287c508b2 0x44438c87c10dfa)))) (q (q (q (w 0x6c40688077083a 0x24020811901f2 0x19401f80050052 0x93c0ee80b6803f) (w 0x179c2e4868b11ee 0x1c8c3ac8709003a 0x5ec3d487c90fbe 0x1c340c78752807f)) (q (w 0x43c3ad81cf04d2 0x552032c0290e9a 0x179c406886f0e1a 0x1c7401240d18bc6) (w 0x45426783530fb2 0x43c0684025816e 0x364012880b11ee 0xa2c014807b0612))) (q (q (w 0x24941ca80c681f3 0x5dc30b866f14c2 0x1f2c4f58021041e 0x3e438c86fd021e) (w 0x10408c803f00ca 0x7c14580290012 0x2f4a010c00502f6 0x1724345824f03f6)) (q (w 0x85c00e80c90bce 0x1c8c3ac87ed0e12 0x5ec02087c90fbe 0x96c0a5403f8232) (w 0x25c0c68315007a 0xf616384fb0376 0x1a2c24381fb1719 0xf43ad80d104d2))))))) (q (q (q (q (q (q (w 0x132c10b86d10ea6 0x1d34378875506a6 0x240bd80410e92 0x8401f81050232) (w 0x51a032c005003e 0x2da063ca79007a 0x291c06389f70b7a 0x129c1c0840f14f2)) (q (w 0xbcc212841d011a 0xa403d8309143a 0x3260e4870a818f 0x103c3078a7913ed) (w 0x23425380c70702 0xa2c21184250192 0x31e0148077083a 0xcac07880270249))) (q (q (w 0x1b7453c831b162a 0x29b401e8381022e 0x1f0438c841d011a 0xdc4fb408d8f22) (w 0x242c0808121104a 0x1f1422c8217011a 0x1dc06387910dfa 0x464082803f00ca)) (q (w 0x7c01480090082 0x86010800502f6 0x95a01bc55f0e89 0x45c05b802703ca) (w 0x166c4518291166e 0x1c2438686350c56 0x1e1c07780450fea 0xfe14580290eb2)))) (q (q (q (w 0x5a40908b45130d 0x1b444c88161057e 0x1bc431a83530b36 0x1d1401b870d0232) (w 0x7c00280290082 0x54437a40658042 0x9ac389877f01ae 0x144409f816c811b)) (q (w 0x23425080970126 0x94405811b0856 0xa4077828b0082 0x1ec18480d904d6) (w 0xfc03280ef04d6 0x1401480090082 0x85a012c021003e 0x1d143aa8037011e))) (q (q (w 0x85c04787f4806f 0xfe3c387ed008a 0x109404680450191 0xfc13580770846) (w 0x104012803701de 0xa2c00280290012 0x5b2012c021003e 0x12841038093042a)) (q (w 0x1f0c01bc4cf016e 0x42201fc00905aa 0x85c4858207057a 0xfc3e2845900ee) (w 0x1dec13580ef008a 0x943c887c90e9a 0x24020801f0042 0x4b200fc0050052))))) (q (q (q (q (w 0xa43df8767015a 0x1f5a010c74f04d6 0x1b7c15489350376 0x43422f8a790cce) (w 0x1df437f8801026e 0x1d9c0108909009e 0x9ac07787bf0f2a 0xa42010c0290e9e)) (q (w 0x133c05b88f70ff6 0xa437f82d50f9e 0x1f3a012c74f0f2a 0x943be82d5006e) (w 0xddc2d88a1c804b 0x1a0c53c830902fe 0x1b7c47d8a2b13b2 0x1bfc077826b0f7e))) (q (q (w 0x6342d88a78806f 0x27dc4fc8097062a 0xdc080812108ca 0x1f44027877d0dfe) (w 0x9ac01080251212 0x7c3ca87d50e9e 0x1401480090082 0xb1c0488236800b)) (q (w 0x57440081210d62 0x18040bd86170b36 0x1ae436386b703ce 0x1402083530d4e) (w 0x108458382b88013 0xe041ed844b072e 0x203444e862b0636 0x16543fc88a1104a)))) (q (q (q (w 0x7e29d8801026e 0xb9a010c09100b5 0x83c259824d09fa 0xa74090886b054a) (w 0xb1c01086af03a6 0x1afc004801f0d62 0x1acc35c86c70d6e 0x10435d83530d4e)) (q (w 0x8ac0bd4009800a 0x157416e82a904be 0x9c3588301060a 0x20041ee81350262) (w 0x228c45c815d02c2 0x18ac31685e90b36 0x108c38686130c6a 0x1afc02080090d92))) (q (q (w 0x1acc35c86b70d56 0xfda004c0050d76 0x1ac409b89b9083a 0x1435c839b0082) (w 0x38412f82591862 0x8608c80050d52 0x1a9c40e843f00b9 0x291c1988381126a)) (q (w 0x840ab84c10d62 0x1b1c35b80410736 0x8600286b30d72 0x38412f873104b1) (w 0x230a012c0050232 0xe041c6844f1062 0x8401284c1148e 0x1435986c70082)))))) (q (q (q (q (q (w 0x2cc53987288043 0x228c211839b09fe 0xde386862b1222 0x111c05c8091027d) (w 0x18c4f586b10d4e 0x843648037004a 0x1af400480e10232 0x1b1c35c86ab0082)) (q (w 0x1aec35486b30932 0xeb41ed4009800a 0x864068565113a 0x2f42c940258b2a) (w 0x210409b801f008e 0x10435d86a90232 0x8c35786c70d72 0x2402286b10d7a))) (q (q (w 0x1aac01b401f800a 0x7c36484990d8e 0x1aec35c80410d7a 0x7dc10d403f800a) (w 0x9c09086b104ae 0x5840ae880107ba 0x18d4315859b1146 0x46401f80278e1a)) (q (w 0x1b2435e86bb0d52 0x2401186af003e 0x2600286b90082 0x85c36083f71879) (w 0x97c0bd841d0996 0x1b1c02081e70c26 0x1af400486c30d72 0x1b0200fc0050d76)))) (q (q (q (w 0x7c2658217034e 0x1400486b30d86 0x1c341a1862c803f 0x1aec1cd803f8846) (w 0x2436186b90082 0x1af400286c709fe 0x7e002801f0d92 0x4140e6803d0d61)) (q (w 0xd4c353807903a6 0x7c36386b70082 0x85c35486bb0d7a 0x2436184cb0d82) (w 0x5ac458403d800a 0x1b0401e80e10232 0x2436184cb042e 0x1a2a01ec01f000a))) (q (q (w 0x67435781d303b6 0x17a42cd85cb0d82 0x1aa438686350996 0x1b0c35c80410d76) (w 0x1b2400f86b30012 0x1435e8005007a 0x97c0f888cc803f 0x181c1c58a1d0d4e)) (q (w 0x81c65a86bb0d7a 0x10426582170d82 0x1abc36186c70d72 0x4643548009070a) (w 0xf600f8023000a 0x1ac4170825f0399 0xf43638045059a 0x1a9c08c8217040e))))) (q (q (q (q (w 0x1aa402086bd0716 0x2436186bb0d72 0x1400f80230d5e 0x18d433986b0807b) (w 0xf4364870d011e 0x1aec35e86a90232 0x243618041042e 0x1600f8023000a)) (q (w 0xb3c0b74009819a 0x7e002851b0016 0xf63b2807f0ee5 0x11e06d80c51879) (w 0xabc255881910d1 0xed426d86ad0622 0xf3c5f3838f080e 0x2fc41b881fb041a))) (q (q (w 0x1446c848f08fe 0x1413d8001008e 0x13540f484b480b7 0x2c4186831880bb) (w 0x14c44e862b07ba 0x1402085950ff2 0x204053869680a7 0x1963e087190702)) (q (w 0xbac13383250ab9 0xc2c18685e91172 0x76457d86350c5a 0x8cc099805300ca) (w 0x1740f181ab03de 0xf3c1e8824305a2 0x301c18383af1602 0x402480eb092a)))) (q (q (q (w 0x3c1578a7504f6 0x1e443e08719000a 0x1374104817280a7 0x2a40d1821f00a6) (w 0xe943c887c31102 0x9ec03a8001001e 0x124075803d000a 0x16c1d383bb0082)) (q (w 0x9ec00f8041007a 0x1240758075000a 0x3c11d80b6801f 0x10400f803d00b6) (w 0x9ec03a804901d6 0x16e422c400f800a 0x2c167848f0866 0x9ec020851b15ea))) (q (q (w 0x85c038401f800a 0xf92029c467008e 0xf40298459074a 0x10413d800f003e) (w 0x14000804901d6 0x1efc05a8766801f 0x3ac020800f17f2 0x67a007c0090092)) (q (w 0x16141318991026a 0x1c443b485e90b36 0x215430b87430eba 0x67a00fc0eb0c02) (w 0x4cc2c185690bbe 0x31144e685c90b6a 0x1d343b282630426 0x7c38c87c10ef6)))))))) (q (q (q (q (q (w 0x7ec409401f81d6 0x6fc2f383c505b6 0x13cc5f8801d17ce 0x1d74388876904c6) (w 0x117402087430ece 0x1b82029c005044a 0x83c23b82970356 0x6bc160833f0a6a)) (q (w 0x22741ed8395037e 0x20042c985950ba6 0x3ac0208053026e 0x14112845d0092) (w 0x4c0e081f880a7 0x6fc1ca8a8707b6 0x1d3413184f317e2 0x89407580530ef6))) (q (q (w 0x124007801f0086 0x275a029c0050082 0x98c0df82a7072a 0x85c3aa878317e2) (w 0x3ac0218053016e 0x124007801f044a 0x7fa029c0050082 0x18d42e4805b92ce)) (q (w 0x3a4131844b003a 0x102c3ae87110ed2 0x12407587430ece 0x176123877c803b) (w 0x14dc1078cb301b9 0xf6c1ca81bf067e 0x8940208565113a 0x200400e4065800a)))) (q (q (q (w 0x67a00ec04901d6 0x1d943f181650106 0x16438c87c10e9a 0x16607581611322) (w 0x200400e817d0e85 0x178c2ca816100b2 0x3ac029805d00ca 0x104024800f003e)) (q (w 0x167c1b18bf0801f 0x76002827b1862 0x6d42448c2910d9 0x9ec3da84cf016e) (w 0x1f4200fc001192a 0x18a421984590b72 0x211408180c30452 0x10413d821d04b2))) (q (q (w 0x7c1dd80050002 0x184a029c0050776 0x1f0c1a280598b12 0x133c53a879d0f9e) (w 0x14c02ec0b703a2 0x14020801f01d6 0x7e007801d0776 0x177c2948587101d)) (q (w 0xa442ca87f9113a 0x1402080f701ba 0x7c62d8029001e 0x2fc4025837080a7) (w 0xf4411180ce8097 0x2d3c00a83a9080e 0x1c60028abf00ae 0x2284184848f03f9))))) (q (q (q (w 0xe1435680710242 0xa4002804100a6 0x10e400f810518b6 0x12b45104071801e) (w 0x120c02583751722 0x1d6002848f0926 0x80463387370d2d 0xc36681fb03be)) (q (w 0x25d406e807502fe 0x14020848f189a 0x2dc00f8029001e 0x7c0028c4d070a) (w 0x2be41f2400380e2 0x1f44309841d0846 0x14020805308b2 0x7c62d8029001e))) (q (w 0xc1dd805d0006 0x316c01480050082 0x8d429a4003803e 0x48402b8917078a) (w 0xf6c30b859b1322 0x104112848b072a 0x2462d8029000a 0xfc003001e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16711606407),(1,864774699056619545),(2,2031768),(3,1425561),(4,12282167410),(5,9335174031757284933784),(6,1728663),(7,864793393237319705),(10,94018043199622),(14,127006143864984),(15,1040437077239652377),(16,1042382087327481035551121268758),(17,1581239),(18,710614156798999121878155976726),(19,2620544473277936018738233364126622818819571734),(20,1491030),(21,1121530462466408600),(24,139103993077936),(25,114362766647431),(26,571996911774500810861650526272),(27,2535600816706494325583344736854050),(28,14161649810),(29,704571),(30,623977999093631773307184824342),(31,309520072913346968416594624594),(32,1245273),(33,136904970133618),(34,16980123835),(35,8523224525002308255878),(36,1523798),(37,1121523314231541912),(38,846779546229506194),(39,128655813894240),(40,100615582826610),(42,11806781000567619272760),(44,5111736707298673108371983982845974),(45,1072149772228812642387820273686),(48,2332739577330310856679650824142879),(49,37782510941183410327478328),(50,1042400524811406313690853744662),(51,1116995523670524024),(52,139104932790455),(53,1058470169058599051),(54,2398342469450127876118),(55,100615112966208),(57,138555109113945),(60,127005875363954),(66,102814874550419),(67,102814874550386),(68,1282437145754741668977888429077720855931510810),(69,1135012671697158205),(71,8633945524040234934363),(76,1121524965579432110),(77,477898052143236709364611104790),(78,128655142805639),(79,1098999817731268722),(80,100061598179351),(82,9187532497134846009478),(85,1058448728514551943),(87,1059735010793124028277760385050),(89,2332739578539458082276755523690530),(91,1425454),(93,2028471242300489109506482273075206),(96,129758144094347),(102,16711606386),(105,16980582430),(106,139104597401788),(107,105563586183232),(109,127005875363990),(110,14564114486),(113,127248039242166956353658935),(115,128655075106870),(121,1135009369000501275),(123,1121525514328563887),(131,1098981675721973874),(134,26296534919090934823247901),(140,12215058455),(141,1035930730847658123),(142,1121502421831860254),(145,102265050619931),(147,136901747777566),(149,16712040649),(156,143611321533501596293037899782),(157,139101644275869),(162,9298280509520709828655),(164,86745039725303814443991066),(166,37782289463144991978414102),(167,34894689343195732318635864546532057110),(169,1441255792728088631),(172,136903694704667),(175,307039356319764441765715181596),(177,12282175635),(181,12282388594),(186,136355147202680),(190,11806699869247094595599),(192,16712007869),(193,4612095881731566329887),(194,136904701386927),(195,11807055747080574738487),(201,864793387331739675),(202,71032878246906568029356166),(203,8486524694388450672815),(204,26217079572744485360425486128742550890240347930646),(205,139104932823197),(208,1121523864255873177),(210,12550824050),(212,136904768495730),(214,103372307702606537484328982),(220,36573585126071831024336951),(222,134155586969714),(223,14094377074),(225,8153870753227769856022),(226,16443170982),(227,14094409842),(229,1121531011081502914),(230,2454453841690618017425673590923286),(234,1053945129424044062),(241,1058470169058599082),(243,42039289823015535177171099898522042390),(246,8523418193530180657295),(249,1072108970797933207916078424086),(250,1058452027854946479),(257,5755654399413434179606),(264,139102986150002),(267,1425515),(274,16712114290),(275,16443416690),(279,136345482371159),(286,453123836704922919987776544799),(288,12550643859),(292,7785444843393597464690),(298,1121508470421954674),(304,7869884441453394024628792597020689),(311,136904768413846),(315,36573585103544484756668438),(328,86446866914429972905386015),(332,1058466870925951030),(334,20106885878558996534003890481451450390),(335,138544975421470),(336,16980549746),(345,15237960912789815353375),(349,16711819465),(367,7870515857365382719099762832269346),(369,1292599620019126359),(372,164715609117155299606560010449384571658266),(384,1751918947952836614),(393,53499579640864965908766779),(395,69520909383212929630978182),(398,103670001262959567227592760),(399,386577386038335467288713041540026365878298),(403,3394610782210705539094),(406,8744806156107557232810),(408,3579078226249758760989),(409,14315123814493904920648),(413,5821299173575732107058574642094106),(415,134154512908402),(416,129208120270962),(417,1032479775976032704315389599826),(418,1139547610694648002),(421,128656552321162),(422,16376160370),(429,455617246170867498827846647839),(431,1288131758478581774),(432,15503646784),(434,9298212955529789431953),(436,1053944579198673031),(437,1040450825162916016),(438,8486524705383231389871),(440,136904701575352),(444,2398346976348290105366),(449,1032479775902164654429017956383),(450,15705333875),(453,29319808829440772280672285),(457,12685074598),(460,74960485185537028854874142),(464,16980476089),(465,837755300718526519),(466,309519770017737215012013072406),(467,1058446529491198067),(469,136904701305007),(472,12987070844371909402653),(476,136903694753906),(477,15436898419),(478,574474000631317234551666983027),(486,1044956624149086402),(489,34760011924706101771714630),(490,100617059246215),(491,139104932790425),(498,138554170458236),(503,128655142739998),(507,16980345011),(508,1135043461244567728),(511,138546787590233),(517,128658297012282),(518,136904365793394),(521,12618392664777339625542),(523,9150449853955188408377),(531,873798944769122442),(533,15168135282),(535,102816619372694),(537,128658296766492),(541,824242854582894678),(556,15705358426),(558,1597554),(562,842259452384034912),(564,124829265630550321422589974),(572,614076294787898632880335282234),(580,129207784300683),(581,136903292051570),(587,124257096056946),(596,15168151666),(603,106115422871705),(607,136351924822074),(610,1035927976699158551),(612,136349911810141),(614,58639839069350577887559794),(616,213862125977646),(631,103366643630194),(632,10469466139),(633,136904701575282),(636,134155587002482),(643,102816753614962),(644,1139531664621789354),(645,309519467786282299260091490318),(650,136903694426226),(651,129208120131698),(652,1121523313761779887),(655,37782326473739374294351901),(656,3549773284930045095105665733976090),(660,12618437700773613142038),(663,194075681103928),(664,4612208489316584456252),(680,76473192157747074961719434),(684,1139531665427153084),(685,36574249231378683204780061),(699,16912195614),(702,129662902481831927279706167),(709,3416349),(710,1139539913509134511),(711,127005405601927),(712,138555109081181),(716,1544803396027375664),(717,3547423),(718,1116998272918429726),(723,6457108103609828458526),(725,842273747042017419),(730,3383607),(732,34760196392146838866862102),(735,1950106471098474522),(736,100617260572822),(737,9150404801458388541468),(741,3547447),(746,34760011924706101771681818),(748,15237573608169932406810),(749,1135035756072149085),(750,15705358563),(752,1062978719843836079),(756,3547457),(761,1585333595798208599),(767,128658297061440),(768,12618090910408166268950),(769,134705946517679),(771,136352797950119),(773,1042415336882693115867868577814),(774,9187537021627945992345),(775,15705358366),(777,34760196396652087829258262),(780,124804368777350),(781,3383643),(793,14564352155),(795,80273610948638),(807,1116972981198831736),(808,1053968766440915078),(810,1135043453391888414),(814,11806479223652350386231),(834,14832705692),(836,71334298022519443156566081),(840,7158178969948368552070),(854,136904701657289),(881,106115489980569),(902,1585335794821455960),(933,846779546229506199),(972,623979814954053745647871672346),(1000,15705358432),(1019,102815746982023),(1020,3383583),(1021,2629919),(1023,1116998272918749241),(1028,157784281120816),(1030,3449209),(1031,11806974655902626881592),(1034,837722313356206107),(1040,3088695),(1043,309514329630174494103362068497),(1047,15839617219),(1051,1058448728514674830),(1053,828762948495417479),(1054,139104932823228),(1056,10551947485560669921311),(1057,1035927981665894553),(1059,139104932790464),(1066,34759975017706603835285526),(1067,96218677125259),(1069,4611978784841981575194),(1072,139103993397456),(1073,1044962122311065775),(1075,139103993348298),(1079,3514721),(1090,37783211917454912755327005),(1091,1134987379708313724),(1100,2810167),(1102,3449175),(1104,3247018808625449877526),(1105,3383639),(1109,1040455772025577647),(1110,819735405792378934),(1113,136351656386614),(1116,3416445),(1126,106115490054319),(1127,16979525662),(1129,3416411),(1132,16711999683),(1133,1135044010932404326),(1139,1040432130981970062),(1140,1035891143059628115),(1145,842269348726947979),(1146,15503745190),(1149,85768349671451),(1151,136355281420464),(1154,1135043453593067613),(1157,16912711773),(1178,14228791490),(1205,15503999177),(1207,1117022465396703432),(1220,3579082731499056414794),(1228,3394610777814538117142),(1239,16443203754),(1243,190771777732696),(1244,3579082731499056414746),(1245,35063091961364546388115530),(1247,9335174018565091754189),(1259,3247018815222519611406),(1260,3247018808627060531226),(1262,4612208495364301086808),(1275,1288077325875011610),(1276,127008761045127),(1286,12765561280205473407007),(1296,136905037242576),(1299,57128644878783260614418486),(1301,10551947485560401289245),(1302,37782510941183410327478320),(1309,34760011924705551143452694),(1314,175933739245628),(1315,8707800018039761018936),(1318,846779546028187787),(1328,12618009843415447429145),(1338,15772434637),(1344,12765709898993713274909),(1345,16980467932),(1347,14564352146),(1349,4612122915974116933661),(1352,1139532215182966941),(1353,1058448728716075162),(1375,12550750362),(1376,3579082725447916797974),(1384,1135035764461666505),(1390,139104597278925),(1396,1121515617918664857),(1397,16711999704),(1402,139104932921527),(1403,139104597278907),(1415,75264155229776005848113211),(1419,1121530462130856089),(1445,1139539912905294018),(1447,102816082509963),(1460,127008157278374),(1464,11437499272096421175334),(1468,136904701657254),(1470,12617969311018801094687),(1474,34760196396652087829258266),(1480,12550873258),(1483,138548934877277),(1484,837755298839748666),(1485,6715317457704702402614),(1487,9297978721614351261750),(1489,1058470170803527855),(1491,1053944579198673062),(1499,16443203723),(1523,14564303000),(1528,136905574113464),(1547,9150404784419448447030),(1570,11437499272096421175318),(1572,139100771729562),(1574,1121523315976356014),(1607,96768768688267),(1609,9298212982471246872743),(1610,15705358422),(1622,15772262570),(1626,1040455770549117094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076497 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1774549863301ed 0x3c0d2848b081a 0x14e00f80050006 0xe542f1817d13ad) (w 0x2424580650ea6 0x1ed407580050082 0x133c3c080b7099e 0x3c00f8053016e)) (q (w 0x34c2bb40038006 0x1bfc37682170166 0x413d8046801f 0x49c62286f28003) (w 0x298430986170b96 0x4378811904c6 0xe6c37f8467001e 0x10437a86fd0df6))) (q (q (w 0x1bca007c003000a 0x22e45d1830105be 0x3b419e805f0bd2 0x26e431a862d01ca) (w 0x15dc38686131312 0x133c05b80d30e16 0x1bd4381839b0c1e 0x1bfc37d87010dda)) (q (w 0x10400783bb0dfa 0x952007c003000a 0x20f4112834d15ba 0x35411c802a803f) (w 0x7e0028225003e 0x46438680650c5d 0x10406980090e16 0x1bf437d80050dfe)))) (q (q (q (w 0xe00186f5001e 0xa1428d82cb0015 0xf43b3400b800a 0x1bfc14f8612801f) (w 0x12ac01981908057 0x26415d812b16d2 0x14640258371189a 0xc00282850046)) (q (w 0x1f3c02c87c28067 0x3742be80ae807b 0x242c007853709e2 0x81c16482bd047e) (w 0xa140148041119a 0x8c08c800b000a 0x46401e84cf016e 0x2c01180290082))) (q (q (w 0x1daa01ec0330006 0x1f3c3e1869d104e 0x2dc26781450e06 0xb84466848b0416) (w 0xcd42038255078a 0xa140058be7069a 0x1041dc82250352 0xc01980050046)) (q (w 0x60c3644003807a 0x7457a80b70d62 0x1aec35480050002 0x20f436440018006) (w 0x464309841d0846 0x1ae400281810002 0x123c02080030d76 0xc35986bd000a))))) (q (q (q (q (w 0x38413781188003 0x2e8c358401d800a 0x26244dc833d026e 0x108c1a286c88067) (w 0x2dc361803314ea 0x1adc00284cf0996 0x1aec1cd86a90d7a 0x1b041dd80410d72)) (q (w 0xdfa000c0030002 0x24d403e834b0622 0xf144eb8013080e 0x2f9c0df8395150e) (w 0x10c279801d17e2 0x1adc02086a9044a 0x123c00080030d72 0x7c3644005800a))) (q (q (w 0x46426586c3004e 0x1af402080090d5e 0x1436086bb0002 0x600186a90d72) (w 0x108c35880450d91 0x1aec35c861310aa 0x1af402086a90232 0x1600080230006)) (q (w 0x85c420808f0d61 0x9c31a86c30b36 0x46400586c90e1a 0x1abc35e80410d52) (w 0x1435c80010046 0xa42000c0030d76 0x20543df4003804a 0x263fd880e800b)))) (q (q (q (w 0x10ba005c5df030d 0x4e00080490876 0x23d400ec3a7084d 0x7e00080070316) (w 0x152c02484bf001d 0x7141c980e111e6 0xdf426a80db084e 0xe1443188ab196a)) (q (w 0x1c0c588f5003e 0x79c3b9401f8002 0x105c3a1803701f6 0x12fc3b8875d0e22) (w 0xa62012c0290eca 0x1c3c0598037083a 0x9e1f584990e9a 0x14a2001c0fb0005))) (q (q (w 0xa440018595113a 0x14243ad400381f6 0x2cc01b841d144e 0xfac001874d0e1e) (w 0x126401281b500ce 0xa42338001000e 0x79c0074025803e 0x1d7420b874301f6)) (q (w 0xa43b284bf0ee2 0x4f42648326801f 0x4a419340338242 0x21462486e9120a) (w 0x19c34882230066 0xfac07d839b0f52 0x400388b3045e 0x2e6c4dc40338052)))))) (q (q (q (q (q (w 0x88c6248121027a 0x215c5268170807b 0xb1401e88ad0d22 0xe144fc800f0066) (w 0x1d240008007004a 0x7c014874d0736 0xfe60b803e807b 0xe6c01f803d0eb5)) (q (w 0xcc014874d0eaa 0x941c289f9001e 0xf600f8001000e 0x8644e80210359) (w 0x10745a78551157d 0x18bc0ae844b0242 0x14a2020c2c50b2a 0x52010c89d0042))) (q (q (w 0x1044858abf010a 0x4845a7862f0896 0x4003859502ba 0xf407d80210087) (w 0xe144fc80290066 0x3c0008007004a 0x74000401f803e 0x1ca012c18b11ea)) (q (w 0xe4c0d5854b10b6 0xdf40fd88e7038a 0x218c4558cb509aa 0x62c1b08025070a) (w 0x8bc09b8001000e 0x16643e540338076 0x152c42a803d87ba 0x36c0e2839301c2)))) (q (q (q (w 0x32d426a830903f6 0x941c288631156 0xd84019818b0076 0xc9a012c001000e) (w 0xe6c09b87df0666 0x8bc1f583e901f6 0x1d62019c03b1166 0x61c3e54027804e)) (q (w 0x1f243bd85e30cba 0xec07d88550042 0x13440198027008f 0x400381d70932) (w 0x7c012803b08ce 0x21043058594804f 0x8bc07d82130736 0x1d6a019c03b1166))) (q (q (w 0xcc401f86d10276 0x1d343a487550736 0x15409d87ca807f 0x1e442f182650cba) (w 0x215401087c90ef6 0xec145803f01f6 0x9c1c2803312d6 0x18200fc01f004a)) (q (w 0xcc109839b08a6 0x1c0eb88b3045e 0x72010c03b0002 0x7600080070f2a) (w 0x1d9c002885b0fad 0x7141c981b30a96 0x239c26a81ab084e 0x22ac65a837d03f6))))) (q (q (q (q (w 0x62c00e838510c6 0x763ca8001000e 0x2152004c0090521 0x126400487670042) (w 0x3ec3df8001000e 0x70a004c7b10e9e 0xb1409d855911f6 0x62010c7950f7e)) (q (w 0x1b7c2328b4f010a 0x843eb84ff110a 0xe6c3ca8001000e 0x1ec43a780fb0f7e) (w 0x1d9c01988548043 0xe144fc896b0042 0x1d3c3ff80fb0012 0x1f543df877d003a))) (q (q (w 0x4003801f0f62 0x23643068aea8013 0x7e004801d8002 0x2baa010ca910335) (w 0x2bac004402581ba 0x131c0218772804f 0x446c8a2115d2 0x18ac227838107c2)) (q (w 0x184c451889d0846 0x27e401383e10c02 0x7c01280fb070a 0x1c00483ab0052) (w 0x227420940278002 0x11f41f080430612 0x9c3b2848f15d6 0x9407d838513f2)))) (q (q (q (w 0x241d58029003e 0xef2013c001000e 0xdac0c089d90242 0x11f41f084010612) (w 0x9c3b3848f15d6 0x1ab41d58029004a 0x4003801f070a 0x226412840258012)) (q (w 0xc2407d82130826 0x11f40bf83e101ba 0x942478b7915d6 0xeac014801f070a) (w 0x2600080070012 0x2cc20e8a830aed 0x1bf437684670932 0x2437f86fb07d6))) (q (q (w 0x75407f85a6803f 0x9637980010316 0x17cc23e80e30c5d 0x9e2ad84250612) (w 0xb0c52682410031 0x9437880270d96 0x1bf437d86f90de6 0x1c2a012c38513f2)) (q (w 0x1be40fd8a2d0276 0x14b44108b70804f 0x11f42ce86f1090e 0x32d4303817f07de) (w 0x9419886cb004e 0xfac00f838512d6 0x1bd400080070e12 0x1bec37e839b0dfe))))))) (q (q (q (q (q (q (w 0x7600e801f8012 0x3d407e805f0271 0x17541e98a8b161e 0x7ec2bb870b0056) (w 0xdac49a89bf0612 0x37457483cd08fa 0x123c1f783e10802 0xe143568b7915d6)) (q (w 0x1bec37e801f003a 0x1be437686f50dfe 0xa2004c0010012 0x109c00040138026) (w 0xbbc00a84b8803b 0x12540e54017802e 0x2ba414381a10a6e 0x960008761003f))) (q (q (w 0x5a013c01f0001 0x20bc00e40118022 0x109a00bc4890982 0x221a00ec0010ec2) (w 0x1c4a015c00102c6 0x13fc01b8531055e 0xf54015403387d6 0x1e44213402b8002)) (q (w 0x8f4037403b8002 0xf5421181630c6e 0xec1cd801d0002 0x1e54213401d8026) (w 0x122400b802b003a 0x400380090776 0x26642378702802f 0x761cd89bb1476)))) (q (q (q (w 0x1dec11786890f91 0x13f40708479003a 0xb3c06f80d5023e 0xce420e86850742) (w 0xd14430896f1506 0x20bc19e83731696 0x4c53a84c110ce 0x1c00483bb0912)) (q (w 0x1bca00ec0170002 0x3ec1d2400f801e 0x22cc1f580730e12 0x11c5cf89b88057) (w 0xdc385403b826e 0xac01d86ed0e12 0x1d3201dc4990736 0xec37e822f008e))) (q (q (w 0xeec2448013001e 0x5c00080070012 0x84c044400f803a 0x12240088426802f) (w 0x400380090776 0x4400f800e803b 0x241dd8a750912 0x5a007c001000e)) (q (w 0x1f3c3b3874f0736 0x3c3df86ff000a 0x1224009849903ae 0x400380090776) (w 0x15dc5c2400f803a 0x37400186fd0dfe 0x19c06f811f07c2 0x4843fb80ab005e))))) (q (q (q (q (w 0x2afc0ca88370342 0x16345c8837b065a 0x3c0da8ba30bc2 0x4453a8013003a) (w 0xeec00080070912 0xfdc2e040038012 0x17041fb87e8801f 0x26e4070841d0846)) (q (w 0x4e09b800110aa 0x1a446d84230479 0xf841f587e70a72 0x23a43b582790026) (w 0x438187810f86 0x38400740138092 0x26e442a83e5083a 0xe6c00083eb0066))) (q (q (w 0x176c11e400f826e 0x1b9200bc45907ca 0x12541f0813b0662 0x1fb400b8af5108e) (w 0x11643d0839b001e 0x132c2ff860f0816 0x12400180090026 0x3e00180090fa2)) (q (w 0x4e32781b300cd 0x2c5c5db8015135d 0x3fc1f083eb0026 0x10ca009c001085e) (w 0x19442dc81b30b56 0x38407f801308b2 0x1c64a809d085e 0x2400787d10002)))) (q (q (q (w 0x3ec073400f8006 0x5d2009c60f098a 0xf841f583e5108e 0x183c0098855074a) (w 0x24014840b08b2 0x243e8800f0006 0x56419340158006 0x5d442383e50846)) (q (w 0x1f4400a83e107d6 0x11641cd80130c1e 0x3c01480090006 0x227402083e4802f) (w 0x5c30986010846 0x1f4422c860f0026 0x1c0078029002a 0xe00180090002))) (q (q (w 0x1f2c3ad88410ee5 0xc45cb89b88013 0xa41cd874f1166 0xc9a007c0030046) (w 0x3c07d809b1732 0xc01180290736 0x26c3b2400f8246 0x48c007874d0142)) (q (w 0x59c0c2820703ea 0x4e00180230002 0xe6c4dc802b097d 0x6644fb40158052) (w 0x1d3405087650f96 0x242c00a87190f82 0xa0c37185190596 0x8c01482d30216)))))) (q (q (q (q (q (w 0x59c0918013009e 0x425b80030002 0x4e00080070006 0xaa405082030ec9) (w 0x9c0b386e3001e 0x8c035801114ea 0xc10381e30356 0x400380130776)) (q (w 0x2e9c05283f8801f 0x81c37182cb06d2 0x3c008c001000e 0xa007c0030026) (w 0x3c0008007096e 0xfac1eb8708801f 0x147c198870b07c2 0x1b2c1cd8213084a))) (q (q (w 0x1bfc37e86f10de6 0x59c00780230052 0xda009c0010006 0xec41f5862d0686) (w 0x15dc1cd87090caa 0x59c365811d0e16 0xa437f86ed0dfa 0x4003800f0046)) (q (w 0xc00980450516 0x1452007c0790007 0x1b4c3b8838b07c2 0x1d9c3b287430746) (w 0x4e02480030002 0x148419d807d06bd 0x1b4445982ad084a 0x400387510e1e)))) (q (q (q (w 0xfac0e640158246 0x5e07d85c30dd2 0x2b040bc87df063d 0xe2c036826505b2) (w 0x5c08682ad084a 0x164c3fc858b0bbe 0xc00a80fb13ee 0x2fc200ac1230092)) (q (w 0xc0008287044a 0x1f24132810c802f 0x1b7a00ec74d0dba 0x543a787ff021a) (w 0x5c00ac049003a 0x4003800f0026 0x291200ec00301ae 0x1fe40458c8f0bbe))) (q (q (w 0x18640ae82a1036e 0x384006833f0bba 0x1440b584971076 0xc000827902c6) (w 0x7e00080070246 0xd1c1bf81eb09bd 0xc2449a8cad0986 0x2ba40de89d90bba)) (q (w 0x8941f080dd0802 0x1c00980150a2a 0x117409180490002 0xc06b801d003e) (w 0x400780068027 0x12fc4ee8772802b 0x1ca00ec7670eca 0x4dc1ad88a1055e))))) (q (q (q (q (w 0x7c117803c803f 0x64c13b8786803f 0x7e024801f0efa 0x7c18484d706fd) (w 0x7ec27e82a1003a 0x6dc647833f0976 0x177406080950692 0x20ec30c80e1001a)) (q (w 0x58c028816b092e 0x4003800304f2 0x5600180cd002a 0x27e44b582490031) (w 0xd0428b848914ea 0x7a40f940198006 0x17cc24184e10c6a 0x1074188838d0922))) (q (q (w 0x3ec00182110276 0x53c159862a803b 0x743b984230e1a 0x12407d87710006) (w 0x9e2e5805a803f 0x1d7420b84bf003d 0x400387670e86 0xc009801508ba)) (q (w 0xcf40f6837e803f 0xe342488a0d0906 0x4ec20e84f90622 0xae00182110542) (w 0x1cc017c2af0705 0x21042c988d30056 0x400380031166 0xac20e89b68063)))) (q (q (q (w 0x1482019c0030422 0x164428582af00fa 0x400380030fea 0xbc0044037826e) (w 0xc31a862d0b36 0x99414e40098092 0x1c343ad87e101f6 0xcc01b8009005f)) (q (w 0x117400080070062 0xc609b80490006 0xcc315870d0f11 0x1e1c42083eb0ff2) (w 0x400380310e8a 0xc6001845d0092 0x1e1c21182e31081 0xaa019c7890e8a))) (q (q (w 0x5342c987d711a6 0x1d3c3ff80fb1082 0x400380310efa 0xae001845d0092) (w 0x210415783830b25 0xc600188b300e6 0x24018802f006d 0xcc09b80490006)) (q (w 0xac00f40098092 0x2ea00fc013002a 0x93c227831b005a 0x16d443783dd16fa) (w 0x179c18e84310266 0x19740dc83790bbe 0x1f2a015c265055e 0x8bc132802b003a)))))))) (q (q (q (q (q (q (w 0x1d3405087650f92 0x1dec38c87c10f7e 0x4c0008007003e 0x54024800308ba) (w 0x3542ee84f8803b 0xc16782110542 0x2df420785f2803f 0xba401386170c6a)) (q (w 0x1dc420b84bf01f6 0x1d9c3a1875d0ed2 0x12400080070006 0x4c00f8008805b) (w 0x2600a802d003a 0x5343fc800b0fad 0x1f543e880fb1082 0x243be874f0ffe))) (q (q (w 0x7400a8049005a 0xc6c1d9815e8013 0xf745be844f0be6 0xac01386170c6a) (w 0x1d943e4822f04ca 0x1f043df874d0142 0x1c004877b0e32 0x4c0a180490002)) (q (w 0x7ac2344009802a 0xdb465683470c56 0x1dcc1c485dd0e1a 0x7c01283e1037a) (w 0xc0008515044a 0x1d0c07d80490eca 0x1c3b380170092 0x5c004400b8002)))) (q (q (q (w 0x7e4ec8798803b 0x1f0434b830104c1 0x4cc09780f30e32 0x7c0028193026e) (w 0xdfc18b83090036 0x137c0fd820903d6 0xd1c26189350356 0x6f401085dd195a)) (q (w 0xf84201840115d2 0x40038515044a 0x2c001845d0092 0x4c00a8009003a) (w 0xab42128398800b 0x1382004c6ff0dea 0x12441c6844b0a5e 0x1b2c108813b083a))) (q (q (w 0x1674031870b0012 0x40038003001e 0x1c241f586f90dea 0x12437986fd0dfe) (w 0x2774385400b800a 0xcfc25d84fd0542 0x109c00685dd0182 0x58c028816b092e)) (q (w 0x1bf437c80030002 0x4e384804907d6 0xa8416780d50c1d 0x2403186cb0e16) (w 0x1c00580130b3a 0x1bf437a80030002 0x12438483eb0de6 0x5c004c0050dfe))))) (q (q (q (q (w 0x1c2c189836c8017 0x10040de88cf126a 0x33428a822507c2 0x148c37e86f90002) (w 0x4003800b0006 0x1437986ff0dea 0xb2c64940058012 0x1b8c00c8ba70952)) (q (w 0xc22e8001040e 0x260028001000e 0x1bac3fa83ff0715 0x12b4254400b8eb6) (w 0x1b8c008884311fe 0x40038003040e 0x2600280090046 0x954254838906d9))) (q (q (w 0xa241038519119a 0x14011845d0012 0x1600080070006 0xb14150809f15ed) (w 0x52451540098006 0x1ba43f682b70252 0x22cc1f580730e12 0x464858029045e)) (q (w 0xe540058a810b85 0xaa40e3839905ae 0x2e00180d70052 0x47c0b880a306c9) (w 0x89c49a8ad1080a 0x1343a580bf020e 0x141c0d2800f09de 0x14004845d0032)))) (q (q (q (w 0x4e00080070006 0xe641ca8b7d0e99 0x4c15481c70016 0x18ac2f488a30c36) (w 0x64008844b0c6a 0x117406b800f0052 0x1400180091216 0x188a005c001000e)) (q (w 0xfac20c87090b7e 0x46014822f1166 0x203420c85270f91 0x112c315862f0c36) (w 0x17643ad40118022 0x149c13286650e9a 0x442c883eb148e 0xd2c01c833f09fa))) (q (q (w 0x1364243837f067a 0x163c0c6848309aa 0x13340908315012e 0xd41a08087149a) (w 0x90400482c305e6 0x3c014842b034a 0x1c001800b000a 0xc04340098002)) (q (w 0x2600b80088017 0x122c1208a870a29 0x46a008c0030002 0x32c0068141085e) (w 0x17743018a93067e 0xc000842b034a 0x360028001000e 0xb0c0cb40158012)))))) (q (q (q (w 0x66001842b034a 0x1c0028009002a 0x54c3ea40098002 0x177c3be80170026) (w 0x1d3c36f8a2b0ff2 0x1c37f87bf001e 0x4e00487b10002 0x163c0fd880902b9)) (q (w 0x4426681210ffe 0x1e543be82c30016 0xc007874f01f6 0x1ec40008007000a) (w 0xe00980090dfe 0x640024009801a 0xc0048001000e 0x425b80068007))) (q (w 0x3000a 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h80 h90 h95 h103 h120 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2076497 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1190,Z2265,Z3661⟩,⟨Z305,Z1430,(R Z2643 u119 119),Z3895⟩,⟨Z546,(R u98 Z1735 98),Z2968,(R Z3973 u79 79)⟩,⟨Z926,Z2011,Z3434,Z4073⟩⟩,⟨⟨(R u1 Z92 1),(R u90 Z1265 90),Z2331,Z3739⟩,⟨(R Z378 u16 16),(R (R Z1495 u95 95) u125 125),Z2706,Z3915⟩,⟨Z618,(R u34 Z1811 34),(R Z3012 u114 114),Z4011⟩,⟨(R u18 Z983 18),Z2086,Z3491,Z4094⟩⟩,⟨⟨Z146,(R u90 (R u82 Z1334 82) 90),Z2375,Z3799⟩,⟨(R u65 Z441 65),Z1530,(R u120 Z2781 120),Z3934⟩,⟨(R (R Z666 u79 79) u109 109),Z1861,(R (R Z3199 u61 61) u64 64),Z4033⟩,⟨(R (R Z1074 u81 81) u86 86),(R u34 Z2135 34),Z3561,(R Z4125 u109 109)⟩⟩,⟨⟨(R u1 Z213 1),Z1399,(R u34 (R u18 Z2557 18) 34),Z3849⟩,⟨Z512,(R (R Z1654 u95 95) u128 128),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z3953⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 Z1924 34),Z3327,Z4052⟩,⟨(R u55 Z1142 55),Z2223,Z3615,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z14 1),(R u120 Z1218 120),(R (R Z2272 u107 107) u112 112),Z3697⟩,⟨(R Z323 u39 39),Z1439,Z2655,Z3900⟩,⟨(R (R Z564 u79 79) u107 107),Z1746,(R Z2990 u26 26),(R Z3979 u79 79)⟩,⟨Z960,(R u120 (R u103 Z2040 103) 120),Z3449,Z4078⟩⟩,⟨⟨(R u1 Z102 1),Z1273,Z2337,Z3756⟩,⟨Z406,Z1500,(R Z2725 u61 61),(R Z3919 u79 79)⟩,⟨Z622,(R u34 Z1815 34),(R (R Z3093 u59 59) u64 64),Z4018⟩,⟨Z995,(R (R Z2111 u107 107) u109 109),Z3498,Z4100⟩⟩,⟨⟨(R Z164 u2 2),(R Z1362 u31 31),(R (R Z2456 u47 47) u64 64),Z3816⟩,⟨(R u65 Z449 65),(R u90 Z1538 90),(R (R Z2804 u86 86) u114 114),Z3939⟩,⟨(R Z695 u16 16),(R u103 Z1894 103),(R (R Z3224 u125 125) u128 128),Z4037⟩,⟨(R u18 Z1083 18),(R u98 Z2151 98),Z3578,(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z232 65),Z1403,(R u55 Z2595 55),Z3860⟩,⟨Z518,(R u34 (R u1 Z1668 1) 34),(R (R Z2934 u59 59) u61 61),Z3959⟩,⟨(R u80 Z817 80),(R u98 Z1942 98),Z3337,Z4057⟩,⟨Z1156,Z2228,Z3619,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1247,Z2285,Z3718⟩,⟨(R u103 Z333 103),(R (R Z1469 u31 31) u61 61),(R u120 Z2679 120),Z3904⟩,⟨(R Z590 u16 16),(R u103 Z1778 103),(R u90 Z2995 90),Z3985⟩,⟨(R (R Z964 u81 81) u84 84),(R u120 (R u103 Z2047 103) 120),Z3460,(R Z4084 u109 109)⟩⟩,⟨⟨(R u65 Z125 65),(R u90 (R u82 Z1316 82) 90),Z2343,Z3762⟩,⟨(R u1 Z415 1),Z1509,Z2745,Z3924⟩,⟨Z631,(R u98 Z1836 98),Z3117,(R Z4023 u107 107)⟩,⟨Z1046,(R u34 Z2119 34),Z3524,(R (R Z4115 u107 107) u112 112)⟩⟩,⟨⟨Z194,(R (R Z1367 u31 31) u59 59),(R (R Z2461 u16 16) u64 64),Z3824⟩,⟨Z459,(R Z1550 u86 86),(R (R u55 (R Z2829 u39 39) 55) u56 56),Z3944⟩,⟨(R u80 Z701 80),(R u34 Z1910 34),(R Z3228 u125 125),Z4042⟩,⟨(R u18 Z1093 18),(R u98 Z2158 98),Z3589,(R Z4136 u112 112)⟩⟩,⟨⟨(R u65 Z239 65),Z1413,(R u55 Z2607 55),Z3866⟩,⟨Z524,(R u98 (R u65 Z1694 65) 98),Z2947,(R Z3964 u79 79)⟩,⟨(R (R u80 (R Z827 u79 79) 80) u112 112),(R u98 Z1950 98),Z3375,Z4063⟩,⟨(R (R Z1177 u95 95) u119 119),Z2232,Z3635,Z4165⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z1259 u26 26),(R (R Z2300 u47 47) u61 61),Z3730⟩,⟨(R Z347 u79 79),Z1478,Z2700,(R Z3909 u112 112)⟩,⟨(R u80 Z608 80),Z1799,Z3003,(R Z3997 u109 109)⟩,⟨(R u18 Z972 18),Z2070,Z3465,Z4089⟩⟩,⟨⟨(R u65 Z129 65),(R u90 (R u82 Z1325 82) 90),Z2349,Z3767⟩,⟨(R u1 Z423 1),Z1520,(R (R Z2752 u119 119) u125 125),(R Z3929 u107 107)⟩,⟨Z639,(R u98 Z1841 98),(R (R Z3122 u123 123) u128 128),Z4028⟩,⟨Z1069,(R u34 Z2128 34),Z3543,(R Z4121 u107 107)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1390 u95 95) u123 123),(R (R Z2537 u81 81) u114 114),Z3837⟩,⟨(R (R Z484 u2 2) u26 26),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u120 Z2904 120),Z3948⟩,⟨Z735,(R u34 Z1917 34),Z3319,Z4048⟩,⟨(R u55 Z1133 55),(R (R Z2191 u47 47) u59 59),Z3596,Z4141⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u90 Z1423 90),Z2630,Z3875⟩,⟨Z530,(R u34 Z1719 34),(R (R Z2961 u123 123) u125 125),(R Z3968 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u111 (R u103 Z1995 103) 111),Z3412,(R Z4068 u107 107)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2240,Z3642,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1196,Z2269,Z3670⟩,⟨Z308,(R u90 Z1432 90),(R (R Z2645 u119 119) u123 123),Z3896⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 Z1736 98),Z2971,(R Z3975 u79 79)⟩,⟨Z934,Z2026,Z3437,Z4074⟩⟩,⟨⟨(R u1 Z99 1),(R u90 Z1267 90),Z2332,Z3741⟩,⟨(R u80 Z396 80),(R (R Z1496 u95 95) u125 125),(R u55 Z2712 55),Z3916⟩,⟨Z619,(R u34 Z1812 34),Z3071,Z4013⟩,⟨(R u18 Z984 18),Z2088,Z3493,Z4097⟩⟩,⟨⟨Z158,(R u90 Z1337 90),(R (R Z2377 u109 109) u112 112),Z3803⟩,⟨(R u65 Z443 65),(R u90 Z1532 90),(R u120 Z2782 120),Z3935⟩,⟨Z671,Z1872,(R (R Z3200 u61 61) u64 64),Z4034⟩,⟨(R Z1075 u81 81),(R u34 Z2137 34),Z3572,(R Z4127 u109 109)⟩⟩,⟨⟨(R u65 Z226 65),Z1400,(R u34 (R u18 Z2560 18) 34),Z3854⟩,⟨Z513,Z1659,Z2912,Z3955⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1936 98),Z3328,(R Z4054 u107 107)⟩,⟨(R u55 Z1145 55),Z2224,Z3616,Z4153⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u120 Z1228 120),(R (R Z2274 u107 107) u112 112),Z3703⟩,⟨Z329,Z1447,Z2656,Z3901⟩,⟨Z565,Z1754,(R Z2991 u26 26),(R Z3980 u79 79)⟩,⟨Z961,(R u103 Z2041 103),Z3452,(R Z4081 u107 107)⟩⟩,⟨⟨(R u1 Z103 1),Z1274,Z2339,Z3758⟩,⟨(R u1 Z408 1),Z1502,Z2732,Z3920⟩,⟨Z625,(R u98 Z1826 98),(R (R Z3094 u59 59) u64 64),Z4019⟩,⟨Z1023,(R (R Z2112 u107 107) u109 109),Z3505,Z4101⟩⟩,⟨⟨Z176,(R (R Z1363 u31 31) u59 59),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3818⟩,⟨(R u65 Z450 65),(R u90 Z1539 90),(R u63 (R u55 Z2817 55) 63),(R Z3940 u79 79)⟩,⟨(R Z697 u16 16),(R Z1903 u109 109),(R (R Z3225 u125 125) u128 128),(R Z4039 u107 107)⟩,⟨(R u18 Z1087 18),(R u98 Z2152 98),Z3579,(R Z4132 u109 109)⟩⟩,⟨⟨(R u65 Z233 65),Z1404,(R u55 Z2600 55),Z3861⟩,⟨Z519,(R u34 (R u1 Z1669 1) 34),(R (R Z2935 u59 59) u61 61),Z3960⟩,⟨(R u80 Z820 80),(R u98 Z1943 98),Z3339,Z4059⟩,⟨Z1158,Z2229,Z3620,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1248,(R (R Z2297 u47 47) u61 61),Z3719⟩,⟨(R u103 Z336 103),(R (R Z1470 u31 31) u61 61),Z2681,Z3905⟩,⟨(R Z591 u16 16),(R u103 Z1779 103),Z2997,Z3987⟩,⟨(R (R Z966 u81 81) u84 84),(R u120 Z2056 120),Z3462,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z126 65),(R u90 (R u82 Z1319 82) 90),Z2344,Z3763⟩,⟨(R u1 Z417 1),Z1510,(R (R Z2747 u119 119) u125 125),Z3925⟩,⟨Z632,(R u98 Z1837 98),(R (R Z3118 u123 123) u128 128),(R Z4024 u109 109)⟩,⟨Z1063,(R u34 Z2122 34),Z3525,(R Z4116 u107 107)⟩⟩,⟨⟨(R u1 Z195 1),Z1370,Z2488,Z3830⟩,⟨Z460,Z1606,(R u120 Z2897 120),Z3945⟩,⟨(R u80 Z711 80),(R u34 Z1911 34),(R Z3229 u128 128),Z4044⟩,⟨(R u18 Z1094 18),(R u98 Z2160 98),Z3591,(R Z4138 u112 112)⟩⟩,⟨⟨Z244,Z1414,(R u55 Z2613 55),Z3868⟩,⟨Z525,(R u98 (R u65 Z1695 65) 98),Z2958,(R Z3965 u79 79)⟩,⟨(R (R u80 (R Z828 u79 79) 80) u112 112),(R u111 (R u103 Z1986 103) 111),Z3384,Z4064⟩,⟨(R Z1178 u119 119),Z2233,Z3637,Z4166⟩⟩⟩,⟨⟨⟨Z88,(R Z1260 u26 26),(R (R Z2302 u47 47) u61 61),Z3733⟩,⟨Z353,Z1479,(R u55 Z2701 55),Z3910⟩,⟨(R u80 Z609 80),(R u34 Z1800 34),(R u90 Z3004 90),(R Z3999 u112 112)⟩,⟨(R u18 Z974 18),Z2076,Z3467,Z4091⟩⟩,⟨⟨(R u65 Z130 65),(R u90 (R u82 Z1328 82) 90),Z2354,Z3774⟩,⟨(R u1 Z424 1),(R Z1525 u26 26),Z2753,(R Z3930 u109 109)⟩,⟨Z643,Z1850,Z3177,Z4029⟩,⟨(R (R Z1070 u81 81) u86 86),(R u34 Z2131 34),Z3553,(R Z4122 u107 107)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1392 u95 95) u123 123),(R (R Z2538 u81 81) u114 114),Z3840⟩,⟨Z486,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R u120 (R Z2906 u119 119) 120) u128 128),(R Z3950 u107 107)⟩,⟨(R (R Z745 u16 16) u31 31),(R u34 Z1918 34),Z3321,Z4049⟩,⟨Z1135,(R (R Z2193 u47 47) u59 59),Z3602,Z4143⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u90 Z1424 90),Z2636,Z3878⟩,⟨Z531,(R u34 (R Z1729 u2 2) 34),(R (R Z2964 u123 123) u125 125),(R (R Z3970 u79 79) u107 107)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u111 (R u103 Z1999 103) 111),Z3417,(R Z4069 u109 109)⟩,⟨Z1182,Z2241,Z3644,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1199,(R (R Z2270 u107 107) u112 112),Z3690⟩,⟨Z314,(R u90 Z1433 90),(R (R Z2646 u119 119) u123 123),(R Z3897 u79 79)⟩,⟨(R (R Z561 u79 79) u107 107),(R u98 Z1739 98),Z2977,(R Z3976 u79 79)⟩,⟨Z935,Z2029,Z3439,Z4076⟩⟩,⟨⟨(R u1 Z100 1),(R u90 Z1268 90),Z2333,Z3745⟩,⟨(R u80 Z399 80),(R (R Z1497 u95 95) u125 125),(R u55 Z2713 55),Z3917⟩,⟨Z620,(R u34 Z1813 34),Z3087,Z4015⟩,⟨(R u18 Z985 18),Z2089,Z3495,Z4098⟩⟩,⟨⟨Z159,Z1341,(R (R Z2378 u109 109) u112 112),Z3806⟩,⟨(R u65 Z446 65),(R u90 Z1533 90),Z2787,Z3937⟩,⟨Z681,(R Z1875 u39 39),(R (R Z3201 u61 61) u64 64),Z4035⟩,⟨(R u18 Z1077 18),(R u98 Z2145 98),Z3574,(R Z4128 u109 109)⟩⟩,⟨⟨(R u65 Z227 65),Z1401,(R u34 (R u18 Z2561 18) 34),Z3858⟩,⟨Z516,(R u34 (R u1 Z1663 1) 34),Z2922,Z3956⟩,⟨(R u80 Z814 80),(R u98 Z1937 98),Z3333,(R Z4055 u109 109)⟩,⟨(R u55 Z1148 55),Z2226,Z3617,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z1229 u84 84) u86 86),Z2281,Z3706⟩,⟨(R u103 Z330 103),Z1453,(R Z2670 u56 56),Z3902⟩,⟨(R Z587 u16 16),Z1766,Z2992,Z3981⟩,⟨Z962,(R u120 (R u103 Z2043 103) 120),Z3456,(R Z4082 u107 107)⟩⟩,⟨⟨(R u1 Z104 1),Z1277,Z2341,Z3759⟩,⟨(R u1 Z411 1),Z1503,Z2733,Z3922⟩,⟨Z628,(R u98 Z1827 98),(R (R Z3096 u59 59) u64 64),Z4020⟩,⟨Z1037,(R (R Z2116 u107 107) u109 109),Z3512,Z4102⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1364 u31 31) u59 59),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3820⟩,⟨(R u65 Z452 65),Z1542,(R u63 (R u55 Z2821 55) 63),Z3941⟩,⟨(R u80 Z698 80),Z1905,(R (R Z3226 u125 125) u128 128),(R Z4040 u109 109)⟩,⟨(R u18 Z1088 18),(R u98 Z2154 98),Z3582,(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z237 65),Z1411,(R u55 Z2601 55),Z3863⟩,⟨Z521,(R u98 (R u65 Z1689 65) 98),(R (R Z2938 u59 59) u61 61),(R Z3961 u79 79)⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),(R u98 Z1944 98),Z3341,Z4060⟩,⟨Z1161,Z2230,Z3632,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1251,(R Z2298 u47 47),Z3722⟩,⟨(R u103 Z342 103),(R (R Z1471 u31 31) u61 61),(R u120 Z2690 120),(R Z3907 u107 107)⟩,⟨(R u80 Z597 80),(R u103 Z1791 103),(R u90 Z2998 90),Z3989⟩,⟨(R (R Z967 u81 81) u84 84),Z2064,Z3463,(R Z4086 u112 112)⟩⟩,⟨⟨(R u65 Z127 65),(R u90 (R u82 Z1322 82) 90),Z2345,Z3764⟩,⟨(R u1 Z420 1),Z1515,(R (R Z2748 u119 119) u125 125),Z3926⟩,⟨Z633,(R u98 Z1839 98),(R (R Z3119 u123 123) u128 128),(R Z4025 u112 112)⟩,⟨Z1064,(R u34 Z2125 34),Z3540,(R Z4118 u107 107)⟩⟩,⟨⟨(R u1 Z199 1),Z1381,Z2511,Z3833⟩,⟨Z472,(R (R Z1628 u31 31) u64 64),(R u120 Z2898 120),Z3946⟩,⟨(R u80 Z713 80),(R u34 Z1912 34),Z3317,Z4045⟩,⟨(R u18 Z1095 18),Z2166,Z3594,(R Z4139 u112 112)⟩⟩,⟨⟨Z262,(R Z1420 u26 26),Z2623,Z3873⟩,⟨Z528,(R u34 Z1714 34),(R (R Z2959 u123 123) u125 125),(R Z3966 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u111 (R u103 Z1989 103) 111),Z3385,Z4065⟩,⟨(R (R Z1179 u95 95) u119 119),Z2235,Z3639,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u90 Z1262 90),Z2329,Z3735⟩,⟨Z363,Z1481,(R u55 Z2703 55),Z3912⟩,⟨(R u80 Z610 80),(R u34 Z1801 34),(R u90 Z3007 90),Z4005⟩,⟨(R u18 Z981 18),Z2077,Z3488,Z4092⟩⟩,⟨⟨Z139,(R u90 (R u82 Z1329 82) 90),Z2355,Z3793⟩,⟨(R u1 Z426 1),(R u90 Z1527 90),Z2773,(R Z3931 u112 112)⟩,⟨Z650,Z1852,Z3196,Z4031⟩,⟨(R (R Z1071 u81 81) u86 86),(R u34 Z2132 34),Z3559,(R Z4123 u107 107)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1393 u95 95) u123 123),(R (R Z2539 u81 81) u114 114),Z3841⟩,⟨(R u90 Z488 90),(R u80 Z1644 80),(R (R u120 (R Z2907 u119 119) 120) u128 128),(R Z3951 u109 109)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 Z1922 34),Z3323,Z4050⟩,⟨(R u55 Z1136 55),(R (R Z2195 u47 47) u59 59),Z3613,Z4147⟩⟩,⟨⟨Z300,Z1426,(R (R Z2641 u119 119) u123 123),Z3879⟩,⟨Z532,(R u98 Z1731 98),Z2965,(R (R Z3971 u79 79) u109 109)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u111 (R u103 Z2002 103) 111),Z3420,(R Z4070 u112 112)⟩,⟨Z1184,Z2242,Z3649,Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u120 Z1217 120),(R (R Z2271 u107 107) u112 112),Z3691⟩,⟨Z317,(R u90 Z1436 90),Z2647,Z3898⟩,⟨(R (R Z563 u79 79) u107 107),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z2989 u26 26),(R Z3978 u79 79)⟩,⟨Z940,(R (R Z2034 u39 39) u56 56),Z3445,Z4077⟩⟩,⟨⟨(R u1 Z101 1),(R u90 Z1271 90),Z2335,Z3749⟩,⟨Z402,(R (R Z1499 u95 95) u125 125),(R u55 Z2716 55),Z3918⟩,⟨Z621,(R u34 Z1814 34),(R (R Z3092 u59 59) u64 64),Z4017⟩,⟨(R u18 Z986 18),Z2100,Z3496,Z4099⟩⟩,⟨⟨Z160,Z1344,(R (R Z2379 u109 109) u112 112),Z3813⟩,⟨(R u65 Z447 65),Z1536,(R u120 Z2793 120),Z3938⟩,⟨(R Z694 u16 16),(R u103 Z1881 103),Z3223,Z4036⟩,⟨(R u18 Z1081 18),(R u98 Z2148 98),Z3575,(R Z4130 u109 109)⟩⟩,⟨⟨(R u65 Z231 65),Z1402,Z2594,Z3859⟩,⟨Z517,(R u34 (R u1 Z1666 1) 34),(R (R Z2933 u59 59) u61 61),Z3958⟩,⟨(R u80 Z815 80),(R u98 Z1938 98),Z3335,(R Z4056 u112 112)⟩,⟨(R Z1150 u31 31),Z2227,Z3618,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1235,Z2283,Z3716⟩,⟨Z332,(R Z1468 u31 31),(R u120 Z2678 120),Z3903⟩,⟨(R Z588 u16 16),(R Z1769 u39 39),Z2994,Z3983⟩,⟨Z963,(R u103 Z2044 103),Z3458,(R Z4083 u109 109)⟩⟩,⟨⟨(R u65 Z117 65),Z1280,Z2342,Z3760⟩,⟨(R u1 Z414 1),Z1504,Z2736,Z3923⟩,⟨Z630,(R u98 Z1828 98),Z3111,Z4021⟩,⟨Z1038,Z2117,Z3521,(R (R Z4114 u107 107) u109 109)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1366 u31 31) u59 59),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3823⟩,⟨Z455,(R u90 Z1545 90),(R u63 (R u55 Z2824 55) 63),Z3943⟩,⟨(R u80 Z700 80),(R u34 Z1906 34),(R (R Z3227 u125 125) u128 128),(R Z4041 u112 112)⟩,⟨(R u18 Z1089 18),(R u98 Z2157 98),Z3585,(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z238 65),Z1412,(R u55 Z2606 55),Z3864⟩,⟨Z522,(R u98 (R u65 Z1692 65) 98),Z2946,(R Z3963 u79 79)⟩,⟨(R (R u80 (R Z826 u79 79) 80) u112 112),(R u98 Z1948 98),Z3355,Z4062⟩,⟨Z1167,Z2231,Z3633,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1256 u26 26),(R (R Z2299 u47 47) u61 61),Z3724⟩,⟨(R u103 Z345 103),(R (R Z1473 u31 31) u61 61),(R (R Z2697 u84 84) u114 114),(R Z3908 u109 109)⟩,⟨(R u80 Z598 80),(R Z1796 u107 107),(R u90 Z3001 90),(R Z3995 u107 107)⟩,⟨(R u18 Z971 18),Z2065,Z3464,Z4087⟩⟩,⟨⟨(R u65 Z128 65),(R u90 (R u82 Z1323 82) 90),Z2348,Z3765⟩,⟨(R u1 Z421 1),Z1516,(R (R Z2750 u119 119) u125 125),Z3927⟩,⟨Z634,(R u98 Z1840 98),(R (R Z3120 u123 123) u128 128),Z4026⟩,⟨Z1065,(R u34 Z2126 34),Z3542,(R Z4119 u107 107)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1389 u95 95) u123 123),Z2525,Z3835⟩,⟨(R (R Z483 u2 2) u26 26),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u120 Z2901 120),Z3947⟩,⟨Z722,(R u34 Z1916 34),Z3318,Z4047⟩,⟨Z1129,Z2174,Z3595,(R Z4140 u112 112)⟩⟩,⟨⟨(R Z270 u2 2),(R u90 Z1421 90),Z2624,Z3874⟩,⟨Z529,(R u34 Z1715 34),(R (R Z2960 u123 123) u125 125),(R Z3967 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u111 (R u103 Z1993 103) 111),Z3395,Z4066⟩,⟨(R (R Z1180 u95 95) u119 119),Z2236,Z3641,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u90 Z1264 90),Z2330,Z3737⟩,⟨(R Z377 u16 16),Z1490,(R u55 Z2704 55),Z3913⟩,⟨Z615,(R u34 Z1810 34),(R u90 Z3010 90),Z4007⟩,⟨(R u18 Z982 18),Z2080,Z3489,Z4093⟩⟩,⟨⟨Z141,(R u90 (R u82 Z1332 82) 90),Z2374,Z3794⟩,⟨(R u65 Z437 65),Z1529,(R Z2776 u56 56),Z3932⟩,⟨Z652,Z1860,(R (R Z3198 u61 61) u64 64),Z4032⟩,⟨(R (R Z1072 u81 81) u86 86),(R u34 Z2134 34),Z3560,(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨(R u1 Z212 1),Z1394,(R u34 (R u18 Z2551 18) 34),Z3848⟩,⟨(R u90 Z497 90),(R u80 Z1646 80),(R (R u120 (R Z2909 u119 119) 120) u128 128),(R Z3952 u112 112)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u34 Z1923 34),Z3325,Z4051⟩,⟨(R u55 Z1139 55),(R (R Z2196 u47 47) u59 59),Z3614,Z4149⟩⟩,⟨⟨Z302,Z1427,(R (R Z2642 u119 119) u123 123),Z3881⟩,⟨Z541,(R u98 Z1732 98),Z2966,(R (R Z3972 u79 79) u112 112)⟩,⟨Z917,(R (R u103 Z2007 103) u119 119),Z3432,Z4071⟩,⟨Z1187,Z2247,Z3651,Z1187⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
