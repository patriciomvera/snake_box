import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2574733 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3309943) (lf 90119) (lf 90119)) (lf 12282306727) (lf 1745097) (lf 1925227)) (node (node (lf 95118293049483) (lf 131951865233436) (lf 95118293049483) (lf 95118293049483)) (lf 8707709976289488486540) (lf 15906480331) (lf 134156727763122)) (node (node (lf 10182981059645284720658) (lf 13087719478) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 4094074931) (lf 6241853525) (lf 3293453)) (node (node (lf 14832345229) (lf 14630559834) (lf 14832345229) (lf 14832345229)) (lf 102816351084699) (lf 139103322218715) (lf 3195205))) (node (node (node (lf 1006706695) (lf 95667175669776) (lf 1006706695) (lf 1006706695)) (lf 12416524455) (lf 5973286983) (lf 68727060930667)) (node (node (lf 81605370723237347941498886) (lf 15369224222) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 96218677297294) (lf 113813011087502) (lf 942135)) (node (node (lf 14563877001) (lf 123157785346106) (lf 14563877001) (lf 14563877001)) (lf 16443187381) (lf 14497235142) (lf 3375389)) (node (node (lf 10671562897) (lf 16107044965) (lf 10671562897) (lf 10671562897)) (lf 68723839311917) (lf 9298167940976811344028) (lf 3277139))) (node (node (node (lf 13745036271623) (lf 10939990040) (lf 13745036271623) (lf 13745036271623)) (lf 102816082665643) (lf 58829979639883) (lf 139104396091565)) (node (node (lf 113811198828687) (lf 13825064995) (lf 113811198828687) (lf 113811198828687)) (lf 106114751783085) (lf 132505178595529) (lf 16980549869)) (node (node (lf 85232590831888008332066826) (lf 131954281152576) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 12349530278) (lf 14564270233) (lf 3162407)) (node (node (lf 1008911880251736208) (lf 16912449656) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 139100905906333) (lf 1843417) (lf 3490145))) (node (node (node (lf 13624254603) (lf 138548666662936) (lf 13624254603) (lf 13624254603)) (lf 3020251149) (lf 8043708269824413548682) (lf 132506789224625)) (node (node (lf 5570207763) (lf 105564793733166) (lf 5570207763) (lf 5570207763)) (lf 1466419) (lf 63228026200147) (lf 3195139)) (node (node (lf 120409073868947) (lf 16241279043) (lf 120409073868947) (lf 120409073868947)) (lf 106115288719513) (lf 53332555817045) (lf 3211577)) (node (lf 827445) (lf 581699) (lf 15235342503) (lf 3539307)))) (node (node (node (node (lf 9518817198302440800262) (lf 3187075) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11745419399) (lf 1026937276964864194) (lf 1630362445917470794)) (node (node (lf 1171471) (lf 10603487262) (lf 1171471) (lf 1171471)) (lf 1360113478899417102) (lf 15906611405) (lf 68727329415253)) (node (node (lf 954862087519273109) (lf 12214640694) (lf 954862087519273109) (lf 954862087519273109)) (lf 3825639445) (lf 7852433429) (lf 3178773)) (node (node (lf 17044242358287) (lf 133055537627226) (lf 17044242358287) (lf 17044242358287)) (lf 103366643761306) (lf 139103053766861) (lf 3342661))) (node (node (node (lf 1543626759) (lf 9664225296) (lf 1543626759) (lf 1543626759)) (lf 15637881001) (lf 7047094345) (lf 68727060930637)) (node (node (lf 87420906365063) (lf 10604183582) (lf 87420906365063) (lf 87420906365063)) (lf 35737416622121) (lf 53331750412361) (lf 8121131065)) (node (node (lf 17044376608787) (lf 131953878499386) (lf 17044376608787) (lf 17044376608787)) (lf 9002857885867424759956) (lf 1720518) (lf 3359007)) (node (node (lf 15100797073) (lf 983141) (lf 15100797073) (lf 15100797073)) (lf 106115557187765) (lf 1843297) (lf 3293529))) (node (node (node (lf 92919001391241) (lf 105563317338136) (lf 92919001391241) (lf 92919001391241)) (lf 129205167038635) (lf 99740291233316286277107722) (lf 9298240007367613317292)) (node (node (lf 1187857) (lf 1876003) (lf 1187857) (lf 1187857)) (lf 97318524493969) (lf 132505178595473) (lf 16980484285)) (node (node (lf 102815008792731) (lf 13825065027) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558553) (lf 1558296054712647706) (lf 3162411)) (node (lf 352291) (lf 1441187618913452080) (lf 16309379299) (lf 3195235))) (node (node (node (lf 11476885643) (lf 95667980976156) (lf 11476885643) (lf 11476885643)) (lf 4094009357) (lf 1679437) (lf 7852679251)) (node (node (lf 3422773267) (lf 119858445107246) (lf 3422773267) (lf 3422773267)) (lf 100617462112403) (lf 14295916691) (lf 3285391)) (node (node (lf 8043618171440365453450) (lf 16912449603) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 864792845495992472) (lf 68725718605909) (lf 3506491)) (node (lf 1482915) (lf 1630403) (lf 15570878630) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (lf 3288670247) (lf 13893181639) (lf 130307900334251)) (node (node (lf 25840603766799) (lf 102265185058846) (lf 25840603766799) (lf 25840603766799)) (lf 97318524510351) (lf 1504246261309063238) (lf 112434528969722038816768052)) (node (node (lf 30238650327059) (lf 133053121708086) (lf 30238650327059) (lf 30238650327059)) (lf 7852171285) (lf 16443416787) (lf 3162391)) (node (node (lf 157232243359758) (lf 15369764960) (lf 157232243359758) (lf 157232243359758)) (lf 35738222026805) (lf 123709890928797) (lf 3162443))) (node (node (node (lf 4764917767) (lf 128652524994576) (lf 4764917767) (lf 4764917767)) (lf 32438747504683) (lf 14564270279) (lf 110016824881924623227781164)) (node (node (lf 113810124972175) (lf 12214255651) (lf 113810124972175) (lf 113810124972175)) (lf 62125695688721) (lf 62127843434513) (lf 66528306077785)) (node (node (lf 50031738724379) (lf 12885450816) (lf 50031738724379) (lf 50031738724379)) (lf 3825655831) (lf 66526963769417) (lf 3490079)) (node (node (lf 15100780697) (lf 133056611369066) (lf 15100780697) (lf 15100780697)) (lf 103916399665309) (lf 193520556802136) (lf 3490139))) (node (node (node (lf 2885787659) (lf 119856968712216) (lf 2885787659) (lf 2885787659)) (lf 129204361715851) (lf 129207314784459) (lf 1657386792527921200)) (node (node (lf 10035389090457605750796) (lf 16107462768) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 132503030849681) (lf 132506252353737) (lf 2072801)) (node (node (lf 102814874558603) (lf 15033172035) (lf 102814874558603) (lf 102814874558603)) (lf 66524816023605) (lf 120410684874907) (lf 3359023)) (node (lf 1400995) (lf 175926222979120) (lf 893029) (lf 3178857))) (node (node (node (lf 1155085) (lf 10469531676) (lf 1155085) (lf 1155085)) (lf 12684992683) (lf 6241787981) (lf 7718199347)) (node (node (lf 12013756563) (lf 128654538260526) (lf 12013756563) (lf 12013756563)) (lf 102816619585683) (lf 14698569875) (lf 3416479)) (node (node (lf 33537050976269) (lf 13825253454) (lf 33537050976269) (lf 33537050976269)) (lf 33539064422427) (lf 68725987057749) (lf 3375425)) (node (lf 1482925) (lf 630857) (lf 66528037642281) (lf 3482023)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (lf 7046832169) (lf 13893165191) (lf 129758144512170)) (node (node (lf 43432789794827) (lf 113260301500446) (lf 43432789794827) (lf 43432789794827)) (lf 96768768688294) (lf 113813078204559) (lf 1103514964915290292)) (node (node (lf 48932092846101) (lf 12482797626) (lf 48932092846101) (lf 48932092846101)) (lf 12148170901) (lf 14564368533) (lf 3522841)) (node (node (lf 10671595673) (lf 15033368672) (lf 10671595673) (lf 10671595673)) (lf 68723570860085) (lf 139103053717661) (lf 3457359))) (node (node (node (lf 13355835527) (lf 138548129792016) (lf 13355835527) (lf 13355835527)) (lf 58827026554891) (lf 15638143177) (lf 139104127639757)) (node (node (lf 113811198697611) (lf 12885426211) (lf 113811198697611) (lf 113811198697611)) (lf 35737416572945) (lf 123709085573325) (lf 1711436585663037532)) (node (node (lf 50029859659787) (lf 123158187999296) (lf 50029859659787) (lf 50029859659787)) (lf 101717107957927) (lf 15101272277) (lf 3227941)) (node (node (lf 12953264273) (lf 16107110512) (lf 12953264273) (lf 12953264273)) (lf 139100906021021) (lf 15101305049) (lf 3375457))) (node (node (node (lf 5033517067) (lf 128653061865496) (lf 5033517067) (lf 5033517067)) (lf 8633913990596238000266) (lf 120410416439435) (lf 16175177905)) (node (node (lf 114910844559503) (lf 1335416) (lf 114910844559503) (lf 114910844559503)) (lf 132504104607913) (lf 8855446076609906966672) (lf 1843393)) (node (node (lf 120407194820755) (lf 15704342595) (lf 120407194820755) (lf 120407194820755)) (lf 94300641405253634983526424) (lf 120960977551514) (lf 3522863)) (node (lf 368681) (lf 1581245) (lf 1941733) (lf 3359083))) (node (node (node (lf 9887797121270329483274) (lf 123155772080156) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 11879686285) (lf 6241755149) (lf 134706483585203)) (node (node (lf 1220629) (lf 138550143057966) (lf 1220629) (lf 1220629)) (lf 6863008549520194945170) (lf 1744981) (lf 3383707)) (node (node (lf 10478164998020038557708) (lf 133054732320846) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 11584825526706189451290) (lf 68725987057693) (lf 3506497)) (node (lf 1368103) (lf 11953940565911115726914) (lf 16175145161) (lf 3309941))))) (node (node (node (node (node (lf 155655) (lf 3342711) (lf 155655) (lf 155655)) (lf 11342766215) (lf 1876169) (lf 59930565173291)) (node (node (lf 95118293082253) (lf 133051376877596) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 13758980237) (lf 133605831098546)) (node (node (lf 99516339626131) (lf 113261912113206) (lf 99516339626131) (lf 99516339626131)) (lf 3557187605) (lf 7852466261) (lf 3162383)) (node (node (lf 14832607389) (lf 15369715802) (lf 14832607389) (lf 14832607389)) (lf 846779546229620890) (lf 123709890977949) (lf 3227973))) (node (node (node (lf 1543577607) (lf 100065222246416) (lf 1543577607) (lf 1543577607)) (lf 15637749927) (lf 7047028807) (lf 62129722712141)) (node (node (lf 87420906365067) (lf 128653464518686) (lf 87420906365067) (lf 87420906365067)) (lf 1450033) (lf 1712209) (lf 205616728391734)) (node (node (lf 14564139161) (lf 12483076154) (lf 14564139161) (lf 14564139161)) (lf 12685058197) (lf 1769682) (lf 3391773)) (node (node (lf 12953313433) (lf 16108003440) (lf 12953313433) (lf 12953313433)) (lf 68723839311901) (lf 9298167940976811278492) (lf 3293523))) (node (node (node (lf 22541129293831) (lf 95667712540696) (lf 22541129293831) (lf 22541129293831)) (lf 96218878664843) (lf 58829174300683) (lf 132507057627309)) (node (node (lf 6420178585566483398790) (lf 13825761358) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 97318524526737) (lf 114912858284177) (lf 16980549853)) (node (node (lf 85232590957988797898440714) (lf 133053792796736) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 12282380454) (lf 1008925627771322520) (lf 3211559)) (node (lf 1008911880251703440) (lf 9298023808193998979228) (lf 1843409) (lf 3514795))) (node (node (node (lf 10403045515) (lf 86871887822876) (lf 10403045515) (lf 10403045515)) (lf 7315234859) (lf 8634004080183119200394) (lf 16174948529)) (node (node (lf 1812127763) (lf 11677491246) (lf 1812127763) (lf 1812127763)) (lf 63225878454323) (lf 12470512450370236071954) (lf 3227907)) (node (node (lf 120409073868939) (lf 16241942642) (lf 120409073868939) (lf 120409073868939)) (lf 101717107875993) (lf 53332555817037) (lf 3359035)) (node (lf 10773348927599370633250) (lf 614467) (lf 15571108038) (lf 3244397)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (lf 12282290311) (lf 1630279) (lf 1630362445917470762)) (node (node (lf 43431850270731) (lf 10940039198) (lf 43431850270731) (lf 43431850270731)) (lf 1360113478899384334) (lf 15906480269) (lf 68727329415221)) (node (node (lf 17044108140563) (lf 15369420854) (lf 17044108140563) (lf 17044108140563)) (lf 7852204085) (lf 102762974726248130400632852) (lf 3227925)) (node (node (lf 1288046537603203086) (lf 14630715482) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 846779546229620890) (lf 121510733389981) (lf 3162439))) (node (node (node (lf 2617368583) (lf 113259361976336) (lf 2617368583) (lf 2617368583)) (lf 15637749897) (lf 7047159881) (lf 68727060930605)) (node (node (lf 96216999387271) (lf 138549069316126) (lf 96216999387271) (lf 96216999387271)) (lf 62125695688745) (lf 62127843434569) (lf 8121032793)) (node (node (lf 17044376608779) (lf 133053390143546) (lf 17044376608779) (lf 17044376608779)) (lf 1499191) (lf 1777753) (lf 3408159)) (node (node (lf 15101075615) (lf 1876088) (lf 15101075615) (lf 15101075615)) (lf 106115557187757) (lf 53332555800657) (lf 3359067))) (node (node (node (lf 900812294115631238) (lf 10201096216) (lf 900812294115631238) (lf 900812294115631238)) (lf 129204227498123) (lf 120410416455883) (lf 1974385)) (node (node (lf 26939175854093) (lf 1876131) (lf 26939175854093) (lf 26939175854093)) (lf 132503030849705) (lf 132506252353741) (lf 16980353213)) (node (node (lf 120407194837147) (lf 13826023502) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023607) (lf 1558296054712582170) (lf 3244331)) (node (lf 417827) (lf 1441187618913452080) (lf 8929278099347788546210) (lf 3260771))) (node (node (node (lf 13624369291) (lf 100066027552796) (lf 13624369291) (lf 13624369291)) (lf 7315365933) (lf 5436448843) (lf 7852679219)) (node (node (lf 5570256915) (lf 123156980039726) (lf 5570256915) (lf 5570256915)) (lf 133602945179827) (lf 133605361361107) (lf 3293443)) (node (node (lf 8043618172539877081226) (lf 16913031292) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 864792845495894168) (lf 51133398294557) (lf 3522875)) (node (lf 1417385) (lf 1663171) (lf 15168225446) (lf 3375473)))) (node (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (lf 3825541159) (lf 1646791) (lf 130307900137643)) (node (node (lf 43432789811215) (lf 105563719991326) (lf 43432789811215) (lf 43432789811215)) (lf 97318524477583) (lf 1504246261309063182) (lf 139104664576213)) (node (node (lf 30238650327047) (lf 12214796342) (lf 30238650327047) (lf 30238650327047)) (lf 93091568025198314593337364) (lf 14295916693) (lf 3211543)) (node (node (lf 157232243326990) (lf 128657893703776) (lf 157232243326990) (lf 157232243326990)) (lf 35738222026797) (lf 139103322218701) (lf 3342667))) (node (node (node (lf 4765048839) (lf 131951059927056) (lf 4765048839) (lf 4765048839)) (lf 58827026571307) (lf 15638012103) (lf 139104396091627)) (node (node (lf 113811198713999) (lf 12215148598) (lf 113811198713999) (lf 113811198713999)) (lf 35737416605713) (lf 62128917192781) (lf 66527500640313)) (node (node (lf 32437673615379) (lf 13087801408) (lf 32437673615379) (lf 32437673615379)) (lf 3691405351) (lf 53332287234073) (lf 3522847)) (node (node (lf 12953297041) (lf 15704457322) (lf 12953297041) (lf 12953297041)) (lf 139100906021045) (lf 193520556802128) (lf 3539291))) (node (node (node (lf 1812062219) (lf 123155503644696) (lf 1812062219) (lf 1812062219)) (lf 129205167022219) (lf 120410282221707) (lf 1657386792527724592)) (node (node (lf 10035389090457605750792) (lf 16241279011) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 106114751766673) (lf 123709085524113) (lf 2072769)) (node (node (lf 120407060603019) (lf 15033983072) (lf 120407060603019) (lf 120407060603019)) (lf 35737953443865) (lf 120960977617098) (lf 3408175)) (node (lf 1466531) (lf 1441187618913452080) (lf 958565) (lf 3211625))) (node (node (node (lf 15944059559947) (lf 13087506460) (lf 15944059559947) (lf 15944059559947)) (lf 11611234445) (lf 7315529805) (lf 13651113095330339110962)) (node (node (lf 14161240211) (lf 131953073193006) (lf 14161240211) (lf 14161240211)) (lf 133603213631667) (lf 16309182611) (lf 3482023)) (node (node (lf 51129237020685) (lf 15369617486) (lf 51129237020685) (lf 51129237020685)) (lf 1414163272303001642) (lf 53332555767837) (lf 3408193)) (node (lf 1876141) (lf 696393) (lf 62129453998121) (lf 3506545)))) (node (node (node (node (lf 1597587) (lf 83572547584016) (lf 1597587) (lf 1597587)) (lf 7046897705) (lf 13893165191) (lf 129758144315562)) (node (node (lf 43432789794823) (lf 119857371365406) (lf 43432789794823) (lf 43432789794823)) (lf 792729753094504590) (lf 114363102478534) (lf 1135041811574325428)) (node (node (lf 10330573028832560971784) (lf 13087752250) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 16443154611) (lf 16443482325) (lf 3162395)) (node (node (lf 10671595665) (lf 138553498501216) (lf 10671595665) (lf 10671595665)) (lf 68723570860077) (lf 139103053652125) (lf 3490127))) (node (node (node (lf 13356032135) (lf 85772107743256) (lf 13356032135) (lf 13356032135)) (lf 58827831861259) (lf 15638012041) (lf 139104127639725)) (node (node (lf 96217938911367) (lf 12886237248) (lf 96217938911367) (lf 96217938911367)) (lf 62126769446953) (lf 132505178595533) (lf 1711436585663037500)) (node (node (lf 50031738740763) (lf 12885729344) (lf 50031738740763) (lf 50031738740763)) (lf 101167352135846) (lf 14564368537) (lf 3260709)) (node (node (lf 15100747921) (lf 138554572243056) (lf 15100747921) (lf 15100747921)) (lf 106115557073053) (lf 15101305049) (lf 3408225))) (node (node (node (lf 9597722763) (lf 131951596797976) (lf 9597722763) (lf 9597722763)) (lf 8633913991695749628042) (lf 129206509461643) (lf 132507057660081)) (node (node (lf 7674638247921714299016) (lf 16912769148) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030800529) (lf 8855446076609906933904) (lf 138554573062336)) (node (node (lf 102815008776331) (lf 15705071722) (lf 102815008776331) (lf 102815008776331)) (lf 106115288719541) (lf 990912328639266970) (lf 3162419)) (node (lf 434217) (lf 1581241) (lf 2007269) (lf 3391851))) (node (node (node (lf 9887797121271134789642) (lf 10469810204) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 15906250925) (lf 7315496973) (lf 133605898215603)) (node (node (lf 15944596496403) (lf 102266795671606) (lf 15944596496403) (lf 15944596496403)) (lf 8929061900174174208146) (lf 5973385299) (lf 3178761)) (node (node (lf 12684861595) (lf 13825409102) (lf 12684861595) (lf 12684861595)) (lf 1414162721943142426) (lf 105181121517887267174711324) (lf 3522881)) (node (lf 10846928731713944436742) (lf 1679555) (lf 16175145129) (lf 3342709))))) (node (node (node (node (node (lf 286727) (lf 3424633) (lf 286727) (lf 286727)) (lf 100617059360903) (lf 1745101) (lf 59930564976683)) (node (node (lf 774704907479523466) (lf 10469965852) (lf 774704907479523466) (lf 774704907479523466)) (lf 26941189349391) (lf 14832771277) (lf 2007157)) (node (node (lf 954862087250813074) (lf 119858981978166) (lf 954862087250813074) (lf 954862087250813074)) (lf 7852171315) (lf 5973385237) (lf 3457297)) (node (node (lf 8117414155484147122316) (lf 128657491050586) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103366643826858) (lf 139103053766869) (lf 3260741))) (node (node (node (lf 2617319431) (lf 102264245534736) (lf 2617319431) (lf 2617319431)) (lf 12416589993) (lf 4899528713) (lf 62129722712109)) (node (node (lf 96216999387275) (lf 131951999451166) (lf 96216999387275) (lf 96216999387275)) (lf 35737416622125) (lf 53331750412365) (lf 8121131113)) (node (node (lf 972878684850651272) (lf 15369453626) (lf 972878684850651272) (lf 972878684850651272)) (lf 16443220149) (lf 14497235142) (lf 3490077)) (node (node (lf 15100797081) (lf 16241279077) (lf 15100797081) (lf 15100797081)) (lf 68723570810909) (lf 9298154428528259072156) (lf 3342675))) (node (node (node (lf 40133315338247) (lf 100065759117336) (lf 40133315338247) (lf 40133315338247)) (lf 129204361732267) (lf 99739700883462732043010058) (lf 9298240007368016167116)) (node (node (lf 7600770206283894702214) (lf 14630469667) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 132503030849709) (lf 132506252353743) (lf 16980549821)) (node (node (lf 87421711769747) (lf 12885884992) (lf 87421711769747) (lf 87421711769747)) (lf 1515577) (lf 1794139) (lf 3309863)) (node (lf 1008911880117485712) (lf 1581121) (lf 1859683) (lf 3539297))) (node (node (node (lf 11476787339) (lf 10469269532) (lf 11476787339) (lf 11476787339)) (lf 4094042157) (lf 8634058123378647646346) (lf 1085497268139327664)) (node (node (lf 3422740499) (lf 13087653934) (lf 3422740499) (lf 3422740499)) (lf 92487031301390908245950482) (lf 14698586323) (lf 3252619)) (node (node (lf 6862900449933387776138) (lf 983107) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 106115288703129) (lf 68725987057755) (lf 3391803)) (node (lf 1384611) (lf 680003) (lf 15571108006) (lf 3260781)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (lf 6715398561535624495238) (lf 1468213065706651654) (lf 1630362445917274154)) (node (node (lf 17043571204103) (lf 95668115193886) (lf 17043571204103) (lf 17043571204103)) (lf 1360112928808026126) (lf 8707854109071898132620) (lf 68727597867093)) (node (node (lf 17044108140551) (lf 128655075131446) (lf 17044108140551) (lf 17044108140551)) (lf 4094074901) (lf 14564368595) (lf 3277077)) (node (node (lf 1288046537603203086) (lf 138553095848026) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 102816283967642) (lf 139103053766813) (lf 3211591))) (node (node (node (lf 4764852231) (lf 119856431841296) (lf 4764852231) (lf 4764852231)) (lf 8560118009301034123400) (lf 7047028745) (lf 110016382146554406048989228)) (node (node (lf 113809185431687) (lf 11677319203) (lf 113809185431687) (lf 113809185431687)) (lf 35737416622097) (lf 62128917192783) (lf 8121032761)) (node (node (lf 32437673631771) (lf 12483231802) (lf 32437673631771) (lf 32437673631771)) (lf 3825655859) (lf 66526963769429) (lf 3440927)) (node (node (lf 10537345169) (lf 16913309820) (lf 10537345169) (lf 10537345169)) (lf 106115557187741) (lf 1585320401323098192) (lf 3391835))) (node (node (node (lf 1138699) (lf 13087473688) (lf 1138699) (lf 1138699)) (lf 102816082649227) (lf 129206509478091) (lf 62129454063665)) (node (node (lf 26939175837705) (lf 15704809578) (lf 26939175837705) (lf 26939175837705)) (lf 106114751783057) (lf 123709085556881) (lf 1139544861982818492)) (node (node (lf 102814874558611) (lf 14630469699) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136281) (lf 1558295504352788506) (lf 3309867)) (node (lf 811043) (lf 175926223011896) (lf 827491) (lf 3309923))) (node (node (node (lf 13624500363) (lf 102265050841116) (lf 13624500363) (lf 13624500363)) (lf 7315234829) (lf 6241755211) (lf 64329148424243)) (node (node (lf 5570453523) (lf 11677769774) (lf 5570453523) (lf 5570453523)) (lf 133603213615283) (lf 133604958691475) (lf 3326211)) (node (node (lf 1286173) (lf 119860592590926) (lf 1286173) (lf 1286173)) (lf 864792845361676440) (lf 51133398229021) (lf 3277117)) (node (lf 1482921) (lf 1728707) (lf 1908841) (lf 3408241)))) (node (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (lf 7046766631) (lf 13490512007) (lf 129207851638955)) (node (node (lf 43433863553039) (lf 10603749406) (lf 43433863553039) (lf 43433863553039)) (lf 96218744414351) (lf 1504246261309030414) (lf 139104664576181)) (node (node (lf 10256632912558071889926) (lf 138550679928886) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12416622771) (lf 14832836821) (lf 3277079)) (node (node (lf 10671579279) (lf 131956428636256) (lf 10671579279) (lf 10671579279)) (lf 35738222026781) (lf 123709890863261) (lf 3359055))) (node (node (node (lf 13355786375) (lf 133050571571216) (lf 13355786375) (lf 13355786375)) (lf 58827831877675) (lf 14564335817) (lf 132507057873101)) (node (node (lf 96217938911371) (lf 12482723875) (lf 96217938911371) (lf 96217938911371)) (lf 62126769446957) (lf 62128917192777) (lf 13872496542763149099064)) (node (node (lf 50029859659795) (lf 113262583201856) (lf 50029859659795) (lf 50029859659795)) (lf 3691405335) (lf 66526963769369) (lf 3178789)) (node (node (lf 15100780689) (lf 138554169589866) (lf 15100780689) (lf 15100780689)) (lf 103916399599773) (lf 193520556769360) (lf 3244381))) (node (node (node (lf 2885902347) (lf 10201374744) (lf 2885902347) (lf 2885902347)) (lf 6862972516324592599178) (lf 129206375243915) (lf 1657386792259289136)) (node (node (lf 10035389090457605734408) (lf 16241680498) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 132504104607917) (lf 132505178546321) (lf 1974497)) (node (node (lf 120409073885339) (lf 1876035) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023593) (lf 990912328639266970) (lf 3457327)) (node (lf 1859747) (lf 12953559225) (lf 1876195) (lf 3309929))) (node (node (node (lf 24740957921293) (lf 113260167282716) (lf 24740957921293) (lf 24740957921293)) (lf 15906218155) (lf 5436448781) (lf 134706483716307)) (node (node (lf 14161436819) (lf 133052584837166) (lf 14161436819) (lf 14161436819)) (lf 133602945163411) (lf 133605361344659) (lf 3514795)) (node (node (lf 10478164998020038606868) (lf 128656685744206) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1414163272303001626) (lf 68725987057741) (lf 3440961)) (node (lf 1876149) (lf 696397) (lf 13282160193960214593576) (lf 3539313)))) (node (node (node (node (lf 873787397950750854) (lf 85771570872336) (lf 873787397950750854) (lf 873787397950750854)) (lf 7046766601) (lf 1630343) (lf 129207784521898)) (node (node (lf 43433863536647) (lf 123155906297886) (lf 43433863536647) (lf 43433863536647)) (lf 96768768688270) (lf 114363102478478) (lf 991347)) (node (node (lf 14563877013) (lf 113262180548666) (lf 14563877013) (lf 14563877013)) (lf 12685090997) (lf 16443416725) (lf 3244315)) (node (node (lf 12953313437) (lf 15704342629) (lf 12953313437) (lf 12953313437)) (lf 68723570860061) (lf 9298167940976811344076) (lf 3539279))) (node (node (node (lf 891803995215036551) (lf 86871619387416) (lf 891803995215036551) (lf 891803995215036551)) (lf 90067113590792198824411146) (lf 1663051) (lf 130307900154029)) (node (node (lf 113810124955783) (lf 1335363) (lf 113810124955783) (lf 113810124955783)) (lf 62125695639569) (lf 114912858316945) (lf 1711436585662906428)) (node (node (lf 50031738707987) (lf 15369502784) (lf 50031738707987) (lf 50031738707987)) (lf 12349530290) (lf 15101272265) (lf 3309861)) (node (node (lf 15101075609) (lf 16241328242) (lf 15101075609) (lf 15101075609)) (lf 139101174472861) (lf 1843421) (lf 3440993))) (node (node (node (lf 10403029131) (lf 133051108442136) (lf 10403029131) (lf 10403029131)) (lf 1417261) (lf 129207314768011) (lf 16175145169)) (node (node (lf 1204243) (lf 100067235512366) (lf 1204243) (lf 1204243)) (lf 132504104607889) (lf 8855446076609772716176) (lf 3162371)) (node (node (lf 120407194820747) (lf 16107044931) (lf 120407194820747) (lf 120407194820747)) (lf 101717107974297) (lf 120410617757850) (lf 3309875)) (node (lf 434221) (lf 1581233) (lf 15638225095) (lf 3457387))) (node (node (node (lf 86321394720907) (lf 15369207836) (lf 86321394720907) (lf 86321394720907)) (lf 15906349229) (lf 14027432139) (lf 134156727894226)) (node (node (lf 10182836931263069331474) (lf 105565330604086) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1482805) (lf 7852433491) (lf 3178765)) (node (node (lf 14832345243) (lf 138552290541646) (lf 14832345243) (lf 14832345243)) (lf 103916399648939) (lf 123709890978005) (lf 3547567)) (node (lf 100617059377319) (lf 1745091) (lf 15638012073) (lf 3252619))))) (node (node (node (node (node (lf 548871) (lf 3449251) (lf 548871) (lf 548871)) (lf 12282355879) (lf 1876173) (lf 58830516477995)) (node (node (lf 918828891648401546) (lf 138548935098396) (lf 918828891648401546) (lf 918828891648401546)) (lf 1360113478899417126) (lf 15906513101) (lf 68727597867123)) (node (node (lf 954862087519248530) (lf 123157516910646) (lf 954862087519248530) (lf 954862087519248530)) (lf 4094107701) (lf 6241820693) (lf 3522833)) (node (node (lf 1302559) (lf 131956025983066) (lf 1302559) (lf 1302559)) (lf 103366643826842) (lf 121510733455517) (lf 3293509))) (node (node (node (lf 4764803079) (lf 105562780467216) (lf 4764803079) (lf 4764803079)) (lf 15637815465) (lf 5973352521) (lf 68726792478765)) (node (node (lf 113809185431691) (lf 133051511095326) (lf 113809185431691) (lf 113809185431691)) (lf 62125695688749) (lf 62127843434573) (lf 8121131097)) (node (node (lf 1269787) (lf 128655343566906) (lf 1269787) (lf 1269787)) (lf 16443154581) (lf 1769670) (lf 3522845)) (node (node (lf 12953313425) (lf 16242221170) (lf 12953313425) (lf 12953313425)) (lf 95509714816837451367415836) (lf 9298167940976408625308) (lf 3424597))) (node (node (node (lf 9740205152083120300038) (lf 102264782405656) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 102815948431499) (lf 99740291179273090748661770) (lf 9298226494919463764140)) (node (node (lf 7600842263877932630150) (lf 14631067738) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 106114751783081) (lf 123709085573265) (lf 16980484317)) (node (node (lf 87421711769739) (lf 138551351017536) (lf 87421711769739) (lf 87421711769739)) (lf 35737953558581) (lf 1558296054712647754) (lf 3326247)) (node (lf 319523) (lf 35738222010417) (lf 13060808269526108487714) (lf 3162467))) (node (node (node (lf 13624270987) (lf 10940022812) (lf 13624270987) (lf 13624270987)) (lf 3288702989) (lf 8634058124478159274122) (lf 1990771)) (node (node (lf 5570224147) (lf 113261375242286) (lf 5570224147) (lf 5570224147)) (lf 102816619602099) (lf 16309199059) (lf 3260675)) (node (node (lf 8043492070650799079562) (lf 1597560) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 106115288604825) (lf 53332555816989) (lf 3473723)) (node (lf 1417379) (lf 811075) (lf 127558517047462) (lf 3309933)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 13893181639) (lf 1630361895557480490)) (node (node (lf 43431850270727) (lf 100066161770526) (lf 43431850270727) (lf 43431850270727)) (lf 97318524510375) (lf 1695823) (lf 68727597867061)) (node (node (lf 30238650343447) (lf 131953610063926) (lf 30238650343447) (lf 30238650343447)) (lf 7852236853) (lf 14832804051) (lf 3293461)) (node (node (lf 157232243359766) (lf 15033213024) (lf 157232243359766) (lf 157232243359766)) (lf 1548349) (lf 139103322218709) (lf 3342663))) (node (node (node (lf 2617434119) (lf 123154966773776) (lf 2617434119) (lf 2617434119)) (lf 1400875) (lf 14027399367) (lf 110016824868412175078228012)) (node (node (lf 96217938927759) (lf 11678277678) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446959) (lf 53331750412305) (lf 8120901689)) (node (node (lf 50029859676187) (lf 138550948364346) (lf 50029859676187) (lf 50029859676187)) (lf 3825655847) (lf 53332287332377) (lf 3473695)) (node (node (lf 12953297049) (lf 131957099724906) (lf 12953297049) (lf 12953297049)) (lf 139101174472891) (lf 1585320401323098192) (lf 3473755))) (node (node (node (lf 1006739467) (lf 113259898847256) (lf 1006739467) (lf 1006739467)) (lf 129205167055019) (lf 113813212455051) (lf 1657386792527921232)) (node (node (lf 44531361882121) (lf 16107044899) (lf 44531361882121) (lf 44531361882121)) (lf 132504104607919) (lf 132505178579089) (lf 2072817)) (node (node (lf 120407060603027) (lf 14631329882) (lf 120407060603027) (lf 120407060603027)) (lf 35737953542169) (lf 121510733373595) (lf 3326251)) (node (lf 1368227) (lf 175926223011888) (lf 860261) (lf 3342691))) (node (node (node (lf 7453250302387237781643) (lf 105563585773596) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879686315) (lf 5167996941) (lf 7718330419)) (node (node (lf 12013707411) (lf 15369355310) (lf 12013707411) (lf 12013707411)) (lf 133602810945683) (lf 16309248211) (lf 3350935)) (node (node (lf 15944730714125) (lf 123159127523406) (lf 15944730714125) (lf 15944730714125)) (lf 1531963) (lf 68725718605853) (lf 3350935)) (node (lf 1876137) (lf 1859779) (lf 66528037642313) (lf 3457393)))) (node (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (lf 3825606697) (lf 1695943) (lf 129758144512202)) (node (node (lf 25840603750411) (lf 13087522846) (lf 25840603750411) (lf 25840603750411)) (lf 792729753094504590) (lf 1504245711217672206) (lf 134706483601589)) (node (node (lf 1253401) (lf 105565599039546) (lf 1253401) (lf 1253401)) (lf 12685058227) (lf 16443449557) (lf 3293463)) (node (node (lf 10671571086) (lf 133055940280416) (lf 10671571086) (lf 10671571086)) (lf 68723839311931) (lf 139103322218653) (lf 3408207))) (node (node (node (lf 11208351879) (lf 9664659472) (lf 11208351879) (lf 11208351879)) (lf 58827831894059) (lf 15638077641) (lf 132507057873069)) (node (node (lf 113810124955787) (lf 12483584058) (lf 113810124955787) (lf 113810124955787)) (lf 62125695672337) (lf 62128917192721) (lf 2072701)) (node (node (lf 32437673615371) (lf 119859653066816) (lf 32437673615371) (lf 32437673615371)) (lf 3691307031) (lf 12691900403601361141784) (lf 3195173)) (node (node (lf 15101075613) (lf 133057014022256) (lf 15101075613) (lf 15101075613)) (lf 139100906021037) (lf 1585320401323098192) (lf 3318163))) (node (node (node (lf 5033385995) (lf 15369175064) (lf 5033385995) (lf 5033385995)) (lf 8633859947400709554314) (lf 129207314800843) (lf 16175177961)) (node (node (lf 114908697059465) (lf 983075) (lf 114908697059465) (lf 114908697059465)) (lf 132503030833297) (lf 8265082710607389065360) (lf 1974465)) (node (node (lf 102815008776339) (lf 1876163) (lf 102815008776339) (lf 102815008776339)) (lf 66524816023577) (lf 120960977617050) (lf 3506479)) (node (lf 434211) (lf 12953559217) (lf 1908965) (lf 3342697))) (node (node (node (lf 42333143965709) (lf 119857237147676) (lf 42333143965709) (lf 42333143965709)) (lf 12685025453) (lf 7315628109) (lf 134706483716275)) (node (node (lf 945853788618653843) (lf 11677925422) (lf 945853788618653843) (lf 945853788618653843)) (lf 133603213598867) (lf 8929206032956583854226) (lf 3547567)) (node (node (lf 10478164998020038606860) (lf 131955220676686) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1414163272302936090) (lf 53332555702301) (lf 3473729)) (node (lf 1026919682631073954) (lf 827469) (lf 13282196222757233557544) (lf 3359091)))) (node (node (node (node (lf 1105927) (lf 86871082516496) (lf 1105927) (lf 1105927)) (lf 11879653543) (lf 1646665) (lf 1941613)) (node (node (lf 43433863667727) (lf 10604027934) (lf 43433863667727) (lf 43433863667727)) (lf 96768768655502) (lf 114363102445710) (lf 991287)) (node (node (lf 119309428007061) (lf 119859250413626) (lf 119309428007061) (lf 119309428007061)) (lf 12416622741) (lf 14564352199) (lf 3293467)) (node (node (lf 15100797085) (lf 15705350250) (lf 15100797085) (lf 15100797085)) (lf 68723839311925) (lf 8265136760400524181660) (lf 3162451))) (node (node (node (lf 1122313) (lf 10200834072) (lf 1122313) (lf 1122313)) (lf 90068884532266470469812234) (lf 50033081294923) (lf 139104396091597)) (node (node (lf 113811198697607) (lf 1597603) (lf 113811198697607) (lf 113811198697607)) (lf 62126769446929) (lf 123709085573321) (lf 1711436585126035516)) (node (node (lf 50031738707979) (lf 128655746220096) (lf 50031738707979) (lf 50031738707979)) (lf 101167352135846) (lf 15101272217) (lf 3326245)) (node (node (lf 1008911880251736216) (lf 138554706460786) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 139100905971869) (lf 15101272273) (lf 3473761))) (node (node (node (lf 11476770955) (lf 10201530392) (lf 11476770955) (lf 11476770955)) (lf 4094009387) (lf 8634058124478226456770) (lf 16175145137)) (node (node (lf 1543675923) (lf 102266258800686) (lf 1543675923) (lf 1543675923)) (lf 8855301943827363070096) (lf 1728595) (lf 3187075)) (node (node (lf 120409073901723) (lf 16107724912) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719529) (lf 1810525) (lf 3473717)) (node (lf 827437) (lf 1597507) (lf 15637995687) (lf 3506539))) (node (node (node (lf 95117487743115) (lf 128653330300956) (lf 95117487743115) (lf 95117487743115)) (lf 15906218125) (lf 14832738507) (lf 134156727894194)) (node (node (lf 10182981046451145187346) (lf 12214362166) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3825639475) (lf 5704933397) (lf 3244301)) (node (node (lf 12684861589) (lf 123159932829786) (lf 12684861589) (lf 12684861589)) (lf 103916399583387) (lf 123709890977997) (lf 3178821)) (node (lf 11745435815) (lf 1679561) (lf 1080992018976014504) (lf 3277175))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23aa4e1c4ef0a41 0x23824e2c82f0562 0x209a4e3c2b1057e 0x271e4e38821055e) (w 0x10224e4c4ad0921 0x206439449cb886a 0x1dc24e7c771139b 0x273c1e749d19032)) (q (w 0x265429a885a93a7 0x4ec0c749d59372 0x276637b877a93af 0x1bd43bc49db87a2) (w 0x20124eec73107a2 0x4ec4904805900e 0x278621a854293bf 0x10224f1c5c90bc5))) (q (q (w 0x20643a849e58a82 0x27a64e687b893cf 0x27b62da89eb8326 0x1d8a4f7c9e90b69) (w 0x27ce3dc89f19032 0x27d645284b7103d 0x78c3c387b70e79 0x63a4fcc3f913ef)) (q (w 0x27443a849fb93de 0x27fe22b855293fb 0x17fa500c3450679 0x13bc2a94a038446) (w 0x281e23e89ca940b 0x20643f54a09893e 0x12f426184089417 0x283e17a833c941b)))) (q (q (q (w 0xbd434185e10685 0x284e2e486169423 0x1f8a399c6f70e65 0xfe431787830ffa) (w 0x285612782a08c5f 0xcf250bc22f0711 0x279c3f54a1985e6 0x287615783d09437)) (q (w 0x287e4c385671101 0x28863aa87f10e5d 0x21da511c3951101 0xe1a512c3cd072a) (w 0x1862513c2f702ae 0x12dc2da4a298b92 0x28b609d81909457 0x243a504ca090941))) (q (q (w 0x8a419d4a2f8402 0xa22518c2010bd2 0x1acc32a4a33846e 0x1ee43f583d10b6a) (w 0x8242f446b38ee2 0x74c17b801c946b 0x28e6263849e946f 0x28ee34e85c91311)) (q (w 0x1cd43adc8090eb5 0x19f251ec1e305ca 0x139c51fc5230a2e 0x290e1cb83ca9483) (w 0x1aea522c3210d35 0x1942523c68f0732 0x149a524c2ab0be2 0x186a525c42f086a))))) (q (q (q (q (w 0x642526c29d00ce 0x43c0c94a4f9442 0x294e4f8877094a3 0x29561cb83cd06e6) (w 0x1cec03d83f703c5 0x1c3437286e90dfe 0xc00080fd0e16 0x6c449c43f7800a)) (q (w 0x1d541454a57835e 0x64c3978a598de6 0x8401280cd14b7 0x6f44374a5d8046) (w 0x5bc52b887914bf 0x298e3fe870a94c3 0x214c42481b71075 0x29860b7804114c2))) (q (q (w 0x1c2403d83f501fd 0xfd600180010dfa 0x1bf642981b71091 0x297c41d4a6594ae) (w 0x1ed252fca6510f2 0x297a531c0ff14c6 0x298c2bd4a6582de 0x1792531c50708f2)) (q (w 0x298c2d94a67840e 0x1040b780cf0006 0xfdc188830d0d76 0x298e020804302de) (w 0x3fc28285070b5d 0x1ec37f86e50e16 0xf245308a6308f6 0x1be43b887b9101a)))) (q (q (q (w 0x8c00181930e52 0xc2406780cd0042 0x4ec02183f7061a 0xfd436f8749047a) (w 0x1452e804102de 0xfda1e4c00104c2 0x1ae435f830f04d2 0xc3418886bc8b5f)) (q (w 0x16be2d7826d07ee 0x9a6134830d07ed 0x1b961e789cf0325 0x1c241fa81dd01f9) (w 0x77c1fc40fd8006 0x1ba4181878507ee 0x11e407f870d06e6 0x9a400380030a0e))) (q (q (w 0x1b942d98a6487eb 0x1ee413480cf019a 0x1d941fa87290df2 0x8c0c9872b0de2) (w 0x400181430042 0xf2407e86df0e36 0x104022804302de 0x251c1d6892e8793)) (q (w 0xd961b281f687eb 0x10c13486e514bd 0x5bc0118021019a 0x1fa43c246e98082) (w 0x3fc1fc87098e1a 0xef41dc891681ff 0x27ac2d943bd87ea 0xef40c2855f07eb)))))) (q (q (q (q (q (w 0x203c40887ba877b 0x16bc52ec5b30e17 0x158c07f4a5f8aca 0x298600380030ac2) (w 0x297c1de887b07ea 0x8401186e50dd2 0x33c02280cd00e2 0x5bc134812701f2)) (q (w 0xf2409d80410086 0xef61dc838680e3 0xf26429819f1079 0xfd60cc81b11139) (w 0x1ba646e80c11205 0x240445980b50039 0x1be44064a5f91ba 0xf2403883f494c7))) (q (q (w 0x1f021e4c0710082 0x29963bc83f58f86 0x29ae1e78a698b66 0x227c4498a6d94c2) (w 0x2122537c199035e 0x1de41e78a71833a 0x29842d987c10dea 0xf245378855107a)) (q (w 0x9a40678045019a 0x1b7c38d81410086 0x4001804101fa 0x1e621e4c07102de) (w 0x29b443c47998fe2 0x21ec0d181a510de 0x3341e488631076 0x10c13480cf008a)))) (q (q (q (w 0x3f436f871b0282 0x5bc00080030082 0x1f0c3cd407180e2 0x12540a0c75701fb) (w 0x16bc37b881682df 0xf2613483cf0ef6 0x62c2d78a630e51 0x10c02080210046)) (q (w 0x274c0c5471b80e2 0x1e6e4f485b28317 0x20443b9487b831a 0x298e1e78a61901e) (w 0xc283847901fd 0x9a453540ff800e 0x1bd43bc83ce88f3 0x3fc53545078f82))) (q (q (w 0x9a444f889d1126 0x3fc43d4a6d82da 0x29b40c58a571276 0x8401181b1035e) (w 0x1c40678045019a 0x104021816d04d2 0x53c0a9801c94af 0x29be40c87aa94db)) (q (w 0x7841fb4a738f72 0x1bd43b441df83be 0xfde408876483c3 0x7843d84a758e56) (w 0x22dc536891e83c3 0x231c00e4a6d9236 0x5340a888c7929e 0x2032536ca6d02aa))))) (q (q (q (q (w 0x66452b4a7794de 0x236c4b5801c94af 0x24cc45d801c94f3 0x246c45b801c9177) (w 0x62c43d86fc916f 0x33c06680210046 0x77c07f826900e2 0x104022816d0086)) (q (w 0x11e453846fd94ae 0x77c07f819f10a6 0x33437e883d02da 0x295c0678043008a) (w 0x1fa439d44798082 0x1bf608081e30e1a 0xdd42a4830309fe 0x1400187630f56))) (q (q (w 0xfe4384810089ff 0x1c00185090622 0x6f444947098ba6 0x1ca40108023031a) (w 0x1dcc1e7880d0df2 0x1c2435e880f0de2 0x2272386c041008a 0x1eec386818d0b66)) (q (w 0x203c37c86f10e52 0x8401186bd101a 0x63602080450e12 0x126a386c4bf0811) (w 0x15fc3864a57882e 0x164c2c784088e1b 0xd961b383648b1f 0xd9e455887b1335)))) (q (q (q (w 0x27922c9c44b0ab1 0x12544b749e58a76 0x62c43d893894e3 0x1c2440786bc94f7) (w 0xf243b980770de2 0x77c07f43c9879e 0x1bcc3aa40ff82e6 0x77e52c877682e7)) (q (w 0x6320b8c17104d1 0x1c406780cd00ee 0x10c0b8804501fe 0x1c6c431418d8082) (w 0x10c07f8479031a 0x22aa0c6c041008a 0x1022134c9470316 0x6c0b2471b8972))) (q (q (w 0x232c00e4755802e 0xfac1f685529197 0x29f6170837494b3 0x1ca203bc0770e11) (w 0x1bdc3fa47099416 0x240a394c77b0caa 0x9a23bdc97b0d3e 0x8c0c681bd0da2)) (q (w 0x5c403880cd0042 0x72134c0410086 0x1d62459c9011166 0x90c14e47598dee) (w 0x9a60d2826894ff 0x1022540c2070685 0x6341b34a838b12 0x1c406780210046))))))) (q (q (q (q (q (q (w 0x104022804301fe 0x2044407418d84d2 0x1cc637a873086cf 0x6360d186d30319) (w 0x2a164498a6b1139 0x152445d815d126d 0x1cda543c4df01e6 0x2a260f187611016)) (q (w 0x1be427784ff12fd 0x1a7427fc771132e 0x24e44cc8075079e 0x2a2e0b88879131e) (w 0x24ec4a2869d1479 0xddc1e7830304c2 0x1bd43b1877906ea 0x16cc3dc87c10df2))) (q (q (w 0x1400185231516 0x29c2002c32b02e2 0x1dc437c84170f2a 0x24e454583cf0a52) (w 0x840388479004e 0x11402180ff02e2 0x98606680cf0082 0xdd417081230679)) (q (w 0x16cc3dc86f90ec6 0x1c423c800504c2 0x3fc0b88269031a 0x33c02080450086) (w 0x13fc1e74005819a 0x241c49c80750d42 0x1d60b88879131e 0x2a1c27fc0c1032d)))) (q (q (q (w 0x12541e788e1126a 0x1e543d587790516 0x1f0437c86f50ea2 0x7c03a85b30f72) (w 0x2a1423c8025004e 0x8c010807114f6 0x11402180ff02e2 0x1d606680cf0082)) (q (w 0x1de424a83cf1269 0x1f0437c86f50f2a 0x98420b85b30f72 0x9c00280750a52) (w 0x5c4134818d0042 0x104022804301fe 0x1af2002c0cd019e 0x5c407f85af00ee))) (q (q (w 0x1de3bf83f880eb 0x9864d688db03ed 0x16be447869f1151 0x1bbe0f186ef0e7d) (w 0x1cfe1fc830913ed 0xce400e80630541 0x9041c4838501e2 0x24ee2ed867e91b7)) (q (w 0x1a41c2498f8baa 0x1941c649f7870e 0x29ee4f387b894e3 0x29942db4a858516) (w 0x2a1e48b8921079e 0x239a545c4f10a45 0xd0a546c0b7016a 0x231a547c1cf03a6))))) (q (q (q (q (w 0x2a460af815b02ae 0x65a549c24f0531 0x2a5e0ad8a95816a 0x2a661f483ed0a51) (w 0x2a6e0ad81570039 0x24d254ec41712dd 0x1bd43bc83d3082e 0x2a7654e85b30f82)) (q (w 0x2a7e37c87950929 0x8449c83d30ee2 0x5c406780cd004e 0x63413480410086) (w 0x2a7e54f87b89543 0x149c54e8aa10b66 0x9a40c683450246 0x11402180ff02e2))) (q (q (w 0x9c06680cf0082 0x1a744a140278042 0x16cc4754a9d928a 0x1bd43a887c10516) (w 0xf3c3b887790df2 0x740cb80b5153a 0x2a3c17882f31536 0x25123a8ca99067a)) (q (w 0x266254dc8fd0d3e 0x2a8e4838aa18d3e 0x1de437a87c10b66 0x2a1c3a88a9b079e) (w 0x7c01381250a56 0x9a40c681c1000a 0x11402180ff02e2 0x33c07c84790082)))) (q (q (q (w 0x8401280c9019a 0x1c2c2db4005807e 0x212436c8852804f 0x84011818b10f6) (w 0x3fc03880cf019a 0x140218171008a 0x1b4c43040218082 0x1eec378880f00ea)) (q (w 0x33c0d588530b66 0x20f4021804501fe 0x8600280410042 0x1f042d986d110a5) (w 0xf243bc88610dea 0x3340108849079e 0x5c402280ff019e 0x1602080050086))) (q (q (w 0xa7a010c1df079d 0x20643ca4023840e 0x1eb2020c7b9007f 0x172434140439022) (w 0x1c620b849e808b 0x125403ac7990e5d 0x7fc2fd85e8819b 0x126c03380c2819f)) (q (w 0x11642a940f9893e 0x5c610385e881ff 0x221a0c5c2070541 0x24aa0c6c397072a) (w 0x23e2134c883072a 0x17aa1e4c8690746 0x64a23cc3e907de 0x2a241ac45b793ba)))))) (q (q (q (q (q (w 0x239400e46f19352 0x2a3c00e46f5915e 0x7243dca990ea3 0x41a461c94b1186) (w 0x4bc4bf4a878632 0x176c33e4a8990f2 0x93414e4a8f8baa 0x148a553c0b9154b)) (q (w 0xe12554c53b09d2 0xcf2555c3a905ce 0x11f426e4aad85e2 0x137624f84a1086a) (w 0x172a557c6f30fdd 0x2ac600b806b0c36 0x21e44cd856f12fd 0x9c413e861a9567))) (q (q (w 0x2ade40c87d8956b 0xdda55cc41b093d 0xda255dc39d046e 0xf421b4c36b03da) (w 0x77c1e8436b855a 0x2afe50d8650957b 0x182c3288a0b0fb1 0x1fde40c87f69583)) (q (w 0xf0a3ecc9d10fb1 0x29841e64ac38306 0x2b1e2ec8646958b 0x2b2618a831d070d) (w 0xdd2565c7710799 0x1b72566c3cd14a6 0x2439a8acf9012 0x8cc11c8ad183c6)))) (q (q (q (w 0x2b4e11b828c8467 0x2b5614489fd079d 0x1b7636f86dd0011 0x1d4a36fc26f04b1) (w 0x217a3b2c7651022 0xdda56bc3490696 0x2b6e1e68ad994a6 0x2b76496823711ed)) (q (w 0x1daa56fc4c10811 0x187c35f46f78dee 0x2b864f8880c8ed7 0x1872571c5790d71) (w 0x1862572c06900d6 0x1872573c22f0c3e 0x1862574c06500ce 0x282c3ca46338c66))) (q (q (w 0x1fbc37987769417 0x194c575c3d10de7 0x2bbe158828695db 0x2bc6499834b12cd) (w 0x154c541c5851505 0x584278855c95e7 0x2bde0b0855695eb 0x1d9c57cc7f10fb9)) (q (w 0x9c413b829c95f7 0x2bfe10f829c95fb 0xdda580c2370c19 0x1f6a57dc60d15f6) (w 0x286c14447db9022 0xfac1f6855c9437 0x1dfc404879e9607 0x1e4640487908f3f))))) (q (q (q (q (w 0x11161fc84450efe 0x20ca386c57d0e19 0xabc582c8f3055a 0x271c5824b078506) (w 0x2c2631086be960b 0x2512585c5c3093d 0x13bc2ae434d869a 0x2c3e3108652961b)) (q (w 0x128255fcabf0515 0x15fc2044b11882e 0x2c561ce886e9627 0x102258bc03b0a51) (w 0x292c2918b198a2a 0x103c24d4b1b890a 0x2c7e0f882de963b 0x2c8629c853d0811))) (q (q (w 0x149a591c4190a51 0x7ac1b64b258b82 0x2ca62878408964f 0xa82595c57d1625) (w 0x12fc38d4b2d84a2 0x2cbe50d86528e37 0x72598c0c10941 0x1afa420c84d1082)) (q (w 0x1dfa37cc6f9101a 0x1dfe1fc8009159e 0x10220f2c1e50039 0xbcc1a144d189a2) (w 0x2cce179838c959f 0xdd259ac3ab0711 0x141c2d84b378dee 0x168420285a28a0f)))) (q (q (q (w 0x168e3e187f28b43 0x156259cc4ef0a45 0x19f259dc58908a2 0x115c24d451b8a36) (w 0x14a42188522967b 0x11ec13689f8967f 0x1afc1a883550a12 0xf340ba81770d7a)) (q (w 0x11ee3b88721101a 0x2d060c789e90b61 0x2d0e2ae847f0aad 0x1caa5a2c2f30d05) (w 0x29d40c84b479022 0x19f25a4c39706ea 0x29d41bb4b4b8b92 0x154c0358462969b))) (q (q (w 0xe8c1e64b4f8aae 0xc6c33c869896a3 0x191e24486468cf3 0x151c34cc6f90f55) (w 0x124c02085ac8df3 0x18843044b53895a 0x1eb65a387ac96ab 0x2d1e09d854b13ae)) (q (w 0x152a265c4cb09a1 0x118a268c441025e 0x2d0c2ae838900da 0x1fc43d74b5782aa) (w 0x1f7630785470fba 0xc941c24b598882 0x27bc0c84b5b8636 0x2d7604984af13df)))))))) (q (q (q (q (q (q (q (w 0x152a5afc4170a51 0x2bfc1504b618aca 0x1b6436883c295ff 0x127c01b80f896c7) (w 0x1ac031849c96cb 0x2da653985b096cf 0x1dbc3c94b6b8a92 0x2db600484470dda)) (q (w 0x1f025b7c6390c2d 0xbcc33f45a38b46 0x2dce27788e896e3 0x2dd62da80410921) (w 0x193a5bbc56710d1 0x94c5994b79895a 0x8042fd85e496f7 0x2dfe25485b496fb))) (q (q (w 0x16c25c0c5350b61 0x203c4088b838f76 0x2e162b286b9101f 0xd025c3c69f11b9) (w 0x168c3274b8986c6 0x1e241fc4b8b8b62 0x2e362af85b08f13 0x1afa5c7c03b0bc9)) (q (w 0x94c51b4b9194c2 0x1f144ec8b509727 0x127401c849a972b 0x2e565ca85b0972f) (w 0x9525ccc39d06e9 0x282c3274b9b8702 0x2e7e2e48a3e973b 0x6425d0c4ad0b65)))) (q (q (q (w 0x12b432949e993d2 0x2e6e0348b9a9747 0x19f4341831b0d35 0x18e45d3c5c9174b) (w 0x23944778b9f0812 0x2eae53985b29753 0x2eb63428a5d0d71 0x16d252eca5d0d7d)) (q (w 0x193c3f787f10f7e 0x2ebe0dd88428fdf 0xcea5d8c2250681 0x8042f24bb386be) (w 0x2ede2738408976b 0x18f430e8b9b0ab1 0x13ac20484810912 0x1e0c1fc4b9b8b92))) (q (q (w 0x2ee63dc85b08f07 0x1ae25ddcb690a8d 0x1f0c40a8bbd8d4a 0x12b45c585ad0f82) (w 0x159447b8a5711ce 0x107410647c191f2 0x7dc2f185e505d6 0x2e4c17c4bbf8bfe)) (q (w 0x179420e82011783 0x2f0e0f685c90bc6 0x17ac20e83411781 0x1b6c1b28bc30446) (w 0x2eb433f8bbf03da 0x295c42188e7095a 0x15943e0853509e6 0x121c31e861d11f2))))) (q (q (q (q (w 0x22bc20484810c72 0x2ea430f88e511de 0x16a447b88f30b92 0x18f620d85ea86cb) (w 0xd965d484e706c9 0x1f062f18a030bd5 0x2dca501c5ed0c9d 0x1aea1b2cba906ca)) (q (w 0x20341e68b738d52 0xddc3b188190ee2 0x238444683970276 0x1a436c88df032e) (w 0x23e4117806504a6 0x7424086390c3a 0x139c279841d0812 0x187c47288ef115e))) (q (q (w 0xd9447585c91752 0x23dc47785c90f82 0x742ff8b8e86cb 0x156434d806903da) (w 0x18e4244867f0c3a 0x13d42048b9b0902 0x1f041b288e909d6 0x2ea447288ef115e)) (q (w 0x18d45db43658b92 0x2ea447288ef06ca 0x1d8e09d837a86cb 0xfe25c7c13b0a95) (w 0x171433e47878f0e 0x2ea61ab83cc9737 0x16ca5d6c52b0a45 0x24c5dbc4930082)))) (q (q (q (w 0x1e7c1fc4bbf895e 0x2f0654f85b48f3f 0x15723d8c7c30f61 0x157c2d94bc382c6) (w 0x1eae4e887aa978b 0x186430b806d08c1 0x2f1e251865493a3 0x2f261be827104a9)) (q (w 0x23bc51f86d11749 0x105c2904a3f8b92 0x16b40c28b769797 0x745d680f101de) (w 0x1e5440c87b9083a 0x22bc3e0840b1392 0x23cc25688e511de 0x22bc3418bc911ce))) (q (q (w 0x206657086bc8f2b 0x23a43ca86cf1749 0x114423f844d0906 0x28fc4758b9f0812) (w 0x1b421e88e511de 0xd9451485c90c2e 0x22be04981908f2b 0xf4251fc40b0929)) (q (w 0x3340c84b778692 0x3bc54340cd8126 0xbee0e982fa950f 0x172a106c1cf0419) (w 0xfb427b45cb83aa 0x9560e8825489ef 0x95a12cc1d104b1 0xfac230425783a2)))))) (q (q (q (q (q (w 0xbe60e982f888c3 0x1a6a522c5db1489 0x74412d469b8bb6 0x11961f5846484b7) (w 0x117a231c3eb08c5 0xfac233445f87d6 0x281e1f58a0688cf 0x19222ffc5d70bfd)) (q (w 0x176432246498bb2 0x2c161e28b048c8b 0x19e236fc1d10dbd 0x173c2fa46798bb6) (w 0x10361f0840c8beb 0x111a224c3e30891 0x72411f444787c6 0x17de2e785f6847f))) (q (q (w 0xb92348c5d30d21 0x174431842e58396 0x18b62e8862c8c63 0x8f2271c3e509c5) (w 0x71c0fd423d8392 0x171e0e685c683f7 0x28f2596c0b51659 0x235c3784a3d8396)) (q (w 0x2c6e54c8b1a8de3 0x2ac25b6c3e316d9 0x7241194ab183aa 0x236e0f388da8467) (w 0x22375c6eb0011 0x1b8400446ed8dda 0x1b8e37180088dc3 0x78a004c6e70011)))) (q (q (q (w 0x1cdc0f146e78e6a 0x1cde39c81e28e6b 0x78a39cc73b03c5 0x1d7c18941e38e7a) (w 0x1cee3c083f88627 0x142a1fcc78507f1 0x1ffc351450b8f4e 0x1d7e40086a28e7b)) (q (w 0x1c8a351c8030d45 0x201c28547239022 0x1c163f887048a17 0x1c1a392c7c30e49) (w 0x1df438c47078efa 0x1c9e3be87268e33 0x1e2a3bec8090f8d 0x202438147819012))) (q (q (w 0x1c4640487108e07 0x1d223a0c8090e81 0x202c3e447499012 0x1b8640586e08f0b) (w 0x1cea39ac80b0e69 0x1ff4371473b9016 0x1cde3fe87368dc7 0x1f2a3c1c7fd0f05)) (q (w 0x1fa43f2478b8fd2 0x263f480088f4f 0xfe239cc7e90e71 0x1edc38043f98fd2) (w 0x1c3e3db870e8e03 0x1c7a38bc7b70e2d 0x1edc3d1471f8f6e 0x1ea63db87a88f47))))) (q (q (q (q (w 0x1e1a375c7b70dd5 0x1dbc3a347878f6e 0x1d3e3b7874e8e8f 0x72376c76f0dd9) (w 0x7a400e41cf839e 0x7560ea801c83d3 0x720e8c1d10039 0x79c00e41d383a6)) (q (w 0x1dbe45e801c83cf 0x723dbc88b0039 0x234400e47c391aa 0x1f26433801c8f8f) (w 0x723e5c8d90039 0x3c0fb401d919a 0x5600a81f6801f 0x7da00cc01903ed))) (q (q (w 0xf9c2e341f7917e 0x255c46545c78b9a 0x172e2ea85ca8fcb 0x75233cc5110cf1) (w 0xf7c3b741d587de 0x7de4ab81f68edf 0x1f0a3dbc8970f6d 0x257c3e347c392c6)) (q (w 0x1f2643987c88f8f 0x723e5c9670f95 0x1a4558401d92b6 0x1b5420d87c08fd3) (w 0x13ac276846103a2 0xbe2276c06d0812 0x10740e947f18416 0xec0e747fd81ea)))) (q (q (q (w 0x9541c385e501e6 0x7b40f883250bfe 0x1f043fe867f0d36 0x13b420286d10daa) (w 0x1b43ca88ef11ca 0xd942e486171452 0x1ffe1fb837489db 0x74a400c1311731)) (q (w 0xf32401c015001e 0x181435f4807872a 0x202e1ab83d09013 0x95a408c06904ad) (w 0x219e1c6838704e2 0x1832445c01301e6 0x1bcc32948bd86e2 0x7e41a048bf879e))) (q (q (w 0x1ffe3ff872a9197 0x1a0a28dc50f0a35 0x642288c67f0a22 0x234624b88cd80ea) (w 0x127c24d806708c9 0x23663d6854c91ab 0x102427385390a45 0x1bba4abc8e511de)) (q (w 0xf241e7495b8742 0x29dc2a54ab1938e 0xe742b781310d7e 0x2e7e20587c09733) (w 0x2e6a5e4c56f09a1 0x1a642684b9b89be 0x1adc43483c90ade 0xd5c2588aec8d33))))))) (q (q (q (q (q (q (w 0x6d44218821138e 0xf3a410c8e10362 0x205c0d489d9138e 0x1a642b786bf111a) (w 0x188441088690792 0x1b5447088f311ee 0x1adc27688f10db2 0x208626f8b5e8d33)) (q (w 0x1afc4068a6f0a92 0x21a41e4856f025e 0x17a2576c8e10d6e 0x194420b85ed16ca) (w 0xd5c1e88777155e 0x6c40da8843138e 0x23dc470888d15da 0x15bc5c883ce95db))) (q (q (w 0x67c4e388690792 0x23cc3108aed0352 0x12e436c86d511c2 0x23c44ab869911ce) (w 0x1a0a34cc6b709da 0x295c4734aed8b8a 0x1bd25e6c43d0882 0x2f3e00a8019001e)) (q (w 0x124a5e8c4df0d01 0x2f4e04988cd919a 0x2f5604984b11199 0x2bb617084df15d9) (w 0x1a6634c86d111f1 0x28025ebc0890321 0x18845cc4bd985c2 0x2f763ed860897b7)))) (q (q (q (w 0x21a41cb815511bd 0x2f7e1ab8b51079a 0x210c5f0c53f0a45 0x18243f089d917be) (w 0x154c5d2843d0b8a 0x23cc31084ef1686 0x1b4436a88e111f2 0x23c447788f70db2)) (q (w 0x23a42bf840509da 0x14a2276c9570d32 0x102c2484699883a 0x2f7e53b854892af) (w 0x23d45f1c69d11ed 0x1e5a5f3c4ed17cb 0x110437c4bdd97ba 0x2f7c35e4be98c42))) (q (q (w 0x125a5efc39d0262 0x27641e94beb8f32 0x273c1e64bed902e 0x298c35e4bef831e) (w 0x298e343856f0746 0x18745f8c2750c91 0x2fd601b81ce97e7 0x2fde31687870fcd)) (q (w 0x27e25efc56f17bd 0x193a315c62b0c52 0x20644004bf98c42 0x19a62b786710cd2) (w 0xf42338c4df0a45 0x15bc2a447298e52 0x202c4214bfb825e 0x6dc0d888e1138e))))) (q (q (q (q (w 0x102c2944bfd836a 0x300601c852897ff 0x1e9420683f309c5 0x14c07586ed0f1e) (w 0x27242a3854b005a 0x182413186309807 0x16d2603c60f180b 0x23bc5e74c0987ea)) (q (w 0x1e7e3cf84e2979f 0x1032605c4410a8d 0x124c4e48c0d805a 0x1bb43c74c0f895a) (w 0x166c2044c11805a 0x137c2a34c138b32 0x185c21e8546982b 0x305e3ca85c909be))) (q (q (w 0x11043558b9d181d 0x14c430f836511e2 0x30664ec879c973b 0xb43c780eb0dd9) (w 0x151c2a58c1b80aa 0x18345a98c0f1392 0x2e2c47885ef0882 0x22b4471861f06ca)) (q (w 0x171c5ee4c1d895a 0x1e1c3c687cd181e 0x11045ba4bdd8e76 0x12443c68c0c981f) (w 0x14c42d5873b0926 0x23844e386b2983f 0x21a442181af035a 0x16cc2da85670a6a)))) (q (q (q (w 0x102c26f85209843 0x30964e485471847 0x178a613c7e30c59 0x178a614c4130bf2) (w 0x2742615c5c90826 0x11044784c2d87fe 0x104c2488c17185f 0x193c30f85270816)) (q (w 0xfc5378aaf0d56 0x16cc29587b90f7e 0x2f8c47a88f3095a 0x17246144c3191ee) (w 0x2f3a61ac3651867 0x149417585e11712 0x1a4c273867d0d02 0x239431f86410812))) (q (q (w 0x1e8c3e6463f91de 0x182407585c709c6 0x29bc55b8b610a8e 0xcf25c4c6b9101a) (w 0x80433d8bcf06ba 0x30a420985e90a4a 0x23e4320863f0bf2 0x30d447884411712)) (q (w 0x17aa31fc8f50c3e 0x1bd4320c41d0416 0x27443ca845509e6 0x23942e48c330c2e) (w 0x124c6068490986f 0x183c1cb823c981b 0x276457c85c7079a 0x1ebc313874b0f9a)))))) (q (q (q (q (q (w 0x2e243c187870f66 0x110402684690a8e 0x13cc47886f50812 0x107420984df09ce) (w 0x18fc2938523186e 0x1a7c35786a711ba 0x1b5c36788e111f2 0x14b429a88431862)) (q (w 0x23bc472852b0a62 0x23dc24788e311da 0x189e5f188f50a8a 0x152c4e48c1b1819) (w 0x11043068b530a8e 0x104c2f689e311e2 0x187c60e8b8b083e 0x18fe25688ad11c6))) (q (q (w 0x23942e48c2d182d 0x300c5a9474b8a8a 0x18fc3a588f10882 0x1ee401f8a6f156e) (w 0x22b447184ad0b5a 0x2f8c47a88f7091e 0x30d461b463f8c4e 0x2e261fa85b08e97)) (q (w 0x3032601c68d0d71 0x1e843c684e307e6 0xb407580090dc2 0x124c2a5854700a6) (w 0x1ee401f8a6f0922 0x285c46f4c1b8b5a 0x1af41cb860f071e 0x2e9447088f90b8a)))) (q (q (q (w 0x2adc1b386d70d9e 0x13f42d887b90f76 0x3ac26f879f09f2 0x23bc2a58547024e) (w 0x23c422088e311da 0x151447a88dd0e96 0x16c43dc8a6f091e 0x110460d84a9094a)) (q (w 0x1a7c46e874b11e2 0x238c313863f11e6 0x151447b848f115a 0x23c2075cbe311ea) (w 0x307c21e84411426 0x15842b188e311da 0x18fe20985268c4f 0x1e342d5852b173a))) (q (q (w 0x238c47685310e76 0x3082456c5610ac6 0x189c3cc803f0f7e 0x23d42d588f3115a) (w 0x1e5c3ed8c068b57 0x1d2c4788441183e 0x171c46e85ab0c96 0x1e1c3f187cd0d3e)) (q (w 0x238c47685310f06 0x23d42a288f7091e 0x15842b2856317c6 0x30ac1b245ab81d6) (w 0x1e34606844111e2 0x193c2f685ef0e76 0x189e47188ed0c3e 0x10f41ff8b9f1391))))) (q (q (q (q (w 0x123c2e4861713a2 0x189c6068c2f0e97 0x151447b88ef11ca 0x1cec3c688f3095a) (w 0x19f2313c8e311da 0x285e28b88ad89ce 0x17a2456c6931159 0x1b3c47c4b9d8826)) (q (w 0x280a5cfc0eb0aca 0x23c401f89e30fd6 0x12b447a8bdd181a 0x238c476873b0f1a) (w 0x301e34a867e9407 0x17f45e78c1b85d6 0x23c42e489e30c76 0x107c2098a030882))) (q (q (w 0x1fba501c61f11ea 0x23c42208bdd0bde 0x23b430f8a0306ca 0x158c5f188f511c6) (w 0x3ac2b288f90ac2 0x23dc34f88dd0b56 0x23b65cf88f3095a 0x1efc01f8aaf0c4d)) (q (w 0x12b420f85b50f72 0x8041a0462791e6 0xf345e783451407 0x23841c783c1077e) (w 0x307633a852897bb 0x102c3e08bdd0d9a 0x1d2c478844116ea 0x1f143dc89d9007e)))) (q (q (q (w 0x23b431386d30b6a 0x23745cf88f3095a 0x23e443485ab0d3e 0x158c2b285610ace) (w 0x2f8c47a80eb0abe 0x23dc47788e50a8a 0x16ae0a786f481d7 0x15ee3c187b50af5)) (q (w 0x189e2778c330f29 0x1d2e31a84510c2d 0xcfa3dac4ad0b69 0x10c42f085430246) (w 0x1a0434185290a2e 0x148c34c86f501e2 0x13bc2a9855700d6 0x1a7c34e88dd11ea))) (q (q (w 0x23a42af85a911ee 0x11b430448ed81d6 0x1bbc3eb446d88ee 0x2c340a985a6973f) (w 0x30862098520983f 0x237a407c80f0d79 0xe3c1cb83c916ae 0x16c43dd83670d7a)) (q (w 0x13bc47286d711c2 0x16c2313c6270d6e 0xe5c5abc3cd14ca 0xbcc46f86d711c2) (w 0x189c34286a90d02 0x23d4277869f11ba 0x10043ca46278d3a 0x193a46fc8ef174e))))))))) (q (q (q (q (q (q (q (q (w 0x237c4788621177a 0x1efc3dd8aaf06ce 0x189c47984ad0b5a 0x13bc476848f0d6e) (w 0x23a447b869d11ea 0x10e4290462781d6 0x30ae3ca841313c6 0x154c21e89570a51)) (q (w 0x255c59f8a8292af 0x12b42d687b9007e 0x189c47c86cf11e6 0x239434e88f509de) (w 0x3ac47488f711de 0x100460f462791da 0x13bc3ca845d07fe 0x1a7459c88f491db))) (q (q (w 0x3ac47486270a56 0x11742ac40eb91ee 0x8b24abc1630c4f 0x11742ad40498092) (w 0x2a1c092455b82c6 0x307e21e8492950f 0xd9413a83ff0c91 0xd962e48a130c3a)) (q (w 0x30b62f584330bc9 0x141a617c3af0711 0xc9434d4c31872a 0x30e62bc85b0986f) (w 0x1724509847f13a1 0x30ee20e852693a3 0xe2261ec79b031d 0x31061298c3f82a2)))) (q (q (q (w 0x29f2621c0f10679 0x10f460a4c45824e 0x222a1b2c36511be 0x2ac4470488b81ea) (w 0x2ebc1e48ba891bf 0x192246fc8e111be 0x2ff446f4ab18492 0x1874558861691bf)) (q (w 0xeac12483889563 0x18a6314864e9753 0x13b45d7c53d0c7d 0x3ae07588eb17ca) (w 0xd96310836511e1 0x10225fec2f30675 0x30562c585878b0e 0x185c30e848917e1))) (q (q (w 0x124c505865297e3 0x1c2e38586be988f 0x29762bc839d14b9 0x17942f1803b0419) (w 0xd0418a82fa9893 0x31361058c4b8686 0x28fa627c52b0b69 0x31460cb85270112)) (q (w 0x185a629c50d140d 0x187c52e4c558c6a 0x145424289ca98af 0x316631c84089397) (w 0x155a62dc3970799 0xe5c1e74c5d829e 0x31862568c4e98bf 0x178a5b7c45116dd))))) (q (q (q (q (w 0xbc41a14c638bda 0x2f9e2008be698cb 0x2f3a633c1e10a91 0xcf21dfc3bf0782) (w 0xe5c28343c185ce 0x31a626f854c979f 0x1af2635cbab0a8d 0x9241c24ac5958a)) (q (w 0x13d43414c6d85e6 0x10c421c89e298df 0x31ce26f8bba98e3 0x309601f8a6f1849) (w 0x31d625685b30f72 0x154a63bc10f031d 0xd0263cc4890902 0x12142044c7b8416))) (q (q (w 0x31fe179838698fb 0xf32640c4ad17f1 0x1e7424a4c83873e 0x6260c48548990b) (w 0x178a643c77d0dcd 0x14344ff4c89882e 0x323622684089917 0x149a647c27504a9)) (q (w 0x29c37a4c918832 0x1e442234c93815a 0x168c329444780ee 0x325660a85588f23) (w 0x151c64bc4df0a51 0x16c43dc8a6f1933 0x239c20b8a57087a 0x149a64dc52b01d6)))) (q (q (q (w 0x19424e4c9d882e 0x328622d861d193f 0x3272645c5151915 0x326e07588e71936) (w 0x1bd262ac44d18a9 0x1f02651cca11922 0x10042cf4ca5886e 0xad415d86ee994f)) (q (w 0x32ae09381909953 0x151a656c2ff1479 0x1a425cdcb551736 0x2c623fcc7870ff2) (w 0x128c5e64caf88fe 0x329464d4cb19716 0x105c47785c913c6 0x2e6a64dc0eb11ce))) (q (q (w 0x1ae434286a51962 0x1eec5378ab706ce 0x23c42d886210f72 0x23dc47c88f31936) (w 0x2d7a5cdc8eb17ca 0x32964748c9b89de 0x3ac4738be51736 0x23b42d585a69737)) (q (w 0x2c8c2ae83ff0802 0x13bc22b879513fe 0x10dc21c8ca28b4f 0x30ac4f187c109e6) (w 0x16ae20b88ef0b92 0x1e565e688210a8d 0x271c1e886ad178d 0x10f447084a11926)))))) (q (q (q (q (q (w 0x137c27985470da6 0x29bc557879516be 0x1f143dc87bf13b2 0x3ac473841717ca) (w 0x23c465288eb0b62 0x2e6c47b88f30b56 0x1e5607588e717ca 0xc3e18785030ff1)) (q (w 0x148a410c45b0939 0xc3c35c48ed89e6 0x5842ae430f8d7e 0x14ac64e48f189ea) (w 0x3ac47387951737 0x2f1e226849a8f2b 0x322256fc4bb15bd 0x2c725e6cbcb0cea))) (q (q (w 0x276c3e24c2b8982 0x324e20b88d493b7 0x23a4651cc7316bd 0x14ac52b843d0896) (w 0x329607588e711d6 0x30d46198c1711d1 0x326c64945a78b4e 0x16c43dc8a6f0b4e)) (q (w 0x1e545f288eb194a 0x169e29580eb11ce 0x130420484e716bd 0x23bc47285a70976) (w 0x3ac473879517ca 0x169e20788d48983 0x305e0758c9d11cd 0x305a61ac2f70719)))) (q (q (q (w 0x13063ca86cf0982 0x12823cac47f1651 0x8ec3074b298836 0x53c59186f4982f) (w 0x157c27780ff0aae 0x3ac473857910d2 0x23e42b288e917ca 0x18f237ac8eb0982)) (q (w 0x13d462e4ca58416 0x82c20d85e898bb 0x130e26189c69963 0x150a659c50d09ed) (w 0x3cc5af4cb58332 0x178c21c87c0996f 0x32ee10f820c9973 0x1b34243848114ad))) (q (q (w 0x14a433d8a31077e 0x1b3c47783ff0f82 0x130c32943bf882e 0x1b34273861f0812) (w 0x27645578bdd16be 0x128c2da87c50f7e 0x23bc47283bf1926 0x23a42b388690abe)) (q (w 0x23cc36988eb0982 0x3ac4738be50b56 0x1f021dfc6f50d9e 0x10dc5e644c1983a) (w 0x13041ff8c93086a 0x16ac20b88ef077e 0x239c37a8be50d9e 0x2e6c47b8b8701d6))))) (q (q (q (q (w 0x2f921dfc0eb11ce 0x3ac47383bf1936 0x13062d18654877f 0x130e20b89e50a4d) (w 0xefa2d5ca37070d 0x14f427646f5836a 0x23ae1df8be311ea 0x13b42078c9101f1)) (q (w 0x17040cf8be311ea 0x3ac4738be70e36 0xefc37a88e511de 0x7860f083768deb) (w 0x29bc1b383650d7d 0x15bc46f87710ee6 0x23d443488f911d2 0x23dc36a88f317c6))) (q (q (w 0xefc36c88e10792 0x103c4e143658dea 0x239c47583650793 0x2f8c47a84ed01d6) (w 0xb8419d40eb877e 0x3ac36883be86cb 0xefe07e87de81d7 0x103e25b87911455)) (q (w 0x16d2276c579101d 0x89c2ff44c18982 0x1a3431546f58872 0x4c42a4468d8d1e) (w 0x41e28981068f23 0xa7a289c5c90f81 0xa7c46e48df8412 0x2452472c2a3055e)))) (q (q (q (w 0x66c367886b0af2 0x12bc2568823121e 0xe3c1c488fa91cf 0x24541dc886a91d7) (w 0xa72477c5650ace 0xa8c15788dd14be 0x23de2b28bce91e7 0x276e1ab89db0b69)) (q (w 0x130c64988450946 0x130e48589011226 0xab441184c91925 0x23cc14e890f11ba) (w 0x116422d84c30546 0x2c44459806d089e 0x244a227c8b3016e 0x130e1e886550d5a))) (q (q (w 0xf345c3c3571225 0x21ac4228395179b 0x9340cd81a111f6 0xabc15f88dd1046) (w 0x276455784c311e6 0x12b42da87c50f7e 0x113e22789031166 0x244c1e686a90d79)) (q (w 0x1b3c4ec8367122a 0x16c448787c50f76 0x56c47d8395089e 0x21ac0ae89050ace) (w 0x1bf2261c8b3028e 0x464282830901c2 0x5d42a4821704ce 0x29bc1e683cf02ee))))))) (q (q (q (q (q (q (w 0x1f143dc89d90e4e 0x19c42a440e1872a 0x244c23d811994de 0x12b448786cf122a) (w 0x128c2138b671206 0x130c29580e10b66 0x23ec48283950ace 0x51c0ad815d10d6)) (q (w 0x242445888ff024e 0x14ac08c43099166 0x11d4282873e8233 0x5dc0ba821704ce) (w 0x1c841e683cf04cf 0x23fc09881190ee2 0x46621389091162 0x243223dc1451165))) (q (q (w 0x130e30f86210c36 0x14161e78c5f11d5 0x149a37ec22f0511 0x1bf428247218a7e) (w 0x23f2282c9d90eb2 0xac4156890f0dae 0x15942ac89048dfb 0x15e45ca473f8abe)) (q (w 0x1a14340891091d7 0xe8c2bc850691e7 0x2f3e0cf886a972b 0x111c00286890a15) (w 0x1954310842d16da 0x11bc25d890f081e 0x292c06880d30812 0x10f402b8a570946)))) (q (q (q (w 0x1c1c5378aaf0a8e 0x1f143dc87bf0f7a 0x24142b28b6b0b62 0x137c27984f11222) (w 0x240464e8b5f0a1a 0x242445888ff1216 0x1bf4044848f01ba 0xa0c00680c9018e)) (q (w 0x2e1c5a840058026 0x15e42d887c513b2 0x69c422886b11fa 0x208c216c1a10336) (w 0xc1c0f14005800a 0x194c375826b06aa 0x16401983cf07a2 0x125424989d9155e))) (q (q (w 0x1f143df82890516 0x1acc2da89e7007e 0x22c447f8903095a 0x2b42019c2af1212) (w 0xd541838051004a 0xf3c1e880d101a6 0xa2c4ec870704c6 0x28ac4f387c50512)) (q (w 0x12dc15786b3081e 0x23f401980b11046 0x1b3c3698913121e 0x22c447f8005122a) (w 0x1606e80891212 0x9648985351089 0x327406340338346 0x4c006828300a3))))) (q (q (q (q (w 0x244a02cc0050a56 0x68401240d18a6a 0x160028059004b 0x13c44888a631209) (w 0x67c291886b09e6 0x245436c88fd0b82 0x2b1202cc9130da2 0x21141ab8a6311e6)) (q (w 0x243c1578058888f 0x241c36c86d511fa 0x12c43294005800a 0x2dc03389030986) (w 0x142e01c8b2488df 0x19423785050fe9 0x142c45981a91046 0x245448782af032a))) (q (q (w 0x1b6436886d511fa 0x16ca237c0050112 0x141628287c50e7e 0x113c01f852b18a1) (w 0x1b3c489890f0d66 0x19c0448505122a 0x240c25786fd00c6 0x208c2378907016e)) (q (w 0x113e00288b30146 0x243c2618033081d 0x23f436986d7122a 0x19441186fd089e) (w 0x241c45980a300ce 0x17a2002c00508de 0x68c2a180338872 0x1b9c3c0840c889f)))) (q (q (q (w 0x97c18382130a0b 0xf3c1e882890516 0x1254212844f11fa 0x1d64383803f01a6) (w 0x16d43e287b913b2 0x7c04489091162 0x149c286852b006e 0x240c25780390a52)) (q (w 0x1bf42378907017a 0x1600280a91046 0xc1c10984250a09 0xa2c069849504be) (w 0xfc1e783d10512 0x1ee44ec87590e0e 0x242445885b50f8a 0x2f02069c6fd095e))) (q (q (w 0x148c294852b0816 0x11be127838c889f 0x13cc488869d1225 0x2bc41184af089e) (w 0x2ec52f80890dd2 0x16d2282c00511ba 0x16452f450b81a2 0x1b6447e82bf0176)) (q (w 0x141448386d5121e 0x1446e80af1046 0x1e242f98654800b 0x13f4065862d0dce) (w 0x5dc0ba826d0622 0x1c9c1ce8a5d09da 0x16d43df8aaf0f8a 0x32e1ca83ce80b3)))))) (q (q (q (q (q (w 0x1b4c48788fd057e 0x1f9c02c89150d9e 0x1bac36e86ed13b2 0x2dac3e28441087e) (w 0x16d45ba808f0116 0x102c483844f0ace 0x148c294852b0b82 0x3cc435890511f6)) (q (w 0x3740a2815902ae 0x49c48488b111fe 0x484104803c80b3 0x41c092403d8a3e) (w 0x9bc16f81ed044a 0xec01a82a1053e 0x1434c803d0a4e 0x22e51f8526807b))) (q (q (w 0x1acc295808f807e 0xf446e809501a6 0x71415f8309003e 0x244c487890711fa) (w 0x32436786d10da6 0x1a1c489403d80b2 0x23ec488839d0d7a 0x1524482815f09de)) (q (w 0x742069c12709be 0xf7414e869900d2 0xca400741079202 0x9041bf86850596) (w 0x1b6c150829f0702 0x47458b88fb09da 0xc2462f83a30246 0x237408388fd038a)))) (q (q (q (w 0x148c227852b012a 0x2764537836701a6 0x16cc3e287b90f76 0x1448589070af2) (w 0x245443580590192 0x107445940d3807a 0x194c21e84c300d2 0x1ddc01f8aaf0922)) (q (w 0xd5c20583d30ee2 0x243c42285270746 0x6942e088fd1226 0x16406986d90daa) (w 0xf601e891510d6 0xa7c03482091165 0xa8c37e88dd053a 0xf602c8005007a))) (q (q (w 0xa8c37e88df11b9 0x15945348c5e81a7 0x244c29a89da820f 0x23f4459884501a6) (w 0x6740a38199120e 0x1402c803d033e 0x21ac0a58904807b 0x34e2e4861c80b3)) (q (w 0x10f422084a11205 0x128425e84648243 0xf4e36889148653 0xf762b3856f120e) (w 0x10fe1bb822f0539 0x27645e644fd91ba 0x23ec1ca81a1108a 0x69c47e819b10d6))))) (q (q (q (q (w 0x2ae448145059046 0x244c29a85b111ce 0x684422850b0946 0x6a448381590612) (w 0x208c00281a711fa 0x17ce0af85050f8a 0x1064293850d1411 0x242c480862d9646)) (q (w 0x14d421646e9800a 0x10b636789151226 0x23f400288e5121e 0x1c1e0d08845034e) (w 0x241c0d0842d1089 0x152a216c8230352 0x93c537890d0242 0x2374285829d0f72))) (q (q (w 0x10b448782af095a 0x5a437489030076 0x23f4093800b001a 0xa8c0d08845034e) (w 0x1c1c0cd886b07ba 0x6a448385f3120a 0x16c2216c823000a 0x55c28287c501a2)) (q (w 0x24141ee842d0612 0x23f40d489070be6 0x21ac0d08845034e 0x30c2216c8230336) (w 0x241447d83dd175a 0x241c0ac815701e6 0x21ac0d388fd0352 0x141621688230336)))) (q (q (q (w 0x208c0d48025120d 0x27644058912804b 0xf7401285b10f8a 0x66c43581a1108a) (w 0x241c0d388fd085a 0x30c2012c8230352 0x2ae448188e701a2 0x1de41fa850b0946)) (q (w 0x57c47d8395079e 0x6844228025120a 0xc24216819b10d6 0x241c0d388fd0a0a) (w 0x9600288230352 0xa8c37e86f709f9 0xe542d88c310f8a 0x46407085b281a3))) (q (q (w 0x23ec1ee839501a2 0x5640ab886b120a 0x1448488b1028a 0xf2068c025024e) (w 0x24043168903095e 0xc2401280051216 0x159402c403d81a2 0x17c431540598af2)) (q (w 0x3ec42240d18bde 0xaf40f181a30dd6 0x142418880d10caa 0x5d435e826d00e6) (w 0x7c1ce8a5d02ee 0x52c45988fb10d6 0x23fc0ac815d02be 0x244c09389091162)))))))) (q (q (q (q (q (q (q (w 0x1efc55787c50e4e 0x1642d987bb06ce 0x243c25b86d3122a 0x9401e88fd0dae) (w 0xc0c3368a3c80e7 0xde40ba86bd01da 0xec09040e1873a 0x55c12788b3121a)) (q (w 0x8bc03480e111f6 0xaf446e829f053a 0x242415186fd056e 0x1f1437b8727000a) (w 0x15242a587bb06ce 0x29bc0938073120a 0x243c25b85b30f72 0x245402c80250dae))) (q (q (w 0x38601e88fd0da6 0xe9448884e101a1 0x17bc34686bd1426 0x23fc32986550c3e) (w 0x2c3c48689091162 0x244c07086550be2 0x1eec1b387bf155e 0x24142a4854b087a)) (q (w 0x1ee4537812700e6 0x1b5c48784b70b66 0x1b4c48a8059004a 0x21aa02cc03d11fa) (w 0xf447e8059033a 0x15442618652807b 0x170448185230962 0x1448589010c5a)))) (q (q (q (w 0x243c15f86d1122a 0x1b6447e80250daa 0x8bc0ae81591166 0x1ddc4f88aaf06ee) (w 0x21ac1ca8c5f0ee2 0x49c0af814b11f6 0x243c15f86d1122a 0x1b6447e80250daa)) (q (w 0x1a0202cc03d120e 0x137c34284c30702 0x152435e86bf087a 0x244453783670a96) (w 0xf3c53187710ee6 0xe8c1ee82bf024e 0x2454489816d02d2 0x9436a890f0da2))) (q (q (w 0xf448386d911fa 0x340058059120a 0x1ce01e8907179e 0x317a068c14708f5) (w 0x1ac47d84c31722 0x243c15f815b00d2 0x24141ee80250daa 0x1b6447e83a300b2)) (q (w 0xf448386d1122a 0x3cc0d2844681c3 0xe8c07088b301e2 0x244c068886b07ba) (w 0x243c15f86d1122a 0x1b6447e80250daa 0x164482803d120e 0x16002819700e6))))) (q (q (q (q (w 0x1ad2012c6f3161d 0x2e424e403d8bea 0x14d41ab8b5680b3 0x3464fe828880e7) (w 0x38609981370dd9 0x1af207dc3511905 0x4661cf83cd0616 0x48615282a90dcd)) (q (w 0x52e1cb8ad918bd 0x4d609a81390dd5 0x5b62ca85910811 0x78a136c5671861) (w 0xe3215bc2a50552 0x32ea181c389062e 0x2d7a149c0370526 0x1714631430989e6))) (q (q (w 0xc46055829e8617 0x41a1bcc24f0711 0x172450b43a5855a 0x10b6162829c87bb) (w 0x2c4a223c0b90941 0x1b7c150447b8a2a 0x3cc2a944c3853e 0x7fc2f244e18ab2)) (q (w 0x11f623e846489fb 0x22ca282c2ed0709 0x124a285c15b02ae 0xbdc1c345518082) (w 0x2b405388b28be3 0x284c2e48bf28be7 0x22cc51b8c6e8beb 0x1ac435c462b9202)))) (q (q (q (w 0x1a360ff82988c5b 0x1ac61c480f10709 0x2c2235ac12f0321 0x1b7e1ce8abb15c2) (w 0x1ba620c80ad093d 0x9e25b80271611 0x1bce58782371435 0x1bf620485150aad)) (q (w 0xf0a383cad9079d 0x32cc2934727862e 0x15642878c7c8e7f 0xc6c17c47818aba) (w 0x127a3dec6830cfa 0x314c293447d88fa 0x13bc34147e7893e 0x19f418d86829017))) (q (q (w 0x97c56848e589de 0x239417c868291cf 0x48c2a148f389de 0x1bf65a186fc93b7) (w 0x9615f802518bd 0xa8250dc2070681 0x2cc251fc1d1039e 0x83252fc3e907d6)) (q (w 0x298e2f185eb0446 0x1064591850d0a4d 0x2b66244864895a3 0x185a3b2c76506e5) (w 0x17aa570c61d191e 0x10bc3c04b13882e 0x1022217c4a1093a 0x105c5314b318826)))))) (q (q (q (q (q (w 0x2e463a486e696db 0x2f362ea85d71911 0x2d7a5bbc2af16ed 0x1f9e20b8b110fce) (w 0x147e286851f1411 0x183a4fec9fd050d 0x105c2f44bcf887a 0x10e4219852697bb)) (q (w 0x2f961ce888097c7 0x2f9e13a827f00dd 0x17aa5f9c27d0c91 0x1bf260ec0370072) (w 0x2a6429485230826 0x314e1c78ad48dfb 0x148a631c52b0a4d 0x150c2914c7d81ea))) (q (q (w 0xffc52585a6991f 0xdcc0fc83648b4f 0xd963ac86f7050e 0xca525c0bd1571) (w 0x120430e4c918822 0x27c40f4cbb8c32 0x2444154cbd812a 0x195265eccbd1132)) (q (w 0x12b43f74cbf8962 0x12b42a885b48fdf 0x11442bf85588aa3 0x226409688749983) (w 0x4b44404cc3923a 0x1862662c929114a 0xabc5754cc78c6e 0x3326256849295d7)))) (q (q (q (w 0x32ec30c8bf30711 0x24d404f889297e7 0x5400787c29997 0xb040074ccd934e) (w 0x3c45b4ccf858e 0xe32668c925002a 0x73c14c4cd382be 0x7dc00a800f03a2)) (q (w 0xa640318bf499ab 0x646684bf5853a 0x335e0ad838899a3 0x335266cc6b117e9) (w 0x33641c44cd58032 0x228466a824119b3 0x543db4cdb912e 0x228400c88a1001e))) (q (q (w 0x15bc5f68b0899bb 0x6445d4cdf8746 0x338649e800f002a 0x338e33f85111489) (w 0x65a672c0bb1175 0x2ec0f44ce782ae 0x2d46724ce9816a 0x55c0ad88ba99cb)) (q (w 0x33b62e485ea99d7 0xe12677c5c90bc9 0x88414c4cf1863a 0x18ec30c4cf3844a) (w 0x90457e838899eb 0x33e62af855899ef 0xa5a678c31519e1 0x25da14bc2250442))))) (q (q (q (q (w 0x221a67dc4af096e 0x31a67ec5650ace 0x14342a14cff840e 0x221429a883a9a03) (w 0x262c29a88509a07 0x24842b3886c9a0b 0x342601f84929a0f 0x342e37787cf0b8d)) (q (w 0x124a686c4410921 0xec39f4d0f8882 0x2d0c2314d11962e 0x2ec0cb44638aba) (w 0x102c5f587ae9a27 0x8141a14beb8a8e 0x345e2b28b6a9a2b 0x346605180a910f5))) (q (q (w 0x65a68dc15f0711 0x13dc6474d1d818e 0x2632647c3ff080a 0x33f667e88770af2) (w 0x2c3268fc6871361 0x93c30e4d2180ce 0x2f463428bd09a47 0x103a559ccfd1565)) (q (w 0x307446f4d258a6a 0x133426984089a4f 0xb2c1628cdc899b 0x34a631b861a89a7) (w 0x9ec0f581f119b5 0x54c2ac4cdb84fa 0x1b430b4d2b88ba 0xffc26d4d2d8c32)))) (q (q (q (w 0x101426b44d989b2 0x29c05687b689af 0xa7c032825889b7 0x8840f58cf304b3) (w 0x1a744544d2f844a 0x319e0988c669a63 0x226a0b2c06b02c9 0x11042a54d338882)) (q (w 0x135626a84089a6b 0x17fa69bc1550aad 0x34ee1148d398872 0x1d740fd81db05c9) (w 0xac07486eb0e8a 0xa1c144837306ee 0xf2c3b889e713e2 0x14c1bb41db846e))) (q (q (w 0x14e4f389f10512 0x8dc1e581db0ee2 0x14e11b805283b7 0x226a69ec2370c15) (w 0x4c5704d3f8aca 0x179410081ff05f2 0x9d45c98cdd0bf6 0x225c509861d0bea)) (q (w 0x17ec3324d418b92 0x9f40c288629a87 0x187c3248b9904fe 0x17fc6244b999156) (w 0x351e0f582451a8b 0xd026a4c2f50b5d 0x10743db4d4b8452 0x35260368d491a9b))))))) (q (q (q (q (q (q (w 0x353e20e84f30f6d 0x17240368d490d06 0x353407886fc9a93 0x1024288845d09d6) (w 0x22846a48cbb0826 0x31226a6c5c9112e 0x2e644488cdb05e6 0x186466e8cc70bfe)) (q (w 0x32ec20485110a36 0x2e662e488971142 0x17ec2f282010b5d 0x14745cc81eb0c92) (w 0x139c456867d0d2e 0x353444d846100d6 0x186465d84130812 0x228444b843d1a92))) (q (q (w 0x350228ec4170b92 0x139c456867d0d2e 0x1a5e2e484050a22 0xbac5cccce30679) (w 0x35060f685ff1892 0xbe41008d4b0bc9 0x350434d8cdd0cfe 0x1a5c20486350c72)) (q (w 0x2c009825104a6 0x284c13a88a1112e 0x35062e4851d0c3a 0x353c34b8c591749) (w 0x17244508897083a 0x104c6a0851d1426 0x1a5e1a082f88a3b 0x316631a85f90811)))) (q (q (q (w 0x31642ff83ff0be9 0xbac33f85110d2a 0x92c5098a6319ba 0x225c005806d04a2) (w 0x17242f582231142 0x9526a0c51d13c6 0x3d417687b70412 0x16ba6a4c67d0cfe)) (q (w 0x352418d8321067a 0x14742e485eb03e2 0x1fc43db431b9a82 0x19fc288869a8fe3) (w 0x3417a8a629a93 0x1a0a3f8c5eb0fe2 0x9143f88d4b89e6 0xc6c66e82491a82))) (q (q (w 0x278c2e485eb0446 0x82c2d7431b8a3a 0x17ac6a0831b0f6e 0x16ba18dc51d0b92) (w 0x1a5433f87b785d6 0x17ac111863b19ba 0xc6c30c851d13c6 0x336c17c4d418b92)) (q (w 0x2afa66dc1f1040e 0x36c40f8cbd0562 0x17b43f88ae908b6 0x14742f581f913c6) (w 0xc6c30c861f0c3a 0x16ba3f8c88d0b92 0x19fc66d87f105e6 0x100421b843b0d36))))) (q (q (q (q (w 0x278c2f582230bfe 0x9ec0f888a50a3a 0x350465d864904fe 0x1fc62e4831b0c32) (w 0x316466e87b70a21 0x228444b87f1198e 0x14744f185eb0446 0x1ede2e4831b0c32)) (q (w 0x316466e82ef0a21 0x88c4508897198e 0x186428e89e30bd6 0x1fc63db85c90636) (w 0x18ec5d284010a25 0x228407a82ef19ba 0x14744f185eb0446 0x1edc2e4831b0c32))) (q (q (w 0x18ec34d47b78fe2 0x1a54324463b99ba 0x19fc288863b03e2 0x186465d87f10f6e) (w 0x278c2f582230636 0x5aa18dc5c90a3a 0x115c24e451d80d6 0x1a5621b85fe8c77)) (q (w 0x26d23dbc5351079 0x3d443d47f18882 0x344c291833d016a 0x19414c488d832e) (w 0x29361288a4c9143 0x229a450c8a1053d 0x316634e8abf8636 0x336e1138223053d)))) (q (q (q (w 0x65c0ad815710f5 0x1a4331829c9a27 0x7fc66a4d4196ce 0x155c5594d4d8baa) (w 0x1c0fd4d4f8abe 0x1f443e987410e76 0x1e2e782150bee 0x354648784ad1205)) (q (w 0x29aa6a9c09f1205 0x14f423d4a6b872a 0x172e1f785ca88f7 0x32ba323c5d90c8d) (w 0xfb43ca4caf87d6 0x136e05884da8f2b 0x1fa2401c0191005 0xfb43fe47e98baa))) (q (q (w 0x2d3e52c8b4e8ffb 0x1e7a5d2ca8f1749 0x34626479f87ca 0x1fe62e987f8989b) (w 0x147a3c0cb030f01 0x48c1b6451f87da 0x186403684609aab 0x7dc4014d578c2e)) (q (w 0x19a61ce86689007 0x334266fc2bf19bd 0xe8c5624cd1924a 0x356e22b842e9ab3) (w 0x35764be84af1071 0x357e40e84af10e9 0x358600b801b1175 0x2c226b1c3170679)))))) (q (q (q (q (w 0xd0a6b2c7bb06ce 0x33966728d6785ea 0xbd4670824303cd 0x182a121cd6105d6) (w 0x12b46074d618c42 0x35a60348bf4981f 0x35ae2f28c2d0bfd 0x186430b806d04a9)) (q (w 0x2e7e5cf85f69adb 0x35be1a08205039d 0x35c641784b112dd 0x35ce30c8cbb0c91) (w 0x546bac019147d 0xb0416381f7199e 0x5400c87ca999f 0x13fa6bbc9ab001e))) (q (q (w 0x310e52f8d6f1886 0x35e62e5867b0ab9 0x183a6bdc4410a99 0x91414c4d7d8882) (w 0x360603180c49aff 0x360e1d583a919a9 0x7c45558811070d 0xbcc67148118752)) (q (w 0x36161008bfc9557 0x26ac4d386871359 0x29e43438ccc9b0f 0x3c00a80190f96) (w 0x640ea4d879b0e 0x36262ea800f002a 0x73a6c5c2e71005 0x7dc00a8d8d8032)))) (q (q (w 0x20d425889789b1f 0x22142b7898a9b23 0x1ce639c876c9b27 0x1ac41c4806b02cd) (w 0x2ca605f8b288edb 0xfbc1f583fb1561 0x2ac6277867c87f7 0x4a609581290dd9)) (q (w 0x1bb26b2cd651741 0x5542ac4d95821a 0x366622e8bc29b2f 0x362a6cdc2d10539) (w 0x36761c68389076a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,12215115830),(3,36271648783038509220282407),(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,1053922586415644778),(16,2398346971951317434382),(17,100617126535310),(18,37783101309046965024546833),(19,309519165923789313520106438673),(25,119310502117542),(30,7627077364375599745621268613234728),(31,3383631),(32,2892111),(33,3416411),(34,133606435078322),(36,70124486732194071539032209),(40,7969777145352123662470),(41,124825538748690652589318155),(44,936862535503962251),(56,13960339598),(57,4464548965583463874585),(58,2744607),(59,14315123807345938333762),(69,1504321028166901774),(71,1860105398729170958),(101,1441187618846277661),(102,2951834874649078087697),(103,132504440135849),(104,1445681871819456526),(105,133606435012778),(112,123615100291544634567647238),(117,1425454),(124,62871780463815627174445190),(125,1441220608355999797),(126,3514703),(127,990912328639307915),(131,37782510941179012280967216),(140,14020966716625669070901),(144,117269494144196338226946082),(148,123615100178952994481725446),(154,122407096840658888262115334),(160,2744623),(165,4611978784841981575194),(178,7490215850328657715346),(182,8412728729037172129949),(183,1364634672860545038),(184,127556637876399),(185,3481903),(196,104575478007447634317598735),(197,100617059385486),(198,1134992872366907451),(231,873790146729820294),(232,873792345753075846),(233,873796743799586950),(234,124804368777350),(237,155186539079191546771280519075977541050402),(239,1445681871819423758),(240,1562782060006162458),(241,14905419600110310195234),(242,873791246241448070),(243,873793445264703622),(244,873797843311214726),(251,107214464712872),(253,1324087979945549830),(262,819750800968704134),(281,2170465435547780508135207559380998),(286,10994520702001000833034),(287,10994736881380184383498),(289,4929100957977402469016370397888576),(298,837765199746654346),(299,1053937981860438154),(300,70729023428980979902275750),(301,1053944579064422538),(304,1135006073687965820),(307,25942769225122153660684405521167855167062856146970),(308,8929061886975671803965),(310,29319808829428677921341469),(329,100067437764751),(331,833262149740863630),(347,122105197422654854925770786),(370,11289920813158069854226),(380,837769598330101906),(381,1089973376486105234),(385,102816485294234),(388,16309149843),(389,13288415331),(391,517249969341432039186687935647780430217282),(392,792729752825897095),(393,128150416794022560659816468),(397,133606434652190),(404,579421832554398342737652990090),(422,864726316652879897),(434,1072111691360620170398830813226),(435,3416445),(436,105565532897432),(437,1441187618644942865),(444,1058449279075868826),(466,309514329630138468605683425297),(478,1139513522008596634),(479,2974031),(480,102816686727349),(484,1094495120471482569),(489,123707272953910),(494,133606435135701),(506,3514721),(507,3416379),(508,14794739153262386675778),(509,1135039063264878779),(518,179225227747334),(519,4169450602750334599185),(534,1085463729074946190),(535,68916852324294334302339214),(543,94907170881870340119027738),(546,2028463814962558657141726528421898),(547,932356186829086859),(548,12175328519691929477130),(551,945809253431107598),(559,1053962173398221003),(560,981897982156300426),(561,8634062630277010899082),(562,1053962173263995018),(563,1053962173398212746),(566,1630361895557636173),(567,1058448728716075162),(572,1597606),(573,8412728729038447386818),(574,70730204160228680669446282),(608,4169432588351825379376),(609,8633913992245169733770),(613,8892357587952331268290),(614,8412728724089973784721),(616,104576031414278396255133725),(617,8892141388779454971934),(618,72846193301957052991029393),(619,8265100726655300206736),(620,1080987069898670224),(621,932325396946477086),(622,72543814295617704243101838),(624,120960977551507),(625,1522279351851835410),(630,4612208489316382900253),(635,1089990970819895442),(638,127558516859049),(639,113811198828698),(642,1094478076094881962),(643,3579082729848245289008),(645,6899902026121131114550),(648,133605831123122),(649,8966198612941329727686),(653,133605831188693),(654,8043694749126906568850),(655,1026940026213752974),(680,4169401058206027431950),(685,8670960626972128403595),(701,2515266406971510306941989988876316),(707,68916926165314924583600285),(711,9335079445721964413122),(713,990912328437964954),(720,1135030266232520860),(721,3023201),(723,128657491878089),(725,73449401725068866288173190),(727,12215107614),(731,2398328957551734079502),(739,23757471843),(741,16242262243),(760,1094478076094660755),(761,7637771781922016583734),(762,9298253519816232632522),(763,1621361843598065704),(767,131957033337000),(787,1058466873409224843),(788,13577366650333038248013),(789,601707171482019217629267410998),(790,114852565094403134571905113),(791,2515288693821595292415957181939756),(792,13429788193594314162220),(793,1139543212648317098),(797,1058466322915647630),(798,124258706833543),(799,1769673),(800,15168102535),(802,1135039063399416012),(803,1135037413930541228),(804,1135039063399170220),(820,4612203982417885093917),(824,1769555),(828,16443400371),(838,96768768688297),(840,13724918087124272185396),(842,131957033410728),(843,6863017556719449718930),(844,1720455),(845,138554908508340),(849,224308426063926),(856,103366643761299),(857,124523824041332732282282032),(858,1288079523287638030),(878,14351864145614343323654),(879,309519165923766777377276010522),(880,14499438098204019736582),(881,14647012050793696149510),(882,2398346971950243561486),(883,14315123789751604543522),(884,114363102011527),(885,14942159955973048975366),(886,15089733908562725388294),(887,15089887040847405711394),(888,36269877760486248263516184),(889,309519165923712734181814820878),(890,131957033476273),(891,3547451),(892,37782916774058281973399612),(894,125359024128154),(896,3318029),(897,3186959),(898,3481873),(899,2398346977998698528794),(900,3023135),(901,1589839395187032124),(902,68917073748282960456048834),(903,3318037),(904,3186967),(907,3318039),(908,3547417),(909,8412728724089973891266),(911,3318043),(912,15101116569),(913,3416349),(914,3514653),(915,9298023808193931870364),(916,4169432579004432842800),(920,3514655),(921,3547423),(922,14499591230488700059682),(923,14647165183078376472610),(924,11695686131284848214050),(925,14499591248083033849922),(926,219910379552822),(927,1089990970752680082),(928,3186983),(931,3350823),(932,3186987),(933,1085496717980950733),(935,3350827),(936,873798942822842502),(938,878304192523108507),(940,3547439),(941,3186995),(943,222109402808374),(945,11584965138294637936671),(946,1364623676401926186),(949,1711498158918041660),(950,65893947393870761792094364),(951,80273610948675),(957,13825917006),(958,3187043),(959,2028448957264014187361744988487686),(960,8412701700842472407194),(961,14647165200672710262850),(962,3219811),(963,14942313105852063088706),(964,15052993570294320398402),(965,3285347),(968,12765561280206010277917),(970,1026942225236975816),(972,3481935),(973,157786428899408),(975,34458075586179676921987090),(977,3318099),(979,3285357),(980,3318105),(981,2842945),(982,2842911),(984,3514715),(986,1585329197751664719),(987,5829855740962542395422),(990,8966135548799832473746),(992,1080989270062727366),(993,1089951383434608754),(995,1080944184179867760),(996,702641815480746012),(997,80273610948728),(1004,2974017),(1005,3416427),(1006,32342381650910976496189482),(1010,125903880405126),(1011,15302516878),(1012,1090000867430719627),(1015,4169450606599229603919),(1016,9298212923638247186507),(1019,3383667),(1020,297140974714950986839901093940),(1022,116011832860810),(1023,1292566082363998234),(1024,11585118278274758623261),(1025,1026919683100868776),(1026,3449209),(1027,1441187618846343197),(1028,114852565031343941682167851),(1029,133605831172274),(1031,4612208489316651565116),(1032,70729281732942006387622062),(1036,1418702609883824188),(1040,1058460275534053515),(1056,684627416971264024),(1075,8633918497494601515146),(1085,100615112966278),(1093,1053958323832209555),(1094,7969822202791021764762),(1104,96768768655499),(1110,139104530219221),(1111,1288072926217846801),(1113,819735405792378934),(1115,837749804301860922),(1117,864771402066083904),(1118,109411771653769707727052827),(1119,4169450593402942357552),(1121,927821796849270862),(1123,981864992377716826),(1125,12349530151),(1126,2951834876848101343246),(1128,2914918868503522131982),(1130,8634058125577939419334),(1132,1292583126337929242),(1133,480377561656164984347566645382),(1135,96768768458887),(1138,133605831172277),(1139,16616688737389691836617105506075492358),(1141,4612122915974116999197),(1142,16309223571),(1143,57128644878783260614418486),(1144,1094495119531794579),(1145,8966135553747634798738),(1147,37782510941183410327478320),(1181,133606032556210),(1195,1058466873409495179),(1197,1012672734756945604285477224482),(1223,16309330098),(1249,133605361385670),(1250,8264925050529462878257),(1251,864786795631353905),(1252,12322934001327489499206),(1253,1026942225639678146),(1254,3383583),(1255,2629919),(1256,73450951463258936370118850),(1257,157784281153584),(1258,1080987066072694873),(1259,1288079525166702614),(1260,3547457),(1261,1008925627771322553),(1262,157784281120816),(1263,8264979067335235330075),(1264,1008925627771396248),(1265,133606435258566),(1266,1026940025743884441),(1267,3383599),(1268,194065882890254),(1269,194065882857486),(1270,3579064711049407283214),(1271,3579064711049407315982),(1272,3383611),(1273,2892091),(1274,8855148803293056737310),(1275,103366643826827),(1276,2028448957264014187371642338213922),(1277,3579064711049407315990),(1278,1445681871819456550),(1279,1058466873409683663),(1280,12282380345),(1281,12349530281),(1282,133605428519114),(1283,1026940026280878283),(1284,68916778559838786648817806),(1285,3023183),(1286,8412670175645416308881),(1287,133603012305043),(1288,1094490171528110227),(1289,133606502392010),(1290,1058448728514674830),(1291,133605831155925),(1292,133603213639863),(1293,12349530287),(1294,1441214007528063023),(1295,8855419025868775497821),(1296,2482463),(1297,8855139778499468304443),(1298,96722109052197495596605496),(1299,1094478076094701715),(1300,133606502391978),(1301,1585329197751664657),(1302,1288079525166702606),(1303,1080956830509563958),(1304,108863933530281),(1305,11142315338119512449038),(1306,127556637810823),(1307,8965991420966902775942),(1308,1013423728900579470),(1309,1058470721632542810),(1310,282280554095039643588122443794),(1311,7158124910807975280774),(1312,16309305557),(1313,11806479192865622130736),(1314,138554908508345),(1315,14020088512500382261301),(1316,13577348635934796931113),(1317,114363102126215),(1318,1062978716488294539),(1319,166578092195854),(1320,1288059732078305294),(1321,2629947),(1322,4611978784842518511658),(1323,13960339658),(1324,14765744323),(1325,1771099121151404851214),(1326,4612172460518827057181),(1327,113812541137055),(1328,3121473),(1329,1017922379652120710),(1330,2892097),(1331,127558516924591),(1332,176478126571600),(1333,29319845686888028321480733),(1334,707150362641645626),(1335,3383643),(1336,842270997189091467),(1337,2892123),(1338,2580767),(1339,3121499),(1340,1134987379708313724),(1341,2892079),(1342,1414228693312036890),(1343,792729753295634571),(1344,12282380463),(1345,9335079443522806939842),(1346,1589797059895279630),(1347,65289816507437976481112200),(1348,8265123215508995563547),(1349,14698610835),(1350,716150965162065966),(1351,16309330130),(1352,842260551895662682),(1353,1058448728581857446),(1354,96217939001483),(1355,102816082550923),(1356,195),(1357,12886392896),(1358,16241918016),(1359,1589814654229069838),(1360,15033172023),(1361,15033876576),(1362,842269899086741643),(1363,932347939015483531),(1364,14295441555),(1365,9298253512116429856951),(1366,102816686727315),(1367,3481969),(1368,134156727894235),(1369,1135030266030686301),(1370,129206173802669),(1371,3383659),(1372,114363101986951),(1373,94905289007684416478355482),(1374,2398328957552807952398),(1375,129203220398110),(1376,34156139382775536758947882),(1377,9298154414233064210604),(1378,4612208486566060326968),(1379,1135037413930401964),(1380,102816753819802),(1381,226503757889592),(1382,2398346977999235465242),(1383,133603213631654),(1384,14295883911),(1385,11142315338119445266446),(1386,2398346971951317467150),(1387,83567246254135),(1388,1135039063399309484),(1389,2398346977999235399706),(1390,837765196256469035),(1391,8892357580805304344770),(1392,8670987639222433071242),(1393,14020088509751603503133),(1394,129207784136843),(1395,129207783759915),(1396,129207784038539),(1397,1661890389269217327),(1398,133597307232307),(1399,11142342353119804178449),(1400,107215269077047),(1401,76472970792326687528386754),(1402,120410080764051),(1403,990912328639144083),(1404,3481963),(1405,32644945066126123295129626),(1406,103915594293390),(1407,96218677321870),(1408,13355929156954310008879),(1409,14698438810),(1410,1080959577744744497),(1411,1080943079768596527),(1412,14020088508102268911676),(1413,123708951281806),(1414,133605361270938),(1415,13577366650333239574576),(1416,13893189774),(1417,15168299174),(1418,7084252354570109820987),(1419,14094229639),(1420,8412710712439907877058),(1421,125359158345937),(1422,114363102478537),(1423,8855301946026721869968),(1424,1026944424662892738),(1425,14094557319),(1426,1843398),(1427,864792845361717400),(1428,113813010899079),(1429,8412728729038447247554),(1430,1058442130840871051),(1431,34156139261147557071765518),(1432,1026937276964856002),(1433,1094477526070542490),(1434,869297544030929050),(1435,1950091627960090650),(1436,16309248216),(1437,1139539913039519898),(1438,1058466322915647686),(1439,1720521),(1440,3579082729845963309078),(1441,120410617782426),(1442,1094498968359362743),(1443,3394610777814538117142),(1444,37781330205426611837419534),(1445,134156727967954),(1446,1292566082363932698),(1447,8634067138824709456076),(1448,1441220604597829661),(1449,34155733486843123370377230),(1450,13356005721448725102666),(1451,3579082729848245289016),(1452,32342381650910976496230442),(1453,134702725243050),(1454,3579064710499651502097),(1455,1720527),(1456,12765709902292852490266),(1457,1013413832088191132),(1458,62871780463815627778539664),(1459,114363102093451),(1460,190771777732696),(1461,3579082731499056414746),(1462,1017927327454445702),(1463,1139539913509396685),(1464,1099011914909311159),(1465,14020088512500382269497),(1466,3579064711052628934726),(1467,11806425149669825175577),(1468,13577312604388730871887),(1469,8966176068551893532811),(1470,132506319249577),(1471,1585320401054589001),(1472,1585333595798208537),(1473,228704928890968),(1474,4612208495364301086808),(1475,819690870134980633),(1476,235851754471512),(1477,34156139369260889183813712),(1478,193528878342232),(1479,12765561280205473407007),(1480,11031603344631304355874),(1481,73450914385104509913620614),(1482,4612122915974116933661),(1483,114363102478471),(1484,1135040711928242354),(1485,1695833),(1486,15570903206),(1487,297137347420929252496962289698),(1488,1585329197751697487),(1489,13577312604388260962352),(1490,1135040711928479954),(1491,9298253517066983866578),(1492,1058452027854921882),(1493,190771777732688),(1494,1720409),(1495,1843401),(1496,100617193595046),(1497,869295345343209638),(1498,127558516924585),(1499,3579082725451138416654),(1500,226505905635416),(1501,3579082731499056414794),(1502,14020088512500382638172),(1503,3579082724901046706193),(1504,3579064711052628901902),(1505,986403780672577675),(1506,193528878342224),(1507,1058460275534569670),(1508,104576695564619044209549341),(1509,14497235151),(1510,1876175),(1511,1630414672719790122),(1512,133602609111123),(1513,2951834876848101343249),(1514,4169319985712931749905),(1515,157239759593498),(1516,12281389107),(1517,37783101309053012942479389),(1518,15570952358),(1519,4612208486017445355549),(1520,15101214873),(1521,1908937),(1522,8855139785649448001595),(1523,8744666513181148037259),(1524,309519165923766794971811274812),(1525,60147454136610015368790030),(1526,1715907196183052336),(1527,2398346976348290105366),(1528,9298240006267967611082),(1529,76171182131347188388020378),(1530,7158129430352400441490),(1531,2271899778577775247328590166507564),(1532,13577366650333239771216),(1533,12765709898993713274909),(1534,1094477526137757862),(1535,1720391),(1536,14094033031),(1537,14020088512500382531669),(1538,7383693401798483610300883088785451),(1539,1139544311555596466),(1540,235851754438736),(1541,12765628834750780817487),(1542,12323893258702270578760),(1543,34156102444244245569724486),(1544,98832305488410670100766730),(1545,9335079443521531822237),(1546,8412710713539151020189),(1547,13355924648406880313355),(1548,2744641),(1549,1139544311555612853),(1550,15167774855),(1551,1504313881341321230),(1552,14497235145),(1553,14496194631),(1554,1022603758613384357447966777418),(1555,14610325769466728251436),(1556,16175087817),(1557,132505044336841),(1558,15168250022),(1559,1139516821147566234),(1560,29319845722916825340444701),(1561,133606837936329),(1562,1094477525197996179),(1563,138554908508349),(1564,1585335794821431325),(1565,1769607),(1566,3579082725447916797974),(1567,846779545692643467),(1568,1058449279075721355),(1569,7637780809464249835658),(1570,1414228699687387195),(1571,34156139261164601313984526),(1572,1044959370579132584),(1573,1089973376687325330),(1574,133053390708871),(1575,193528609906768),(1576,12323397906179002335311),(1577,6973162020229423120398),(1578,1085496717980852429),(1579,8744319694223431917597),(1580,129203220455454),(1581,1441220604597854264),(1582,1094495670428213395),(1583,1441220604597854256),(1584,1585386373430124623),(1585,1622105),(1586,102816619479187),(1587,11621863147636018077725),(1588,1558361475654434842),(1589,3579082731498653745226),(1590,8966176069101918019757),(1591,1094498968963268755),(1592,133606435135689),(1593,7784962898852928225354),(1594,65286163660250381290168394),(1595,1288059732078313497),(1596,130306826453197),(1597,12349530247),(1598,14496981139),(1599,1094478076094898330),(1600,111225787599529900205940815),(1601,1441220604597829685),(1602,1945599024791339022),(1603,13097638680886774136866),(1604,15571108047),(1605,1058466323519676623),(1606,71032804572534009650282690),(1607,8929233057852479963282),(1608,119310904795302),(1609,1053962173532463308),(1610,68916852301775236653883546),(1611,1622099),(1612,1558354328896102474),(1613,16309248207),(1614,1769679),(1615,936862535503929483),(1616,1058470171206344843),(1617,7637388946263251812426),(1618,124258706972807),(1619,8265136760399987286172),(1620,123616834470152191827386402),(1621,157240564899854),(1622,282280554205729115229634494482),(1623,1026942225639629000),(1624,127557241856135),(1625,1089990971155439762),(1626,8265118742702674141341),(1627,13892804755),(1628,1080989270062866630),(1629,129207784546474),(1630,927828394320977935),(1631,13577312602188029493265),(1632,1058469622188712090),(1633,7600896314770914394139),(1634,8855274911783164182555),(1635,1085496717980573866),(1636,12322934001327489499150),(1637,7600923336362504347663),(1638,8929034874177625145458),(1639,8412584591307564245134),(1640,837768498281513018),(1641,986391134678106271),(1642,8412526042313250930856),(1643,846779545692659851),(1644,7158183480145401471146),(1645,128104850071694),(1646,810742502202261534),(1647,309519165923762277076787503121),(1648,864790096045736000),(1649,1135040711928258738),(1650,601696894284332867983982583872),(1651,102815008710798),(1652,7158151948349799022735),(1653,7084391984856363483200),(1654,133606434980006),(1655,133606435258534),(1656,102816753819818),(1657,101716571013289),(1658,1139539913509019818),(1659,842269349196808334),(1660,120410080493661),(1661,1080977166776803345),(1662,1135026963334570077),(1663,62266431970664692399030406),(1664,1008925627704213656),(1665,702645111263797276),(1666,981868288160776281),(1667,8264979100320718872634),(1668,1860030631871332366),(1669,34458075653716626754568226),(1670,12322906976431257542726),(1671,12322906976431257542670),(1672,1089990967799464071),(1673,842273746303697030),(1674,100617260753031),(1675,4612122917624928157722),(1676,824246152782291087),(1677,986391685037899935),(1678,62266099893248066233385094),(1679,8929278042715825545322),(1680,1094495116310208651),(1681,1058470170803527855),(1682,36574175493945280184918033),(1683,124256626532487),(1684,1085496716369961130),(1685,1058466873409249419),(1686,129758144512139),(1687,1053944579802652841),(1688,10604142622),(1689,8043492043707663343646),(1690,12765628834750780792858),(1691,990912328639144093),(1692,131957033476264),(1693,131957033476281),(1694,13355929156955920621615),(1695,8043492053604476100638),(1696,8892262984868540039307),(1697,1085497266528452777),(1698,8855455078859748524200),(1699,72544220164515873135370411),(1700,1135040711928217778),(1701,133605830836371),(1702,8375632554165831827623),(1703,9298167934925336166493),(1704,8855364996965891448886),(1705,7600878243190485016591),(1706,977386684672278696),(1707,8707921672962785788108),(1708,4612208486566060294173),(1709,71032804604059206437519502),(1710,9298086833846011830353),(1711,7600761199081552486428),(1712,13356005721448725102634),(1713,103916198355125),(1714,37783101309056312685486140),(1715,133602945056915),(1716,7158129430351393734795),(1717,131956563312806),(1718,8707921672960638042284),(1719,7158165463547801387146),(1720,8265069165717538734161),(1721,9298240006267967209642),(1722,4624869764775942602002249773301894),(1723,98967590600824),(1724,8634098664021563957402),(1725,12765628834200420999194),(1726,13355924648408021327914),(1727,1058442681200779430),(1728,7600770212331275804806),(1729,68915893012529460567990440),(1730,1094477526137757865),(1731,9298248983227028275317),(1732,124806650757288),(1733,8412557571359201657000),(1734,564559297457987292910505246854),(1735,8412526040113757872262),(1736,8929151952371149840465),(1737,981870489063325789),(1738,1012654900665982928595003260938),(1739,990912328102273181),(1740,1058466323049701515),(1741,1085463728873414798),(1742,68915671624569631903293594)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574733,get4 s2574733 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574733 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0a6cfc2f30709 0x2c626d0c3ad029a 0x148c2948a990862 0x368e1c783849633) (w 0xd026d2c41d0bd1 0x9ec30c4da7806e 0xac440f4da99ae6 0xd041008d8a9b57)) (q (w 0x2f4435e4dad867a 0x34c44534bd18a92 0x36c6163868c9b5f 0x36ce453831b1145) (w 0x36226dac24f1b61 0x2c32678ccf119e6 0x206a679c06900da 0x77c1e54db78352))) (q (q (w 0x5400c88409b73 0x36ee42b800f10ae 0x726dec88b0d01 0x267c00c8015001e) (w 0x370612086b09b7f 0x370e00c800f03a1 0x37161af8d891a91 0x28b46e3c12d10ed)) (q (w 0x8dc57d4dc98322 0x25bc220897e95f7 0x371e09d8dc69b97 0xe125a3c441168d) (w 0x2544bc43af875e 0x23ec11b890c9b9b 0x374635089129b9f 0x1a7c4884dd3937a)))) (q (q (q (w 0x21726e9cdd30d3a 0x1a744cc4dd58d3a 0x218a6ecc9971baf 0x262a6edc1310276) (w 0x343c4814ddd8d3a 0x28845164ddf921a 0x29ec1444de18512 0x333600c8ccc94f7)) (q (w 0x50614481410925 0x37826f1c69d1259 0x1a744414de58122 0x37a60488a2c9bcf) (w 0x1bf26f5c2371bc9 0x10e44e14ded89de 0x17744e144338866 0x10cc2048caf0a36))) (q (q (w 0x155c5a18b03161a 0x27c4f5443389de 0x27c24b49eb9742 0x186c36385589bdf) (w 0x37c622e806500c6 0x33d26f9c2ed180d 0xabc1e74cf58492 0x37de1a483cc9beb)) (q (w 0x196630c86591b51 0x19226fcc3db0679 0x8542fb448b8916 0x37f604f896e9bf7) (w 0x64a6ffc09f14b5 0x2442db4e01813e 0x271c4a04e03855a 0x188469e49c7960e))))) (q (q (q (q (w 0x381600982f8960f 0xfbc1f683fd1749 0xeac1238d9e87fb 0x382617986809c0f) (w 0x152a593c1f1164d 0x29f41a141e183c2 0xe441a881da9c17 0x1e1a706c69d0d3e)) (q (w 0xe7c4ad4e0f8ae2 0x18a6259862892b7 0x1e223fdcca90ff5 0x2862708c5750ae2) (w 0x14c45bf4e139556 0x383e2ba8e0e96ff 0x171a3b2c765050d 0x1a3c6854e158f9a))) (q (q (w 0x82431e4d0b8d0e 0xa2401581fa8c7b 0x10ac2da402b850e 0x35aa70bc4b50c9e) (w 0x16b270cc5e519b6 0x386e707862d8c5a 0x15d42b884ad0889 0x8a450d44458aca)) (q (w 0x387653382071ad6 0x2c245878e170889 0x1de41b38aaf07ea 0x18841e787730eee) (w 0x387e28185b0888b 0x388637387410055 0xf2a711c4f515ed 0x1fb44ec836716e6)))) (q (q (q (w 0x2fb435d47ed8fea 0x1fb432886a50d5a 0x18be23b862e8fdb 0x2fb657482510539) (w 0x29fa552c0a51549 0x15942d94e25814a 0x94405c829c9c4f 0x38ae3768e109c53)) (q (w 0x1bb4716c78f0819 0x1e1c7078c029c5f 0x1fac3278629096a 0x17bc70d4629901a) (w 0x17be40686290c9a 0x20342f78a4703c5 0x2c1c3ef8ab707ea 0x31222f7c2a70c42))) (q (q (w 0x18a632f85e5043e 0x193605f8205053d 0x2e225cbc457172d 0x1af456288150d5e) (w 0x1aa43538b56902b 0xb8452a4815902a 0x2d5e09b86dc94ab 0x186a5c4c737184d)) (q (w 0x32fa601c635089a 0x18142a54c27857e 0x10c5e84e1b8d7e 0x12dc7134bd186ce) (w 0x38ce08986dc9c63 0x1dfa71ac3310799 0x142406f8029084e 0x16cc35e8475009e)))))) (q (q (q (q (q (w 0x5d40c8818f0b62 0x1cc41fa880d02ee 0xdd43b489f10e4a 0x13e1ce812d0af2) (w 0x5d609d85651879 0x22bc0bbc7ad09a1 0x14264e6819088eb 0x1c964e687711bed)) (q (w 0xdd23bfc5670f21 0xcb41ba4e37825a 0xccc1b94e39879a 0xcce4f389f1050e) (w 0x290c196832f0ec9 0xcb61cb83330ee2 0x38ca199c13316ad 0x159435e47658222))) (q (q (w 0x38ce07a82f896af 0x2f4271dca210511 0x205271ec5650276 0x11040f04e3f8aca) (w 0x2ba4034842e9c83 0x383c15b4e438c3a 0x4ec53e8e3c9c8b 0x386e70d837694fb)) (q (w 0x183271ec441171d 0x8dc3108053088a 0xabc1e78771156e 0x133c26a4053872e) (w 0x133e11b8372888b 0x1fe40ee830517ee 0x1afc35e84730a06 0x1dcc21389f106ce)))) (q (q (q (w 0xf3c08388f70ee2 0x32b2083c565072e 0x3a61bb837301d2 0x19420eec2291769) (w 0xc7419d43058d5a 0x27c5164317862e 0x13562b78bd088e7 0x2c02281c2f518dd)) (q (w 0x1a1c44347f98882 0x15944c546879106 0x93461f48f79382 0x2ed60a88d9c9603) (w 0x12545e8c40b0bd1 0x1b8c38e814297ef 0x1c7614f80ea8dc7 0x2ee261fc0bf11bd))) (q (q (w 0x1ce41d34c6f8a56 0x1ce602f8184874f 0xa82656ccf701d5 0x12b44194e47817e) (w 0x2d0267dccfb1056 0x12bc4b64b41825e 0x39262d885b50aca 0xa72725c225053d)) (q (w 0x223a726c2410586 0x2e1c4224d539aa6 0xd344244b8795ae 0x7e45e8434d95ae) (w 0xb240fe829e95af 0x39466ea885e9c9f 0xa7a729c69d1355 0x395e0fe8e559762))))) (q (q (q (q (w 0x370e0fb80151b85 0x396600c801502cd 0x323630b83eb1919 0x396e16b82db1005) (w 0x2d0272ec135056d 0x2a3c4d34b418ace 0x33364d38ccc9cbf 0x3986156809515a9)) (q (w 0x186a5d1c2af1745 0x73c19d4e6388ba 0x24d404a88269ccb 0x2e842d18b789ccf) (w 0x39ae2208b609cd3 0x39b641c85651059 0xa2a69fcd3f1155 0xcde3b889e7066e))) (q (q (w 0x39be44083a31375 0x39c6440812f130d 0x2e84739ca651439 0x39de34f88369ceb) (w 0x39e64c5869f1209 0x39ee4e0869f1229 0x159c0bbc1770d69 0x15dc2b987889cfb)) (q (w 0x3a0634f88849cff 0x20d2741c5791029 0x1ccc35a4e858d3a 0x3a2634e89be9d0f) (w 0x21d21d2c4af0749 0x208a745c96d0262 0xd141a04e779cee 0xdc41444e8d83f2)))) (q (q (q (w 0x3a341e84e8f879e 0xe5c53e4e8d8516 0xa141bb4a7d87ee 0xa163bc8769079e) (w 0xcf2740ce8110d5 0xfa42f14e9185c2 0x15e44414e9387de 0x3a5e09d88fa9d2b)) (q (w 0x26ca732c1d31cc9 0x3847084e9995ba 0xcbc1988dfe9d37 0x3a7e34e89789d3b) (w 0x38e2389c7130229 0x1cac4e683f70ee2 0x3a86175833c9c73 0xf8c4684ea386ba))) (q (q (w 0x18dc1404ea587c2 0x752041c0830492 0xbb41c34ea78416 0x25d431089769d53) (w 0x3c00c87c89d57 0x643e34ead802a 0x27e2757c015001e 0x27e64c088c5129a)) (q (w 0x3ac64da85651309 0x3ace09e813f0dd5 0x323620486391919 0x21ba3b1c2370ec5) (w 0x1c4403b4eb58ace 0x3ade2b384d08e23 0x370a75cca770d71 0x27c1464ebb84de))))))) (q (q (q (q (q (q (w 0x3afe09681909d7b 0x1eca6e8c69d1ba1 0x27c73e4ec19d0e 0x11040978bd49d87) (w 0x226c04f8dc89d8b 0x26ca763c91f12da 0x1ad2764c92d046e 0x35aa765c5670f36)) (q (w 0x36ac452420d841a 0x1d64399828b0322 0x22a40968aba9b57 0x3b3649689c1110a) (w 0x26ba767c6b51d8d 0x22aa768c929046e 0x1bca769c92f145a 0x25bc4178d71012a))) (q (q (w 0x3b067608bc89dab 0x2242543ca870679 0x20aa76bc91d013e 0x3b2a76cc9770562) (w 0x3b3c4364edb895a 0x24b276fcdc91dbb 0x2cba770c8fb0d3e 0x2242597c22f0c3e)) (q (w 0x16cc6af8ecf1002 0x1cc41fa8ec71da6 0x32f43a9875707ee 0x37226afccbd0516) (w 0x266c43c839d0ffe 0x357c490889d1512 0x20b23ffccbd1566 0x261a544c81d1d96)))) (q (q (q (w 0x39b26afc8811d96 0x1ec43988b8f1bd2 0x243c34f89b89d9f 0x5400788c69dc7) (w 0x268c7574ee58032 0x213c29a897a9d5f 0x3ba650f85b09dcf 0x24b276dc09f1db5)) (q (w 0x3b92775c98b0276 0x14d44964ee59306 0x20dc29a881a9ddb 0x16c42d98ee7095e) (w 0x34c13a8a129ddf 0x218429a89c09de3 0x224476b8edc9de7 0x3bb677688469dbb))) (q (q (w 0x357277ac5791109 0x3bde2da85b10aca 0x3bdc77785651de5 0x3bd677a89c09def) (w 0x333277cce9f12f5 0x12b44ea4efb8d3a 0x16a42d885b31dce 0x26e401389b29dfb)) (q (w 0x2544164027906e 0xac41454eff92da 0x3bfe4c3882d1dfe 0x34d2780c3391ad5) (w 0x384a3d6c1910f5a 0xeac6364e138b92 0x17245208ba69e07 0x2e92782c4ef151e))))) (q (q (q (q (w 0x14a42f08f07942e 0x3c2627783411672 0x3c22785ca170a85 0xd7c5014f0987b6) (w 0x12dc15886f29e1b 0x275c76346f38122 0x3bf43e287331dba 0x3b1a76ec5a91566)) (q (w 0x1ccc5378edf0312 0x3b7477e87c50f72 0x34120c4c5a91566 0x27343dc85b51dee) (w 0x6cc65e8cfb0322 0x3922763c185024e 0x3bdc736898d1a0a 0x14d45b54e499dde))) (q (q (w 0x33446bb85650276 0x2632668cee504c2 0x125476c4ed39da6 0xd6c4018dc49db3) (w 0x33ec76c828a9dbb 0x102c0d98ed9997a 0x1ee43e08759007e 0x167477e83ff0f8a)) (q (w 0x73c0408ec70abe 0x7cc1dd81f90416 0x19ec66881051ad6 0xff42d4833d05d6) (w 0x137c0c484e709e6 0xf6c08b8f090dae 0x6262f085288103 0x104c78543bb8682)))) (q (q (q (w 0x16a429485230776 0x3c3408b808107b6 0x24bc09d898c8103 0x3b1e65c852699a3) (w 0x2d7c20b8bcd0cf6 0x20419e86d71dbf 0x3b96242859c8103 0x2eca040c3db0101)) (q (w 0x10142a14bb38402 0x37161ad8dc49e13 0x3c0e1798f03067a 0x82c29484f310f5) (w 0x36247038acf0bc2 0xbcc78188111a92 0x2041798bb31e07 0x4b436f40818506))) (q (q (w 0x3bec6bb4f0b8af2 0x3b3676689b29df7 0x20da787ce95137d 0x3c4e41a8f118d3a) (w 0x3c564bc84af1069 0x26a44e0804f1109 0x3c5e496896511ae 0x154278cc69d136d)) (q (w 0x3d437e4f1b813e 0x3b1a78ecc4b0686 0x26d2763c417179a 0x3a7a78fc92f046e) (w 0x127a790cf19095a 0x3c842da46958d2a 0x64c04f8e9e9e43 0x3a7e79087c50e66)))))) (q (q (q (q (q (w 0x1e3c60a841f0819 0x4b40708559110a 0x1254086898b024e 0xfc0c984730322) (w 0x10f43e287b90e66 0x27c2568f1b0b6a 0x3c8646b89ab12ca 0x2cf44c5813b1a2d)) (q (w 0x137c293850d13c2 0x3c844bd8b5f082e 0x345e54c81170b52 0x64477e810d1d35) (w 0xfc39987b90326 0x27c25684950f3a 0x149c20584171dce 0x26e468b852b0a66))) (q (q (w 0x259446b89a91382 0x1da68bc117125a 0x25dc2b886dd0952 0x26ec4ae88cf1342) (w 0x38ac4be447188e2 0x12d44b888c11292 0x16c42da8471095a 0x10341f8844888e3)) (q (w 0x11cc24a878f0f26 0x1bb404f84ad1e36 0x258449588d312f2 0x1ccc01f8f190d3a) (w 0xfc623887c50f72 0x1126625820b10f5 0x3d407881b31a9d 0x16d467d83db067a)))) (q (q (q (w 0x1e4e36b85a90b62 0x4dc02b85511239 0x1f143998f190322 0x13404b84490f26) (w 0x3a7c085810d07e2 0x1b5c68b85350c02 0x3d46fc4d178102 0x14344f08b3d09ee)) (q (w 0x345c5af84170a4e 0x345e04081170b52 0x24b44dc8f2112f5 0x25e411b8ebc9bf3) (w 0x1f143ac869d1256 0x6421f8c47107e2 0x1d64399828d00aa 0x25c22487930f8a))) (q (q (w 0x42c08683f1009a 0x7e454c8df91d3e 0x20468b85cb1ad6 0x5bc14643f18dae) (w 0x3a6404f84ad0816 0x14d44ea8ee70a4e 0x7e476383f10a56 0xa0c68b85cb1ad6)) (q (w 0x1b5c04081170b52 0x102c64b416f9e1a 0x27c25689ec87e3 0x30ec69d85e688e3) (w 0xce4123887b083a 0x179e1c3838905e2 0x1e4e5d48d8917e5 0x18742f0873f0775))))) (q (q (q (q (w 0x94c3c9816300d6 0x82c54c81cf05ce 0x1e4e19e82f10682 0x36b44eac5d70bc5) (w 0x3b641178b350816 0x36ac01f828d024e 0x16d43e287b90eb2 0xd040fc8cbd19f6)) (q (w 0x58c647864493db 0x91c03f8b350502 0x27b477d83ab05a6 0x82c0e787930b96) (w 0xcf41a082e705e2 0x26e2169ca990b52 0x172c2f346459e32 0x1ccc0c881271752))) (q (q (w 0x191425685b50f8a 0xf5477d8ef9013e 0x5bc36b82d306b6 0x13da169c1170102) (w 0xce430a876d1b42 0xf54648849b167a 0x14343c9854313c2 0x3b1c5af85270b96)) (q (w 0x45c2d482d3082e 0x20636b816f0102 0x36b2169c69d1371 0x2041af81ef03d6) (w 0x12bc684408182de 0x307c2ac43398f72 0x1cbc6828a6d0f32 0x64c2af85651dea)))) (q (q (q (w 0x27c779836f13d6 0x13c443d43d5895a 0x15943718d05009a 0x1ee40c88efd0af2) (w 0x12543ce803f0e66 0x43429185270816 0x27c25683d50216 0x235c4dc8ee71876)) (q (w 0xdbc08b8ef312ca 0x20429a852b02de 0x2042958c9d0dae 0x5be129861c8103) (w 0x540fb800f1b19 0x3b5c09d896c87ab 0x179e0c9818f013e 0x2212040c6d30101))) (q (q (w 0x25ec4dc898b1db6 0x14a421885428c2b 0xfac50446e38a46 0x247a4f6c4171622) (w 0x30ec3e54a099a0e 0x171c1538c8697e7 0x2c1c5878a471492 0x1a7462c88a30c42)) (q (w 0x2adc55783671152 0x16d43dc87bf0f76 0x222436b88a5095a 0x226444888ab113e) (w 0x3c0467142a78102 0xa9c29a88a8983f 0xe6c68542a78102 0x2c1c5248b090d72)))))))) (q (q (q (q (q (q (q (w 0x1eec55b8aaf06ce 0x18842d887b90f7e 0x321c64d8d3e990f 0x227c444831b1146) (w 0x229c45288a91156 0x1b5c45485351a62 0x1b4c0408891054e 0x321e6ed8374854f)) (q (w 0xa9c64bca191b5d 0x326c44c4d078102 0x16d42d884ad1a7e 0x188430587df07ea) (w 0x367c2e288a3045e 0x1a744538aab1c26 0x33741d586d7114a 0x14d4153835f06b6))) (q (q (w 0x2044558d071152 0x6cc41d40818da6 0xa9e379881b1e16 0x211c430885910b6) (w 0x27a64f48a2a99bb 0x24451582b11509 0x341e7508dba950b 0x20ec684c2e1009d)) (q (w 0x341c0f881b31a92 0x35ac0fc8a851036 0x212c41f88550b92 0x1b5c42d8861108e) (w 0x342c15388589a17 0x1b5c42d8861108e 0x52153cf0d0102 0x357a685c5d91d46)))) (q (q (q (w 0x32f43ff8a890562 0x6e42d481af19f6 0x352422d845d05c2 0x34b468581f11de2) (w 0x17246b581f9039e 0x31ec50783fd0dae 0x2684027888083e3 0x26ec494895d119e)) (q (w 0xd0417081f9150a 0x3c2c41947ff867a 0x20c440e8839104a 0x7c436b81af0ffe) (w 0x280c15381b9054e 0x21b4097891e854f 0x220a542c1911b92 0x234c4d2892b1a12))) (q (q (w 0x3a2434e833d12c2 0x13b633584ec9513 0x3942684c14f0f95 0x342e04082a7035e) (w 0x13b23ffc7ff1d09 0x26f44428f17073a 0x6e43ff89c1125a 0xa9c36b8e511a16)) (q (w 0xb8478b42a78102 0x13b60d78a89067a 0x1ffe39583f71575 0x3bc4428843d1d9d) (w 0x194c6838f050fe6 0x206c25b82b11e1a 0x187c36b885b108e 0x20447688411a5a))))) (q (q (q (q (w 0x1724153852b1876 0x1fce0408e510366 0x1fcc41d8e91009d 0x20fc425884710c2) (w 0x7c2027c08110aa 0x4920f8c04f1406 0x49617d804b0632 0x13e0f884ed009d)) (q (w 0x216c42c86f31035 0x2a1a0f8c84710c2 0x80420981af0096 0x148c1a0852709ce) (w 0x12e29581f11876 0x216478581b31a05 0x12c423886110b6 0x20415386d7009e))) (q (q (w 0xa9c040804b0372 0x492025c04f0dae 0x149c291841301ea 0x14ac0f8833d1876) (w 0x6e466e41259406 0x1b5c027804b024a 0x347a025c081054e 0x6bc41e404f8c42)) (q (w 0x133a092c04b0102 0x2c2440b86f71d22 0x15e41ce86d7114a 0xc6c451812510c6) (w 0x36bc02588911156 0x17bc710404b8096 0x1fac4068a49148e 0x2c1c3f08ab70eb2)))) (q (q (q (w 0x172442c82370c42 0x21541958c1f0b8a 0x97442f884b107e 0x21841af835b1b76) (w 0xd8436b885b108e 0x217c6ea80810096 0x1b4c040804b06c2 0x49676386148097)) (q (w 0x4920f8c08110bd 0x2cd42e5816302a2 0x36b40f582470f26 0x1f2c4d586d71432) (w 0x7c41b08aad18f6 0x361478141258096 0x12c141869d10ba 0x37520f8c081024a))) (q (q (w 0xd7c09282831e06 0x7c6040804b03e2 0x73c6a48e071b11 0x2ff41fe8bb31022) (w 0x179212ec2f31c26 0x3be2153c201044e 0x58c76389891d86 0x1e4c59a85cb1362)) (q (w 0xd046d68201048e 0x1a744d388830f86 0x2ab463d825d0dae 0x12c0d7828306c2) (w 0x1872092c1f1024a 0x293c14441f183a2 0xc6e43e8eac84bb 0x325a092c6d30249)))))) (q (q (q (q (q (w 0x12c040883d06c2 0x2060ce804b824a 0x49677a869d1e1d 0x2f921adc6211a49) (w 0xd8611b8365161e 0xd9640e84b71101 0xd82276c62114b9 0x207443f88810562)) (q (w 0x24b4158835a86c3 0x211c41289271252 0xd861b2836086b7 0x1af4013804f0d7d) (w 0x2abc1b38361073a 0x16c43e287bf0f76 0x9e1ad8645024a 0x9e0138e891381))) (q (q (w 0x65c401806b1de1 0x39946968ae90bb2 0xd04175820b0402 0x13e2e48a0f067a) (w 0xa1a2f7c3fd0096 0x1856158840f15ce 0x2614093899f1bd9 0xe744008375099e)) (q (w 0xcf4170835b06c2 0x2bbc4dd435b8dee 0x2abc1ad88391e3e 0x16d43e287bf0eb2) (w 0xd0476f81f919f6 0x1b5c2f78081067a 0x39244f9880086b7 0x2ce41708edf1a0a)))) (q (q (q (w 0x3bcc6818eed067a 0x20436b835b0a56 0xd86633880086b7 0x187c04487e9032d) (w 0x1854158840f0516 0xeec07a8448881f 0x1d647898615081e 0xcf41a087c503f2)) (q (w 0x12c32281250b62 0x33ec62b41258dae 0x178420b887b1a5a 0xcf41a0852718fa) (w 0x14ac7798d031dda 0xd6c62686d7024a 0x25454f41258102 0x33ec7738efd1e26))) (q (q (w 0x15e42938ec70816 0x9c2958ef31a06 0x1b5c04081250b96 0x31ec732402786b6) (w 0x12c0d380268103 0x1f9a013c04b0346 0x2a3c6f64125816e 0x9a1adc4ef02ba)) (q (w 0x79c76e402787b6 0xd7e3f2835f07fa 0xeee41b809512f5 0x65a207cdcd1069) (w 0x9fc24545ef816e 0x122e14189c684ff 0x3892219c5d70865 0xb5c04146158586))))) (q (q (q (q (w 0xb5e18e8d628107 0x36f2379c5cf173d 0x17445c4479385ee 0x18be2e8862e8fcb) (w 0x38323f4cb031929 0x2e46a041d783ae 0x20e1da80828fe7 0x135a400c4af0925)) (q (w 0x188457144d78802 0x3abc1308d870636 0x67459a82011b7e 0xb9c3dd83670682) (w 0xbc46d381cf00ca 0x65c54c8341067a 0x3bf467c8e489023 0x73c05b80671022))) (q (q (w 0x69c54c81971b4e 0xcf417883410346 0x57c6888d129023 0x15646474195832a) (w 0x2ea430d86490912 0x19c0d185a91022 0x2a646d381cf00ca 0xcf41788195032e)) (q (w 0x9c02583db0682 0xe439f41958dae 0x55c1af473f9802 0xeac70383870416) (w 0xbcc567833d1b8a 0x9e0258027032a 0x12e41685671039 0x9a0cac2751b85)))) (q (q (q (w 0x12c2d842758da6 0x154c17a81648097 0x6421afc6830aae 0xfb433e47ff8ffe) (w 0x215613e8d729023 0x74a4e3c1fd1525 0x81c6b549f385e2 0x93c1fd8cd89407)) (q (w 0x266478b88a887f7 0x292650d80ea948f 0x2652527c5650b61 0x29760d381ab138a) (w 0x3b52543ca6f17f5 0x26444908993024a 0x2974040899b132a 0x283c54c81ab034e))) (q (q (w 0x2acc21e8a048103 0x188436f8afb0abe 0x22744c9839d025a 0x38da36fc8791242) (w 0x1b7c4ca4a5d873a 0x326c4bf46df9336 0x3b544c94a899bd6 0x30842044a939242)) (q (w 0x2aee2958670953f 0x23e647c82751335 0x13bc1af851b1749 0x1d0c00181fa86bf) (w 0xe0e58735147a 0xc2e685d11a79 0xa3413283010422 0x8dc519876306ee))))))) (q (q (q (q (q (q (w 0xfdc3ed81730007 0x72e09d872b0e5e 0x5c1f580c30941 0xa62061c01107d2) (w 0x159c4c5421184b2 0x9965398d3484b3 0x4c4180c5671742 0x376c6e3889a94e7)) (q (w 0x2b9e0988d3495c7 0x3762577c0951465 0x372c0a04afb84ea 0x72c2394b07812a) (w 0x1b6457d4b35813e 0xf6c50c8afb81d6 0x1b4c02780809713 0xf6c36c89530dae))) (q (q (w 0x297453a8472809f 0xcf476382e112de 0x21e42e4835f12fe 0x23e449086d70dbe) (w 0x13c44e83db0da6 0x3ac13a86d915f6 0x2a2454940819712 0x20bc49089951326)) (q (w 0x25fc3988de886bf 0x7e41458f050eae 0x2714048835f0682 0x227404081b3105e) (w 0x1b4c47c83db009e 0x9d449086d7132a 0x2bec36c8b8901d6 0x2061208dc2809f)))) (q (q (q (w 0x34821afc1fd1141 0x1b7e679829d17ea 0x35ca027ca1b009d 0x145c37148f983a2) (w 0x13cc47682f50d02 0x13e1ed804e94bb 0xe0a1edc3f50f69 0x2aac7324383871e)) (q (w 0x1382544c3fd03aa 0xe5c4954a9388ae 0xd0c07a8c4a95f7 0x2e7e2568d0c9713) (w 0x2ff25d4ca5f147d 0x18c72c81fd052e 0xe341d983b702c6 0xa5e179824d1b3e))) (q (q (w 0xe1c5d9c22f18a5 0x5243e44be5871a 0x27f41e74c1f82ae 0x30864ec8a1c93fb) (w 0x3082410c0a71041 0x16d426087c50d5a 0x2bac32a4c21855e 0x2bae15786ab0d5e)) (q (w 0x21ea629c45715c1 0x159c5d04c5782b2 0x13e408b86e298cf 0x1e9438a84e3022a) (w 0xa407386ed0012 0x137c39989d7145a 0x16a42d88b6b0f8a 0x1c0c37341178276))))) (q (q (q (q (w 0xad41c880290142 0x28b45d082bf0576 0x1ee41e883cd13ae 0x1ecc53789d90e66) (w 0x1952050c13b0a92 0x24da15ac3d10d5a 0x1bdc21f42bb9d6a 0x13e60d6885e887f)) (q (w 0xdb2381c1ad106d 0x3dc0fe831f023e 0x13cc50788ed0686 0x56c3e5411f85ea) (w 0x1b464f4c7b82ae 0x32560d6885c991f 0x5264bc0a51b35 0x6644274c9b858a))) (q (q (w 0x33761cb8814993f 0x196c30d4cf98aca 0x94422d8e2900b2 0xd7e165835e80b3) (w 0x196e128865917d9 0x7a40e986331a91 0x21ea319c1d503a2 0x7f414c411f823e)) (q (w 0x3ec7224bed8596 0x3d607a833c9a07 0x7c2682cadf0935 0x57462b41f194b2) (w 0x3c4079868298af 0x228c69a88989a0f 0x208626488209a17 0x65a688c51b0b39)))) (q (q (q (w 0xdd268bcd1b00ca 0x1de43b483cd17b2 0x346e17084ce97b3 0x1e0622b87811679) (w 0x347e10280bf0985 0xa7c15082250101 0xcfc6d682fa8103 0x17fc69d81ed03d6)) (q (w 0x13dc59141eb8bae 0x1cfa17dc00d15a2 0x34ec19f44f7801a 0x1cfe589867b0bd2) (w 0xe32568c0c11751 0x29fc00a4ba9849a 0xbd46a54a7f999e 0x2ba45728196999f))) (q (q (w 0x349622985529a43 0x35061f483eb0935 0x352e1f683e90a41 0x77a6afc0f1032d) (w 0x32e20efca1d055e 0x13c457b49d593aa 0x32e66928b4e95ef 0xd0a692c2af0ca1)) (q (w 0x3cc63e819719fe 0x9f45b14cff8026 0xbcc0ad8a709ac7 0x139c5e54a719a26) (w 0xfac2258b209797 0x361e15f87289ae7 0x36361178da30d75 0x14f44d589670811)))))) (q (q (q (q (q (w 0x295c22b85ca9b43 0x11fc6494da39d8e 0x1e545f84dab94ae 0x923cac51b174a) (w 0x13ac5a740258962 0x79c47c4daf880a 0x73c0f28d6a91f3 0x23e60ea88f89b77)) (q (w 0x2cc2313c15d0c4d 0x1f1a598c9c31a96 0x20ea6a5c15702b6 0x11942504dbd8746) (w 0x268c4af840888cb 0xfb400d87bc9b7f 0xabc3944dc587de 0x29bc2a48e789b93))) (q (q (w 0x62c0754dcd8ee2 0x37661a688fc9bab 0x26d44be8d351319 0x117e23f845e9bf3) (w 0x26ca23fc9d91c69 0x4ec2a44e078d3e 0x384e1cb80729c1b 0x2432712c4d71dc9)) (q (w 0x16cc4cd4e079c0e 0x24dc70988509c53 0x2f62709c97f1316 0xe5c3854e2b8f62) (w 0x1eac69a470b8c42 0x4c41ce81e08f57 0x38f44524e358882 0x22f469a4e3d930e)))) (q (q (q (w 0x22f655b8a6f0882 0x22ca722c2c501d5 0x146c2d24e658d3e 0x16964e885c90912) (w 0x3982742c2371c69 0x41a744c237072e 0x10042ce410799f2 0x1cc64f4e9187fe)) (q (w 0x25bc49a839712f6 0x327e36a85a10abe 0x151a74dc2371cc1 0x8dc267860f15da) (w 0x2adc53789f10882 0x264c4ac810695db 0xd9c35e85d315da 0x199c62f87710ee6))) (q (q (w 0xce42d94107872e 0x2bb625780950673 0xfd434f8ef71331 0x145c38c5b0ef2) (w 0x34bc674836c9d3f 0x66474f888d032e 0x23b42d0836f02fa 0x33a60cc85a0911b)) (q (w 0x1b542d0819b1119 0x20bc67c8836911b 0x3ac08382ad0336 0x1684325855f111a) (w 0x384a083cc9f0daa 0x1b542af810719d2 0x14d40cc8848820f 0x24e429184df1776))))) (q (q (q (q (w 0x24fc49b8441128a 0x16842af8c9f020e 0x12244e841078daa 0x2236291850f0b3a) (w 0x16840ce81070daa 0x19c42a341078daa 0x357471487b914de 0x66c4be84411336)) (q (w 0x19c444689b48ce3 0x263436a85a10abe 0x20544bd4107820e 0x22361cb867192de) (w 0x327e44e8cf91151 0x1ec439982851459 0x33a609d8e0d0f66 0x27442e484891a21))) (q (q (w 0x384e1a28c5a9a23 0x294e1ba8a5318b5 0x1e6e257879b115d 0x81c61d88a110f5) (w 0x2a8c7158d349c53 0x244a715c13b1326 0x316c19887b117b2 0x26cc3b98b471a6a)) (q (w 0x19c4715881514fa 0x19c61cb8c9f0276 0x2d1e07582d11c51 0x209a338c55f0ce1) (w 0x24e43cd8473168e 0x1ccc54d88ed0276 0x24fc09d8d350f66 0x157c33889351126)))) (q (q (q (w 0x19c636a81071a22 0x25fc49b8cdd1315 0x1b542af8671168f 0x8c73d46718dae) (w 0x11cc04480eb05a2 0x37e43d987331da6 0x4ec3cd883906de 0x266c4be88ab131a)) (q (w 0x41c36a8d110abe 0x2a3c54f40238ce2 0xfc2058d0c820f 0x2c2426f880d0a42) (w 0x3b8c70384ad17d2 0x16f436d45219546 0x1b6454fc0230ce3 0x2e2c1b38bbc97d3))) (q (q (w 0x33ec7248ee70f76 0x25dc4bd81b3035e 0x1bca0d9c96f1d56 0x10ac10c862d11ae) (w 0x20342d6864f161e 0x188445e87b90fd6 0x381c1cc839b095a 0x13c2908aa31dc6)) (q (w 0x157c5f485a10366 0x39e20d9ca9f0046 0x6ce54f81b3009e 0x86626f843d0df1) (w 0x8621ccc5a50365 0x274408385f50c3e 0xe642c885950abe 0x5b210cc0230366))))))))) (q (q (q (q (q (q (q (q (w 0x8641cb893d0c7e 0x5b60d98d110732 0x6cc10cc1b70b49 0x5b60d98d1102da) (w 0x3ac13d80db1dfd 0x10dc3ac846100ce 0x19244f188170876 0x104c0fc82070d7e)) (q (w 0x30b430f848904fe 0x39e44e8879517e2 0x260c2af83971476 0x864688427f9316) (w 0x6cc0b6827f126e 0x102c185416d8046 0x2abc68686091902 0x2034409803f156e))) (q (q (w 0x11045848621095a 0x188475c8d348367 0x2c2453b8d348433 0xc2e19a876284ff) (w 0x3aa1ccc10f13d5 0x2eac5c7439b813e 0x10ee0da8838886f 0x26d4230c44118e9)) (q (w 0x157c5f4899b1a22 0x25f401189bb131a 0x5b62dd802382da 0xd0a290c88d1269) (w 0x38ac44e45918cf6 0x2e3a2cac397102a 0x224c22085a596d2 0x14ac2ca8939127e)))) (q (q (q (w 0x22a453e8b828b2b 0x6642ca89451332 0x16842af85210a56 0x3a4428a85431a22) (w 0x157c5a3802302da 0x302c451452182da 0x16ee0be81968b2b 0x150a324c04f1545)) (q (w 0x3a442d0864f835e 0x1484011816d0a2a 0x1be631087f88a43 0x1e564b684ad130d) (w 0x2d523fcce3d135d 0x664455488d8882 0x25f44da84410b4a 0x150c688898d1336))) (q (q (w 0x3a442d0852b0abe 0x5b429080230a2a 0xd5c11b8ada8047 0x1b44011416d872a) (w 0x1da43d8877e8a43 0x8dc291837709be 0x3a2c43a8975072a 0x16964b7896d126a)) (q (w 0x39e47408ae71c0d 0x175c62448bd94de 0x8a4f5c5d503de 0x1a40c54a3b8d9e) (w 0x3ac546877b152a 0x169661d85a51186 0x3a047038a731545 0x164470e4a779dc6))))) (q (q (q (q (w 0xe545ec4a7d840e 0x1ee477e893910f2 0x49c2a48a6f0f62 0x137c0e280a3032e) (w 0x23b453b852310f6 0xe540f04a8d9876 0x372c11b8a9f8262 0x308256dc99310f2)) (q (w 0x22144408ae795d6 0x2d1e56d8cfb14d6 0x24fc4378a731281 0x122c5a3893916d3) (w 0x29dc53e80eb0342 0x23b42d28a8d0a46 0x148c53e80ea94ef 0x12b453582af1cf2))) (q (q (w 0x24dc43b897f130e 0x157c47685a514ee 0x304a2d2ca3b0a42 0x2a364b98a778c7e) (w 0x3b8c70384611545 0xd5c0cc885688c3 0x26444d5893d1cea 0x3ac2098c131b7e)) (q (w 0x157c2308a7d0a4e 0x2a342cd8599020e 0x29f44c18a7694fb 0x8c2d28a3b0a42) (w 0x29f61ca8aca8b4b 0x45c67486af0141 0x230c291804d09be 0xe5434f8c3b11da)))) (q (q (q (w 0x25ec43a889912ee 0x25c44a488c1126a 0x38aa050c66712de 0x24e443c889d072a) (w 0xe5435783cc822f 0x1ee45d088811372 0x2dac3d98a6f13b2 0x2da429184df0a92)) (q (w 0x2860508ddb022e 0x2e841fa8bd91cf1 0x226c4c383951b8e 0x25b449b887712fe) (w 0x14842af8a3b0142 0x264453b40a18b4a 0x16567068594822f 0x1ee45d0863f1b7d))) (q (q (w 0x45c546859514de 0x166c2cc810709be 0x1694290855f0046 0x3aa050ca3b0142) (w 0xad415182af1c52 0x39e44ec8aaf11da 0x12b45d087c50f7e 0x262c49b897f130e)) (q (w 0x148451d80a112da 0xb4414f40a18abe 0x8c36389d0820f 0x22b42cf40a18142) (w 0x45e4e885c90912 0x2292290c3ff194d 0x8a2ccc899095a 0x286050859f8da6)))))) (q (q (q (q (q (w 0x4f46648c111819 0x342c2208d0d027e 0x16541f288891146 0x2b6c49c4595895a) (w 0x16c445e87b88b4b 0x110463948bd8ef6 0x276415183ca94ef 0x1ecc11783450532)) (q (w 0x34d40f08a1b040e 0x372c098839501d6 0x24e443c85a51546 0x16e42af899312de) (w 0xfd45ec41e18142 0x21d41ca85a58b62 0x286a546c9351d16 0x2b2e29588bd0246))) (q (q (w 0x65c40e8ccf1a31 0x2bb409381310b8a 0x110469a82370c1e 0x26bc157826c95b7) (w 0x2b6a136c93f10fe 0x16c43dc8a6f156e 0x288e511894095b7 0x2b6c6ed82650b61)) (q (w 0x2a3456580eb04da 0x14ac2af81e1117a 0x145429085431476 0x16e408b80a10b72) (w 0x24120f0c0a10046 0xf341a2834b1436 0xabc3e280eb13b2 0x261c1ca8c310b62)))) (q (q (q (w 0x262c49b897f10ee 0x14ac2af85b903c2 0x5020f0ca3b0142 0x16ec0448d191ae2) (w 0x2cd444e426592de 0x3ac157823704ca 0x2a8c34f8a5d02e2 0x25bc33389931b96)) (q (w 0x10e42188c711332 0x24e44ca8c1313ca 0x165c51d80a11322 0x99601181e10b36) (w 0x1b842e381c90c1d 0x1e3409f813d0f0a 0x303469a83e1005a 0xfc5378ab71392))) (q (q (w 0x12b45a985ad0f72 0x381c3bd8ee30882 0x16c473980ea805b 0x25dc427835702e2) (w 0x29ea09ec93512f6 0x2dac2d6850706e2 0x346426f848b19f6 0x157c2dd8b190112)) (q (w 0x11cc2ca87f8827f 0x1ee4399803f14de 0x157c09f85b10f8a 0x2242dd8cca827f) (w 0x24fc4a0844116a6 0x4f40b880eb027e 0x10e4218802d14ba 0x157c2a18403083e))))) (q (q (q (q (w 0xb628a852b0cce 0x25cc5478a77133d 0x14ac2af802d13ca 0x166c2cb8a3b0142) (w 0xb6132802303c2 0x4f628a8c710a85 0x4f44f285d913a1 0x166c2cb80a1005a)) (q (w 0x39e2016c02303c2 0xd5c73a80eb02e2 0x279421c843110a2 0x24dc4bf89871826) (w 0xb44c1896d1316 0x28ec0f085970b36 0x8e05080230abe 0x8a016cb8707a1))) (q (q (w 0x11d2011ca990b3e 0x16f42d040a1825e 0x4fe34f886a827b 0x244c0f0c12f18ed) (w 0x99642f88851152 0x1ba136ca7110f5 0xd2e1c488b7016a 0xd2e1a58a9503a1)) (q (w 0x2094490844115d9 0x11d648e892701d6 0x2a8c34f8aed106d 0x3ac3bd8e070882) (w 0xd2c23a826d000a 0x150a1a5c8ed1876 0x39e2290ce910a2a 0x30ec1a5891f04da)))) (q (q (q (w 0x6640cd852111da 0x60c22f80230abe 0x4f436a818102fa 0xbb412088028303) (w 0xd2e2208bbe84db 0xe1c22fcc3b146d 0x3a8c64d45959602 0x30ec08f8e2906be)) (q (w 0x16544928ee111da 0x2c042d5411f8386 0x3b844768e288387 0x47c1688c3b0386) (w 0x1b540be81830046 0x3a08fc181027a 0x904176841d019e 0x16561c483870386))) (q (q (w 0x64415b810d0269 0x276439983d10bce 0xd5c1cf85b10f8a 0x211c49688151dda) (w 0x245c4488ed71242 0x4d645a89231232 0x166e314867b0a45 0x91c3238d431005)) (q (w 0xbcc4f5859b08be 0x11d41c4838705da 0x60c011855f1c4a 0x117e09e86d502fa) (w 0x20341e881190241 0x1ecc537877d13b2 0x151c0e685cd0b8e 0x2e1c703844116b2))))))) (q (q (q (q (q (q (w 0x148c54d877b09be 0xe241c3822f05e6 0x157c22f81ad026a 0x5f40c180230cce) (w 0x604075813d0daa 0x31fc73c411f823e 0x8c08f8135923e 0x47e09e817d0306)) (q (w 0x60c01185951dc1 0x48c50d840702fa 0x1b5428a859d0a42 0x2a8a0e6c11f027a) (w 0x1d5c1fa845f8b62 0xa241568e768b2b 0x2a6c2ca8389045e 0x14ac2af847518fe))) (q (q (w 0x3ac65e813501d6 0x47c29081ad039a 0x1b540be81830046 0x39ea08fc181027a) (w 0x5f408f892f18fe 0x47e09e80230306 0x4d61c4826d070d 0x219a0c0c2090621)) (q (w 0x137c5f54183946e 0x2b3a0e6c5230a4e 0x5340e8426d8416 0xc466cf8c7f00d2) (w 0x320208fc6d7023d 0xfd43f5880d0c5a 0x12b431087df156e 0x1ebc57c888c88eb)))) (q (q (q (w 0x16560a681d48a43 0x381c77184410aa1 0x167e08f86708b37 0x182a2d0c41d1469) (w 0x16ae4be89751d56 0x16b620e82090bd5 0x28dc0a681d10709 0x70e58081c30b77)) (q (w 0x2dda2cac1510b29 0x66c4278cfb14d2 0x16ea2e6c9770332 0x43c70045bb82a2) (w 0x18b62f68e688c53 0x1d3c45b804d0479 0x2e942d687cf09e6 0x17142e3825f0a36))) (q (q (w 0x6cc23a8b550c1a 0x24b449084410c42 0x2474493892f1252 0x6ce14186670abe) (w 0x5f41c3867b1801 0x16b42f485ff19b6 0xeb40e1841d0412 0x3b820d9c1b70366)) (q (w 0x8f649080eb004e 0x19ec29185150c9d 0x118212fc3ad070e 0x146c3bd81af0a86) (w 0xc442dd855f04be 0x3a440d9823d075a 0x167c011811f036e 0x19ec3e0425f827a))))) (q (q (q (q (w 0x8f41d6817d070e 0x3a4420e85290046 0x14a4287859d080e 0x4f40db8e910366) (w 0x1074011811f0b3e 0x8bc66c41b384be 0x17142ff860b058e 0x70c10485ad1b4a)) (q (w 0x9c73c423d875a 0x25fc23a823d11d2 0x262c31081b71d22 0x263448f8985130e) (w 0x8c2af81b312da 0x9e2cf811f027a 0x74208fc17d0269 0xe3c66c413d849a))) (q (q (w 0x34420d9c3cd0546 0x241a013c0270b7a 0x8f6481890f1742 0x24a212fc0231dc1) (w 0x30cc30f89e30c5a 0x24742af89d10826 0x9c01189251826 0x21bc0bb893e880f)) (q (w 0x1456368802688eb 0x9a2cfc69f1355 0xfc45dd45bb8d9e 0x1104256852b16ea) (w 0x2a8c7038ee308c2 0x14542af877b1cf2 0x1444744618b76 0x34341f885468a2b)))) (q (q (q (w 0x2e843dc803f14de 0x45a1f8c441095a 0x118408bc0270da2 0x6ce0d983d088c3) (w 0x22a41578e9d1ce9 0x17f408f45bb9372 0x26e208fc1c30b42 0x17341a6869f1cea)) (q (w 0x16ec4bd434d8332 0x3ac550834d0d3e 0x157c2cf8c13023e 0x9c36785970772) (w 0x3ac2958c20869b 0x12b43dc811f184a 0x243c11e84411826 0x244c4858907121a))) (q (q (w 0x27441a689051206 0x165c12f83b90abe 0x9c36386cf08c2 0x11040e6411f9536) (w 0x9c369811e847b 0x97e69988a2823f 0x248436783f11251 0x2474013855f0da2)) (q (w 0xd360118927123e 0xfc663f80691b3d 0x3824279826d10f5 0xbcc36586c313ee) (w 0xd3608f8027069a 0x101c4904117822e 0xd3401381170b2e 0x5f463f434d8046)))))) (q (q (q (q (q (w 0x47c1a681170772 0x2d147324027804e 0xfb400880170036 0x9c48d896707de) (w 0x1a844de40118046 0xb8456640238d3e 0x81c50d8343068a 0x45e1128ccc804f)) (q (w 0x204208fc29d01d5 0x5dc436417d87de 0x5de48f891d124e 0x295a1a6c7551605) (w 0xcdc2db44078896 0xabc74e82af143a 0xcc45664461813e 0xcdc1e845bb866a))) (q (q (w 0x1e222dec5b7066f 0x20d2297c52f0a66 0x8dc0a045cd8352 0x2b5c24a45fd8882) (w 0x182e4f3803f0516 0x18b651689cf18b5 0x37d41e683451491 0x1f0c63e83428c8f)) (q (w 0x193e01189111142 0x81c47a840f0515 0x19c6011891103f2 0x19c44bc840f17ed) (w 0xfc5578c270bda 0x25e43b8877713ce 0x103e41a82bf1b22 0x2e22361c4171649)))) (q (q (q (w 0x3ac3e18671152e 0x1dc42078cff13ce 0x17041e78c3b0a46 0x250c36a89b70352) (w 0x1b0c0118911009e 0x1b2e36a89b68ce3 0x24440278943057e 0x26fa2e6c5cd0046)) (q (w 0x220c1d1874f8da2 0x1734338819f0f0b 0x8c488804f1286 0x13c3c289428b9b) (w 0x7ea338c0231222 0x1d145938d8b041e 0x7e437583410686 0x644145828900aa))) (q (q (w 0x42c08689cd13ce 0xab41e88e030ee2 0x271c2e5420f8122 0x2c9c6c5822503ba) (w 0x1e161038a1b0686 0x3aa3c6c0890b6d 0x21741ab820f0f0a 0x26f44698961134e)) (q (w 0x8c488804f1286 0xe22107c5cd114e 0x204126827700c6 0xd741b187c3199a) (w 0x81c50d8c650c9e 0x244429f8c3b134e 0x103c36540818046 0x20447a82ad079e))))) (q (q (q (q (w 0x6c43908671082e 0x13c4a18f13041e 0x2f62040c0231222 0x4b44bc88af0e62) (w 0x1c844418269082e 0x244402789430362 0x24ac2e688a70046 0x1dc462d874e841f)) (q (w 0x21741ab892b139a 0x8c488804f1286 0x314725440f937a 0x340098b5f06da) (w 0xd0c6258b89062a 0x3c72338c2071436 0x49c4f3828b03f2 0xdac0c889890ee2))) (q (q (w 0x23d404882ad1bd2 0x173445389a70ce2 0x250c42e83571256 0x26f40118911009e) (w 0x2c421b5cf13081e 0x83c1b5440f88b2 0x6ec040cf130102 0x2af415786ca841f)) (q (w 0x105c4bc809f06d7 0x250c1ab85cd114e 0x23d40fc89bd009e 0x19c60118911040e) (w 0x22404f8a3912f1 0x1f06053849e8d97 0x23d433886cb06d5 0x229c04081f9040e)))) (q (q (q (w 0x83c42e83570b9a 0x8c488804f1286 0x6d4040436b937a 0x26245d78b2a8ce3) (w 0x229c4b189a70d6a 0x2d443a747cf8b9a 0x2444027894306ae 0x10323a7c9bd0046)) (q (w 0x10f424984970956 0x368c2ac878f12f2 0x4ac08689890dda 0x1ad43e7812701c6) (w 0x273401f81910326 0x19c4441874f0ee2 0x83c42e88d312c2 0x1b544db85cd114e))) (q (q (w 0x287432780ea8257 0x25e461d808f0ee2 0x133426380d90a72 0x1b544db812b0946) (w 0x2044b189a70112 0x250c107885d06ae 0x26f40118911009e 0xa8c38e40d986d6)) (q (w 0x23c3b883d1143a 0x1334263853912f2 0x1b5409589b70946 0xd5c0408963134e) (w 0x13c4a1820f10ba 0xdac4de80231222 0x105c4bc412b81b2 0xd0a107c09f0d96)))))))) (q (q (q (q (q (q (w 0x2854128844905d2 0xb0c6b58ccd0b96 0x393c0c5829f05a2 0x364095820f01d6) (w 0x229c011891106d6 0x25e2040c0810b9a 0x1c6044809f00e2 0x244413a82af1285)) (q (w 0x36604089970046 0x452095c4fb0f3d 0xa2c0c8802f01c6 0x269c3f3420f8326) (w 0x23c235871085d3 0x25e404f8497041e 0x279c01f840b082e 0xf443b88527139a))) (q (q (w 0x26944de85350d5e 0x9d44a1852b12c2 0x265c45380231222 0x27c24a420f8102) (w 0x2444027894284eb 0x1b4588436b8046 0x112608586ec881b 0x2442235c1551b39)) (q (w 0x3022263c0231436 0xf4439487790d56 0xb0c4db8835096e 0x89418a8ccd058a) (w 0xa8c26383450686 0xdac04089970532 0x8c4888207137a 0x45e1378116898f)))) (q (q (q (w 0x13360c28c13137d 0x3c46168269072e 0x312c2e5837301de 0x91413982711256) (w 0xdac4b189a70482 0xd0c17084c7045e 0x13ee0118911040e 0x128c2568665136d)) (q (w 0x184420b85b512f2 0x21742e581710a6a 0x33341b181dd0452 0x1de44f883f509f6) (w 0x26f404089970ee2 0xd041a18315022e 0x131c0118911040e 0x26dc256844e89f7))) (q (q (w 0x316c4bc89bf0d9e 0x5c44958b89082e 0x269c1b182290f0a 0x2241e28081132e) (w 0xd0c18a8117053e 0xd041a284fb098e 0xdac0118911040e 0x3c461684cc822f)) (q (w 0x9a42e58c5b01de 0x914139892b1896 0xe3c08b8ccd0482 0x258c4d384fb079a) (w 0xc541a284c706d6 0x244410383410686 0x38ec0c940ef8046 0x9a61098286822f))))) (q (q (q (q (w 0x239a139c3891255 0x38c02a802f0426 0x64c0c8828b0512 0x131e18387330eb2) (w 0x22404f82e912f1 0x26941e883cf098e 0x23d41b588d312c2 0x16d43e289d901de)) (q (w 0xe0a266c081132e 0xd1414683cd045e 0xbc4632833d03f2 0x29c0c887c3024e) (w 0x23d41b58089015a 0x1f9c011891101de 0x23d41568835134e 0x2d7a1c1c36b01de))) (q (q (w 0x1f0c4c484fb89e2 0x22405680a7145a 0x20d41c1892b05d2 0xdac07788f5055a) (w 0x46c21280468707 0x4541a783cd061a 0x2437d81210e2a 0x38c01880570dba)) (q (w 0x380413a84930322 0xaa41c18979013e 0x1c6401f84cd055a 0x1ee44ec87590e66) (w 0x25844d285b50f8a 0x2044cb802311a6 0x2607788f506d6 0xe7c023c6cf137d)))) (q (q (q (w 0x10424b411b86d6 0x7ec146430d8b62 0x27c375842580aa 0x1ccc70080e30eb2) (w 0xdc413944cd8e82 0x1334017828d045e 0xe3c08d82b70242 0x234c4b089a5079a)) (q (w 0xdac154809f0046 0x1ccc7008759024e 0x46e4bc80ef11ea 0x11c139ce111029) (w 0x2044cb8961134a 0x232c146437186d6 0xd6408686eb00aa 0x1bbc39a876106e2))) (q (q (w 0x234c4b089a5056e 0xa9415480231222 0xd1407180ef11ea 0x26f21b8c36b078e) (w 0x380408d837106a2 0x27c1b587590e66 0x25e425480ef11ea 0x46e04089970012)) (q (w 0x16c44de8d03008d 0x25844d2811b0f8a 0x3bc47a836b11a6 0x265c00489790952) (w 0x1a3c01e411b8102 0x383c37787d506a2 0x26f436789bf1c22 0x265c4698961134a)))))) (q (q (q (q (q (w 0xa94154864b0102 0x16c41b580ef11ea 0x1de440283f5007b 0x25e4254811b0eea) (w 0x46e04089970012 0x273440287b90079 0x27c08d81910e5a 0x25e425480ef11ea)) (q (w 0xf604089970012 0x38c01780550dd9 0x38040c8828b0512 0x46e04f89cd13ce) (w 0x256c44183531929 0x265c46989a5172a 0xdac1e883cf0102 0x269436789bf1c22))) (q (q (w 0xdc6040899712c2 0x1dc408d8e11008d 0x234c4b089a506e2 0x12a407788f51e2a) (w 0x2044cb800912f2 0x131c1e8411b807a 0x16c428387c513b2 0x25e404f803d0236)) (q (w 0x265c4698961134a 0x3bc47a836b0102 0x131c04482e8807b 0x1ccc1c1850707a2) (w 0x16c43e289d90eb2 0x265c4698961134a 0x3bc47a836b0102 0x1594023411b807a)))) (q (q (q (w 0x279422583719312 0x105c1ab852710ba 0x258c4d389bd14ae 0x242518081132e) (w 0xf44453811b007a 0x300c204438386d6 0x14345898c910b96 0xa2429381f9045e)) (q (w 0x1c45af84170516 0x3bc47a8963134e 0x128c1c1877113ce 0x26453803d0012) (w 0x2044cb84fb06e1 0x20d405380ad0f86 0x46c00482ad05d2 0x3bc47a836b007a))) (q (q (w 0xf65cd8009914e 0x26f4298852d041d 0x3bc47a8081132e 0x26242b2823c80e3) (w 0x18dc20489b109ca 0x265c4b189a70c86 0x9ca08dc5230102 0xd743778dad15f6)) (q (w 0x26944d38ccd05fa 0x8c48888d312c2 0x83e1b58081132e 0xe3c1da8e951589) (w 0x1f0c123807f0502 0x177c1a18b8918fa 0x8c488811b0cca 0x229c01e8979013e))))) (q (q (q (q (w 0xdac47a82ad106a 0x30ec29186a70d5e 0xa8c4de85270826 0x3bc040899700e2) (w 0x12203fc0090a56 0x12610085fb06c6 0xa94154820f008d 0x14d442e80490a62)) (q (w 0x20d40408997137a 0xdac07788f5055a 0x244400480710546 0x1fc02340718046) (w 0x131c3ce407180e2 0x1dc413a83d1079e 0x2694293808f0816 0x14ac1b588d312c2))) (q (q (w 0x229c07788f5013e 0x1ee4713898880ff 0x265c291808f09ca 0x3bc47a809f0102) (w 0x20d4222852b114e 0x25e4251807f055a 0x3bc47a8009007a 0x269c4b1807106d6)) (q (w 0x15e46ac4009808e 0x1a9c42e81991106 0x265c4de85350d5e 0x11c004836b0102) (w 0x7e45c48556807b 0x20d41ab82ad1b72 0x664044819b10ba 0x15e462b8883032e)))) (q (q (q (w 0x33e440a89890abe 0xdac0408997072e 0x244462680ef11ea 0x24ac4de80090046) (w 0x20544de4047808e 0x2044cb83a30af2 0x4943a8407186d6 0x16d42518f151496)) (q (w 0x1de40fc83f518ca 0x26f41ab83d1157a 0x2044cb8963134e 0x2240cc885d007a) (w 0x20d41568149032e 0x26fc03888830336 0x8c48880470d9e 0xdac07788f50012))) (q (q (w 0xf610d86f28013 0x3882023c0890fcd 0x7e455e407184d2 0x2174648835700ff) (w 0x2f1c4f2850d0812 0x105c64e85cb0112 0x25e476387e716be 0x26f461084a3095a)) (q (w 0x2044cb8963134e 0x244db80d906d6 0x25e206cc0ef11ea 0x265c57584ad193a) (w 0x3bc47a836b0102 0x3642958009136e 0x9937a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,4036862325767564787850139144829966806031745038),(2,12215115830),(3,36271648783038509220282407),(4,1982578),(7,1026919682631073927),(8,133605495619790),(10,1026919682631073931),(12,1026919682631073939),(14,1053922586415644778),(16,2398346971951317434382),(17,1982519),(18,37783101309046415268732945),(19,6752296496650640646170),(21,91284746309640615218200616),(22,1441251946517766192),(25,119310502117542),(30,36271648728984866989113378),(31,3383631),(32,2892111),(33,3416411),(34,133606435078322),(35,15302516751),(36,8892154899028178575505),(37,106393515609144217955926032),(39,1581239),(40,7969777145352123662470),(41,2535581007247792759327058047754287),(44,1085496716705521803),(56,50180385222982426264936842372453842978),(57,4464548965583463874585),(58,2744607),(59,14315123807345938333762),(63,6161505285384316510222),(65,8892389092256384262289),(69,1504321028166901774),(71,1860105398729170958),(80,32342160285471891861512209),(97,932352336927637648),(101,1441187618846277661),(102,2951834874649078087697),(103,132504440135849),(104,1445681871819456526),(105,133606435012778),(112,123615100291544634567647238),(116,52174511276858908223245567086349860904),(117,1425454),(122,116010826260627),(124,62871780463815627174445190),(125,1441220608355999797),(126,3514703),(127,990912328639307915),(131,1085463728604979342),(139,1771099123350428106766),(140,14020966716625669070901),(143,96768432914478),(144,117269494144196338226946082),(146,125358218403979),(148,123615100178952994481725446),(149,34458075608697675058839570),(154,73450656103665879947215002),(158,7158178969948368552070),(159,100066028101660),(160,24181431311148993462222862),(165,4611978784841981575194),(178,7490215850328657715346),(182,299613830671079185656737644569),(183,1058470170803527819),(184,127556637876399),(185,3481903),(186,37782510941179011878084630),(187,4746623651378161906564458566901774),(190,16376553667),(192,96768768483463),(193,601709588411321238805166506118),(196,15235432615),(197,100617059385486),(198,1134992872366907451),(202,1067478468093370536),(217,96721223748140282277273656),(225,73449401725068867697614982),(229,5821333838919109726230351664373774),(230,7969407821041325654030),(231,873790146729820294),(232,873792345753075846),(233,873796743799586950),(234,124804368777350),(235,299613830707999702000601530415),(237,155186539079191546771280519075977541050402),(238,124257230577833),(239,4169256925423617753102),(240,10551947467966604615705),(241,14905419600110310195234),(242,873791246241448070),(243,873793445264703622),(244,873797843311214726),(245,599235523160461060232894005394),(248,581900130890490747562029564038),(251,107214464712872),(253,1324087979945549830),(262,8855455068963606954118),(264,8633913992795529773222),(268,309520072839559989372977274906),(281,2170465435547780508135207559380998),(287,10994736881380184383498),(289,4929100957977402469016370397888576),(298,837765199746654346),(299,1053937981860438154),(300,981850695974756381),(301,1053944579064422538),(302,1771099123350428139534),(303,8634058098081557733406),(304,1135006073687965820),(306,86444911428943329501315163),(307,25942769225122153660684405521167855167062856146970),(308,11142090152090762821673),(310,133603213631623),(314,12322785372643577421855),(319,309519165923766794971609792538),(322,129357461045743320324849679),(329,100067437764751),(331,5132051337498636936644635561001099),(339,124257096310953),(346,111232981865750740874043440),(347,122105197422654854925770786),(349,8043645193034236928064),(361,16107069552),(363,12685074613),(370,11289920813158069854226),(380,837769598330101906),(381,133055538389127),(384,34156102444244244965335066),(385,102816485294234),(386,13577348635934797013040),(388,16309149843),(389,777458686794466667999950790679),(390,29319845722924522928652302),(391,517249969341432039186687935647780430217282),(392,73449401725068868234485894),(393,128150416794022560659816468),(395,103916131229862),(397,810742502202245148),(404,579421832554398342737652990090),(406,37781330205429361757511722),(409,117570471193471488694116358),(411,19647110851798350497505294),(412,29319845686895725909254158),(421,32342344757422828875407377),(422,986395533261389980),(429,133605360918667),(431,1085468127255666827),(432,37782326473739374294351901),(434,8855139796093801996316),(435,3416445),(436,105565532897432),(444,1058449279075868826),(460,279803768724178321057532600345),(461,95662813470735),(466,309514329630133965006056054801),(467,2515266397298923014271456770277404),(471,1139516821147631786),(477,927820696128970767),(478,1139513522008596634),(479,2974031),(480,102816686727349),(484,1094495120471482569),(489,123707272953910),(490,1026919682631073959),(493,1932106369059192911),(494,133606435135701),(504,1094478076094898315),(506,3514721),(507,3416379),(508,14794739153262386675778),(509,76171182131326297667141807),(510,16913424579),(515,120410483581133),(518,113810930253963),(519,120410415939723),(530,6126015625368137010532962571214854),(534,1085463729074946190),(535,68916852324294334302339214),(537,133606300934298),(539,29319845736435871566487583),(541,1135030811692597264),(543,130872714015405558066536474),(547,932356186829086859),(548,1012654900665982928595003195398),(551,945809253431107598),(559,1585390226351292504),(560,4169319980766740209695),(561,8634062630277010899082),(562,70730204160229230425260170),(563,1053962173398212746),(565,68916852234211894783967389),(566,1630361895557636173),(567,1058448728716075162),(568,34155733468823774910734358),(569,10551947481162623344671),(570,4746559263381078040980319530901518),(572,1597606),(573,8412728729038447386818),(574,70730204160228680669446282),(575,1950094376806309911),(581,1080969473349263407),(608,4169432588351825379376),(609,8633913992245169733770),(611,71946493676245460195525294270208794638),(613,8892357587952331268290),(615,11585037196439035723823),(616,104576031414278396255133725),(617,8892141388779454971934),(618,1032515441575152628214060523546),(619,1008923428546789520),(620,1080987069898670224),(621,932325396946477086),(622,72543814295617704243101838),(624,120960977551507),(625,1522279351851835410),(630,37783101309056311880015901),(635,133055537864839),(636,86321394548760),(637,14698537107),(638,127558516859049),(639,113811198828698),(641,1094498968963309715),(642,1094478076094881962),(643,3579082729848245289008),(644,227051231723534),(645,6899902026121131114550),(648,133605831123122),(649,8966198612941329727686),(650,12214255646),(653,133605831188693),(654,8043694749126906568850),(655,1026940026213752974),(656,104878927046553096636031055),(663,123314123386405014953541657),(680,4169401058206027431950),(685,8670960626972128403595),(701,2515266406971510306941989988876316),(707,68916926165314924583600285),(711,9335079445721964413122),(712,1094499518182252710),(713,990912328437964954),(714,1022419930287661190),(716,8855364983771751915550),(717,594281947732481729786116956174),(719,1876023),(720,15570690183),(721,3023201),(722,453115374224172097438487109658),(723,128657491878089),(725,896344759624742151614636867626),(726,15168036999),(727,12215107614),(731,2398328957551734079502),(733,2398346977999168159767),(734,19647110851798350497570830),(739,23757471843),(741,16242262243),(755,708167596529302829295919685654),(759,113810125045899),(760,1094478076094660755),(761,7637771781922016583734),(762,9298253519816232632522),(763,1621361843598065704),(766,264946674421302480245042307086),(767,131957033337000),(773,124830150524792067640909838),(778,96218878451851),(787,1058466873409265803),(788,10551893424772149927961),(789,601707171482019217629267410998),(790,37782289463144991978414094),(791,307042076882487431396084695084),(792,13429788193594314162220),(793,73451135930684825226264710),(797,1058466322915647630),(798,124258706907271),(799,1769673),(800,15168102535),(802,16242311280),(803,1441252493656334396),(804,15033966688),(806,932345739992227975),(812,1135036313881682090),(813,1135036313881665675),(820,4612203982417885093917),(828,16443400371),(835,9298248970029465772060),(838,96768768688297),(840,13724918087124272185396),(842,8855486607906504507534),(843,6863017556719449718930),(844,1720455),(845,138554908508340),(849,224308426063926),(856,103366643761299),(857,124523824041332732282282032),(858,1288079523287638030),(865,1843407),(878,14351864145614343323654),(879,73450324089288103625375883),(880,14499438098204019736582),(881,123159531110552),(882,2398346971950243561486),(883,14315123789751604543522),(884,114363102011527),(885,14942159955973048975366),(886,15089733908562725388294),(887,15089887040847405711394),(888,36269877760486248263516184),(890,131957033476273),(891,3547451),(892,896306371543924372040243961903),(894,125359024128154),(896,3318029),(897,86321931419664),(898,3481873),(899,2398346977998698528794),(900,3023135),(901,106692315775975039995224123),(902,68917073748282960456048834),(903,3318037),(905,14462490561363849658374),(907,3318039),(909,8412728724089973891266),(910,96768164479022),(911,3318043),(912,15101116569),(913,3416349),(914,1292568831210217497),(915,9298023808193931870364),(916,4169432579004432842800),(920,3514655),(921,3547423),(922,14499591230488700059682),(923,14647165183078376472610),(924,66497856824778177679360139),(925,14499591248083033849922),(926,219910379552822),(927,601711402648708992675519848614),(928,3186983),(931,3350823),(932,3186987),(933,1085496717980950733),(936,873798942822842502),(938,878304192523108507),(940,3547439),(941,3186995),(943,222109402808374),(945,94904624852840169098043423),(946,117570471175457090184601610),(949,1711498158918041660),(950,65893947393870761792094364),(951,80273610948675),(957,13825917006),(958,3187043),(959,12765583798204147130397),(960,71032804604059206840533146),(961,14647165200672710262850),(963,14942313105852063088706),(964,15052993570294320398402),(965,3285347),(966,5276061569846257901590),(968,12765561280206010277917),(969,9003105611335123452051),(970,8855419053355559501905),(972,3481935),(973,3579082724898160984081),(977,3318099),(979,3285357),(980,3318105),(981,11843291631065303212058),(982,32342160285471891861487630),(984,3514715),(986,1585329197751664719),(987,5829855740962542395422),(990,8966135548799832473746),(992,936862535235281035),(995,1080944184179867760),(996,702641815480746012),(997,80273610948728),(1004,2974017),(1005,3416427),(1006,32342381650910976496189482),(1010,277331515939561726010775109666),(1011,15302516878),(1012,8412701696994047139994),(1014,37783396483989135304392752),(1015,4169450606599229603919),(1016,9298212923638247186507),(1017,1085481321395085451),(1019,3383667),(1021,112736502093620529255030818),(1022,116011832860810),(1023,309517350763947246979794550798),(1024,12322861933837510909966),(1025,1026919683100868776),(1027,1441187618846343197),(1028,114852565031343941682167851),(1029,133605831172274),(1031,4612208489316651565116),(1034,4612231007314788229180),(1036,1418702609883824188),(1040,1085496716705276043),(1056,684627416971264024),(1066,76171182140359338062487722),(1075,8633918497494601515146),(1085,100615112966278),(1093,1053958323832209555),(1094,109412398870107956041179215),(1104,96768768655499),(1110,139104530219221),(1111,1288072926217846801),(1113,819735405792378934),(1115,837749804301860922),(1117,864771402066083904),(1119,4169450593402942357552),(1121,927821796849270862),(1123,981864992377716826),(1126,2951834876848101343246),(1128,2914918868503522131982),(1130,8634058125577939419334),(1132,1292583126337929242),(1133,480377561656164984347566645382),(1135,96768768458887),(1138,133605831172277),(1141,4612122915974116999197),(1142,16309223571),(1143,57128644878783260614418486),(1144,1094495119531794579),(1145,8966135553747634798738),(1147,1135026960918650973),(1148,76171182131329593450250374),(1181,133606032556210),(1195,1058466873409495179),(1197,123617277192009961460531234),(1223,16309330098),(1249,133605361385670),(1250,8264925050529462878257),(1252,12322934001327489499206),(1253,1026942225639678146),(1254,3383583),(1256,73450951463258936370118850),(1257,157784281153584),(1258,131956563714246),(1259,1288079525166702614),(1260,3547457),(1261,1008925627771322553),(1262,157784281120816),(1263,8264979067335235330075),(1264,1008925627771396248),(1266,1026940025743884441),(1267,3383599),(1268,34155733468797385222266894),(1269,15369420974),(1270,1026940026280861838),(1271,3579064711049407315982),(1272,3383611),(1273,7158178974346951868550),(1274,8855148803293056737310),(1275,103366643826827),(1276,539769061058762446553242501160),(1277,3579064711049407315990),(1278,2398346971951317467174),(1279,1058466873409683663),(1280,12282380345),(1281,1080988167665213608),(1282,133605428519114),(1283,1026940026280878283),(1284,8265123232005697019962),(1285,3023183),(1286,8412670175645416308881),(1287,133603012305043),(1288,1094490171528110227),(1289,133606502392010),(1290,1058448728514674830),(1291,133605831155925),(1292,133603213639863),(1293,12349530287),(1294,1441214007528063023),(1295,8855419025868775497821),(1296,2482463),(1297,8855301932278463569979),(1298,96722109052197495596605496),(1299,1094478076094701715),(1300,133606502391978),(1301,1585329197751664657),(1302,1288079525166702606),(1303,1080956830509563958),(1304,108863933530281),(1305,11142315338119512449038),(1306,127556637810823),(1307,8965991420966902775942),(1308,1013423728900579470),(1310,282280554095039643588122443794),(1311,7158124910807975280774),(1312,16309305557),(1313,11806479192865622130736),(1314,138554908508345),(1315,76170591614823062465085490),(1316,12349530158),(1318,1062978716488294539),(1319,1585335794821455960),(1320,1288059732078305294),(1321,37781330209935160945033242),(1322,6604497364079528575018),(1323,13960339658),(1324,14765744323),(1325,1771099121151404851214),(1327,113812541137055),(1328,3121473),(1329,1017922379652120710),(1330,2892097),(1331,127558516924591),(1333,29319845686888028321480733),(1334,707150362641645626),(1335,3383643),(1336,8965959893569145757830),(1337,34156102444244244965580829),(1338,2580767),(1340,1134987379708313724),(1342,1855518784564428829),(1343,68915892971990466314748043),(1344,12282380463),(1345,9335079443522806939842),(1346,10552519497145680912398),(1347,15237573604870793191453),(1348,76171292595615206279823494),(1349,14698610835),(1351,16309330130),(1352,842260551895662682),(1353,1058466873409659027),(1354,96217939001483),(1355,102816082550923),(1356,195),(1357,12886392896),(1358,16241918016),(1359,27808651491859996669722653),(1361,15033876576),(1362,842269899086766219),(1363,932347939015483531),(1364,14295441555),(1365,9298253512116429856951),(1366,102816686727315),(1367,3481969),(1368,134156727894235),(1369,1135030266030686301),(1370,129206173802669),(1371,3383659),(1372,114363101986951),(1373,729171),(1374,2398328957552807952398),(1375,129203220398110),(1376,34156139382775536758947882),(1377,9298154414233064210604),(1378,4612208486566060326968),(1379,1135037413930401964),(1380,102816753819802),(1383,133603213631654),(1384,7637740263871517638790),(1385,11142315338119445266446),(1386,2398346971951317467150),(1388,1135039063399309484),(1390,837765196256469035),(1391,8892357580805304344770),(1392,8670987639222433071242),(1393,981871590654828571),(1394,129207784136843),(1395,4464621025927287545903),(1396,129207784038539),(1398,3579082724901046837265),(1399,91277847339953085911261201),(1400,107215269077047),(1401,76472970792326687528386754),(1402,120410080764051),(1403,120960977428627),(1404,3481963),(1406,103915594293390),(1407,96218677321870),(1409,14698438810),(1410,1080959577744744497),(1411,304929226402487328758542961326874851360785),(1412,14020088508102268911676),(1413,123708951281806),(1414,133605361270938),(1415,13577366650333239574576),(1416,13893189774),(1417,15168299174),(1418,7084252354570109820987),(1419,14094229639),(1420,125359158345932),(1421,125359158345937),(1422,114363102478537),(1423,8855301946026721869968),(1424,1026944424662892738),(1425,14094557319),(1427,105565532823704),(1428,113813010899079),(1429,8412728729038447247554),(1430,1058442130840871051),(1431,71635164107590728847581198),(1432,8966144560948903051468),(1433,1094477526070542490),(1434,282282671080404632232341659679),(1435,1950091627960090650),(1436,16309248216),(1437,1139539913039519898),(1438,1058466322915647686),(1439,1720521),(1440,3579078226246335963158),(1441,120410617782426),(1442,1094498968359362743),(1444,37781330205426611837419534),(1445,134156727967954),(1446,1292566082363932698),(1447,8634067138824709456076),(1448,1441220604597829661),(1450,13356005721448725102666),(1451,14020088509750865256508),(1452,32342381650910976496230442),(1453,134702725243050),(1454,3579064710499651502097),(1455,1720527),(1456,12765709902292852490266),(1457,1013413832088191132),(1458,62871780463815627778539664),(1459,114363102093451),(1461,3579082731499056414746),(1462,1017927327454445702),(1463,1139539913509396685),(1464,1099011914909311159),(1465,14020088512500382269497),(1466,3579064711052628934726),(1468,13577312604388730871887),(1469,8966176068551893532811),(1470,132506319249577),(1471,1585333595798102089),(1472,1585333595798208537),(1474,4612208495364301086808),(1475,100065759207481),(1476,1089987120784138406),(1477,34156139369260889183813712),(1478,193528878342232),(1480,11031603344631304355874),(1481,73450914385104509913620614),(1483,1058466322915647623),(1484,1135040711928242354),(1485,1695833),(1486,15570903206),(1487,100949475383920686996774982),(1488,1585329197751697487),(1489,111225344855148633803726895),(1490,1135040711928479954),(1491,9298253517066983866578),(1492,842270998598467723),(1494,1720409),(1496,100617193595046),(1497,6973639411135840378894),(1498,68915671624569631903293579),(1499,3579082725451138416654),(1500,226505905635416),(1501,3579082731499056414794),(1504,3579064711052628901902),(1505,986403780672577675),(1506,193528878342224),(1507,1058460275534569670),(1508,104576695564619044209549341),(1509,133605160034511),(1510,1876175),(1511,1630414672719790122),(1512,15570616391),(1513,2951834876848101343249),(1514,4169319985712931749905),(1515,157239759593498),(1516,15791237121565339901978),(1517,37783101309053012942479389),(1518,15570952358),(1519,4612208486017445355549),(1520,15101214873),(1521,1908937),(1522,56523849801464234482458638),(1523,8744666513181148037259),(1526,1085468127255675049),(1527,2398346976348290105366),(1529,118757054824568),(1530,7158129430352400441490),(1531,12323469967616364896270),(1532,13577366650333239771216),(1533,12765709898993713274909),(1534,1094477526137757862),(1535,1720391),(1536,14094033031),(1538,7383693401798483610300883088785451),(1539,1139544311555596466),(1543,34156102444244245569724486),(1546,8412710713539151020189),(1547,13355924648406880313355),(1548,2744641),(1549,1139544311555612853),(1550,15167774855),(1551,6899798441129537486876),(1553,14496194631),(1555,13577312602188029632529),(1556,16175087817),(1557,132505044336841),(1558,15168250022),(1559,1139516821147566234),(1562,1094477525197996179),(1563,138554908508349),(1564,1585335794821431325),(1565,1769607),(1566,3579082725447916797974),(1567,113811266068615),(1568,1058449279075721355),(1569,7637780809464249835658),(1570,1414228699687387195),(1571,34156139261164601313984526),(1572,1044959370579132584),(1573,1089973376687325330),(1574,133053390708871),(1575,193528609906768),(1576,12323397906179002335311),(1577,71032730817082911062605962),(1578,1085496717980852429),(1579,986388934379659398),(1580,129203220455454),(1581,1441220604597854264),(1582,1094495670428213395),(1583,1441220604597854256),(1584,1585386373430124623),(1585,1622105),(1586,102816619479187),(1587,12987016787981838704669),(1588,1558361475654434842),(1589,3579082731498653745226),(1590,8966176069101918019757),(1591,226513958740060),(1592,133606435135689),(1596,130306826453197),(1597,842260551895662712),(1599,1094478076094898330),(1600,111225787599529900205940815),(1601,1441220604597829685),(1602,1945599024791339022),(1603,94906506713487256108621874),(1604,15571108047),(1605,1058466323519676623),(1606,626468692683038006252437831874),(1607,114363102224523),(1609,1053962173532463308),(1611,1085463728873414795),(1612,1558354328896102474),(1614,1769679),(1616,1058470171206344843),(1617,7637388946263251812426),(1618,124258706972807),(1620,123616834470152191827386402),(1621,157240564899854),(1622,842268248410013742),(1623,1026942225639629000),(1624,127557241856135),(1625,1089990971155439762),(1626,8265118742702674141341),(1627,13892804755),(1628,8634067138824709456011),(1629,129207784546474),(1630,927828394320977935),(1631,13577312602188029493265),(1632,1058469622188712090),(1633,7600896314770914394139),(1634,8855274911783164182555),(1635,1085496717980573866),(1636,12322934001327489499150),(1637,7600923336362504347663),(1639,133605830877331),(1640,9298140900131283918875),(1641,986391134678106271),(1642,8412526042313250930856),(1643,846779545692659851),(1644,7158183480145401471146),(1645,128104850071694),(1646,4612231007314788229179),(1647,309519165923762277076787503121),(1648,864790096045736000),(1649,1135040711928258738),(1650,601696894284332867983982583872),(1651,102815008710798),(1653,7084391984856363483200),(1654,133606434980006),(1655,133606435258534),(1656,8375664084311025746090),(1657,133605361016971),(1658,1139539913509134509),(1659,842269349196808334),(1661,1080977169931051089),(1662,1135026963334570077),(1664,1008925627704213656),(1666,72846193301955953345216706),(1667,133605830647955),(1668,8080381054647694049400),(1670,12322906976431257542726),(1671,12322906976431257542670),(1673,842273746303697030),(1674,100617260753031),(1675,8080520683829738029195),(1676,824246152782291087),(1677,11585361481450796834863),(1678,62266099893248066233385094),(1679,70729798237272470224715911),(1680,129207784169611),(1681,1058470170803527855),(1682,13577312604388730609711),(1683,124256626532487),(1684,1085496716369961130),(1685,1058466873409249419),(1686,129758144512139),(1687,1053944579802652841),(1688,10604142622),(1690,12765628834750780792858),(1691,990912328639144093),(1692,131957033476264),(1693,131957033476281),(1694,13355929156955920621615),(1695,9298140884736309698590),(1696,13960339651),(1698,8855455078859748524200),(1699,72544220164515873135370411),(1700,1135040711928217778),(1701,8855279415932480438384),(1702,8375632554165831827623),(1703,9298167934925336166493),(1704,8855364996965891448886),(1705,7600878300365559554063),(1706,977386684672278696),(1707,8707921672962785788108),(1708,4612208486566060294173),(1709,71032804604059206437519502),(1710,9298086833846011830353),(1711,98416962199694),(1712,13356005721448725102634),(1713,1067476819429982364),(1714,37783101309056312685486140),(1715,133602945056915),(1716,7158129430351393734795),(1717,131956563312806),(1718,8707921672960638042284),(1719,7158165463547801387146),(1720,8265069165717538734161),(1721,8412728727938801459403),(1722,4624869764775942602002249773301894),(1723,98967590600824),(1724,8634098664021563957402),(1725,12765628834200420999194),(1726,13355924648408021327914),(1727,1058442681200779430),(1728,7600770212331275804806),(1729,68915893012529460567990440),(1730,1094477526137757865),(1731,4169432579004432842769),(1732,124806650757288),(1733,8412557571359201657000),(1734,114854852747382799903588395),(1735,8412526040113757872262),(1737,981870489063325789),(1738,1012654900665982928595003260938),(1739,990912328102273181),(1740,1058466323049701515),(1741,1085463728873414798),(1743,1094478076094898346),(1744,1013429227398725752),(1746,15570616455),(1747,101167351849095),(1748,9298240006267967250602),(1749,1053963823471001807),(1750,1026923531727200428),(1751,8966171583096624423118),(1752,106114617524393),(1753,86869069873182),(1754,1058452027854938281),(1755,1013397337533513744),(1757,8855455075558797426822),(1758,5756068766864579731480),(1760,846779546028318867),(1761,1026919682631098536),(1762,133603750527158),(1763,981870484633411611),(1764,4169432579004432842799),(1766,11843791580102031720474),(1767,8633913996085943459883),(1768,1491059),(1769,1982646),(1770,100616723611694),(1771,15033327712),(1772,864791194214334521),(1773,711654509138894875),(1774,14630674522),(1775,827014676003959742973000204302),(1776,27505239328232134907518990),(1777,12483190842),(1778,27505239328232134907518993),(1779,133051376934940),(1781,32342123247851515010080785),(1782,133605965389978),(1783,12322780866295170981919),(1784,1139539913039011979),(1785,1139544311555645621),(1786,1441214007528095791),(1787,1441187618913443865),(1789,1621361843598065703),(1790,8265069139324829949967),(1791,2914801762269296582678),(1792,1288072927291629590),(1793,2398328957001978265617),(1794,837769598330101899),(1795,15704965226),(1796,1099011913835569335),(1797,11585379528284899336218),(1798,12765561280206010277919),(1799,122408351372412926619615298),(1800,123315045737123898500644930),(1801,1441253593973268539),(1802,27112915043),(1803,13578388967448719925321),(1804,1080988167128268942),(1805,63145348290970494991996903881989120026),(1806,131956563435695),(1807,1585331396774953045),(1809,1094495670428459155),(1814,224305204486150),(1815,21763284487978060213207046),(1816,12987070839973862924305),(1817,950361788171845811),(1818,309517351981630540618521722909),(1819,11584825526706189361181),(1820,10588723865274370416666),(1823,4612231007314721120316),(1824,264946977058585754074440089626),(1825,581900735574761486513669161099),(1826,132503030833198),(1827,932341341542989959),(1828,106394770266998495654314081),(1830,842269349196734606),(1832,16241590296),(1833,1876083),(1834,824254950418989198),(1835,100617059377294),(1836,564566551012904980684949651611),(1837,8892357563211104788625),(1838,136128068075627420567365118791552516448262),(1839,15369650290),(1840,2914878330610391531537),(1841,1062978719373934731),(1843,7600923328665922953231),(1845,104576695564622343550132250),(1846,9298140877039728304144),(1847,9298239962829606625341),(1848,8855419025868774957083),(1852,14631223386),(1853,16912924796),(1854,32342344752912628957028366),(1855,123314123386407213708361757),(1856,12215091228),(1857,4612231007312976248861),(1858,309517351981630540618521763869),(1859,1950108668511100942),(1860,37782879822009044203593745),(1861,8043708243427744768027),(1862,96725208226785323703984142),(1863,792372901440366748789819793422),(1864,1135030266232520905),(1865,1900739),(1867,6863008500583537827867),(1868,1053944579064004651),(1869,32341680553021941620269073),(1870,2914842299064660647967),(1873,133602945179801),(1874,355821206282387470),(1875,1022417731935420554),(1876,1094478076094881946),(1877,8855491110951476633678),(1879,1080962878159519856),(1880,9298212975316300472413),(1881,122407096840672632358789126),(1883,104576031436796394391986205),(1885,1026919682966642856),(1887,1288061931101593614),(1888,37782879876059934434238478),(1890,34156102417216046910119953),(1891,16107978959),(1892,1053944575439527979),(1893,3579078221848289452046),(1894,777502515631768517173306130479),(1896,8855491099955487432747),(1899,7600896314764337471503),(1904,12483739706),(1905,16107618416),(1908,106394327545113236149641304),(1909,981886981401468955),(1910,837753100084912186),(1911,12987435652987310841948),(1912,133606435012781),(1914,1134992876058189917),(1916,16242032718),(1918,12987588805061992259676),(1923,1135040711928520914),(1924,1008925627301560472),(1928,9664618512),(1933,34155733468823776722804767),(1935,9298212957725321977899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574733 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27641e884c7079d 0x27643ac8e8c8103 0x3be0098d6881b3 0x41208dc1ed0bfd) (w 0x61428c8319023a 0x4c1c4838700be 0x12b45e0410582a2 0x10d42188b3c841f)) (q (w 0x9ce0af8558847b 0x3932140c5650a8d 0x2e40e942e9814a 0x11f425042fd9c8e) (w 0xdae2908bc88633 0x93467b8aff0029 0xce6257833886e3 0x35d21c1c2070bd5))) (q (q (w 0x10b2007c015001e 0x2272122c00f048a 0xf1e41789931bd6 0x2d9c64780b900dd) (w 0x98c1bb442d88b2 0x2e1c6ec443584d6 0x17c036848c888b 0x4ec46c8a2c88fb)) (q (w 0x133615f8652898f 0x1f8440b8d8d0b55 0x191a290c97d1d56 0x115c2ae45ab93b2) (w 0x5de50481768b9b 0x16f219bc331066d 0x4d22dec09f1d3a 0xcc41c7818f024e)))) (q (q (q (w 0x276439983d1079e 0xeac1608cd88c6f 0x27c06842c18482 0x2fda068c2af143a) (w 0x1a3415082270112 0x15945d043ab83fe 0x193e25b85b28c87 0x391a2a5c5670a95)) (q (w 0xa4c24f46718412 0x1a3e51289368527 0x32ba2a5c1310a95 0x1b2e24e849f0862) (w 0x5962a981650aad 0x25dc67d844117a5 0x3aba379c833135e 0x1f1a37dc3b3076e))) (q (q (w 0x1912388c14d02a2 0x247a322c207159e 0x4ec494468f8d1e 0xabc1434715930e) (w 0x1c66165868c850f 0x390a396c3911951 0x1dc46fa474f88ae 0x58444584628eeb)) (q (w 0x87c50a47858026 0xe223c7c24f053a 0x335a3cfc3b90292 0xd741e047c384a6) (w 0xa8c157871c86bb 0xafc4e988ae8783 0x1fe616288028f9f 0x20161738bed0532))))) (q (q (q (q (w 0x20461e78a6116ad 0x3aa41ac2af161d 0xabc4a3485d8542 0x34fc44e48a79376) (w 0x380403a8dee917b 0x25b4157881080eb 0x25dc4be896f126a 0x33ec6b889949023)) (q (w 0x58c0a88ab29197 0x239e2eb8a6691a7 0x21e21a5c5650695 0x264c4cd896f1d0a) (w 0x23a6559892112fe 0x23d649a834b1271 0x72e09d81cb0321 0x1252488c2c301d5))) (q (q (w 0x10a401e44958962 0x2b246e144298ca2 0x10f45aa492b8442 0x3c40e84943956e) (w 0x33540fe821092c3 0xfa41f584a08423 0x38343368b5692c7 0xfdc021836706ea)) (q (w 0x1594516813b0e56 0x21d41da83108cdb 0xd141b188eb1b12 0x34da4bcc04f126a) (w 0x157c2b2896d09de 0x21d4188838f00e6 0x24d429a835711d6 0x17846314989809e)))) (q (q (q (w 0xcf46a4834312f2 0x9b44c4884f1d46 0xbcc4b7897d12f6 0x25e636783fd0daa) (w 0x2c42206c0650819 0x10341c6806b00c6 0x13cc294440d85e6 0x10341848a889313)) (q (w 0x24ac1a149978d9e 0x2ccc13882f3141e 0x269670480f318fe 0x25e64bc826d132d) (w 0x149a4cbc037159d 0x1c8436d49a78bc2 0xc746c7836d076e 0x178444588c307e2))) (q (q (w 0x25cc5b88e090b92 0x13c1798a810442 0x27642e285209363 0x9f451483cb1556) (w 0xfc4123838f0d8a 0xd14027893505e6 0x284429445218d0a 0xbcc540888b136f)) (q (w 0x28a2445c26d1186 0x222c1248c6d04fa 0x26c41908d8f0a42 0x88454080eb055e) (w 0x25dc4b9826d05e6 0xcf4027893512f2 0x24ea290cacf05e6 0x2ccc138892b1b12)))))) (q (q (q (q (q (w 0x9c618e822105e6 0xbcc33f86c51555 0x1142f08464863b 0xd0c13881610cea) (w 0x26943628a45080a 0xbcc19e85d503aa 0x218c26a88aa88cb 0x1dcc4e681911136)) (q (w 0x135439546758ee2 0x21bc49b89470322 0x22433a83cd1126 0x49c0b0815708ca) (w 0xe3c13886c5076a 0x26941908d89068a 0x8842ea840d03aa 0x11961798343067a))) (q (q (w 0x64445281df1125 0x22414687570e62 0x3ac2f08319068a 0x31b40938161045e) (w 0x31fc6cf8dc1144e 0x26941908d8908ca 0x7e420685d503aa 0xbcc1a1833d0442)) (q (w 0x31fc68381ce88cb 0x11945a2831d07da 0x10341798343067a 0x7541f68b44863b) (w 0xc74290440d83a2 0xc764bc804f04da 0xcf41a1827118fd 0x2f40cb427185e6)))) (q (q (q (w 0x6562ec819488cb 0x62640584ef0311 0x368207cc7c101f1 0x56c60f44d58a72) (w 0x222e1248cc68a43 0x3ba024c2db0091 0x3fc65c40ef802e 0x24ee0058a7085b7)) (q (w 0x179a4bcc56f1c69 0x7dc00745e7830e 0x3e600580f8801f 0x345a0fbc0170dbd) (w 0x56c1b846df82b6 0x1cfe39f8b5e86e3 0x7da3a7c0170e9d 0x2d41b841f78026))) (q (q (w 0x1cfe20b873e86e3 0xa0f5c43903d5 0x274c0c840038276 0x2b1a21cc091055a) (w 0xecc6c449a584fa 0x58c5d449b1876e 0x89c05f8694937b 0x1a5620d8a35187e)) (q (w 0x14a40ac841d03a9 0x26fe277835b1bda 0x271e61d841d13a9 0x307420b89ed0a4d) (w 0x4c443c49cf96da 0x3afc0968b4c93a7 0x262c5e489b293c7 0x26ca504c9c1110a))))) (q (q (q (q (w 0x20dc4c58d930142 0x20ca050c9c1110a 0xaec23a4a0f812a 0xaee49b8939126a) (w 0x11d644e8b811151 0x24ba508c5651cf5 0x22ac4da898d166a 0xd5c4964a2592fa)) (q (w 0x1a7c4224a27908e 0x70a525c85f1477 0x89c3464a5d8772 0x39340754a6189fa) (w 0x25b409d891c94d3 0x4ec6bd4a719132 0x29ee702825494ef 0x5aa546c0411741))) (q (q (w 0xbdc3414aa195ca 0x87c5d84acb89e6 0x5ae031816a959b 0x24bc4da8441098d) (w 0x2b5e4be88ab131a 0x2b6e00680130189 0x2e8a3f8c7f11319 0x2f4a384c4730e12)) (q (w 0x25bc4ca882f1ae2 0x25bc4c98441113a 0x122c12e4aeb92fe 0x145c34d4afb997a) (w 0x381c22086088d37 0x124a580ce790ef6 0x2021dfc609077e 0x27c08681911cba)))) (q (q (q (w 0x205a304c7330bce 0xe7c30445ab8b56 0x159452788150f8a 0x246449188471dda) (w 0x182648f891d116a 0x226444e85511149 0x2c966fe889c8aa3 0x166e551859b1cf1)) (q (w 0x2d163ce89d90059 0x25da5a3c56512f9 0x2a6a5a9c8a5013e 0x2d5e3e289d907a2) (w 0x2c025b4c4df17f5 0x2c062d987b9156e 0x63443683a3125d 0x16c0b58184831b))) (q (q (w 0x5ae5a3896c80b7 0xa7a3fcc2cb0ff1 0x22825a3c2051802 0x1fe45a381d3040e) (w 0x1a0417582f50db6 0x19dc36a8a8f07fa 0xa82547c6cf009e 0xab441642fd85fa)) (q (w 0x185c0ca861c968f 0x7fc165822c832b 0x2db615780ea845b 0x2dde4a084ad1269) (w 0x16c42da84a91c21 0x1afc30f86649703 0x13bc21985570abe 0x20f41ab88a89707))))))) (q (q (q (q (q (q (w 0x99e2138266970f 0xf2a213c22f1af9 0x204c4ec8aaf060a 0x3b144864305902e) (w 0xf2e487886b1046 0x4be0978ddb10d9 0x165c43e88730b1d 0x371c097891e8b1f)) (q (w 0x21d41ca8934825f 0x204e11b89748b2f 0x20b25c7c20701d5 0x37dc42f4b95836a) (w 0x3a5c4824ba9928a 0x133625884cc9757 0x16c25d7c2af0ca5 0xf3c1e685b304ce))) (q (q (w 0x273439187710f72 0x425d8c3950e56 0x66c41b4bbd961a 0xbd45404bbf910a) (w 0x2f4e2e48d069783 0xe541bb89f114f9 0x7760ee8d6a94fb 0x2fa6273853b0a45)) (q (w 0x2a8c5f5c4ad16e9 0x13cc291852b0da2 0x102c20e87cb199e 0xffc226851312f6) (w 0x1b421e85c91356 0x2fc64dc8a291426 0x2fde2098c710a4d 0x38525fdc2370659)))) (q (q (q (w 0x35f404e866f1d66 0x2adc51984cf06ee 0x27611b89e713e2 0x133e645823d0811) (w 0x2512337c81906ed 0x9c454e48198d3a 0x30262778c009807 0x1412605c3a91d51)) (q (w 0x2cbc30e43a98752 0x31c420445058c2e 0x4ec2a6461787ba 0xab404880808c3b) (w 0x20cc04888a4965f 0x30460058d1e981b 0x3aa260c2af0981 0x13bc6a74c13816a))) (q (q (w 0xabc08f4c1f99fa 0x9440e411f8546 0x2ac443b8c870352 0xfdc1e2864b0db6) (w 0x2d542e2867f05c2 0x1a1c342843d0fb6 0x221c31083670d76 0x2ccc09f4025910a)) (q (w 0x1aec343802510da 0x1b4035888506ce 0x3a02012c8870c42 0x9409fc7730c8e) (w 0x218c239886c804b 0x2734441819716f6 0xabc1e787710d3a 0x1ac442818b01d6))))) (q (q (q (q (w 0x117443b806700da 0x1a1e0c58e80878b 0x9443f83c51d01 0x191c3ec888c804b) (w 0x21dc2e285c910fe 0x1a744418b0d1c3a 0x3a04443864b110a 0x65c6ed43c5804a)) (q (w 0x34c117806506ee 0x21944f8809d10fe 0x1dd4586887710e2 0x94442869d1106) (w 0x2761e280eb055e 0x18840ed830516e5 0x1a7444180d310fe 0x18c08f868701d6))) (q (q (w 0x21c4432809d00d2 0x3a041958887110a 0x58c33a4025804a 0x27c5f28df5024e) (w 0x220c49d82f310c6 0x21b474088850d3a 0x1a1a04ec2af004a 0xf14182c24d00c6)) (q (w 0x94436809d01d6 0x2760f68b1e804b 0x2c290830306e1 0xb9c7404371849a) (w 0x1e3a1e2c3b313ee 0x19d6126861b00ce 0x3a0414b85cb1c39 0xedc364831b0cea)))) (q (q (q (w 0xdc41e283050712 0xa5e325887d049a 0x1a746e38b0d1105 0x294431881d0f9e) (w 0x62c03180b500ce 0xa5c43688851d02 0x2c3443b4297804a 0x38742e285cb1afa)) (q (w 0x21fc740813f0fb6 0x8bc034806d04a2 0xe2209fc2970c96 0x28a406986c900d6) (w 0x21e45738884852f 0x21e4256813f01d6 0x379a012c0250da2 0x221409fc18d07e2))) (q (q (w 0x21e218dc38f060b 0x3a0418d86d115ce 0xc1218dc025110a 0xc6c25688790da2) (w 0xc167408025071e 0x1ca43bc86ab07b5 0x286a18dc4ad07a2 0xa8c442831b068a)) (q (w 0x1b4443c82071142 0x4fc740830510d2 0x2214012838f1d02 0x4fe0278e80804b) (w 0x2b9a012c02510de 0x2e405380eb06ca 0x9443a864b110a 0x1b4c43786d110f2)))))) (q (q (q (q (q (w 0x21a40348686860b 0x10bc24e84a315ce 0x1b4c43c886f060a 0x2214439887d0da2) (w 0x22fa182c02510ea 0x128c437811f031a 0x1a40b1813f827e 0x21cc43e842f093a)) (q (w 0x221c310802510ea 0x13bc441431b860a 0xc6c031855d0d3a 0xf24441431b910a) (w 0x122434e84cf0812 0x17342ac861b0a1e 0x21cc43e806300ca 0x21fc0128875110a))) (q (q (w 0x187c09f43658636 0x127403481630c36 0x21cc43e8365085e 0xc6c43f802510ea) (w 0x72c43f413f860a 0x220c59980d310da 0x221434f869d10d6 0x2e405b80eb10c6)) (q (w 0x21d4044806300ca 0x2c4409f8877004a 0x1f9a09fc02510ea 0x9443a813f00ce) (w 0xfc40c6402590fa 0x1ac502413f871e 0x20542af8cfd183e 0x1a747408883027e)))) (q (q (q (w 0x221c36a8879110a 0x220436b886f0d9e 0xe240c64025804a 0xbd47404305871e) (w 0x148a18dc4f30d06 0x82c74043659e0e 0xdc420e85ea86e3 0xc6e012831b0f92)) (q (w 0xdc660e82091c31 0x77610581dd0681 0xf162f282291ad5 0x16421edc4f3136d) (w 0xc6e18d86990416 0x9418d83db0f91 0x2acc5b540259d02 0xd0c1c082a08637))) (q (q (w 0xe0605d8205032e 0x10be50e8a650f69 0x9644280251bcd 0x1862244c69d1109) (w 0x4341ac449d90aa 0x28f437587610d3a 0x39417f81e30e6a 0x24c3f3890286b3)) (q (w 0x8ec1ac8b490112 0x23fc458890b1212 0x240a159c2b30572 0x1cc44578191008e) (w 0xe5c15983770ed2 0xd4c38940479216 0x23407283590dc2 0x27344f8819106ea))))) (q (q (q (q (w 0x52c3b8823b046a 0x24241cb8047079e 0x1f9a023c8ff1162 0x64448180891216) (w 0x2363b889cd115e 0xe5c04680470799 0x824600829a808f 0x241427782db1166)) (q (w 0x1af4302855f0a9a 0x3b448986a90d76 0x374400482e501ba 0xa8c15c86e70eb6) (w 0xf34117823505fe 0x1dc41bb837518be 0x27341fb804306ce 0x22c4023818f0e56))) (q (q (w 0x10e407586011212 0x16ec0c74047872e 0x11e1cb80471c72 0x26fc0ac815f11e5) (w 0x1a8400489ab1bda 0x1f9a046c69f0656 0x3a6472040ed8162 0x30ea0a5c92d1366)) (q (w 0x1b3c5f842358a86 0x13cc5a58ba70d82 0x2fdc52087cb0812 0x26ac4b38ae9183a) (w 0x1a8400485c90d3e 0xa6e68381968477 0x1f2c0cf81990469 0x65c572816917ee)))) (q (q (q (w 0x1ef427385c90536 0x8ec14d808d0d3e 0xcac35080090b92 0x2a8c26f831a846b) (w 0x14ac2e085290d9e 0x52461d841d138e 0x8d40cb812718f6 0x2434f85c90476)) (q (w 0xcac0468e790d42 0x39ec61c8aa2846b 0x5243678e810b82 0x32d211dc52b0656) (w 0x1ee411d8169033e 0x137c273854d14de 0x10744e385291852 0x24005800d1876))) (q (q (w 0xcac0468e790d42 0x5143e54169824e 0xe545d4429b828e 0x20dc0d381a1128a) (w 0x27643dc85b3095e 0x159c2a587b314de 0x1a7c11a89b30882 0xace195808d1cf2)) (q (w 0x11146c987ab100d 0x6ac0d28e7b128a 0x3a041598aa30da2 0x5a463d892d0536) (w 0x25ec2208197024e 0x8d44d989ab0fce 0xcac0468e790d3e 0xa6e5328c5a82d3)))))))) (q (q (q (q (q (q (q (w 0xae625880951a1d 0x2514222829b1ddd 0x22140ce81990336 0x1a7c195897b0566) (w 0x23dc73d89ab0fce 0x1a7c046832b0d9e 0x1a7c4d587e68537 0x29bc3dc823a8567)) (q (w 0x49c63d8d351876 0x24b4159897b032e 0x23473c88f70536 0x1b3c34f82351366) (w 0x1b54551423b8656 0x8ee195823b0537 0x337c159c6d11cf5 0x25142228e81106e))) (q (q (w 0x6ac0d2819f0352 0x26cc195808d1cf2 0x1a7c11d89b9046a 0x2adc213811e8637) (w 0x25ec77e87b916ae 0x111434f89451372 0x26ac2b387e70656 0x8d44d9808d1cf2)) (q (w 0x2a8c11d81690b8a 0x47e195869f0636 0x17dc03d821d01a9 0x1f2c3e986ff009a) (w 0x23b439d87830c4a 0x14cc23686531876 0x2abc382852b0a02 0x1ddc2da864f156e)))) (q (q (q (w 0x1ca40168b570ee2 0x47c5df84b7057e 0x1a84004885f088a 0x8d44d989651352) (w 0x8ec4dc81690b8a 0x2514195831b1546 0x49c180407b8d3e 0x1f9c0cb8e8112f6)) (q (w 0x23473c89ab0332 0x8ec4dc82351366 0xcac18d8aa30d3e 0x354369807a81ab) (w 0x1ee44a18b10823f 0x39e425b8e311602 0x1a7c4d986210656 0x20dc0d3807a843b))) (q (q (w 0x47c73d88f7043a 0xcac18d8aa301aa 0x5a42e28235011a 0x1ee34f823b1372) (w 0x8bc3cf8c671d01 0xfc3ed87b91afa 0x25ec2208cc90f2e 0x8d44d9808d1cf2)) (q (w 0x2a8c03d80890d3e 0x60a06ac32b0da2 0x30405e80b718f6 0x259c350800901aa) (w 0x35603d82350d3e 0x2f405b83090f95 0x1f2c279844e823f 0x35f456e80b50176))))) (q (q (q (q (w 0x12b466487970fb6 0x2243688aa301aa 0x1ec08f897b0882 0x39e434f82351366) (w 0x1a84004832b011a 0x14ac368859a81ab 0x22411a87cb11da 0x1a7c03d811f12f6)) (q (w 0x24195864b011a 0x180c0a041698d42 0x3ac25882b1188e 0x28c05a8141906e) (w 0x2a40a041a78112 0x17140d381690b5a 0x25ec220808901aa 0x1a84004807b023e))) (q (q (w 0x39e434f82351366 0x3b8a06ac32b011a 0x35619580d50d9e 0x1b5455188f71775) (w 0x300461d84df0a56 0x1ec08f897b0882 0x8d44d986a10012 0x3540468e790d3e)) (q (w 0x23dc19c41418656 0x25ec22080890536 0x1a84004807b023e 0x39e434f82351366) (w 0x5a619580d5011a 0x14ac294840b0619 0x1f2c47b81cd09e6 0x20dc0d480a31546)))) (q (q (q (w 0x1104044814102d2 0x2403d811f12f6 0x1a7c11a89b30d42 0xcac06a808d1cf2) (w 0x1714565892c8283 0x1e5c3ed8b550df2 0x13cc294840b092e 0x2a405180eb0f96)) (q (w 0x25ec2208089015e 0x1a84004807b023e 0x23473c82351366 0x26e419580d51cf6) (w 0x364a0b4c69f0282 0x3742718547033a 0x2ec2fb87cb07e6 0x3ac3d187d117f2))) (q (q (w 0x1df402187eb1536 0xaf415f82b10f9a 0x171c0d38797007e 0x12c41df8d0f188e) (w 0x26e43108169106e 0x110406a8e7b0282 0x1ec044811f12f6 0x23473c82351366)) (q (w 0x24195869f1152 0x157c22f407b8d42 0x39e45a185571642 0x1de4093813b07ea) (w 0x259c1958c5f008e 0x236295869f1356 0x23406ac6cf1cf5 0xb441678837128a)))))) (q (q (q (q (q (w 0x50434f88a90656 0x1b5c54d408d8546 0xcac3678e7b17f6 0x172407589b30546) (w 0x47e34f86a10012 0x39e409d804701a9 0x23441b894509de 0xcac08f82d1059e)) (q (w 0x17244d981411152 0x23634f86a10012 0x2d0c2ab84130b0d 0x221473c84ef1386) (w 0x11c093812d0276 0xb441678837128a 0x26ac4b381411152 0x1a8400485c91366))) (q (q (w 0x1b3c73d808d0d3e 0x379473c40478656 0x3a4208fcc1501ab 0xffc20086d51662) (w 0x1a84004832b023e 0xfdc76689ab12ce 0x22a40488a330ea6 0xdbc0a0869f1366)) (q (w 0x47c50280d4823f 0x1d4c3ed860f087a 0xb7441b80911466 0x3ac74c8bfb1536) (w 0x2343678e7b008e 0xcac2e285c91366 0x22a41b786a10012 0x11e15181410d3e)))) (q (q (q (w 0x23611786591d31 0x35dc6f288e51cf1 0xb7416c82d5106e 0x39ec046832d1536) (w 0x1a84004832b0d9e 0x50434f88a906de 0x23607580470546 0x322458986610525)) (q (w 0xe5c73d4091882e 0x25ec45786cf1c72 0x239473c813b0122 0xb3c41b8d77128a) (w 0x23416882cb058a 0x1a84004832b008e 0x11e0a0869f1152 0x294a046c3971c71))) (q (q (w 0x2344eb83350662 0x4ec36b8945072e 0x50434f88a91cf2 0x236367832b1cf6) (w 0x13bc4798d070aad 0x1a84004832b011a 0x31e4332409186de 0x36bc5a785dd140e)) (q (w 0x172465b8b390a52 0x35627785530aae 0xb6c06a86990f95 0x172434f89ab09de) (w 0x24404686a10012 0x31c4657408d808e 0x105c24d8c9d1b56 0x272c5e540918022))))) (q (q (q (q (w 0x246008809115be 0xd9c3408c451705 0x1f143dd86850dee 0x39ec1cb85b1101e) (w 0x1b5436789451546 0x157c023852b0dae 0x26ac046809109de 0x24195869f12ce)) (q (w 0x2340488b390d42 0x2434f89671356 0x2442778b1b0d42 0x1a7c4b389ab011a) (w 0x275a023c6a10012 0x2f344e7408d821e 0x3560c3807a8123 0x47e33e85dd0a51))) (q (q (w 0xd0c56683151d75 0x1ec42a341419ade 0x506147814082d3 0x244a0ceca0b197d) (w 0x36a41fd41a780f6 0x314a10ec24f093a 0x16346cb42358e9e 0x10f42af8bb68477)) (q (w 0x154a147c55d0aae 0x273421e87b9178a 0xa3c0938191119a 0xa6e53a8ebe8527) (w 0xc6215ec3151501 0x14ba16ac4a100da 0x81c63242d98892 0xc06049862c85bb)))) (q (q (q (w 0x87e113821f0bd1 0x300a186c4b9178d 0x90a18dc04f19d6 0x286c14c8d270452) (w 0x28a2114c207009e 0x89c75d8ce104f6 0x33bc2e482eb0452 0x2a04103804f127a)) (q (w 0x34ec2924243953a 0x90c470432d8bba 0x13c54e4243809e 0x6760ce8494866b) (w 0x2fc05c83091175 0xd6619a804f11c2 0x2a3a1dfc04f19c9 0xc543fc82290cf6))) (q (q (w 0x238419a893d1502 0x1b5415d4229809e 0xc7c5de8b0d00b6 0xb145998015062e) (w 0x2284032806700c6 0x5c401c80c506be 0x224c121893d0452 0x81c19a83bf15b6)) (q (w 0x286c027835911c2 0xcb202dc04f11c2 0xe454081710cf6 0x81c45088bb1a4e) (w 0x8a6027833511c2 0xfc68789c3126d 0x32fc0ce87eb0816 0x250425885ed1a76))))))) (q (q (q (q (q (q (w 0x1b4449c4317904e 0x251c4a286ab1456 0xfc3dc87eb161e 0x5c4205819d092a) (w 0x90c49f82a3062e 0x250425888e1066a 0x209c1ac893500b6 0xefc56d8229009e)) (q (w 0x16c4708207066a 0x156202dc04f06b2 0x16c50d419d8b02 0xb7a02dc04f11c2) (w 0xa7c0c5826f159a 0x13c470820700b6 0x338417583428453 0xa7c13782290596))) (q (q (w 0x2384103805b0316 0x395202dc04f066a 0x2a02114c2070112 0x8a4670824385d6) (w 0x2240c5829f04de 0x13c470820700b6 0x90c19a405b866a 0x238416182c919c2)) (q (w 0x22ea114c05b009e 0x8a445081811ace 0x2384103833500b6 0x1a74004405b809e) (w 0x90e36888608453 0x9be42f804f1475 0xb7e35485ab0d75 0xb7418bcc3b1081)))) (q (q (q (w 0x3542e08845152e 0x17040ab831685bb 0x14661d8050863f 0xb74064831f032e) (w 0x211218fcdb70b82 0x3142196c18700f6 0xcb419ac0d90f3a 0x22405b884f0962)) (q (w 0xcb60ad8849055e 0x206c1968d131495 0x210c18f800b0352 0x1b5442d85c105ba) (w 0x1e442b7824285bb 0xafc065877114de 0x206c26f88511076 0x6a4291815d028e))) (q (q (w 0xb744238849032e 0xc7e2e086d510b6 0x8a196cb0d0045 0x21442fe885901a6) (w 0x12c419a8845065a 0x206c4278843160a 0x2dc05a806300ca 0xc7c04480670146)) (q (w 0x212436a885b0b82 0x31a011c2dd108e 0x170461d8c9d0352 0x3142032c2830046) (w 0x20ec0658771007e 0x206c427819f0962 0x19407581a909fe 0x212436a885b0b82))))) (q (q (q (q (w 0xafc0cb82dd108e 0x36dc42486d510b6 0x148c079831680cb 0x8e03285c10046) (w 0x280c31085c910b1 0x2abc15182270ca2 0x81c42087771142 0xe5c52588ed0c8e)) (q (w 0x1962f6885b1092 0x394436a8c3b0486 0x2142121c5c1108e 0x2d54446843d140a) (w 0x171455b8859109e 0x299c3b88cef17ba 0xe5c5258647040e 0x212412186d110c2))) (q (q (w 0x1b5442d8e51108e 0x104c59580108487 0x292c103817117ba 0x30ec426885700ca) (w 0x17044238e510daa 0x327400840658486 0x90c03288610b02 0x2142032c5c11ca2)) (q (w 0x213a121c4731672 0x1dc44e68243193a 0xabc368886118be 0x20f442480651086) (w 0x216c72888470046 0x2102032c5c10daa 0xa62121caa51a2a 0x3ac10e824f134e)))) (q (q (q (w 0x214216ec2a3055e 0xbcc59c804516d2 0x1a743b8800914de 0xe8c42d82dd079e) (w 0x90c075404590c2 0xbcc3f682a3055e 0x188434e800911da 0xe8c525804510b2)) (q (w 0x20f442481b51076 0x1b5442d80650046 0x217c2e086d110c2 0x172469688408047) (w 0x2442c88ed1876 0x1fb434e861f0c42 0x394461d8310808b 0xe3c34f8845109a))) (q (q (w 0x216c42f82bf008a 0x206c15f80451b7a 0x1b44430885f0046 0x216c2e0884900ca) (w 0x11613780238daa 0x22032c0930115 0x158c03b408b99da 0x202c00442438ac2)) (q (w 0xb7630b8b3884df 0xc5e41180931205 0xc7e41b809312f5 0xcb61f783eb1a45) (w 0x26544b789c5160d 0x3ac4658993105e 0x12e515804a866b 0x19921acc7c51455)))))) (q (q (q (q (q (w 0x43c022435f958e 0xefe3418008808b 0x111a1f9c9d10011 0x32dc20b87cb00d6) (w 0x2e43f343fb8ce2 0x30d43e544279356 0x11262138dd30ce2 0x117e1038c650f95)) (q (w 0x109c224818b017e 0xea453f43fb87f6 0x3adc3688aa2884f 0x26cc442898b1412) (w 0x112431b87b28893 0x7fc0698427128a 0xa844898dd30546 0x25ec4d5818b01de))) (q (q (w 0x5440b1806307f6 0x3be0ad88a900d6 0x1c844dc88cb0e51 0x33c459388050bda) (w 0x345405585e9068a 0x1f2c01c8c1d1b4e 0x16c14c82a318ca 0x26ac027818b040e)) (q (w 0x109e1fd80ef0506 0x89e1138d391875 0x1f2c5fa85a10cbe 0x145c61b444992ce) (w 0x148c34086c508db 0x112427980f10d62 0x3be07784271ba6 0x16b420e867b0a51)))) (q (q (q (w 0x374c61a838d0f96 0x9dc1bc442781de 0x34542e58acd1b16 0xa6463287cb0b5a) (w 0x26ac2138b33040e 0x9dc46d437981de 0x259c5668a1b1aee 0xa641c6800b05ce)) (q (w 0x109e1bc80ef040e 0xa8c1eb86e51289 0xe3c15082990112 0x7dc52680a08893) (w 0xed41db827d05d2 0x6ca050cd7704ee 0x12c419883ab1832 0x26e42248945106e))) (q (q (w 0x1c640ff82c70592 0xc0c1c480a10d1a 0x109c4898dd300f6 0x3bc1fd897b12ce) (w 0x3be12780a186f2 0x69c05a80bb08bd 0x13c423141a7830e 0x6ce07781610026)) (q (w 0x9f605580a50f95 0x13bc06280671785 0xa4469342c79812 0x259c050824d03a2) (w 0xb1c148c0ef0b96 0x6ce0d381b304fa 0x12c455186d51dc5 0x1f7c07e8d0f1002))))) (q (q (q (q (w 0x265c2d685c51afa 0xa44117824d03a2 0x11044b380890142 0x3bc4d981b31316) (w 0x69c0648adb12f6 0x69e61a80088193 0x2622148cc651ba5 0x1f7c07e84970816)) (q (w 0xa4456585c51afa 0x9f4050822f052a 0x262c22080c9106e 0x26cc044897b0366) (w 0x262414840a181de 0x2fc3e583fb052a 0x28420b80a10172 0x326044862c8143))) (q (q (w 0xdda077c3b11b11 0xb146bf41b3872e 0xa461cb866c84fb 0x22a2163ca0f12ed) (w 0x13bc00442e98f6e 0xbae175800886f3 0x22176c2ed0011 0x19fc00442ef85de)) (q (w 0xfee34080088757 0x22213c5c90011 0x199c2e54449946e 0x126e33b800888bf) (w 0x2224ec67b0011 0x139c00444a18d26 0x13ae275800889cf 0x22277c4f50011)))) (q (q (q (w 0xbcc00444f389e6 0xbde17b800885e7 0x2217ac2f50011 0x2e9400444f5961a) (w 0x14ce5c980088a4b 0x222a3cacf0011 0x22b4004454b974e 0x146e28d80088aa7)) (q (w 0x22288c5110011 0x270c004455d9426 0x16463338c4c8b0f 0x222cdc8ed0011) (w 0x144c00445ab91e2 0x16ee50b80088a27 0x221e4c3c90011 0x317400443dd87ba))) (q (q (w 0x172e47980088b93 0x312a2eec8e50011 0x17d400446038cce 0x183e31580088beb) (w 0x222f8c5f10011 0x2aac004461999c6 0x18ae6a480088c4b 0x2231bcb390011)) (q (w 0x2864004464f9562 0x19865b880088ca3 0x2233acd9f0011 0x3614004467797fa) (w 0x19f660380088cf7 0x221fec3fd0011 0x33cc004467f8f7a 0x10ce21980088d03))))))))) (q (q (q (q (q (q (q (q (w 0x22341cded0011 0x1e4c00446879be6 0x1aa660d80088d27 0x22069c0d30011) (w 0x388c00446c19732 0x1b9e75180088d93 0x3be237ccef10011 0xd6c00446ff8cce)) (q (w 0x1c16667800886b7 0x13da281c5030011 0x199c5c444f78cce 0x18ce31980088e43) (w 0x2217dc66705f5 0x199c0f547318e7e 0x1cd6544800883d7 0x220fbc1f70011))) (q (q (w 0x341c004473b9276 0x4600880088e7f 0x22136c26d0011 0x36bc00441c38386) (w 0x1d6e50280088e9f 0x221f8c3f10011 0x4d400443118622 0x1d865988008826b)) (q (w 0x223bacdc50011 0x2ccc00441838306 0x5f60be80088f07 0x223c7ccef0011) (w 0xc74004479198fe 0x10362068008863b 0x32ca138c2710011 0x62400447938cce)))) (q (q (q (w 0x1e7e4c780088313 0x22184c3090011 0x2ef400447a394ba 0x1ede56580088f57) (w 0x2214bc2970011 0x2fdc004413f827e 0x1ef660580088f77 0x221d4c3a90011)) (q (w 0x47c00447c997a6 0xf6e1ed8008823f 0x2230bc6170011 0x2fa400447cd9482) (w 0x1f4e5e080088fa3 0x221b2c3650011 0x302400447d99ace 0x8a633382289003))) (q (q (w 0x24a2004c2dd0011 0x3043f342dd9446 0x96612c89988ccf 0x61c402c07b0009) (w 0x8721c0c3811017 0x74c0ea82cf075e 0x93c0ab815b17ea 0x36d46c442cf865a)) (q (w 0xb3c181832d0582 0x1b5c10e432d849e 0x93c1678c2f065a 0x4f41c442cf8702) (w 0xff41ec832d8be2 0x13c6e886d30702 0x13c350850a87b3 0x862285c3d90702))))) (q (q (q (q (w 0xeac53c86850ade 0x2a6409e81d3075e 0x230c28586d71a96 0x2a440ea801d15a2) (w 0x49c0ab815b0a42 0x761c082cf07b2 0x741e186cf1ad5 0x7940f481d50292)) (q (w 0x56c1c081e7039e 0x4f40e9838502ae 0x2a640ad838102ae 0x5261bc8462803b) (w 0x14640bf83230211 0x13cc29180f7023a 0x22ca07bc2f70be2 0xa541c6410990f6))) (q (q (w 0x65c00282f118ca 0x741c080d50212 0xe7470d401d952e 0x5208ec1310ade) (w 0x1bf20bfc2c90586 0x2a520f2c15909e2 0x10fc3e24147828e 0x79e28385b10546)) (q (w 0x61210cc0690e71 0x25e443741038206 0x29da14ac93f126a 0x10a432942c389be) (w 0xbde1ff8f08859f 0xfea191c0f107f5 0x111462d438185c2 0x2542fe43af91fa)))) (q (q (q (w 0xafc5a28dde8787 0x242c48785130962 0xfc03243d99206 0x4ec2c9890480cb) (w 0x160c0084429824e 0x27b42148bd6887f 0x32742dc8b210a72 0x6c41d78771139a)) (q (w 0x67c44789011216 0x1b4448a88fb0db2 0x28b40da83168853 0x10a447d819f111e) (w 0x142e0da8822862f 0xde42ab8127115e 0x37442c1819f111e 0x10a44818317120a))) (q (q (w 0x1dc40d883ae862f 0x6dc47d8317139a 0xde469b431787a6 0x241420583d8875f) (w 0x1941d784950a7a 0xb43b8843f007e 0x23f415f83171ba2 0x223c049848f0db2)) (q (w 0x1b5448784b1033e 0x109c10e402d8362 0x243431087ec80cb 0x1a540e1838f00ca) (w 0x1b4448989151202 0x23f415f8dd1062e 0x240c36a890f0db2 0x2d544864093805a)))))) (q (q (q (q (q (w 0x295c5e385c5087a 0x32742df8b2113aa 0x237459787e1082e 0x242401689030126) (w 0x240448588ff1162 0x23f448a819f111e 0x1b4436a890f0db2 0x11c770402d8a16)) (q (w 0x8762c786cc8127 0x262a18bc9d312fd 0xca1d7c8850262 0x57c27b40338862) (w 0xf4e01b85471806 0xf4c1ecc0d511f9 0xf4c18d83d887a7 0x172c39f868287a7))) (q (q (w 0x208c72d80da87b3 0x242c25684af121e 0xde436885248853 0xde4294443f8b76) (w 0x146c1bc852489ef 0x142c2c48b188a17 0x2dd2285c90b06f2 0x240c48384830852)) (q (w 0x16ec21f8a070812 0x105420c80350a56 0x102c30788010c6e 0x155c27b843d02c6) (w 0x17741ec850b0eb6 0xde4485890104de 0x10561bc8698806b 0x2246a984c311b9)))) (q (q (q (w 0x1144481818911a2 0x10c428b84090896 0x14a431b83fb0816 0x1b240ac80f1111e) (w 0x49c03584151166 0x24043ad8557087a 0xe02035c3791216 0xe7440783750d0a)) (q (w 0x7521c0c91511f6 0xe042d581630d32 0x32bc43587ab024e 0xd41bc8c151506) (w 0x1ed43e286f70abe 0x242c035847b120e 0xe7629589031202 0x243c1ce83ff1631))) (q (q (w 0xe76485806b06f2 0x162c2c4838110d5 0x1bdc1bc81271632 0x11ec48385b10f8a) (w 0x157c29589011216 0xe06485868300d6 0x1ac485854f0d05 0x354c08388dc8833)) (q (w 0x6444008b171046 0x2f0c09381d50f36 0x223c20c87ab0b56 0x240c1ce8381000a) (w 0x1f14399803506f2 0x242c23d89070b62 0x1ac2af852b1202 0x7540ac888e8703))))) (q (q (q (q (w 0x13d40938b670322 0x1b2c04488010832 0x1f1439989cb006a 0x242c23d89070b62) (w 0x1ac2af852b1202 0xe9a01ac6370702 0x1304135821b060e 0x12b45d18a1d1bea)) (q (w 0x1efc55787c513b2 0x49c4f7406b8f6a 0xe060d6882284d7 0x26621ceccdb001d) (w 0x2c544a343a791ee 0x394c3304419831a 0x26b2214c5d50bb6 0xe3c1cb8395043a))) (q (q (w 0x8762ec85db0806 0x1a7431082df03b5 0x35b413089ab133e 0x175453380eb0da2) (w 0x255446485d90bae 0x3384492821d0656 0x10a40f981f503de 0x280c5b686d51346)) (q (w 0x33842ea86d51346 0x8760f981f503de 0x242a16fc263047d 0x87610e84038b3e) (w 0x17543508a671215 0x198420144318bae 0x176c2ea8e53087f 0x11040b487688907)))) (q (q (q (w 0x260c4b983730aca 0x193c5e682e109be 0x8dc34e879f1cbe 0x176c0758d6d133e) (w 0xe5c10e89910bb2 0x9846708483124a 0x26ac0fa81f303de 0x38cc72f41698baa)) (q (w 0x242a130c1f50f3e 0x17540b48a67008e 0x1b3c24189250bae 0x25cc5cf898282d3) (w 0x1d5c07e8c890c9e 0x178c0fc840b050e 0x175c2ed85d50bca 0x7bc670821d1322))) (q (q (w 0x5a44d181f303ea 0x17546b6899f046e 0x7cc07589250bb2 0x9842ea88e681fb) (w 0x10a407ece5301fa 0x10c421f416993d6 0x3f42ed85d502d2 0x3f4027840281fb)) (q (w 0x1d542c18a5881fb 0x7be093870682d3 0x23620f9cae71151 0x3b1a0fac9d70276) (w 0x63448b421d88be 0x1b5447c418d8832 0x2b9c48942618da2 0x2c3c2d18e3086e7))))))) (q (q (q (q (q (q (w 0x5d448a4403896e 0x223c483890511f6 0x106661b83fa82eb 0x2792204c0fd0811) (w 0x3f458d442981fa 0x10fe07e8a828863 0x2c82241c0fd0e35 0x3f426544c181fa)) (q (w 0x13de07e854a8997 0x5200cc0fd0031 0x3f44e5401581fa 0x145e07e8c148a17) (w 0x1f9a289c0fd0a25 0x3f4401451b81fa 0x14f607e8af28a43 0x147a2a5c0fd0df9))) (q (q (w 0x3f4386451f81fa 0x160e07e8ade8a9f 0x360a2c5c0fd1b15 0x3f458c458f81fa) (w 0x167e07e8dac8b27 0x39622d1c0fd0d05 0x3f46e145ab81fa 0x49607e81248b7f)) (q (w 0x34122e5c0fd0fd1 0x3f43c045d581fa 0x176607e8d728baf 0x1d8209ac0fd0269) (w 0x3f459545db81fa 0x91607e82448bbb 0x11aa007c0fd001d 0x3f475d446b81fa)))) (q (q (q (w 0x179607e8a0c8bc7 0x32322f8c0fd1769 0x3f4108460f81fa 0xf5607e83d48423) (w 0x1fe2327c0fd1255 0x3f46ad466181fa 0x185e07e86168d07 0x502076c0fd01d9)) (q (w 0x3f411a414181fa 0x133e07e84ce846b 0x199a004c0fd0011 0x3f40bf466781fa) (w 0x79607e81e482ff 0x11ea1ecc0fd07b1 0x3f41ce447b81fa 0xe7618a861881fb))) (q (q (w 0x2592365c95b0799 0x1a7c4b246fd8d3a 0x30fc3318ab88e1b 0x315430b4663817e) (w 0x322c2ea471b884e 0xf941f1861c8e73 0x109c3a580088c3b 0x327420b87388013)) (q (w 0xf8c140473988ae 0x80c045428187ca 0x1d560d488288e97 0x109c64e85bb0121) (w 0x14f411e83c88123 0x272211ec37908ae 0x157c2c08951151a 0x35aa1e4c3e307c2))))) (q (q (q (q (w 0x1a1c67a8a6107aa 0x1962138065049e 0x21c229ec30d0981 0xf622c0c131033e) (w 0x1dba1ecc42700ca 0x18dc2dc82db0fa6 0x1a6436a8e1d084e 0x16e638688ff06f2)) (q (w 0x22544a4809f1d49 0x1d6c0938c570896 0xf7c260847b1686 0x1c3447f88e306f2) (w 0xde434c85b90c6e 0x16ee1ca87068b73 0x54c48c8871046e 0x13c498812702c6))) (q (q (w 0x1d864ac870d11fe 0x1e6424884b10ea9 0x1dbc627859a8923 0x2d544b483c905b6) (w 0x1e5c3ed84ad12b2 0x272434c803f0f72 0xf841f185b912a2 0xf261bc83e712ba)) (q (w 0x1dbc340845d01a5 0x1a641e484270a06 0xf261bc870d11fe 0x6442cd89cd18dd) (w 0x18ec5b380890ede 0x49c62b88950862 0x27fc2e68b230abe 0x16e44a8870d11fe)))) (q (q (q (w 0x18ee1e4894906f2 0x10b447182af0ec1 0xb6c27a805d0862 0xc24591876f08b2) (w 0xde41e489490c76 0x23fc027893112ba 0x10c45b3405d8e1a 0xde422c80ff09ea)) (q (w 0x27c6cd88e281ff 0x18c3cd882911a2 0x1741f183e1024e 0x168c2dc8951112a) (w 0x17607f89490d02 0xb6c695855b02c9 0x4c1ad805d0abe 0xf6c3b7405d86f2))) (q (q (w 0x17438688ff082a 0x3fe367896880bb 0xd6e1f283e318d5 0x25441ad856501fd) (w 0x1744a683df0996 0x1b544a840ff8946 0xf26165829e86b7 0xfc44a8838f1c7d)) (q (w 0x30ec4b4876f0daa 0x13c49886cf0b36 0x23fc4b2805d129a 0x15941ad44158e1a) (w 0x17471f894c885b 0x23fc0278931072e 0x1b3c4b4835b0e1a 0x10564b284151232)))))) (q (q (q (q (q (w 0x22a218c2eb0d81 0xbd43fe876f0416 0x11f427b84310c56 0x18d465d80ff07e6) (w 0x109c30b871b07ba 0x17438688ff07be 0x10b43ee40ff882a 0x25a41f283e707c6)) (q (w 0x3fc4ac805d129a 0x18921efc22f07bb 0xa041ad43f399e2 0x2464521877114de) (w 0xd1415182c507e6 0x24c41038a1b0532 0x253438688ff009e 0x2252140c96900ba))) (q (q (w 0x125c6f780891a26 0x1ebc3cc826d063a 0x24643c181270a9a 0xa0447183dd046e) (w 0xf941f183e107be 0x1744a6870d11fe 0x3fe36780ff12b2 0x2be45aa842712b1)) (q (w 0x1b04093854d0f5e 0xf941f383e304e2 0x23fc17980ff12ba 0x1744a689690e1a) (w 0xfc41ed8ea68503 0xbcc19e82211362 0xedc1f842c58a8e 0x1edc354876f07aa)))) (q (q (q (w 0x884140820b058a 0x23fc2a382f3067a 0x131c44a42818e1a 0x252205bc089016e) (w 0xf941f180b70a36 0xa0448c805d129a 0xf8c26340b79292 0x246402e894d07ca)) (q (w 0xc243b7435b8502 0x2241ad8895017a 0x252428d80b71292 0x25a411781b2816f) (w 0x13c49886d10316 0x25443d986f70276 0x238c07f895d1392 0x18743d787991bde))) (q (q (w 0xa0448c805d129a 0x23fc1f183e1016e 0x49c0cb41b38e1a 0x27243cb80430a9a) (w 0xf941f183e112a2 0x257405b805d129a 0xd6e0d9889501fe 0x246402e85811299)) (q (w 0xd6c0d988950502 0x153424887ae87bb 0x6cc44a835b07ba 0x25341f283e307c2) (w 0x3fc4ae80b700ba 0xf942c0854c8367 0x1e5c021861d112a 0x2dc0d98089092e))))) (q (q (q (q (w 0x1744a683e307c2 0x25921adc2811232 0x6644258beb0a6a 0x2254438835b12a2) (w 0x10c2a6861d0262 0x6cc04484970f2e 0x25741408919016e 0xf8402e894d01fe)) (q (w 0x17637e83e507c6 0x146a05bc3951c6d 0x142c52b40ff8112 0x2c2a0d9c559193a) (w 0x27542934281882e 0x10221adc4270daa 0x109c65d83dd8826 0xf7e273835b07d2))) (q (q (w 0xfa465d86170a45 0xf7e1ef842706b6 0x18ac20e84f303d1 0xfa421384f70ffa) (w 0x157403686d106b6 0x3f427e43e187be 0xbbc6a38a7b0b7e 0x106c299826105ea)) (q (w 0x14446ab86d50932 0x1b41f08401080a 0xd6c1f484270aba 0x1b542fa40fd87be) (w 0x3f430986d1080a 0xbac624426187be 0xbe21f0c42703da 0x1e3c1f081950402)))) (q (q (q (w 0x7b434b4195884e 0x6542ef85ff078a 0x7b46a243e1884e 0x94c1f0862b0d82) (w 0x107427981d10cb6 0x109c204863509ee 0x184c368835b07d2 0x3f613083df01fa)) (q (w 0x3f607e841306b5 0x642130c73f02cd 0x365209cc0990272 0xf22085c05d0216) (w 0x3bc09a435b83fe 0xf262b28aec81df 0x1b444a08a731271 0xa544a3886f0d9e))) (q (q (w 0xa562478601046e 0xc421180571c5d 0x11c410789ef01c6 0x174256809f1e36) (w 0x5ee0bd867480af 0x24a21efc9dd0321 0x114420443e18c8a 0x82c01984e50b96)) (q (w 0x18a21f1cc3b0d32 0x139420443e58e4a 0x2a6054819687cf 0x14a45d6840b17d5) (w 0x100627981d087e7 0x20f220ac4c90dd1 0x143c2c9442d88ea 0x2d340c744318b3a)))))))) (q (q (q (q (q (q (w 0x340cd8d1c88eb 0x185a23ec1450026 0x2a64248c63716de 0x185c31f4499884e) (w 0x1002265ca990812 0x100654c85231876 0x2a8c73c8a111775 0x144c31a855d087a)) (q (w 0xde428986cf01fa 0x22c294820b09be 0x10743dd852b0c2e 0x16fa045ca991876) (w 0x1b3c6a38d6d03fe 0xffc3678d4689eb 0x3b8c5f5877a89fb 0x13f42df85fb1546))) (q (q (w 0xbbc20584f50f1e 0x1edc38283bf0a52 0x10040e8852b09e6 0x157421e844d08aa) (w 0x3f41ff8cbb0c72 0x2a642a984990996 0x13da177c08b084e 0x100621384f30f9a)) (q (w 0x46e17c811b0329 0x46c31581ed0419 0xffc65d848104a2 0x109c33f84e70996) (w 0x22c54c840111f2 0x132c27385228237 0x46a106ca990c2e 0x18d447c848102de)))) (q (q (q (w 0x100410684271532 0x141438a411b8116 0x232c2458afb197a 0x654153822b01b6) (w 0x2ba407e862b002a 0x2afc02780eb084e 0xa345108a84802b 0x8640c68811013e)) (q (w 0x7e43428c37064e 0x7b41758d6b0756 0x13c0cb8abf002a 0x1eac07586350236) (w 0x121c6508ae900be 0x94412582530aba 0x10040e8806900da 0x8bc202808b1532))) (q (q (w 0x3f4213820d1976 0x2584137401585de 0x5454c86810b46 0x109c045820d1976) (w 0x275424e8528802b 0x2e7202fcc3b083a 0x9b477140db97c6 0x5840b187c68237)) (q (w 0x7b654080ea832b 0x11d2106c6a1121d 0x1f247688a7d0662 0x24a445281270d42) (w 0x25040b082dd1102 0x29f210cc14f02b2 0x49c3e48ed11402 0x584440892901e2))))) (q (q (q (q (w 0x864487814f1282 0x3b8a0a7c2d301d6 0x2a047714219809e 0x3c60788219029e) (w 0x3c607884f10a95 0xf3c1e6821701d1 0x2652074c9d90dee 0x354487414f834a)) (q (w 0x141c55682dc8457 0x287c4a0852b0246 0x2c144ca8c9d01e2 0x6840d1894109fe) (w 0x92e11581a50332 0xb7409882e1166d 0x19141f08a810f8a 0x92c46580c70b66))) (q (q (w 0x65c4ca8881143e 0x8ac0d281990342 0x261c009800d0346 0x2eb42d2424b81e2) (w 0xb744a08929143e 0x3cc093814f009e 0x514078800d1a96 0x1fa0a2c22b0496)) (q (w 0x2c14044807f868a 0x3b428d80f50e42 0x250433380eb16be 0xc241b7820d009e) (w 0x11f416987d2829f 0x53e0a780d5121e 0x1dfa106c67d06d9 0x261c4ca8ee91576)))) (q (q (q (w 0x2c140ed424b9102 0x543e989af01d6 0x233c4dc82d306ae 0x25041b782dd0656) (w 0x5140a7885b009e 0xfd412581a900ba 0x250416e8bd90f62 0x2204098836f009e)) (q (w 0x8ac0788987029e 0x55c16980f6828b 0x2f8207bc1451252 0xc244bb414589e6) (w 0x229407889870602 0x1b444dd414f81ee 0x26e41ab814f0457 0x6c4494883310b6))) (q (q (w 0x53e0da81b71282 0xe3c1178e6101d5 0x1e443c18645063a 0x6dc4a0814f029a) (w 0x53e77181b51066 0xe3c1cb83111251 0x13c4a0801b001a 0xa9e21c80ea8497)) (q (w 0x22940da80271066 0xe5c027894101ee 0x3dc45289290e2a 0xb86027894101e2) (w 0x6d45828c0d1579 0x319455681f9068a 0x3dc170864501d6 0xb86115804f1282)))))) (q (q (q (q (q (w 0xb8448786a1029d 0xb8601380ea829f 0x35f20a2c2d30289 0x42a177c441180a) (w 0x1f84399818f0272 0x1e2c3d385c705de 0x15b427187a10f4a 0x2f24268854d0ad6)) (q (w 0x39c444088cf01ba 0x3dc0a7885b114a 0xb4c07e89af0882 0x3764bb80f1130e) (w 0x27c177c2f503d9 0x1ccc0f086b5121e 0x22044c380dd0f66 0x216c16980f1114a))) (q (q (w 0x5144bb80f7029e 0x2d4a06ec2d30612 0x22454080eb0a36 0xf343b889cd0322) (w 0x250417a833d068a 0x51607b88a5009e 0x544bb8b35135d 0xcac07889870612)) (q (w 0x39ba0a7c0f7114a 0x13c4a089bb0496 0x2a040a780ea83c3 0x6c00683111252) (w 0x6e0a2838f05ea 0xb7413882c504c1 0x4c0a281e10036 0x3b8c02780f701e2)))) (q (q (q (w 0x51602e82328037 0x1bb20a7c05d0dd5 0x1742bd41e180ba 0x92e02e83f88467) (w 0x1da130c05d0f0d 0x1743c4407780ba 0xbe602e86dc858b 0xc3a180c05d0dc1)) (q (w 0x174070430f80ba 0x76e02e81da81c3 0x383a094c05d0251 0x1740eb432780ba) (w 0xcc602e8e1083af 0x1d92029c05d00a5 0x17419943e180ba 0xfe602e862e8667))) (q (q (w 0x2021ffc05d1cfd 0x174297408180ba 0x99e02e82668803 0x2ec2226c05d1701) (w 0x174597445580ba 0x90e02e824288eb 0x1e0a02ec05d05b1 0x6542d1417b82f6)) (q (w 0xdb20cac3790d32 0xfc419e8a2f05ae 0x3b8c34f82f30686 0x46c3e389b90432) (w 0xb6629f821981ba 0x28bc2f086fb0c55 0xbcc373834307e2 0xb642938ee30656))))) (q (q (q (q (w 0x46c06e87c70432 0x287c3d688a481bb 0x1c446a589af16a6 0x9c400a80eb024e) (w 0x25dc08d8ee30c8a 0x3744ca8195130e 0x123c18e8ee281bb 0x61c09740dd81ba)) (q (w 0x24e19580928237 0x2d7a097c253052d 0x103a0cacc9d0f26 0x5c0d9421980c6) (w 0x7c200bc21908b2 0x5c0ea80171526 0xde42ab41b389c2 0x86624e869883e3))) (q (q (w 0x2b5a14bc4df098d 0x234216cc4df06f2 0xf7a207c7f119a2 0x263222ccbe5024e) (w 0x16544438e7d0312 0x26d42a382710416 0x27c1798625084e 0x24bc328892f063a)) (q (w 0x11641a286508903 0x12044cd86d5114e 0x27c027894705e6 0x2a04075892f063a) (w 0x3a9a22cc92f05e6 0x151c138815b02ae 0x116445544818c4a 0xcf41b7892f0902)))) (q (q (q (w 0x9843ea445985e6 0x2ac08344818bee 0x110e2218c168157 0x121e5cb84570365) (w 0x96a24cc77503a1 0x1a84480838315c2 0x7441f583e903aa 0x96c37c82548997)) (q (w 0x75426584990706 0x9560e883eb07d2 0x103412dc22912cd 0xf521f5c1d104aa) (w 0x3a4c2f582410446 0xa4a111c3e914c6 0xbb41df440d895a 0xfb40ea82230d42))) (w 0xfac459825503a2 0x3a3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,492781045625923436016862688577876807376910),(2,12215115830),(3,36271648783038509220282407),(4,1085496717510983794),(7,810744151738220686),(8,121510666289266),(10,1925234),(11,14698537099),(12,98967590600851),(13,1080944732324888602),(14,12550791327),(16,2398346971951317434382),(17,123707944271896),(18,1277980),(19,6752296496650640646170),(21,91284746309640615218200616),(22,123707273224246),(25,14564270246),(26,120408737988662),(30,36271648728984866989113378),(31,3383631),(32,2892111),(33,3416411),(34,1013393482733314071),(35,16173719607),(36,1085468126852882577),(37,106393515609144219029741656),(39,1581239),(40,972873186688491658),(41,309519165923802827066224107567),(43,279806186760325536643763421215),(44,1085496716705521803),(45,12281446446),(46,16617317561419300461217300369379508230),(47,131953408925810),(50,1080993115735974002),(53,168798831366707087146609887580291774824476),(56,50180385222982426264936842372453842978),(57,4464548965583463874585),(58,2914918868504595914774),(59,1747451636638908488),(61,450590),(63,6826047444147654483982),(64,1072086299564922611997169934350),(65,8892389092256384262289),(69,15771689074),(70,10551947470167238500377),(71,1860105398729170958),(72,1058459724100780146),(73,16174759991),(78,1080969475833340048),(80,102816082419832),(84,87421510361223),(85,1085463728604979335),(91,11584848044704326213661),(97,932352336927637648),(100,43223710147104724562149407),(101,1441187618846277661),(102,2951834874649078087697),(103,132504440135849),(104,34155069282441685553725471),(105,129206173646962),(106,1302583),(108,15975704562301630013454),(109,1646758),(110,131953945624688),(112,15089702383366206349318),(116,8782565638935674197615565276020778),(117,1425454),(118,13892837521),(119,562081301574764766021884788850),(120,131956093378672),(122,116010826260627),(123,131952066846832),(124,7674777888649368551563),(125,1441220608355999797),(126,129207717544050),(127,1695759),(129,66497856869814173953056908),(130,8117544776917985763467),(131,1085463728604979342),(132,80273610948662),(133,15089589791725851959306),(139,1771099123350428106766),(140,14020966716625669070901),(141,981886983817388059),(142,940939013525403961419945697309),(143,134156056674418),(144,117269494144196338226946082),(146,13892837515),(148,15089589791726120427526),(149,34458075608697675058839570),(151,1139539910891495538),(154,6936818041063652671602),(156,1288079526508879883),(158,7158178969948368552070),(159,76169078846690581281251389),(160,58639654556873845457961098),(162,264949393471234821048244518918),(163,96217939026059),(164,8634062628074497851506),(165,4746544413541805826861177466486810),(167,1823976541990764550),(178,66499000698567076326113426),(180,8302021228702559617179),(181,9298140911124588765262),(182,299613830671079185656737644569),(183,1058470170803527819),(184,127556637876399),(185,3481903),(186,5111721883151140974732571075592214),(187,4746638510286148794877766455779342),(189,842273747042017394),(190,16376160370),(191,810745251450986635),(192,96768768483463),(193,579414578187675272741955616882),(196,120408469987442),(197,100617059385486),(198,1135012671697158205),(202,119860660158579),(206,1139534415481356442),(211,842266599142613106),(217,8670960626971927199878),(225,58639839069350577887559794),(229,282282671080314557490545287182),(230,7969407821041325654030),(231,873790146729820294),(232,94018043199622),(233,873796743799586950),(234,124804368777350),(235,36573953939340721308172335),(237,18943669318712983088976300106284654626),(238,131956563435655),(239,4169256925423617753102),(240,1841990940500246534),(241,14905419600110310195234),(242,14698143891),(243,3549773284930045095105665733976090),(244,873797843311214726),(245,72544146336997834728030323),(246,12282380334),(247,5718783429815048732714),(248,120960977158258),(249,47756739275831659442069534),(250,3357676757270472679446),(251,986385087162572914),(253,1324087979945549830),(262,626465971271593633750669525106),(263,4169401058206027399182),(264,70729023460508926341406892),(268,124806583345266),(270,131957100503155),(271,13289005225),(275,131957033148551),(276,991347),(277,131956495843440),(278,8892375579808369025160),(281,307039356319764441765379637276),(282,8670987648569691291822),(285,1139531115805499549),(286,9335110967619881549938),(287,10994736881380184383498),(289,14315123814493904920648),(290,72846451475293346767110286),(293,1805998431794724936),(299,1053937981860438154),(300,1008926171352244253),(301,1597555),(302,1771099123350428139534),(303,8634058098081557733406),(304,1824012830304206920),(306,86444911428943329501315163),(307,386577386038335467288713041540026365878298),(308,11142090152090762821673),(309,5718927560397696524302),(310,102816619225202),(311,124259512238194),(312,102816619380850),(313,990912328102273183),(314,12322785372643577421855),(318,1085496714558021798),(319,309519165923766794971609792538),(320,15101190286),(322,129357461045743320324849679),(323,11142342363015744405542),(327,66196436950019579625201678),(328,309519770017737202917385166862),(329,66196436693305054948745230),(330,475416127140564098874016751663),(331,7784935867357411401742),(333,1418666320295337998),(339,6419759704614132465681),(345,15100985468),(346,111232981865750740874043440),(347,122105197422654854925770786),(348,100949475383917387656323089),(349,4746638510286148821899364622655502),(350,101717107974319),(352,873804443132747949),(353,104579868404599722252656671),(354,1837523629186318408),(355,8855364976076176875535),(359,7464223873909382364845528995692578),(361,16107069552),(362,8634058125027579355278),(363,12685074613),(364,5111746639837044385789817847169038),(365,1053963273782313099),(366,8855301948774091194429),(367,10994750418568285085706),(368,6751801097942783606810),(370,11289920813158069854226),(372,711652310518538270),(373,100617462112370),(374,102816485367922),(375,100615179878446),(377,102816619585650),(378,100617327632498),(379,123159866613912),(380,1751918947952836614),(381,119860660068467),(382,62569069307998211073687698),(384,1769933346462318598),(385,102816485294234),(386,9297924710858509262909),(388,13892739186),(389,777458686794466667999950790679),(390,1058469621383405766),(391,63140865398124028221031242144504447048),(392,58639839069354975934070898),(393,128150416794022560659816468),(395,8265123215508995792923),(396,8634058125027579117706),(397,842273746303631424),(398,102816619053134),(399,927820696128839695),(401,1098993768202395762),(403,14942425704640249831496),(404,579421832554398342737652990090),(406,58639839069350577686233202),(408,15053106169082507141192),(409,14351832620417824284678),(410,4868357728522676066388554661232682),(411,2398324453953180459022),(412,3579082724901046591502),(421,37782879903088132489469969),(422,986395533261389980),(428,1945617167941304337),(429,132502896582798),(430,102816619602073),(431,623994626214584615929455706284),(432,37782326473739374294351901),(434,138553633423474),(435,3416445),(436,105565532897432),(437,309519165923793816569373777949),(440,131956563370119),(441,55010294193519434490363951),(444,14698569842),(448,819741454112309264),(449,124258102993071),(460,279803768724178321057532600345),(461,95662813470735),(462,1135031363327926386),(466,309514329630133965006056054801),(467,1135030266030391389),(468,869297544567799922),(469,134155586650226),(471,981870488727281691),(477,927820696128970767),(478,1139513522008596634),(480,747675611052908593),(481,264946674421302480245042307089),(482,131956563452070),(483,4746638492149973699033488326787119),(484,37782510941178463129034769),(485,4868357715826667284900997350473759),(489,864793943463813184),(490,98967590600871),(492,8855495621701755330674),(493,12282126450),(494,116561924382914),(495,2398328957551734112270),(496,14351814606019314769930),(497,71032472450062692358766727),(498,23878683284364725808521241),(499,986404330562715842),(504,846779546564911218),(505,945818050664980554),(506,3514721),(507,3416379),(508,37480722275694266527842348),(509,134154512908402),(510,16913031282),(511,15052993577442286829597),(512,15052993577442018426905),(513,37783101309056312618123281),(515,120410483581133),(516,116561924391106),(518,66196436765371994835509262),(519,5111746641951926421085859290013710),(522,132505043869831),(524,9298113891732022509682),(530,6126015625368137010532962571214854),(531,15772442738),(532,119310703411353),(534,12987516721079675224094),(535,34155733468823776118898735),(536,1135030266232520908),(537,128107802738802),(538,1414190210337841178),(539,29319845736435871566487583),(540,2398346971400487780369),(541,1135030811692597264),(543,1139532216458084546),(545,13355924648407215857675),(546,105565331324985),(547,932356186829086859),(548,7158178972145177116786),(550,123323420671525002857349199),(551,945809253431107598),(554,5821299173575732107058574642094106),(556,1135009922716500082),(559,15705333875),(560,4169319980766740209695),(561,8634062630277010899082),(562,113810125045895),(563,1053962173398212746),(565,8080516178031825715357),(566,138554908549309),(567,1058448728716075162),(568,34155733468823774910734358),(569,10551947481162623344671),(570,130869909614858166656557073),(572,1597606),(573,1013431426891849922),(574,927837191421534355),(575,1950094376806309911),(576,36271648855100501573304360),(577,1013426478418354370),(579,1058466873409667279),(580,10469924892),(581,1080969473349263407),(584,9335110971468977553522),(586,12322933991431280402446),(589,134705409581170),(590,124808731189362),(592,139104664330354),(608,123709622419650),(609,8633913992245169733770),(611,3357676757270472679438),(614,13577312604387052888081),(615,8670956122272788218050),(617,8892141388779454971934),(618,123709622419576),(619,1008923428546789520),(620,1080987069898670224),(621,932325396946477086),(622,72543814295617704243101838),(625,1522279351851835410),(627,14295916658),(629,120410819158130),(630,37783101309056311880015901),(631,120410684416114),(633,14161174642),(636,86321394548760),(637,14698537107),(639,113811198828698),(641,1017933924591100018),(644,227051231723534),(645,121510599205058),(648,124259109585010),(649,1080993116608577650),(650,12214255646),(651,995415927595483293),(653,1695886),(654,8043694749126906568850),(655,119311173279886),(656,98968060395688),(658,1135031365140103282),(670,8670983143870552391874),(675,102816619479154),(679,8302030249097497796802),(680,594278926303651126678300901390),(705,1085484072456282306),(707,120411020378226),(709,842273747646120104),(711,7121294495597609738408),(712,102266863411315),(714,1022419930287661190),(715,7600923335263932358715),(716,8855364983771751915550),(717,14496718962),(719,102816686727340),(720,15570690183),(721,14698102898),(723,128657491878089),(725,65893098771575330949005467),(726,15168036999),(727,12215107614),(731,2398328957551734079502),(733,2398342468351354445850),(734,2914878327861679611935),(735,98967590625448),(739,23757471843),(740,990912325082046578),(741,986399382491603098),(742,1058466323049865370),(746,8892285520462017511618),(747,8670956116774760267930),(748,1013430327245922507),(749,986407079878688882),(750,1013431426891710658),(753,98967926169768),(754,954878033860771985),(755,86446239810705904330072086),(759,113810125045899),(760,6899906535768945041547),(761,7637771781922016583734),(763,1621361843598065704),(766,264946674421302480245042307086),(769,837770147146121331),(772,296760455348854359558339797077963468824607),(773,124830150524792067640909838),(775,76473229078270016700874946),(778,96218878451851),(779,1058465223135477874),(780,1135031363327901810),(786,9298176929482153582706),(787,1058466873409265803),(789,1135031362992357490),(790,37782289463144991978414094),(792,13429788193594314162220),(793,72846451475274652586131570),(795,14698610802),(798,124258706907271),(799,1769673),(800,15168102535),(801,12987070839973862924367),(803,1441252493656334396),(804,15033966688),(806,932345739992227975),(807,6899915544067912818842),(808,102816686727282),(812,1135036313881682090),(816,1085466478256726191),(817,132505044115591),(820,4612203982417885093917),(822,309519770017737200168606097422),(823,37783211921946417352228890),(824,113811198918791),(827,842274297670320242),(828,16443400371),(829,842274297670344818),(830,1139534962686836850),(832,120407999996018),(833,8670956116774357254286),(835,1139534963089514610),(838,96768768688297),(839,96722109214379864847237176),(840,13724918087124272185396),(841,9003065053099081228402),(842,131955288301703),(844,1720455),(845,138554908549300),(849,224308426063926),(856,103366643761299),(857,124523824041332732282282032),(865,1843407),(868,990912327095312498),(869,1012731670813146649329471389730),(879,986391685037809803),(881,123159531110552),(882,2398346971950243561486),(883,100617461899378),(884,114363102011527),(887,15089887040847405711394),(888,36269877760486248263516184),(889,4868357723079779336619114633617434),(890,131957033476273),(891,3547451),(895,13825368142),(896,3318029),(897,86321931419664),(899,2398346977998698528794),(900,2292179709580933188941698881151007),(901,106692315775975039995224123),(903,3318037),(905,14462490561363849658374),(906,8855419042361449373723),(907,3318039),(908,132502896591017),(910,96768164479022),(911,3318043),(912,950361788238839923),(913,3416349),(915,9298023808193931870364),(916,4169432579004432842800),(918,1012669107979486760398422941730),(920,8855414550311459930226),(921,3547423),(922,76169226542244210798542962),(923,14647165183078376472610),(924,1085496717511090370),(925,842273746303672434),(926,219910379552822),(927,124255217016946),(928,3186983),(931,3350823),(932,3186987),(933,1058454775425720434),(935,8634067138824910782578),(936,873798942822842502),(940,3547439),(941,120960977551474),(943,222109402808374),(945,94904624852840169098043423),(949,1711498158918041660),(950,65893947393870761792094364),(957,13825917006),(958,3187043),(962,8634062628076712738963),(966,5276061569846257901590),(969,981904029939548275),(970,8855419053355559501905),(972,3481935),(973,3579082724898160984081),(977,76471716269595242729095282),(980,3318105),(982,32342160285471891861487630),(984,3514715),(986,1585329197751664719),(987,124257364500594),(990,869297544567668850),(992,936862535235281035),(993,1058449279075737739),(995,1080944184179867760),(996,129203019341938),(997,80273610948728),(999,34155069282443883503108113),(1000,14295441522),(1001,100617059197042),(1004,100616455217266),(1005,3416427),(1010,277331515939561726010775109666),(1014,37783396483989135304392752),(1015,4169450606599229603919),(1016,9298212975317508284491),(1017,1085481321395085451),(1019,3383667),(1021,112736502093620529255030818),(1023,309517350763947246979794550798),(1024,120406120915058),(1026,12215115806),(1027,1441187618846343197),(1028,114852565031343941682167851),(1029,1491103),(1031,4612208489316651565116),(1033,8634004010904221769771),(1034,4612231007314788229180),(1036,12885844032),(1040,1085496716705276043),(1050,111225787599529898595065903),(1070,93469629595694),(1075,8633918497494601515146),(1085,100615112966278),(1093,1085496717980688557),(1094,109412398870107956041179215),(1104,96768768655499),(1115,837749804301860922),(1118,9298167939323516395550),(1119,4169450593402942357552),(1123,981864992377716826),(1125,1080987069696835665),(1126,2951834876848101343246),(1128,2914918868503522131982),(1129,9298167922280885215325),(1130,8634058125577939419334),(1135,96768768458887),(1140,5111746643766496111482519551737903),(1141,4612122915974116999197),(1143,57128644878783260614418486),(1146,4543769840547211261093262703976465),(1148,76171182131329593450250374),(1160,97318390079534),(1195,1058466873409495179),(1197,123617277192009961460531234),(1201,13893132430),(1234,1135037413930401981),(1246,986391134678147211),(1252,12322934001327489499206),(1254,3383583),(1258,131956563714246),(1259,1288079525166702614),(1260,3547457),(1261,1008925627771322553),(1263,8264979067335235330075),(1264,1008925627771396248),(1265,2213875024314985848846),(1267,3383599),(1268,34155733468797385222266894),(1271,3579064711049407315982),(1272,3383611),(1273,7158178974346951868550),(1274,8855148803293056737310),(1276,539769061058762446553242501160),(1277,3579064711049407315990),(1278,2398346971951317467174),(1280,12282380345),(1290,1058448728514674830),(1293,12349530287),(1294,1441214007528063023),(1298,41875428490876228158385511652596826159),(1299,837753097937174585),(1301,1585329197751664657),(1302,1288079525166702606),(1304,108863933530281),(1306,127556637810823),(1308,1013423728900579470),(1311,7158124910807975280774),(1314,138554908508345),(1315,76170591614823062465085490),(1316,12349530158),(1319,1585335794821455960),(1320,1288059732078305294),(1322,6604497364079528575018),(1323,13960339658),(1324,14765744323),(1325,1771099121151404851214),(1327,113812541137055),(1328,124256559382697),(1329,1017922379652120710),(1332,842268247806033966),(1333,29319845686888028321480733),(1334,707150362641645626),(1335,3383643),(1336,8043708259925788049435),(1337,34156102444244244965580829),(1339,104576031409769848825667615),(1342,2398342472749400956954),(1344,12282380463),(1346,10552519497145680912398),(1347,15237573604870793191453),(1349,14698610835),(1356,195),(1357,12886392896),(1359,27808651491859996669722653),(1360,71032730812567764683939986),(1361,15033876576),(1363,932347939015483531),(1364,14295441555),(1366,102816686727315),(1367,3481969),(1369,1135030266030686301),(1370,129206173802669),(1371,3383659),(1373,729171),(1374,2398328957552807952398),(1375,129203220398110),(1376,34156139382775536758947882),(1377,9298154414233064210604),(1378,4612208486566060326968),(1380,102816753819802),(1382,12282372265),(1385,11142315338119445266446),(1386,2398346971951317467150),(1388,1135039063399309484),(1389,927828394523099279),(1393,981871590654828571),(1395,4464621025927287545903),(1396,129207784038539),(1397,4868357728522676066379758568210458),(1398,3579082724901046837265),(1399,91277847339953085911261201),(1400,107215269077047),(1402,120410080764051),(1403,120960977428627),(1404,3481963),(1406,103915594293390),(1407,96218677321870),(1409,14698438810),(1412,14020088508102268911676),(1416,13893189774),(1417,15168299174),(1422,114363102478537),(1425,14094557319),(1426,8265069173412978876431),(1427,105565532823704),(1428,113813010899079),(1430,1058442130840871051),(1434,282282671080404632232341659679),(1437,1139539913039519898),(1438,1058466322915647686),(1439,1720521),(1440,3579078226246335963158),(1443,8043428983966091583535),(1448,1441220604597829661),(1451,1589876233792323632),(1452,32342381650910976496230442),(1453,134702725243050),(1454,3579064710499651502097),(1455,1720527),(1456,12765709902292852490266),(1457,1013413832088191132),(1458,62871780463815627778539664),(1459,114363102093451),(1467,8855365002463449587776),(1468,13577312604388730871887),(1470,132506319249577),(1471,1585333595798102089),(1474,4612208495364301086808),(1475,711652308370792478),(1477,34156139369260889183813712),(1478,193528878342232),(1479,12282290222),(1480,11031603344631304355874),(1482,1013429773462618128),(1485,1695833),(1488,1585329197751697487),(1493,8043618185727237677083),(1494,1720409),(1495,13577312604387119996975),(1497,6973639411135840378894),(1500,226505905635416),(1507,1058460275534569670),(1508,104576695564619044209549341),(1511,1630414672719790122),(1512,15570616391),(1514,4169319985712931749905),(1517,37783101309053012942479389),(1518,15570952358),(1519,4612208486017445355549),(1520,15101214873),(1521,1908937),(1523,8744666513181148037259),(1525,4169401058206027432006),(1526,1085468127255675049),(1527,2398346976348290105366),(1529,118757054824568),(1530,7158129430352400441490),(1535,1720391),(1543,34156102444244245569724486),(1544,8634008573885799587975),(1545,87420772114478),(1553,14496194631),(1555,13577312602188029632529),(1556,16175087817),(1557,132505044336841),(1558,15168250022),(1563,138554908508349),(1564,1585335794821431325),(1565,1769607),(1566,3579082725447916797974),(1568,1058449279075721355),(1569,7637780809464249835658),(1576,12323397906179002335311),(1578,1085496717980852429),(1579,986388934379659398),(1580,129203220455454),(1581,1441220604597854264),(1583,1441220604597854256),(1584,1585386373430124623),(1586,102816619479187),(1588,1558361475654434842),(1600,111225787599529900205940815),(1601,1441220604597829685),(1602,1945599024791339022),(1609,1053962173532463308),(1611,1085463728873414795),(1612,1558354328896102474),(1614,1769679),(1617,7637388946263251812426),(1618,124258706972807),(1620,123616834470152191827386402),(1621,157240564899854),(1622,842268248410013742),(1624,127557241856135),(1627,13892804755),(1630,927828394320977935),(1631,13577312602188029493265),(1632,1058469622188712090),(1633,7600896314770914394139),(1634,8855274911783164182555),(1637,7600923336362504347663),(1640,9298140900131283918875),(1641,986391134678106271),(1645,128104850071694),(1646,4612231007314788229179),(1651,102815008710798),(1658,1139539913509134509),(1664,1008925627704213656),(1668,8080381054647694049400),(1670,12322906976431257542726),(1671,12322906976431257542670),(1674,100617260753031),(1676,824246152782291087),(1677,11585361481450796834863),(1680,129207784169611),(1682,13577312604388730609711),(1684,1085496716369961130),(1685,1058466873409249419),(1687,1053944579802652841),(1688,10604142622),(1692,131957033476264),(1694,13355929156955920621615),(1695,9298140884736309698590),(1696,13960339651),(1702,8375632554165831827623),(1704,8855364996965891448886),(1705,7600878300365559554063),(1706,977386684672278696),(1708,4612208486566060294173),(1710,9298086833846011830353),(1711,98416962199694),(1712,13356005721448725102634),(1713,1067476819429982364),(1714,37783101309056312685486140),(1723,98967590600824),(1724,8634098664021563957402),(1726,13355924648408021327914),(1728,7600770212331275804806),(1731,4169432579004432842769),(1740,1058466323049701515),(1746,15570616455),(1747,101167351849095),(1752,106114617524393),(1753,86869069873182),(1757,8855455075558797426822),(1764,4169432579004432842799),(1766,11843791580102031720474),(1767,8633913996085943459883),(1768,1491059),(1770,100616723611694),(1771,15033327712),(1774,14630674522),(1776,27505239328232134907518990),(1777,12483190842),(1783,12322780866295170981919),(1784,1139539913039011979),(1786,1441214007528095791),(1789,1621361843598065703),(1791,2914801762269296582678),(1792,1288072927291629590),(1793,2398328957001978265617),(1795,15704965226),(1797,11585379528284899336218),(1801,1441253593973268539),(1803,13578388967448719925321),(1806,131956563435695),(1807,1585331396774953045),(1814,224305204486150),(1823,4612231007314721120316),(1826,132503030833198),(1827,932341341542989959),(1828,106394770266998495654314081),(1835,100617059377294),(1840,2914878330610391531537),(1841,1062978719373934731),(1843,7600923328665922953231),(1845,104576695564622343550132250),(1846,9298140877039728304144),(1852,14631223386),(1853,16912924796),(1854,32342344752912628957028366),(1856,12215091228),(1857,4612231007312976248861),(1859,1950108668511100942),(1860,37782879822009044203593745),(1861,8043708243427744768027),(1863,792372901440366748789819793422),(1868,1053944579064004651),(1869,32341680553021941620269073),(1875,1022417731935420554),(1880,9298212975316300472413),(1887,1288061931101593614),(1888,37782879876059934434238478),(1891,16107978959),(1892,1053944575439527979),(1893,3579078221848289452046),(1894,777502515631768517173306130479),(1896,8855491099955487432747),(1899,7600896314764337471503),(1904,12483739706),(1905,16107618416),(1909,981886981401468955),(1914,1134992876058189917),(1928,9664618512),(1933,34155733468823776722804767),(1935,9298212957725321977899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574733 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd320b4c1691605 0x398a111ca590b1a 0xbdc267425584a2 0xefe7638c9d07de) (w 0x2d45f386c715b1 0x189c12a845d02ba 0x8b611680ea816b 0x1ed4183842b0079)) (q (w 0x1dc43dc83cf07a2 0xaf615e8a1a84ab 0xa7a1f5c45f1851 0x395c103818b0bc6) (w 0x132e0758499857a 0x1f12267c2b71491 0x4ec48b44d188ea 0xc0438944e1926e))) (q (q (w 0x4e451689d70136 0xc8418a83fa8137 0xc8634a80ea862b 0xc8a229c4530b95) (w 0x74c315432389e6 0x1e4c29444f583aa 0x12c42fe44f78a4e 0xa8411285e289fb)) (q (w 0x2cfc2044225853e 0x2cc075429f9532 0x141664b80ea8543 0x13d2283c2d101d5) (w 0x147c29441e983d2 0x106c194450f8a4e 0x381a194c00b0dd2 0x85c134451f809e)))) (q (q (q (w 0x9a616080ea842f 0xf3a120c24101d5 0xdc407542c18726 0x3bc1da813486e3) (w 0x19603280ea81df 0x1f1a297c9df12fd 0x6b4412453381e2 0x15360d8887e8a97)) (q (w 0x154e0e481c70519 0x159c22a847305c1 0x26644968885072a 0x37444d488d71316) (w 0x156e08d869d1032 0x1264013808902ed 0xa0c08d805b002a 0x245440a89128abb))) (q (q (w 0x6342ae8aa31536 0x123c36780931566 0x159c22a455d8ab6 0xc4ce887f1326) (w 0xfdc08d81770576 0x5cc2a9872b0fb6 0x3ac00a8a850e5e 0x98426783ce8007)) (q (w 0x2dc1a282ff0aee 0x11545bf8573072a 0x262c48288770d1e 0x26044bf891f126e) (w 0x1dc43dc85530006 0x1cbc4e683f702e6 0x3ac04f8a850e56 0x46c24780930aba))))) (q (q (q (q (w 0x41c18f40038ab6 0xa444e040b78112 0x81c05b81778d9e 0x27c0bb4291891e) (w 0x2664496829101d6 0x1a7440c8dd11316 0x22843ec887a82ef 0x209416882918302)) (q (w 0x81c00a89270696 0x14bc09d8bab19a2 0x22408342bb8126 0x1e6c49388250f5a) (w 0x24bc1038565002a 0x2a8a267c9211dc2 0x244c73d83971c7e 0x2ffc207455b9536))) (q (q (w 0x123c0c3862d05b2 0x22424c42d9868a 0x286c00a82d9081f 0xaec267855b00b6) (w 0x24c0bb82830d9e 0x249c1a5854a8577 0x33444968609002a 0x123c29784e10276)) (q (w 0x2484735892685b3 0x26cc7588cdc899f 0x133c59a8993127e 0x1cac0218015144a) (w 0x27c36782d90322 0x61c04982bb01d6 0xe0bb8003091e 0xbd433088a103a5)))) (q (q (q (w 0x81c00f8a81057a 0xdd40728bee803f 0x110c00f80e105f2 0x1dc198877d0b8e) (w 0x27c455b83f516fe 0x26141e687710ef2 0x231450d8015068a 0xe5c4c5894f1302)) (q (w 0x26342ba8571123e 0xbc1998376803f 0x279c4f885e715a6 0x27e407d8771139a) (w 0x3a43e28b7f00ee 0x8dc56a82a9054a 0x3ac04f8015130a 0x20542b88575003e))) (q (q (w 0x39e4367898d072e 0x2604462848f0126 0x25fc49b898b123e 0xe36a81770006) (w 0x180a00fc11b004d 0xe5c013407795b6 0x81c14840e18276 0xc37f40fb85a2)) (q (w 0x293c1fa828482ef 0xe5c29580eb0cda 0x270464e813b01c2 0x1a7440c8999125a) (w 0x1b543678177050b 0x43c42f41779ba2 0x26644b389fb0852 0x73c58942918a56)))))) (q (q (q (q (q (w 0x350426480c28577 0x25f40b588148187 0x21d40b6802282d7 0x3f40da81bb12ea) (w 0x10e4415816b12de 0xe5c4bd80e101d6 0x29c43bd893512fa 0x5dc0018187123a)) (q (w 0x185c64e416d8d9e 0xb662138c5507fa 0x2e605c82d50315 0x22da16acc11116e) (w 0xbe626484150f82 0x1f1452786d51241 0x3ac17c882508ea 0x105c184852b05aa))) (q (q (w 0x245c45a8923193a 0x1b3c0b682d9125e 0x2e40ea42d582ee 0x14a205ccc110706) (w 0x127c21e8089052e 0x2d7a14bc41714ae 0xbe614b858309ce 0xb5616a817702da)) (q (w 0xfbc1f483830185 0x5b40c382d50187 0x5dc17c8ee085ab 0x3220bbc2d502da) (w 0x258c480896b15e2 0xb540bb89331236 0x2e2064c6cf02da 0xb6405cc4170612)))) (q (q (q (w 0x2d1a0b6c96d1bba 0x2244638ad5082a 0x5de075849f01f2 0x13242da84d11059) (w 0x14ac4bf81770946 0x327420b83090daa 0x24dc4c088c5030e 0x5b4075823701d6)) (q (w 0xe5c6ee82d9130a 0xc4b686cf131a 0x39e40648937123e 0x1c8422740038192) (w 0x12b410384990112 0x9520b6c2d30193 0x5cc32a828904c6 0x12b41578709155e))) (q (q (w 0xb4c39789cd11ae 0x3ac04f84730d3a 0x37746eb86ff02da 0x5b66e880031bc6) (w 0x2abc61384230079 0x1cbc1ef83930722 0xafc25880cd0f9e 0x4ec18f8837145a)) (q (w 0x7c075403d91ae 0x191c3b889cd08e6 0xf40da8885072a 0x378c37f869d1372) (w 0x37746e8816d0006 0xafc25b86b2803f 0x12dc04489ee819b 0x14ac4cc883709ba))))) (q (q (q (q (w 0x5de059849882db 0x16c4167856107f1 0x20425a87c50fea 0x191a15fc2af13de) (w 0x8c43b882bf0722 0x28b46f083df139a 0x3ac157851b0112 0x1adc300816d02ee)) (q (w 0x4ec142852b08be 0x266464e84171d8e 0xb4c4d488d71316 0x378c00f80030d3a) (w 0x1354186845e82ef 0x1a7464e84171d8e 0x7c00181770463 0x327420b853c803f))) (q (q (w 0xa160da811a82ef 0x7e40c801f1ba1 0xafe4ca80150de5 0xf1410c80a503a9) (w 0x81c50d8a810932 0x544d78b3501d6 0x25dc771869f057e 0x6c4dc89871252)) (q (w 0x6e00f80030e2a 0x2cd407580e10455 0x26bc4dc8ee30d3e 0x24a44c3801b01fa) (w 0x6e00f800312ee 0xf1424e844107e5 0x5450d8a81124e 0x12b457380eb040e)))) (q (q (q (w 0x8ae48e892d1242 0x95625682550ca9 0x233415fc40f01d5 0x4ec1958441166a) (w 0xb5400a89b285ab 0xbe64bd8999095a 0x74c366827b1141 0xbd424d85210432)) (q (w 0x26d41c783c51a5e 0x9c50d82bd1502 0xb54075820701c2 0x2a6409d84ad15ce) (w 0x2940e942d5802a 0x12641e282f50432 0x2961038a1b1502 0x264c5758b3501d6))) (q (q (w 0x61c54c801505aa 0xbe4008813b0656 0x252c05242d58456 0x78c2b08260814b) (w 0x12d435783550b62 0x3ac5738a1d0966 0x20ac1c98391014a 0x1dc43dc80cd0c8e)) (q (w 0x1d72052c8c112e2 0x75c07282e5029e 0x3ac15780970ec6 0xa400a89750932) (w 0x27c451689d70112 0x23044b780a5139a 0xcac11582f905aa 0x944574806e812f))))))) (q (q (q (q (q (q (w 0x1f2c550843d00fa 0x148c26f84f303ea 0x1be0c384270116 0x26cc53b8c231a19) (w 0x10c3cc8e8100de 0x1cac39785670a56 0x2a8c4eb8c3d13f6 0x1ed2037cee10276)) (q (w 0x1e643dc8d0d0842 0x138c53b87af14de 0xf840f082430f4a 0x10dc46685610132) (w 0x44c08889b30882 0x1184075806f002a 0x26a446b8913007a 0x4ec3bd8aa3095a))) (q (q (w 0x1cb4162406f9dc2 0x1abc29886b317de 0x27ec4e685610ac6 0x1f609d89d7187a) (w 0x1ed45bf80e70255 0x273402187b914ee 0x1e6418940998e56 0x37c65489c90722)) (q (w 0x26c162840b01ca 0x14d429885270e52 0x14ac35586a70d5e 0x158c2b0807d0d3e) (w 0x14a204dc4ad086e 0x1ee42058a6f0586 0x26404d87b517d6 0x243422084370ac6)))) (q (q (q (w 0x2424458807d002a 0x3b84256806f0d3e 0x1be04b8aa30ef6 0x113a03ec4271c39) (w 0x2a0404483c5093a 0x3ac10384991436 0x25fc73c879515ce 0xc037896d1316)) (q (w 0xdb2037c01b003e 0xf14697849d17c2 0x81c50d82bd1502 0x14a41428c68812f) (w 0x37bc258840b104a 0x2043ce87b30926 0x25c0758ed7055e 0x248c45a89270882))) (q (q (w 0x3f4001801b030e 0x63204cc01f00de 0x1fc43238bd50876 0x3f400d80e10da2) (w 0x26409d801f00de 0xe542a688588137 0x28746fa89b306ae 0x1dc404d80eb166a)) (q (w 0x1bc07e801b139a 0x26e04c832b003e 0x26c23982bf1459 0x1b444be40998132) (w 0x25c075409b872e 0x27c41bb8237014b 0x25d404d86470ee2 0x61c04c891d14e2))))) (q (q (q (q (w 0x1bc07e801b0006 0x3f404b4099803e 0x1ab465f8b94812f 0x97406887f50236) (w 0xabc04f82370102 0x262c4c2809701d6 0x23144c0896d123e 0x3f4001801b0132)) (q (w 0x221204bc01f00de 0x6ec0da8445100e 0x217a04cc9cd0ee2 0xf404c808d0376) (w 0x245201ec77b1226 0xb443586d117b6 0x3b84220803d0d3e 0x25c7038e790ef6))) (q (q (w 0x7c00d806f01fa 0x72c044850e8037 0x109c4d780b901d6 0x24a464e841713aa) (w 0x2b445b403d8656 0x12dc24f80f9104a 0x2e40758ae70946 0x105c18489d5084e)) (q (w 0x1be4968921193a 0xc046c4271d8d 0x287204bc01b003e 0x3ac74c82af00e2) (w 0x191c1c983910172 0x1cbc4e681730ee2 0x1c646b89a90656 0x1bc03880ff1459)))) (q (q (q (w 0xc00f801b007a 0x21e2038c097030e 0xe5428e8061030a 0x1c1c5888319071e) (w 0x72c11b85190112 0x142c1e389930bca 0x128c1f782af15ce 0x2e414b89d501d6)) (q (w 0x1c464e84170612 0xf4037813b012e 0xcac00f8003030e 0x72c075403d8036) (w 0x26bc14080b90112 0x18607e832b1252 0x289c0ef81f90e61 0x2e429f808901d6))) (q (q (w 0x1be07e8c9d0502 0x1c61cb86d11381 0xddc04484991d31 0x27344f88a2d012f) (w 0x4ec03886470ee2 0xabc1ab83de8137 0x14fc04480eb0046 0x26c64e82810172)) (q (w 0x3f4030806f0276 0x6c00f8003007a 0x20b405688c6807b 0x128c25b80f9093e) (w 0x2f3a030c0eb15ce 0x120c0408a570fc2 0x25fc14085390112 0x3ac157823700c2)))))) (q (q (q (q (q (w 0x171421389850172 0x327420b830913aa 0x253c48f898b130e 0x61c01e88c51302) (w 0xf600d801f0006 0x208a030c0b30a35 0x137434f808913d2 0x14ac20b8ee302da)) (q (w 0xa44489406f9546 0xa5c25184bd15ce 0x2a8c037806101d6 0x39e409d8c9d1dc6) (w 0x111431682b280df 0x1bc140853f0112 0xc73c8ee1193a 0x24fa00dc03d0036))) (q (q (w 0x16c59a803d802a 0x2a6c48b89370656 0x1be00d801f126a 0x109c49f80ff0395) (w 0x7c02d832b1d8e 0xc00d8917126e 0xe00d8a9b00de 0x4b41ca8027054d)) (q (w 0x5c423a80ea8037 0x16cc2fc84130f8a 0x2d7200fc55f0a2e 0x30ec1f1852b024e) (w 0x221400f8d2b0f96 0x12bc14984f10036 0x259c4968999063e 0x1bfc78889a911ae)))) (q (q (q (w 0x1dc24c401b8d3a 0x6c001401f840e 0x8bc52a83428037 0x286c14c89c1068a) (w 0x1be16882070d9e 0x16ca03bc76b0c35 0x113204dc4a50aea 0xd3c37780b38802)) (q (w 0x316c27c80cd8136 0x1b3c15482a51382 0x5cc3b887b91d1e 0x235c4d4872f139a) (w 0xadc01040df81d6 0x3861a9834f03f6 0xfd404d805d0899 0x1d0c0708c5b0ef2))) (q (q (w 0x4340858301029e 0x1b3c4e084f9072e 0x4cc44280df0326 0x1bfc195812d026e) (w 0x1bc07588d71352 0x334378405d8d3a 0xaa415282e301bf 0xe5c62f8c5b06ea)) (q (w 0x1dc43dc86cf1382 0x64439589cd07ee 0x26a437f832b00ba 0x1a7403780eb11ae) (w 0x266403780eb013e 0x6c34e86ff125a 0x286c70989c08037 0x6c6e8405d8d9e))))) (q (q (q (q (w 0x1be3f582548037 0xf8c070c4f10f95 0x3aa073cd2b0aae 0x64404f80c98192) (w 0x1bc4e680e7024e 0xe4c1ca88850b1a 0x26e446b81870446 0x8cc096843481cf)) (q (w 0x10ac280847707f2 0xfd432a8ba10f6a 0x1ddc3bc89f1155e 0x39c32388bf0ee2) (w 0x26a435b86010a8a 0x322073c9b9095a 0x1a744dc80e7055e 0x37446f1801b0006))) (q (q (w 0x6c36d40c98dfe 0x3874075401b8192 0x6e00d8dd68193 0xc36783fd0011) (w 0x88c24840098036 0x1b6c0018427030e 0x1ba004c0090036 0x1ce200dc7710582)) (q (w 0x24001869d12ce 0x224251826a80df 0x295c29585410bae 0xefc64e84170a36) (w 0xc4cc80e788ae 0x1be34e806f0012 0x74427787c90b99 0x109c06982350c7a)))) (q (q (q (w 0x2422b801700de 0x2600a88190006 0x117426a8a8b17e5 0x18fc2ee406f88a2) (w 0x273475f40d38006 0x3ac323809f0ee2 0x18c442818b072a 0x34c2ac8d2b00d2)) (q (w 0x5a45458c3b0f96 0x24037892d030e 0x27c28440638006 0x9c32380eb0ee2) (w 0x15644e08127072e 0x26e4031847b0da2 0x25ec496806f0daa 0x61c001800902d2))) (q (q (w 0x18e00a8dd10d3a 0x1a62ee854f1639 0x106c26282310a25 0x1a424381b3097e) (w 0x240b4806308ae 0x5440c81870006 0x117c614843e8013 0x9c74c866e80c7)) (q (w 0x2214523812d0cd6 0x1a60c3869d1382 0xc6f18063031a 0xe6a031c55f0012) (w 0x4b422a8ebf0706 0x235c4cc88850826 0x1be34e86ff1352 0x12b421f84ed1381)))))))) (q (q (q (q (q (q (q (w 0x1bc4cc89b3110a 0x378c34e86ff05a6 0x157c004845f00c6 0x37440c38003069a) (w 0x254c66e896a80c7 0xfaa037c91b12ce 0xe0c07540d38012 0x26cc4e0841300a6)) (q (w 0x1a7416989a91332 0x34c6e88de308be 0x18c2c6806f0a2e 0x14e2af80090006) (w 0x1a740348ef51331 0x246f186cf031a 0x155c22983e680c7 0x276402e406982a6))) (q (q (w 0x155421e84970f3a 0x49c20580b70e42 0x1760138383040e 0x1be34c8d090aad) (w 0x1a74320806901c2 0x24029806308be 0x117c614825b0006 0x3afa029cdd10012)) (q (w 0x1dc44e689f1012e 0x24b409683950c8e 0x6c4f3828880c7 0x26e474c809f055e) (w 0x235c4bd892d1332 0x117c70e869d01d6 0x2de2029c0530012 0x3742034c5cf0ba2)))) (q (q (q (w 0x14b4226405380a6 0x25e04d8b7f058a 0x1f2a029c0531031 0x5c22f8ca509f6) (w 0x2de6e880090006 0x5c58984fb039d 0x1a7405b40d3994a 0x12bc149405380a6)) (q (w 0x2de4bd8837063e 0xc9c35e8e1f0495 0x1f1440b873d0ebe 0x12a425282a501d2) (w 0x3a6404f829315aa 0xe5c05b80fb01d6 0x26a41bc86cf1382 0x25ec1958999125a))) (q (q (w 0x386004800300a6 0x1be1bc82db00dd 0x18c44286db0b1a 0x14c00180e11372) (w 0xde45af40638012 0x30443e981d481c3 0x38403140e9802e 0x244a031c0530006)) (q (w 0x1f12088c0630126 0x14ac3da89fb08fe 0x221409683950c6e 0x44e2568913125a) (w 0x16345d0870b1381 0x24b4089806f0abe 0x26e44bd89b31332 0x2402980030222))))) (q (q (q (q (w 0xc02980e100c6 0x24bc0c68e8280c7 0x21b449080630d9e 0x1a6453685a280df) (w 0x14c037854506f2 0x1a04261406f8006 0x3b5c07582070316 0x61c1bc82930112)) (q (w 0x1bc49484ad123a 0x14c004891d1242 0x2e343ad406f8006 0x23444e6843d0f72) (w 0x9c075809f0322 0x2eb403786cf031a 0x14a420585a3024e 0x446029800306f2))) (q (q (w 0x171c23486311a79 0x1df421487e31872 0x213c39b8af907ea 0x1d9c3b482a50242) (w 0x1c1c1aa835706a2 0x3ac11b8a7d06ee 0x25d443a8597004e 0x49c08889711182)) (q (w 0xd3431b85a3175a 0x1bc0318009030e 0x14c00183790c96 0xb6c0ea85248223) (w 0x145a089c74f0b92 0xff408dc113167e 0x4ae1bc86990d9e 0x14c00180090222)))) (q (q (q (w 0x3ac59287fe8223 0x61c43c812d004e 0x1b3c4cd811b072e 0x1a64088899312a6) (w 0x14c001800906f2 0x3ec075402780de 0x161401985da81f7 0x75416d8589087e)) (q (w 0xce1bc83db0d32 0x88c088c2071c3a 0x157c22a411b830e 0x220466281651d7e) (w 0x12b446789a101e2 0x3c60c3809f0526 0x25dc11b82af0e0d 0x3c44ba8cc30b2e))) (q (q (w 0x75413740f1830e 0x16342e482db03a6 0xde434c80f106f2 0x46c07581870446) (w 0x14c36d80090006 0x442078c02700de 0x49c2d1411192a6 0x2c9411b82af04ba)) (q (w 0x44436d411b830e 0x264c4ca811b01d6 0xc037802701e2 0xd2013c0530012) (w 0x14c013806f8d3e 0x13d2013c0630006 0x286c0748503073a 0x233a031c0171822)))))) (q (q (q (q (q (w 0xff2074c1c7050e 0x38401340f18446 0x21ba013c00300a6 0x1b3c095818d13c6) (w 0x245c11b800300a6 0x61c6658009127e 0xa4a088c02700b6 0x14c0888b7706f2)) (q (w 0x332c49a89390006 0x384013805b030e 0x9c54d800300a6 0x221414d8ecc804f) (w 0x27c7308f11036a 0xe5c02e80eb1d32 0x30a42ee86cf1382 0x259c37f845f030e))) (q (q (w 0x2b52029c69d125a 0x3a6404f82af00e2 0x14c4dc8e1d01d6 0x117c34e86ff125a) (w 0x206400480270006 0x17636a802680a7 0x176a038c6d1004d 0x4462be857f08f6)) (q (w 0xc8c0c48a45067d 0x7c4089816505ea 0xde434c81110e9e 0x24038811b81e2) (w 0x61c0018053004e 0x1c6368811a80a7 0xc0c380c301a5 0x8c4029800908be)))) (q (q (q (w 0x14a004c053004e 0x26001800901c2 0x14fc31b40539ba2 0x20dc04c818f008a) (w 0x7c421e812717aa 0x3b8c01a81110eb6 0x9c3bd8ee100de 0xc02980f10012)) (q (w 0x2a6a02ec05d030e 0x1d6a004c05d0012 0x3c464e81110bb2 0x9c001818700a6) (w 0x159c54f40038012 0x9e25b8d868013 0x34541a082eb0449 0x10344cc4053840a))) (q (q (w 0x1934075405d9372 0x174c2e886ba8133 0x152455d8a4e8187 0x1cac4e680430f72) (w 0x154c04040f18aca 0x23c3dc411b8eb2 0x5fc30a8210811f 0x4b61058da48257)) (q (w 0x3742099c15308a5 0x19ac1b04137809e 0xe9a09dcbdf0ade 0x19242568c3d0da6) (w 0x29cc0d78e8082a7 0x5408789b310be 0x39e47718eeb02a6 0x24c34f877b1dc2))))) (q (q (q (q (w 0x54e36c804f0c92 0x5962b286d31cf5 0x241c0ba86d71aa1 0x5a60c386d3009e) (w 0x8bc0f080e506f5 0x1bdc3dc829d012e 0x29bc0448029059a 0x1eb409c88230f66)) (q (w 0x1594078834b16c2 0x110407586d3122a 0x244c00a890d166a 0x241436c890702d2) (w 0x23ec4848bab1206 0x4dc02781531162 0x149c27283dc8053 0x34240a440978a46))) (q (q (w 0x13b40fb81811d02 0x12b405b851f059a 0x3b8c73d837907b2 0x1b5c369804f00de) (w 0x3b8436c80290c92 0xde402e40b7809e 0x27c0378ee1008e 0x1b6402780b701d6)) (q (w 0xf52023c0290d42 0x11c3bd405d8406 0x4dc01a4047809e 0xa60278029008e) (w 0x111c023c1d50575 0x72c21e80eb1652 0x22426f84f3098e 0x146c5af8905121a)))) (q (q (q (w 0xa420b8035002a 0x13c47d8901026e 0x13c0b285b0816f 0xa2072cc9d0a56) (w 0x275a09cc13701c2 0x1ccc37b80eb0616 0x3940b687c500c2 0x39e420b8c9d0b52)) (q (w 0x109c703869f1372 0xaca030c04f1d8e 0xfdc0218367023a 0x14fc74082650e56) (w 0x381c0308649036e 0x24c7758ec7084e 0x61c027869f1cf2 0x4dc09c8c9d016e))) (q (q (w 0xa60278ee10052 0x2f42021c429012d 0x32fc24a81f90bda 0x12143ad40618516) (w 0x100a049c4070896 0xa403d40978562 0x3960ea8dba816f 0x3aa08ec1fd01d5)) (q (w 0x8140754139849e 0x2fe05f80ea82a7 0x3aa0b2c20901d5 0x2ec0754169946a) (w 0x31e14180c68177 0x3aa0b6c29901d5 0xa0c12b41718596 0x5fe12680ea82eb))))))) (q (q (q (q (q (q (w 0x3aa057c0af01d5 0x7fc07540c18182 0x61616480ea8303 0x3aa0c5caa701d5) (w 0x2cb4075418f95fa 0x6de57f80ea8367 0x3aa0e5c28316c9 0x237c07540cf819e)) (q (w 0x75e51f80ea83a3 0x3aa0f0c28314c5 0x1a3407541e394be 0x7de26980ea83eb) (w 0x3aa0fecbf501d5 0x228407541ff942a 0x81627f80ea8407 0x3aa103cc4301d5))) (q (q (w 0x336c07542098fe6 0x88e2c780ea8423 0x1a4a112cd4d01d5 0x391c075422b8506) (w 0x8d614182348467 0x3aa121cbed01d5 0x70c075405980b2 0x4d609a80ea8387)) (q (w 0x60a125c28310cd 0x16b407541838506 0x93e2d080ea849b 0x3aa122c24501d5) (w 0x11bc075400f801e 0x956141878484a3 0x3aa12bc71901d5 0x26f4075425b8ce2)))) (q (q (q (w 0x3e614180f884bb 0x3aa130c2fd01d5 0x298407542658cc2 0x52e141814a84d7) (w 0x3aa0a0c14101d5 0xa0c19a4107820e 0x28605080ea850b 0x3aa148c7a301d5)) (q (w 0xa0c028427d84fa 0x4f609e80ea80a3 0x3aa0f3c1e701d5 0x740754297865a) (w 0x51e0a380ea803b 0x24214cc66301d5 0xd6c07540918506 0x3be07780ea8537))) (q (q (w 0x3aa141c28308f9 0x36c407540b5816a 0x2ae05580ea853b 0x3aa153c2bd01d5) (w 0x2e4075401f803e 0x18e03180ea8173 0x3aa095c12b01d5 0x14c075407d80fa)) (q (w 0x13c014851480a7 0x15bc13f4029816e 0x3ae334813a816f 0x2ec12786f50e39) (w 0x2d40728c3b02ca 0xfd472440b583ca 0xe84167413b8ef2 0xc03d427f8c42))))) (q (q (q (q (w 0xac4577407b8052 0x2640a082328563 0x266005800d02a6 0xa40018c591151) (w 0x3042658dd08283 0x3246e841538282 0x2afa119c15308be 0x2e203ec07d000a)) (q (w 0x8cc03e888f01c2 0x1f603d80290006 0x1f4119c07b0009 0x1f603e80c10996) (w 0xa159c45f1625 0x117c06442bb8052 0x1ec15d8514857b 0xc5408e8244857f))) (q (q (w 0x18cc10380f30fb2 0x30402c82050132 0x54c159405983c6 0x2afa04cc2bf171e) (w 0x18c05c405980b2 0x11e4014800300b2 0x1f404c86cf171e 0x3e40234059857e)) (q (w 0x2b9c25189f50dd2 0x18e20b88a5112e 0x136c25c81cb0e61 0x18c44e82810982) (w 0x1a7420b8c9d0612 0x18e44788971152 0x1b3c4558d3f19b9 0x18c454869d01c2)))) (q (q (q (w 0xa400188911126 0x227203ec07b00b2 0x164031807d0daa 0xa4001889300f6) (w 0x1646e8809080c7 0x3641ac883680fb 0x327404480b10a56 0x1a7415789990a36)) (q (w 0x1f4046881905a6 0x23603180590052 0x175c2e685e10e41 0xfbc3a88c2b02b2) (w 0x16411a801708ae 0x40a02cc0630b22 0x2c9c1b6808705ae 0x2f1c0918431038a))) (q (q (w 0x3d407985830402 0x49407681950e42 0x327454c8b5f0a1a 0x18c3678029082e) (w 0x1b3c16c405980b2 0x166046807d00b2 0x276a03ec23300c5 0x14a40ca80f509d2)) (q (w 0x32747638c2901a6 0x117c34e8967082e 0x21ea02cc07d00b2 0xc24092851b017a) (w 0x1b0c031807d00b2 0x18e18785b080b3 0x14ca03ec30704fd 0x74c1d54087802e)))))) (q (q (q (q (q (w 0x223a046c17d03aa 0x26603d80290006 0x2c601480031125 0x229444e84ad03e5) (w 0xde420640b99132 0x15e02b87ee817b 0x7cc04c81410579 0x2264452889d095a)) (q (w 0x16401480b10006 0x394095881e8163 0xba461d80270dce 0x224c29586af0d56) (w 0x22a41ed88970052 0xf0415a4027914a 0x1efc04489d9155e 0x9c3da85510f8a))) (q (q (w 0x224c064803304be 0x22a45c788970052 0x2264452889d095a 0x1640a080b10132) (w 0x9e01486db0576 0x9c15d80b91125 0x23f2013c0590052 0xce03d802900b6)) (q (w 0x14ac205820f0dfd 0x224291852901ee 0x2e3c26587210c06 0x2660138dd100b2) (w 0x2c603d8005004d 0x375a05ccb8f0c05 0x37c40cb40998132 0x3060f28c570f96)))) (q (q (q (w 0x1f2c27b85e11a41 0x3b62c880c10c06 0xa0c442825914d5 0x24b402c80c101da) (w 0x26401486db0b22 0xd0a060c0270162 0x7e404486031abe 0x30476482870512)) (q (w 0x235c157801b13ce 0x1a7440c84ad125a 0x16404c80290dfe 0x247204cc0b1004e) (w 0x1c1a060c0591026 0x247474580c10b2e 0x3142076c0590052 0x36464240f598c2))) (q (q (w 0x346424580d88207 0x264169411d8112 0x2ec02940999bae 0x2ec609887a80a7) (w 0x26405882ef0996 0x304c0e940b1804e 0x2ee26581ed0176 0x212449b81990529)) (q (w 0x24fc29585350c6e 0x1a6462b4125802a 0x24dc095c3790b46 0xac4413819b052a) (w 0x4943da87c50eb2 0x23f44a28015127e 0x1ec0148917126a 0x35441b9412580b2))))) (q (q (q (q (w 0x165c0f785a28283 0x2b9c465819b01da 0xa448e897b0182 0x49400a82af00b2) (w 0x30604c80270162 0xa1c10b82151b91 0x6c3a389e70056 0x24b446b86a31d92)) (q (w 0x5406084ad15ce 0x9c03d8125055e 0x17f200dc0b10132 0xa540cd848b1cce) (w 0x28e05181968057 0x16449a802b122d 0x257c05d402b8052 0x1ec00d890f01ee))) (q (q (w 0xb1c2fe40c1804e 0x22040cd88cb0916 0x26bc76884410012 0x243c0958015130e) (w 0x24a4014894100f6 0x6c04c805912ee 0x28a00dc0c1004e 0xbbc05d40a382ba)) (q (w 0x21e418b85ba8177 0x264c11b82850336 0x2654157812b002a 0x27c468d833a8183) (w 0x27f43b8834503f2 0x8dc1578df503b6 0x24e406080b0824b 0x26400d89071242)))) (q (q (q (w 0x16403d8029004e 0x9e0cf82dc8037 0x25406c879d0925 0x16448e88250962) (w 0x31640524099855e 0x1ec454888f0d3a 0x29601480030036 0x2d41ca83af05c1)) (q (w 0x1a7415e892d110a 0x6c052819f00b6 0x16e05282330176 0x2e1c431839503b5) (w 0x29644481bb036a 0x29465e84fd103d 0x1c41578db31136 0x224c44c869d18b2))) (q (q (w 0x22a444788a51122 0xc00d805900f6 0x1c1a052c05b0052 0xe544828dcf0262) (w 0xabc4358035002a 0x23f447d802d1ba2 0x24fa058c07b0052 0x4ac49b80fd0056)) (q (w 0x20640d488270962 0x2c402c8029126a 0xae00d805b014a 0x6a478883bb00c1) (w 0x1ddc4f3803f155e 0xabc4e08c5f0ee2 0x1a7449680590dfe 0x6a404c40618da2))))))))) (q (q (q (q (q (q (q (q (w 0x247c07e89270882 0x2c402c891d0256 0xac03080148133 0x2d600d805b014a) (w 0x30600d81a90149 0x844f881f91c15 0x32c09880950ee2 0x21fc4188985072a)) (q (w 0x4940e389fc8197 0xf0a092c237055e 0xe5440e88770962 0x1ec07680cb024a) (w 0x6c095819f055e 0x18404c80b50182 0x16c00d80b10056 0x9c56a402b814a))) (q (q (w 0x3f424582c71da2 0x2504169812b0352 0x16c052802b121e 0x6c02c807b0052) (w 0xde4089401b9532 0xe5c40a855f117a 0x224c44888a91156 0x1640148003113a)) (q (w 0x1a7407d40278d9e 0x1a7462c80268057 0xc0da88a90036 0x36c68040278052) (w 0x9c1058c3b0d32 0x1ec44781ad036a 0x932013c0290006 0x2b6c10181d30432)))) (q (q (q (w 0x132c0f6801f03ee 0x2e3c00d8059054e 0x9c00fc07b111e 0x22aa02dc0290006) (w 0x8dc73083970d9e 0x22a400d869d1b66 0x16c02c88991122 0xc013881f1126)) (q (w 0xac00d40278052 0x1ec44788a9003e 0x2b8a00fc0290006 0xffa015c1270b46) (w 0x1abc1a885b10dde 0xfd43b88b7f079a 0x1da44f882a50552 0x227401583770e0e))) (q (q (w 0x8dc730881f0376 0x2224454869d1b66 0xe5402c8899113e 0xc448889310c6) (w 0x157c216402b8052 0x49c57181f100e2 0xfd46d9823706ee 0x1de434e8c5913e2)) (q (w 0xac5c388070ee2 0x9c4318395003e 0x224403d888f1152 0x16401480031126) (w 0x7e04d80b28007 0x16440d981e50ea1 0x2a2a013cb8f0006 0x2e452482a71aaa))))) (q (q (q (q (w 0x3744013845f16fa 0x79a013c01b0052 0x14d41ca85670262 0x244c482884510d6) (w 0x41c5c788fb120e 0x1ec05781a10336 0xae01980030036 0x184433284d70dc5)) (q (w 0x90c2fd836316fa 0x7b4390801904ca 0x6cc5248751054e 0x164400d805904fa) (w 0x355200ccb8f0006 0x29243908523054e 0x2e3c00c845f16fa 0xa4013802b1ba2))) (q (q (w 0xa440c40198036 0x794051887a804f 0xae0018dd10b22 0x840fc81e50c05) (w 0x20dc1dd8397055a 0x16434e892d1382 0x374400d86cf004e 0xae00c802b0006)) (q (w 0x221407586cf1381 0x6c34e892d1316 0xc0cd802b0067 0xab4257810280b7) (w 0x102c0814061812a 0xab4257828309ee 0x1bfc78880330776 0x6402c80270d3a)))) (q (q (q (w 0x16c0018dd10056 0x1b5400d40199bae 0x66c00140198032 0x51c0298750804f) (w 0xf0a015c0030032 0x8cc0014033855a 0x14c00c812a80a7 0xbbc015405b8006)) (q (w 0xf2015c0530032 0x399c2b283390882 0x24e449b8947104e 0x1b3c02c8029126a) (w 0x16c013801b0032 0xe5c0b540718056 0x16448e897b12fa 0x209422083c880f7))) (q (q (w 0x25648f8927125e 0x26d441c8d5d0065 0x3a6c7364033931a 0xe9441b40999d62) (w 0xe5c04c88151316 0x16403d80950066 0x20bc74489928067 0xcc490896f1336)) (q (w 0x9c0158071002a 0x6c00c86cf00b2 0x6405d402780b6 0xa5401e40038006) (w 0xa448b8935126e 0x52015c01900b2 0x205449740198032 0x3c7c0044033925a)))))) (q (q (q (q (q (w 0x26443898d0fe2 0x20544c583af0295 0x23a403d80330012 0x2acc001802b0032) (w 0x1b3c02d8027031a 0x6c02c802900a6 0x31a001c01b0daa 0x2a6400140098352)) (q (w 0xa00cc36f0007 0xbb4001401b85ce 0xa61d98002804f 0xa015c3b10005) (w 0x94c00140338492 0x14e09c8002807b 0xa02cc4490005 0x584001405b82c6))) (q (q (w 0x1ee0aa800280e3 0xa04ac15f0005 0x544001409982b6 0x2be0ab8002814b) (w 0xa058c3ad0005 0xe1400140b3829a 0x2e61c48002816b 0xa05dc38b0005)) (q (w 0xee400140c1870e 0x3ae1c680028197 0x50a076c019047d 0xbcc00140fb8032) (w 0x40e120800281fb 0xa089c17f0005 0xdf4001412585e2 0x4c612380028257)))) (q (q (q (w 0xa09cc3b70005 0xdfc0014143876a 0x52e0c58002828f 0xa0a6c5470005) (w 0x255c001415196b6 0x556620800282a7 0xa0abc8ef0005 0x1ac40014159834e)) (q (w 0x576673800282b7 0xa0afc1ff0005 0x31940014161995a 0x5ae564800282c7) (w 0xa0bec6250005 0x3664001417f8b16 0x6363b680028317 0xa0cac6770005))) (q (q (w 0x88c00141998cf6 0x69e2cf80028337 0xa0d9c6870005 0x1b2400141c58456) (w 0x72e5348002838f 0xa041c0830005 0x1cd400141d3955a 0x78e136800283b7)) (q (w 0xa0e1c1c30005 0xfc400141e78b2a 0x7be188800283db 0xa09ac1350005) (w 0x60c00141f38496 0x5be0b780028307 0xa0fbc2510005 0x11ac0014105820a))))) (q (q (q (q (w 0x80e139800283ff 0xa102c2550005 0x17c4001420784d2 0x8663e18002842f) (w 0xa111caf70005 0x974001422b863a 0x8d667a80028467 0xa11bc64f0005)) (q (w 0x234c001423f84e2 0x90e44580028483 0xa122c35d0005 0x4bc00142478f6e) (w 0x9263de8002825f 0xa125c3a90005 0xc6c001424d8e76 0x94e181800284a3))) (q (q (w 0xa050c0a10005 0x1b7c001425599a6 0x976148800284b3 0x1aa09ec13d0005) (w 0x6416f406b8032 0x97e14b80028033 0xa00ec01d0005 0x194001426987a6)) (q (w 0x9b64f9800280cb 0xa077c0ef0005 0x2bd4001417b82f6 0x8ee11d800284e3) (w 0xa139c4590005 0x194400140dd81ba 0xe1de800284fb 0x5840dbc1b7001d)))) (q (q (q (w 0x9fe1bc836482c3 0x8de0b1823703a5 0x25c201dc03b0631 0x2fc01d406980d2) (w 0x2d40ad805904c2 0x2fe15081ca8077 0xeaa0adc25302c1 0x72e0958161986e)) (q (w 0x21ac48a8bc91205 0xa0e482802d121a 0x58628881610169 0x2f74279869b023d) (w 0x9241eb8225193a 0x47e12380c10da6 0x1b6c36284f307f5 0x106208fc0c1023e))) (q (q (w 0x1b4464e84f30a72 0xc8409e811f0182 0x359208fc1031ba2 0x39ec73c877b02ae) (w 0x28434f806f1dc6 0x192428f82250e3a 0x92436c83d70c56 0x3041c781f70da6)) (q (w 0x39e42b38b5882af 0x2a8c703877b0292 0xfec1d584df0b8a 0x1b6c00186c5004a) (w 0x55c060811303ee 0x8bc081811f1ba2 0x89627784628007 0x15a434888d70ff5))))))) (q (q (q (q (q (q (w 0x2c2435d869f068e 0xf341e782830186 0x2adc4ec87b1101a 0x110430687e10fbe) (w 0x1dec0a486211cf2 0x2a6c7718e7b1c0e 0x44c2d780030da2 0x55c060838f03ee)) (q (w 0x8bc081811f1ba2 0x50c01583d48007 0xe00180ea8187 0x44c6e8805f00b1) (w 0x3b04482405f8006 0x1dec34f811f80de 0x52c2d78e7b1c0e 0x5b40128165039e))) (q (q (w 0x19409c82770286 0x28404480b902b2 0x4e602f8dd102b6 0x1a7c3bd83cb1cf1) (w 0x614050825d0b5e 0x19c6bc818104c2 0x87c01c849b011a 0x1940ad815903ea)) (q (w 0x9c09c852104d6 0x23602f8dd10006 0x1b6c393869f0059 0x4e4290829d011a) (w 0x28405c8003004e 0xe02f8dd102b6 0x17e14e83d70335 0x251c41388f5126d)))) (q (q (q (w 0x11b41fd408d927e 0x70209cc4f3193a 0x1b3c09c40ef81de 0xa6409e825f00b2) (w 0x4e608980031ba2 0x2ac36b86d501dd 0xe406740ef82ca 0x72c07780cf8536)) (q (w 0x118c11284eb027a 0x4e408980030d9e 0x3be6e880c100a6 0x1974042848d0811) (w 0x93c05585f90cae 0x13cc273813d02ca 0x40c015832507f6 0x35c116402b8226))) (q (q (w 0x2aa44d283690cca 0x13cc1fd8c37080a 0x5c406780c5027a 0xac2df829b0bf6) (w 0xc36786d70022 0x119c6e880c10206 0x4e407780530226 0x16406781348057)) (q (w 0x374401581130256 0x14140e0402b8006 0x50c0b6816500b2 0x94c075852104ca) (w 0x1b5401582570172 0xe0018dd10dae 0xc84015ccb70279 0xa6401540858006))))) (q (q (q (q (w 0x34e2015c003010a 0x18dc400824f0422 0xc042c071027a 0xf0432a40ab9ba2) (w 0x2adc46687eb0112 0x39e42568d7d0882 0x2a6c5518e070ef6 0x93c2e285ed0b5e)) (q (w 0x39e2067c16506e2 0x2a8c703877b181e 0x148c294852b0816 0x374067813d01e6) (w 0x14c001822f024e 0x374436886d30056 0x2240e840ab8156 0x2b0439982a30322))) (q (q (w 0x381c6b086210fc2 0x17142f685af1cf6 0x14c1178371049e 0x1dec1b58e78819f) (w 0x16bc06bce7b1c0e 0x70c39f80250b8a 0x37404280cf027a 0x14c0018147024e)) (q (w 0x2160558dd10056 0x2004127865f03a1 0x2140018071027a 0x3c40c840ab9ba2) (w 0x16bc73d8e791546 0x93c32f81d10112 0xc0a381270386 0x374404286cf0daa)))) (q (q (q (w 0x39f455140cf8156 0x16bc703877b1cf2 0x17840e081070112 0x9439f80f30a52) (w 0xc08980cf02ce 0x1b5436b802b00a6 0xae0558dd1010a 0x14a2042c5651771)) (q (w 0x29407240ab81e6 0x3140eb40a58166 0x31632f81688167 0x81c02f85210169) (w 0x1b6a02fc29d0496 0xeac01485e11472 0x6dc0138151016a 0x2fe05f82a110ba))) (q (q (w 0x33e038805b01c9 0x2fc05286d10381 0x3744015825b00be 0x32dc0fe40ef8006) (w 0x2d9a083c02b0006 0x2d8a089c6db0b86 0x274089803b04ee 0x33c07786db020e)) (q (w 0xc12d80a5017e 0x3744032802b00be 0x1cfc2f080aa8077 0x3744015816d03fa) (w 0x35c77140ab8006 0x2d41d580290b8a 0x24442d5802702a2 0x16bc0528025030a)))))) (q (q (q (q (q (w 0x33c01d802b0156 0xa66e880650006 0x1b3433c84a1053d 0x1b4426c8011091a) (w 0x63405a827b04f2 0x21740c083d5031e 0x360402f80ab013a 0x33c052803b0052)) (q (w 0x460158dd10006 0x39e454d83a3016d 0x3b8c73d8e070ef6 0x29406780250022) (w 0xac02f8003024e 0x466e8803b00ca 0x217401c82270bd1 0x44006816503fa))) (q (q (w 0x7f2008c02b0006 0xa63e484270cb2 0x96c1048cb703d1 0xac6e880110d9e) (w 0x37341e7403b8006 0x2cc1198241011a 0xfec1c784df01e6 0x9c0a885af016a)) (q (w 0x141c7228d81001e 0x17c09380ab0546 0x1b3c01486d504ae 0xc0158dd10022) (w 0xe4062400f8076 0x340b281fd10ba 0xc0158011001e 0x3e34e80a08007)))) (q (q (q (w 0x2e3c064845f02be 0x2e3c0a640118006 0x2e3c008814c804f 0x5fc1a140118006) (w 0x14c081845f16fa 0x460018011171e 0xc008800f1ba9 0xe00e8003004e)) (q (w 0x3e1318b910031 0x460e480e91171 0x37243b885ed0c15 0x10a00cc2af143a) (w 0x3c167401d9676 0x7ec0ec80ec801f 0x1540a787450e9a 0xabc06881df07be))) (q (q (w 0xa60a2828c804f 0x2f1a015c52b0399 0x23c321403b8976 0x2e842af815280a7) (w 0x12b461d808f01ca 0x38b202ac40d09e2 0x942a18129083e 0x1d6411d801d0022)) (q (w 0x1f14018843d024e 0x1ed41078f1b13de 0x139402a852b08e2 0x13c00184ad081a) (w 0x30ec0f5812c8023 0x76092826d0416 0x2664001809f0021 0x374434e82d30dfe))))) (q (q (q (q (w 0x14ac0aa8bf28023 0x221403581d30196 0x262c00c8ecb068a 0x1a7440c88d71352) (w 0x1adc027809f095a 0x37446eb80030dfe 0x13c36d82d30022 0x82c1a140119ba2)) (q (w 0x80401983d480ab 0xcf41a180eb02d6 0x196027881880bf 0x1fc0e9406b9ba2) (w 0x27c37f407f82c6 0x74c0fc834503be 0x23e2046c16305a6 0x76368801d00aa))) (q (q (w 0xe7c1d08213001d 0x1b946ff81170b6e 0x27c15780810fea 0x38c0178026801f) (w 0xabc04f83df157a 0x85c1d18488804f 0xd040fc82010042 0x26a40078027068a)) (q (w 0xabc34e89c111ae 0xf402686010656 0x7437f82d3013e 0x1b44001806b011a) (w 0x3e6988dd10022 0x188c10d842b0901 0x16cc5d786550a02 0x1f143fa80190b6a)))) (q (q (q (w 0x26a44cc811b095a 0xabc04f869d1366 0xc6e880650dfe 0x77a008c2d3001e) (w 0x66157802100fa 0x1f5c344895b0d75 0x129c6fd8215000e 0x20d400c8d250956)) (q (w 0x26a436889c10c42 0x1fd440b89b311ae 0xcac04f80d90d3a 0x374403586ff055e) (w 0xb4c008800f0006 0x33436540079a62 0x1ee400f82a50552 0x8e4146400f8ee2))) (q (q (w 0x4343a3810b03f6 0x1d040fd80288023 0x320a00cc2a90242 0x1f144ec8019069e) (w 0x4341548011003e 0x27340c88e0101c6 0x3c4f3809f001e 0x53c3a084248023)) (q (w 0x154c15482b70242 0x4643788b508033 0x20c00ecef5110a 0x217c02482451aee) (w 0xab4154800f1e22 0x13c40c832b054a 0x1a744e089a911ae 0x1dc439583670d9e)))))))) (q (q (q (q (q (q (w 0x84c06f401f939a 0xa2c013c3070742 0x1ee400f83d1079e 0x1cbc4e681730ee2) (w 0x235c02788190656 0x1b3c34e89c11352 0xbc076828c803f 0x48400c87490002)) (q (w 0x1f2a00cc2a501c6 0x3bd41d3815307c6 0x90a014c9990abe 0x149c0d383410bc2) (w 0x203c562852b068a 0x14da017c68b073e 0x1f9425486b90d12 0x3c04d85b30b62))) (q (q (w 0x1d5c4f3836707ea 0xadc00c87a90ea6 0x1da00cc2a50552 0x37bc05c843d071e) (w 0x149c43d840b007a 0x205c2d8852b1876 0x6406c879d0f8a 0x17c0928029005e)) (q (w 0x7c7008191024e 0x27c325832b0c02 0x235c02788190006 0x1a744e089991352) (w 0x172c4c540198d9e 0x102c03a843d0882 0x2d4429588850a4e 0x235c37786f1089a)))) (q (q (q (w 0x27343dc87711352 0x3bd200fc09f0326 0x266400f8119035a 0x1dc439583671382) (w 0xc04f8193139a 0x16c43d401f90be 0x49c078898b040a 0xaa40088f11003e)) (q (w 0x206419582a5055a 0x26644d488d7009e 0x1a744d986cf1382 0x6422f86411852) (w 0x27c0c98dd1000e 0x9c2db401f8006 0x1ee400f8dff0dca 0x27c1958193139a))) (q (q (w 0x235c02788190006 0x1a744e089991352 0x7e6e880070d9e 0x9e2b2857901f5) (w 0x1a24391810102f1 0x2d446ac80790ee6 0x7fc07d8469060a 0xa609385450086)) (q (w 0x73401f852b0109 0xbe04f84411bde 0x1f2c12281310b7d 0xbc4c582050052) (w 0x4540008031004e 0x1c0438787170e3e 0x117c32082b70de2 0x217c15482ad054a))))) (q (q (q (q (w 0x26a446b89c10022 0x38c001832b1366 0x7fc03687ca8003 0x3bd41d382230ab2) (w 0x37ba013c9990abe 0x102c14686730c0e 0x148c29381f909be 0x1d6401f87f70682)) (q (w 0x20341a282ff0a56 0x1af4562880f102e 0x4345839f004e 0x2664001809f024e) (w 0x117c32089b31382 0x1f2c099801c8003 0xd9c3b882050086 0x3c439589cd1316))) (q (q (w 0x4442f80010322 0x27c19582a50552 0x26644d488d70006 0x117c32089b31382) (w 0xe8c4048ad48003 0x262c21e85cb110a 0x149c205802f1bde 0x266401385b10a56)) (q (w 0x205c3e2879d1382 0x262a00ec09f01b2 0x49c02d819101e2 0x403f87cb003a) (w 0x2df46148641003e 0x270400c845f1366 0x13c34e88191332 0x27c6e880070d9e)))) (q (q (q (w 0x1bfc00386d50006 0x29c78840019a62 0xbec3e587c51456 0x39c03f80d90a56) (w 0x2664157851b193a 0x1a7416982311032 0x3744000804f0006 0x7ca003c00101fe)) (q (w 0xc00b801984da 0x4003821c803b 0x7e22d816e800f 0x26644c58a4f1381) (w 0x32dc0b5836c804f 0x9b40238a3103a6 0x1f1423a8f111042 0xec2958429004e))) (q (q (w 0x26a420b8c9d0e72 0xc34e881911ae 0xa636a86cf009e 0x32c417d865d1679) (w 0x3262014c0290836 0x3c442648a57087a 0x1f143dc847514de 0x20643678027074e)) (q (w 0x105c4d488d7009e 0x1a744c58c9d0a56 0xa422f80d30daa 0x40038dd10006) (w 0x2b419440019a62 0x9e20e84f6800f 0xa612a8bb30181 0x36408e82af01ed)))))) (q (w 0x224014402f8112 0x684063815c8053 0x12b407a40318026 0x1bfc3ce87c51332) (w 0xee0cb802f0d3a 0x374440c80010006 0x3f85a6 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,13020414067),(1,1589294),(2,12215115830),(3,1053962173464846471),(4,68009678128032224507904047),(7,68457777331740951136429091311237480473),(8,1393942232378523644665520583829097869125869593),(10,1925234),(11,14698537099),(12,70729318608399809492598831),(13,12282405043),(14,70730241053711879279689862),(15,129207784562827),(16,2398346971951317434382),(17,123707944271896),(18,1277980),(19,119856566427763),(20,542271540272727659805787160623),(21,3394610786062217854990),(22,123707273224246),(23,1072128616654690166270172078127),(24,7600774714831592800303),(25,15772000427),(26,120408737988662),(29,326708294806634705210833628693176858976303),(30,15771984011),(31,72543814246070961113874547),(32,2892111),(34,1013393482733314071),(35,932351785292611718),(37,106393515609144219029741656),(39,1581239),(40,972856693946925103),(41,534827880072548295773493256206),(43,279807093454690247615644450847),(44,873796743262683250),(45,14698111115),(46,98967590592647),(47,129204898644122),(48,55311935271542442227523601),(49,517287686287239341286995271216470185050184),(52,1657437920154132577),(55,120408738046066),(56,14698111123),(57,4464548965583463874585),(61,14698127515),(67,1080984320984793200),(69,15771689074),(71,1589889421086941198),(72,1058459724100288559),(73,120410416455794),(74,14698143899),(75,37783101309056312618115089),(76,10671579275),(81,120407194738827),(84,87421510361223),(87,10671579283),(88,12953559197),(92,12617859226),(93,103366039781530),(94,66192894990509842601598990),(97,103915124482205),(99,7600707155339020124207),(106,1302583),(108,15975704562301630013454),(109,1646758),(110,16107061360),(112,14698537074),(114,1080970572995838086),(117,11946770586),(124,7674777888648294653999),(126,12282388594),(127,1695759),(130,990911227650875531),(132,80273610948662),(136,1013431426891661426),(143,30242472504923240408244693318156656654),(146,12282388627),(151,139103992635506),(155,1581171),(157,97025595164985119550341217),(159,76169078846690581281251389),(160,594273485251816488272923115567),(166,12282282098),(176,1135031362858074226),(177,12282282131),(185,3481903),(186,1053936882281431087),(187,129207717454018),(189,100616723734642),(190,1135031363327942770),(191,100617327837352),(193,70729318477786623937232943),(196,120408469987442),(197,129207314825355),(202,101167352037490),(204,101167352062066),(206,1139534415481356442),(217,139103388999794),(226,1099006961804787759),(227,120960977100914),(233,12349530259),(234,124804368777350),(237,9297983252155033763954),(238,131956563435655),(240,1017922379651792943),(241,12282028146),(242,14698143891),(243,124805107114118),(244,9298032791750934839410),(246,103366375071858),(247,7158183477945102811250),(248,120960977158258),(249,1053940179675463727),(257,120960977551519),(258,1053962723153567791),(262,626465971271593633750669525106),(268,129205234032779),(276,991347),(277,12281856078),(282,139103993348269),(283,824253301285666963),(286,9335110967619881549938),(287,12282183794),(291,15167807602),(294,100615985389682),(296,100615985348672),(297,12148097178),(300,120409141010571),(307,386577386038335467288713041540026365878298),(308,105563787747392),(310,873798945037435014),(311,124259512238194),(312,14698496147),(313,138550747037810),(314,12322785372643577421855),(318,12349530226),(319,138553633497202),(320,15101190286),(327,66196436950019579625201678),(329,66196436693305054948745230),(348,100949475383917387656323089),(361,16107069552),(363,12685074613),(365,1053963273782313099),(372,711652310518538270),(379,123159866613912),(388,13892739186),(401,134150821666930),(403,14942425704640249831496),(411,2398324453953180459022),(421,37782879903088132489469969),(431,623994626214584615929455706284),(435,3416445),(444,14698569842),(448,819741454112309264),(460,279803768724178321057532600345),(490,98967590600871),(493,12282126450),(498,23878683284364725808521241),(506,3514721),(516,116561924391106),(531,15772442738),(532,119310703411353),(535,34155733468823776118898735),(537,128107802738802),(546,105565331324985),(559,15705333875),(560,4169319980766740209695),(561,8634062630277010899082),(562,113810125045895),(570,130869909614858166656557073),(608,123709622419650),(614,13577312604387052888081),(627,14295916658),(635,119860056178803),(645,121510599205058),(648,124259109585010),(653,1695886),(655,15705055338),(656,98968060395688),(707,120411020378226),(716,8855364983771751915550),(717,14496718962),(721,14698102898),(723,128657491878089),(727,12215107614),(731,2398328957551734079502),(734,2914878327861679611935),(746,8892285520462017511618),(759,113810125045899),(761,7637771781922016583734),(763,1621361843598065704),(775,76473229078270016700874946),(780,1135031363327901810),(787,1058466873409265803),(789,1135031362992357490),(801,12987070839973862924367),(804,15033966688),(830,1139534962686836850),(832,120407999996018),(833,8670956116774357254286),(844,1720455),(883,100617461899378),(895,13825368142),(897,86321931419664),(913,3416349),(915,9298023808193931870364),(933,1058454775425720434),(936,873798942822842502),(957,13825917006),(966,5276061569846257901590),(969,981904029939548275),(972,3481935),(1000,14295441522),(1005,3416427),(1014,37783396483989135304392752),(1024,120406120915058),(1026,12215115806),(1029,1491103),(1034,4612231007314788229180),(1036,12885844032),(1085,100615112966278),(1094,109412398870107956041179215),(1118,9298167939323516395550),(1125,1080987069696835665),(1130,8634058125577939419334),(1141,4612122915974116999197),(1148,76171182131329593450250374),(1254,3383583),(1264,1008925627771396248),(1280,12282380345),(1294,1441214007528063023),(1314,138554908508345),(1319,1585335794821455960),(1320,1288059732078305294),(1325,1771099121151404851214),(1347,15237573604870793191453),(1357,12886392896),(1361,15033876576),(1367,3481969),(1370,129206173802669),(1377,9298154414233064210604),(1382,12282372265),(1395,4464621025927287545903),(1396,129207784038539),(1398,3579082724901046837265),(1425,14094557319),(1427,105565532823704),(1440,3579078226246335963158),(1448,1441220604597829661),(1451,1589876233792323632),(1455,1720527),(1467,8855365002463449587776),(1470,132506319249577),(1474,4612208495364301086808),(1477,34156139369260889183813712),(1485,1695833),(1521,1908937),(1558,15168250022),(1564,1585335794821431325),(1565,1769607),(1600,111225787599529900205940815),(1609,1053962173532463308),(1614,1769679),(1617,7637388946263251812426),(1621,157240564899854),(1630,927828394320977935),(1632,1058469622188712090),(1671,12322906976431257542670),(1676,824246152782291087),(1684,1085496716369961130),(1695,9298140884736309698590),(1704,8855364996965891448886),(1705,7600878300365559554063),(1713,1067476819429982364),(1747,101167351849095),(1768,1491059),(1771,15033327712),(1792,1288072927291629590),(1793,2398328957001978265617),(1795,15704965226),(1803,13578388967448719925321),(1840,2914878330610391531537),(1852,14631223386),(1853,16912924796),(1854,32342344752912628957028366),(1856,12215091228),(1859,1950108668511100942),(1875,1022417731935420554),(1888,37782879876059934434238478),(1891,16107978959),(1905,16107618416),(1914,1134992876058189917),(1928,9664618512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574733 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x9b434182af0051 0xc00b801d010e 0x1e4c092805e803b 0x2d7c7638c9d08be) (w 0x440c803f003a 0x119401d401d9ba2 0x74169819704d2 0x766e880010006)) (q (w 0x1d4404a80af004d 0xa66e88099015e 0x2b0a00ec001003a 0x96422e8627156a) (w 0x79402f87510036 0xbdc06d84088077 0x1a6461d84e50246 0x1b3c01d8da7006e))) (q (q (w 0x374400e8001032e 0xd8c09d83cc8077 0x34a41a0817f068a 0x86403385e1071e) (w 0x13dc68c8ae9007a 0x94402f812504da 0x7400086cf032e 0x13da01fc03b1ba2)) (q (w 0x10e00681970072 0x375c000803b007e 0xfe367801c8077 0x181406c88170d7d) (w 0x26cc57682ad1cc2 0x1a7437f8f111382 0x80c1c7855f1bae 0x28c044806704b2)))) (q (q (q (w 0xcac0cb82510212 0x2b341af4049840a 0x150c1b68b2717c6 0x369c09182f713c2) (w 0x65c02884e50036 0x2c054846303e6 0x4001803f0092 0x6e01d8dd1003a)) (q (w 0x375c37f80611e21 0x94427b8d190816 0xf5416b80ba807f 0x74c5938b7d02ea) (w 0x4c092803102c6 0x40018197007e 0x374401d801b08be 0x400d8043003a))) (q (q (w 0x760ba80b88037 0x9b40758033046d 0xc600085ef0ea2 0xc01885ef0031) (w 0x119400d8dd10002 0x42200cc0010036 0x2bc04a8099004e 0x374400080190656)) (q (w 0x6e22b82708033 0x65a00cc1370031 0x358c30d40098012 0xf410c806704a6) (w 0xc0cb81a9018e 0x40cf80190002 0x5dc00c40278032 0x4c0044027804e))))) (q (q (q (q (w 0x26cc15c898a8013 0x8a478886ff05a6 0x674367802f0f3a 0x21ec0338d1904a2) (w 0x1332009c1970012 0x25ec41b89b90c42 0x1fd411489b31382 0x2c9c0bf402f805e)) (q (w 0x7e45be83430682 0x221415683a30042 0xbc34e8f111382 0x67c0448d190026) (w 0x117c0cb82510012 0x400c80271ba2 0x170402840098006 0x6a400181970bde))) (q (q (w 0x2600480010032 0x14427b8cc10981 0x40cb80190006 0xe40d4800d0016) (w 0x400c8009032e 0x2c9c393801c801b 0x2c1a083430da2 0x340cb8037033e)) (q (w 0x400180091ba2 0x6400081a50032 0x640d580008013 0x600080290012) (w 0x7740724009802a 0x1b3c213812f048e 0xba4217400b8002 0x49c11f400d913a)))) (q (q (q (w 0xc04f80010322 0x7c2009c0010456 0x2d44435401580f6 0x1dc200cc915005a) (w 0x9f200ec86b150e 0x86000842702fa 0x102c2958587126d 0xc13a85b51a1e)) (q (w 0x50455140278002 0x406e800308c2 0xa654d86cf0ef6 0x235c00789cd14a1) (w 0x1a7c2de89a910be 0x2d5c527400f813e 0x244c00889050a6a 0x22c44848845006a))) (q (q (w 0x2a8c7038e7b001e 0x1dec0018001088a 0x16bc0148a9b0012 0x3a02008c6d1001f) (w 0x39ec41b83a3036a 0xd2434f83e51c06 0x21aa014c003008a 0xd401689051d82)) (q (w 0x27c014890d122a 0x2a6c3bd80010006 0x3c00480230022 0x1b3c5bb400f8b5e) (w 0x8ac001809f004e 0x1ee439787990002 0x24e449f8013139a 0x8e00780090023)))))) (q (q (q (q (q (w 0xa2c1a281f90329 0x400182af143a 0x436780dc804f 0x1dc401180270053) (w 0x27c39789cd02e6 0x3c11580030026 0x1b3c45240238002 0x3f40018a01001a)) (q (w 0x224c000800f0456 0x157c00a400d8046 0x293c2d8886f126e 0x21244a285351872) (w 0x400682731272 0x3c00989cd0f72 0x66406181be802b 0xe3c1e68345032a))) (q (q (w 0x78c1ed81db03da 0x400989cd0ee2 0x56007800d002a 0x1a041c788bd00e5) (w 0x218c0ed817b03de 0xba40f188eb07b6 0x9cc07e8a011152 0x224c44e883d0002)) (q (w 0x36007800d002a 0x9bc10282db03a9 0x4001811106f2 0x17141178160802b) (w 0x1104310888d0c1a 0x8c36a89408047 0x9cc0f18015126e 0x8ac07e893f0da2)))) (q (q (q (w 0x1cac3ed800d0002 0x224c004800f0026 0x5cc3b88026802b 0x4c04f872f139a) (w 0x8e000822b0006 0xe8c0f181ef10c5 0x22a43f68027871e 0x228c36882730c42)) (q (w 0x37400a82af0046 0x3c00080030daa 0x354006c00d0012 0x7c2007c00d000a) (w 0x3a00ac0010222 0x884106400b8016 0x53419e80af1d4e 0x34001824d03e6))) (q (q (w 0x2c000800f01fa 0x2bc75386188017 0x9340f9814d067a 0x8400080fd0006) (w 0x2e007800d0016 0x1044616805d03c1 0x19f428882350c1e 0x123c1158003084e)) (q (w 0x106c3a5400d8002 0x7c11a80590a42 0x4213800d0366 0x8ac54d400d8016) (w 0x2004023400f891e 0x235407c849f038e 0x16d42d884a30abe 0x2874551877907ea))))) (q (q (q (q (w 0xc06e82f7001e 0x111464e852b082e 0x4005848f0456 0x1b3c00686d1003f) (w 0x861bc8b22801b 0x3e000800f0015 0xa02017c00101c1 0x37400f82af0f1a)) (q (w 0x8ac048800f088a 0x2c0018001091e 0x324c36a82f6803f 0x1a7c41b80318992) (w 0xc44114033993a 0x1114701801f0066 0x32740018091001e 0xbc000848f0456))) (q (q (w 0xb400e401f8016 0x139c2a180450032 0x7c5af85a709be 0x24464e802f1cf2) (w 0x111400680031cf6 0x4007848f0456 0x123c11585af0016 0x2012006c0010016)) (q (w 0x4005848f0456 0x1b4c005c00d030e 0x1f5415585f6801b 0x320470b83270ca6) (w 0x2abc1cc8069095a 0x38044e687b90e5e 0x2142007c621021e 0x14ac0478643017a)))) (q (q (q (w 0x27c41f800100ae 0x241200cc4ad0006 0x15c01a852b00a6 0x22c40008003095a) (w 0x39ec34f800e803b 0x62007c04f0c92 0x3c43088530c42 0x147c00086d701ba)) (q (w 0x2400680030016 0x3e005804f0ef6 0x3e00786d90015 0x241c016811f10d5) (w 0x24344878621003a 0x354c4818913122a 0x24006804f001e 0x400586d70006))) (q (q (w 0x36005804f0b5e 0x3a040f480b10209 0x2d042858007038a 0x43c64988370d0a) (w 0x188417b8097170a 0x3b8c64e8e7910be 0x192473d802f0d3e 0x1b5c369804f0006)) (q (w 0x1b64004851f1736 0x16bc0058001001a 0x2e2a003c00b009e 0x2e1464986a50946) (w 0x327473c82f70aca 0x243c4838621005e 0x147c0038913122a 0x1b5c36c8b9b0012))))))) (q (q (q (q (q (w 0x34005804f0da6 0x6c01088f8800f 0x1a006c001002e 0x13c002400f81aa) (w 0x16007800b000e 0x9bc045818b00b1 0x1e000842706f2 0x2e000823d0019)) (q (w 0x16da006c4751045 0x166a007ca5b065e 0x6ec00240198002 0x3fc19b800e8037) (w 0x3b8c23082af0ef6 0x17ca007c0031536 0x76000851b0612 0x2b9c6a884b71046))) (q (q (w 0x23f44838913121e 0x1b3c007c003001e 0x8665585a2803f 0x19942af861f00c5) (w 0x1cac1b3843303e2 0x2d42016c9cd0f72 0x3bd41d18c3904ce 0xb4093807b1d02)) (q (w 0x273439187710f72 0x235c4d48e7b0e56 0x8425182a300de 0x27c14984a50952) (w 0x2a6c551877b0b7a 0xde4007801f0006 0x24c21440218002 0x140008021193a)))) (q (q (q (w 0x2212010c001006a 0x27c73e834b0e06 0xb634f80050006 0x14ec2ea843d1945) (w 0x1dec64e84170a56 0x39e473d8565005a 0x3c0028aa31c0e 0x3e004801f0042)) (q (w 0x14481834b0701 0x7400687c4805b 0xb464e852b149e 0xc48289091162) (w 0x159440a83a310d6 0x24344898915120a 0x8400788fd120e 0x362d78009003e))) (q (q (w 0x4115848f0021 0x3c0118028801f 0x532007c009001a 0x4600080fd0312) (w 0x293c22085650055 0x7649c893f126e 0xc8c1e6813f10f5 0xd14522820b03ce)) (q (w 0x18ac0a6823f0fa2 0x3f400286e7067a 0x9cc008801d0002 0x27343b887b9001e) (w 0x8ac0048013013e 0x3e0018001001a 0x1b3c452859915cd 0x4115848f1152))))) (q (q (q (q (w 0x9c40a40138006 0x4400982731a7e 0x3c449889d1152 0x1b44006c001001a) (w 0x4600d800c801f 0x6400a805b03a9 0x429f827f1876 0x4e007800d000a)) (q (w 0x1dec76081b11d01 0x32f47038e791cf6 0xc29f8c9d0022 0x3c0068009000a) (w 0x5f2007c5af0026 0x1b44293814d0bc2 0x3f4002853f067a 0x36006800f0002))) (q (q (w 0x82c3a8400f9016 0x53411f8099015e 0x36000800d001e 0x6e4002400f8da6) (w 0xa3c3bd4011801a 0x1a640ea805b0c92 0x3c027837904fe 0xc65e8007040a)) (q (w 0x3436b80111196 0x10468740078002 0x39ec3bd8e790c86 0x13c00080dd0c92) (w 0x2428f8007001e 0x232c0018cbd001a 0x68c00686d70022 0x752003c00d000a)))) (q (q (w 0x1640c1826f00e2 0x2c59180010006 0x1c00b800106f2 0x16bc7438e788007) (w 0x14ac324804b0f8a 0x37428d8c9d0112 0x940018011009e 0x6bc0038001001a)) (q (w 0x3436b8005001a 0x6f400680050346 0xfb4000c005001a 0x61f480008007) (w 0x80030a51 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h59 h75 h80 h95 h107 h111 h115 h119 h124 h125
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u128 := (R u127 (R (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) u125 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574733 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3856,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u115 Z952 115),(R u98 Z1736 98),Z2700⟩,⟨⟨Z281,Z3957,Z281,Z281⟩,Z1126,(R u98 Z1937 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z483 u2 2),Z4037,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u18 Z1293 18),(R u34 Z2128 34),Z3378⟩,⟨⟨(R u80 Z712 80),Z4125,(R u80 Z712 80),(R u80 Z712 80)⟩,Z1490,Z2358,Z3633⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3900,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z998 82),(R u34 Z1801 34),Z2755⟩,⟨⟨Z323,Z3974,Z323,Z323⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2010 u111 111) u119 119),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R u80 Z609 80),Z4056,(R u80 Z609 80),(R u80 Z609 80)⟩,(R u82 Z1329 82),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3451⟩,⟨⟨(R u80 Z808 80),Z4145,(R u80 Z808 80),(R u80 Z808 80)⟩,Z1515,Z2378,Z3703⟩⟩,⟨⟨⟨Z146,Z3921,Z146,Z146⟩,Z1051,Z1866,Z2794⟩,⟨⟨Z346,Z3993,Z346,Z346⟩,Z1210,Z2043,(R u128 Z3214 128)⟩,⟨⟨Z640,Z4075,Z640,Z640⟩,(R (R (R Z1392 u75 75) u95 95) u123 123),(R u107 Z2258 107),Z3498⟩,⟨⟨(R u80 Z827 80),(R Z4167 u124 124),(R u80 Z827 80),(R u80 Z827 80)⟩,Z1546,(R u128 (R u80 Z2480 80) 128),Z3762⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3939,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1082 18),Z1900,Z2904⟩,⟨⟨(R u1 Z415 1),Z4019,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1235,Z2070,Z3319⟩,⟨⟨Z663,Z4097,Z663,Z663⟩,Z1426,Z2330,Z3582⟩,⟨(R u18 Z898 18),(R u34 (R u1 Z1663 1) 34),(R u115 Z2636 115),Z3809⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3866,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u115 Z962 115),(R u98 (R Z1745 u66 66) 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z300,Z3961,Z300,Z300⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z1948 98),Z2971⟩,⟨⟨(R Z511 u66 66),Z4042,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u18 Z1302 18),(R u34 Z2137 34),Z3412⟩,⟨⟨Z735,Z4130,Z735,Z735⟩,(R (R Z1497 u95 95) u125 125),Z2363,Z3641⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3904,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1011 82),(R u34 Z1811 34),Z2767⟩,⟨⟨Z331,(R Z3979 u124 124),Z331,Z331⟩,Z1187,Z2016,(R u59 Z3075 59)⟩,⟨⟨Z619,Z4061,Z619,Z619⟩,Z1337,(R (R (R u107 (R Z2222 u75 75) 107) u111 111) u123 123),Z3460⟩,⟨⟨(R u80 Z812 80),(R Z4149 u124 124),(R u80 Z812 80),(R u80 Z812 80)⟩,Z1527,Z2435,Z3730⟩⟩,⟨⟨⟨Z184,Z3925,Z184,Z184⟩,Z1058,Z1877,Z2805⟩,⟨⟨Z353,Z4002,Z353,Z353⟩,Z1214,Z2047,(R u128 Z3218 128)⟩,⟨⟨Z647,Z4079,Z647,Z647⟩,Z1400,(R (R Z2299 u47 47) u61 61),Z3517⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1627 u16 16) u31 31),(R u115 Z2525 115),Z3767⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3943,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1093 18),Z1905,(R u59 Z2915 59)⟩,⟨⟨(R u1 Z423 1),Z4024,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1264,(R u107 Z2094 107),Z3324⟩,⟨⟨Z669,Z4101,Z669,Z669⟩,(R Z1443 u124 124),Z2335,Z3595⟩,⟨(R u82 Z903 82),(R u98 (R u65 Z1689 65) 98),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z971 18),(R u115 Z1778 115),Z2733⟩,⟨⟨Z308,Z3965,Z308,Z308⟩,Z1158,(R (R Z1979 u47 47) u55 55),Z2989⟩,⟨⟨Z524,Z4047,Z524,Z524⟩,(R u18 Z1308 18),(R u98 Z2151 98),Z3422⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z4134,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,Z1501,Z2368,Z3661⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3913,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1025,(R u98 Z1827 98),Z2779⟩,⟨⟨Z335,Z3983,Z335,Z335⟩,Z1192,Z2021,Z3085⟩,⟨⟨Z628,Z4065,Z628,Z628⟩,(R u59 Z1351 59),Z2240,Z3465⟩,⟨⟨(R u80 Z816 80),Z4159,(R u80 Z816 80),(R u80 Z816 80)⟩,Z1532,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3739⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3930,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1065,Z1886,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R Z377 u16 16),Z4010,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1218,Z2054,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z652,Z4085,Z652,Z652⟩,Z1407,Z2320,Z3536⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3793⟩⟩,⟨⟨⟨Z247,Z3947,Z247,Z247⟩,(R u82 Z1107 82),(R u34 Z1916 34),(R u59 Z2928 59)⟩,⟨⟨(R u65 Z449 65),Z4029,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1273,(R u107 Z2103 107),Z3331⟩,⟨⟨Z688,Z4106,Z688,Z688⟩,Z1455,Z2341,Z3614⟩,⟨(R u82 Z910 82),(R u34 Z1719 34),Z2665,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z983 18),(R u107 Z1790 107),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z315,Z3969,Z315,Z315⟩,(R (R Z1177 u95 95) u119 119),Z1997,(R Z3015 u124 124)⟩,⟨⟨Z581,Z4051,Z581,Z581⟩,(R u82 Z1322 82),(R u98 Z2158 98),Z3439⟩,⟨⟨(R u80 Z804 80),(R Z4139 u124 124),(R u80 Z804 80),(R u80 Z804 80)⟩,Z1507,Z2374,Z3684⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3917,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1039,(R u98 Z1839 98),Z2787⟩,⟨⟨Z342,Z3987,Z342,Z342⟩,Z1199,Z2039,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z633,Z4070,Z633,Z633⟩,Z1369,(R u107 Z2250 107),Z3491⟩,⟨⟨(R u80 Z820 80),(R Z4163 u124 124),(R u80 Z820 80),(R u80 Z820 80)⟩,Z1536,(R u128 Z2473 128),Z3758⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3935,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1074,Z1893,(R u128 Z2900 128)⟩,⟨⟨Z389,(R Z4014 u124 124),Z389,Z389⟩,Z1226,Z2061,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z657,Z4093,Z657,Z657⟩,Z1418,(R (R Z2326 u111 111) u125 125),Z3543⟩,⟨(R u18 Z890 18),(R u128 (R u80 Z1648 80) 128),(R u98 (R u82 Z2586 82) 98),Z3801⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3952,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1114 82),(R u34 Z1923 34),Z2948⟩,⟨⟨Z459,Z4033,Z459,Z459⟩,Z1282,Z2117,Z3341⟩,⟨⟨(R Z697 u16 16),Z4111,(R Z697 u16 16),(R Z697 u16 16)⟩,(R Z1472 u61 61),Z2345,Z3618⟩,⟨Z917,(R u34 (R Z1729 u2 2) 34),(R u115 Z2679 115),Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3857,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u115 Z953 115),(R u98 Z1737 98),Z2707⟩,⟨⟨Z287,Z3958,Z287,Z287⟩,Z1129,(R u98 Z1938 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z491,Z4038,Z491,Z491⟩,(R u18 Z1296 18),(R u34 Z2131 34),Z3382⟩,⟨⟨(R u80 Z713 80),Z4126,(R u80 Z713 80),(R u80 Z713 80)⟩,(R Z1494 u95 95),Z2359,Z3635⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3901,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z1000 82),(R u34 Z1802 34),Z2756⟩,⟨⟨Z328,Z3976,Z328,Z328⟩,Z1182,Z2011,(R u59 (R (R Z3042 u43 43) u51 51) 59)⟩,⟨⟨(R u80 Z610 80),Z4057,(R u80 Z610 80),(R u80 Z610 80)⟩,(R u82 Z1331 82),(R (R (R u107 (R Z2219 u75 75) 107) u111 111) u123 123),Z3452⟩,⟨⟨(R u80 Z809 80),Z4146,(R u80 Z809 80),(R u80 Z809 80)⟩,Z1516,Z2379,Z3704⟩⟩,⟨⟨⟨Z147,Z3922,Z147,Z147⟩,Z1052,Z1868,Z2795⟩,⟨⟨Z347,Z3994,Z347,Z347⟩,Z1211,Z2044,(R u128 Z3215 128)⟩,⟨⟨Z643,Z4076,Z643,Z643⟩,(R (R (R Z1393 u75 75) u95 95) u123 123),(R Z2275 u124 124),Z3500⟩,⟨(R u80 Z828 80),Z1552,(R u128 (R u80 Z2481 80) 128),Z3763⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3940,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1083 18),Z1901,(R u128 Z2905 128)⟩,⟨⟨(R u1 Z417 1),Z4020,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1242,(R Z2088 u43 43),Z3321⟩,⟨⟨Z664,Z4098,Z664,Z664⟩,Z1428,Z2331,Z3589⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1666 1) 34),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u115 Z963 115),Z1746,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z304,Z3962,Z304,Z304⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z1950 98),Z2972⟩,⟨⟨Z513,Z4043,Z513,Z513⟩,(R u18 Z1303 18),Z2140,Z3415⟩,⟨⟨(R (R Z745 u16 16) u31 31),(R Z4131 u124 124),(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,(R Z1498 u125 125),Z2364,Z3642⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3906,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1012 82),(R u34 Z1813 34),Z2768⟩,⟨⟨Z332,Z3980,Z332,Z332⟩,Z1189,Z2017,(R u59 Z3079 59)⟩,⟨⟨Z620,Z4062,Z620,Z620⟩,Z1341,Z2223,Z3462⟩,⟨⟨(R u80 Z813 80),(R Z4150 u124 124),(R u80 Z813 80),(R u80 Z813 80)⟩,Z1528,Z2446,Z3733⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3926,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1059,Z1880,Z2859⟩,⟨⟨Z356,Z4004,Z356,Z356⟩,Z1215,Z2051,(R u128 Z3219 128)⟩,⟨⟨Z648,Z4080,Z648,Z648⟩,Z1401,(R (R Z2300 u47 47) u61 61),Z3521⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1628 u31 31) u64 64),Z2539,Z3771⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3944,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1094 18),(R u34 Z1906 34),(R u59 Z2916 59)⟩,⟨⟨(R u1 Z424 1),Z4025,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1265,Z2096,Z3325⟩,⟨⟨Z670,Z4102,Z670,Z670⟩,(R Z1445 u124 124),Z2336,Z3596⟩,⟨(R u82 Z906 82),(R u98 (R u65 Z1692 65) 98),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z972 18),(R u115 (R u107 Z1780 107) 115),Z2736⟩,⟨⟨Z309,Z3966,Z309,Z309⟩,Z1161,(R (R Z1982 u47 47) u55 55),Z2997⟩,⟨⟨Z529,(R Z4048 u124 124),Z529,Z529⟩,Z1311,(R u98 Z2152 98),Z3424⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z4136,(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,Z1502,Z2369,Z3670⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3914,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1027,(R u98 Z1828 98),Z2781⟩,⟨⟨Z336,Z3984,Z336,Z336⟩,Z1196,Z2025,Z3091⟩,⟨⟨Z630,Z4066,Z630,Z630⟩,(R u59 Z1356 59),Z2241,Z3467⟩,⟨⟨(R u80 Z817 80),(R Z4160 u124 124),(R u80 Z817 80),(R u80 Z817 80)⟩,Z1533,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3741⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3931,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1069,Z1887,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R Z378 u16 16),Z4011,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1222,Z2055,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z653,Z4086,Z653,Z653⟩,Z1411,(R (R Z2323 u111 111) u125 125),Z3538⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1632 u16 16) u64 64),(R u34 (R u18 Z2561 18) 34),Z3794⟩⟩,⟨⟨⟨Z249,Z3948,Z249,Z249⟩,(R u82 Z1108 82),(R u34 Z1917 34),(R Z2937 u61 61)⟩,⟨⟨(R u65 Z450 65),Z4030,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1274,(R u107 Z2106 107),Z3335⟩,⟨⟨Z689,Z4107,Z689,Z689⟩,(R (R Z1469 u31 31) u61 61),Z2342,Z3615⟩,⟨(R u82 Z912 82),(R u34 Z1720 34),Z2666,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3895,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z985 18),(R u115 Z1791 115),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z318,Z3971,Z318,Z318⟩,(R Z1178 u119 119),(R (R Z2005 u111 111) u119 119),(R Z3017 u124 124)⟩,⟨⟨(R Z591 u16 16),Z4052,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u82 Z1323 82),(R u98 Z2160 98),Z3441⟩,⟨⟨(R u80 Z805 80),Z4140,(R u80 Z805 80),(R u80 Z805 80)⟩,Z1509,Z2375,Z3686⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3918,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1043,(R u98 Z1841 98),Z2788⟩,⟨⟨Z343,Z3988,Z343,Z343⟩,Z1200,Z2040,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z634,Z4071,Z634,Z634⟩,(R (R Z1389 u95 95) u123 123),(R u107 Z2253 107),Z3493⟩,⟨⟨(R u80 Z821 80),Z4164,(R u80 Z821 80),(R u80 Z821 80)⟩,Z1540,(R u80 Z2474 80),Z3759⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3936,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1075,Z1894,Z2901⟩,⟨⟨Z402,Z4016,Z402,Z402⟩,Z1227,Z2062,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z658,Z4094,Z658,Z658⟩,Z1421,(R Z2327 u125 125),Z3553⟩,⟨(R u18 Z891 18),(R u128 (R u80 Z1651 80) 128),(R u98 (R u82 Z2587 82) 98),Z3803⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3953,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1115 82),(R u34 Z1924 34),Z2958⟩,⟨⟨Z460,Z4034,Z460,Z460⟩,Z1286,(R u34 Z2119 34),Z3351⟩,⟨⟨(R u80 Z700 80),(R Z4112 u124 124),(R u80 Z700 80),(R u80 Z700 80)⟩,(R (R Z1473 u31 31) u61 61),Z2354,Z3619⟩,⟨(R Z941 u51 51),(R u98 Z1731 98),(R u115 Z2680 115),Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3860,(R u1 Z10 1),(R u1 Z10 1)⟩,Z960,(R u98 Z1739 98),Z2710⟩,⟨⟨(R Z294 u66 66),(R Z3959 u124 124),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1132,(R u98 Z1942 98),Z2965⟩,⟨⟨(R Z509 u66 66),Z4040,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1297 18),(R u34 Z2132 34),Z3395⟩,⟨⟨Z722,Z4128,Z722,Z722⟩,(R (R Z1495 u95 95) u125 125),Z2361,Z3637⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3902,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1007 82),(R u34 Z1803 34),Z2757⟩,⟨⟨Z329,Z3977,Z329,Z329⟩,Z1184,Z2013,(R u59 Z3073 59)⟩,⟨⟨(R Z615 u75 75),Z4058,(R Z615 u75 75),(R Z615 u75 75)⟩,(R u82 Z1332 82),(R (R u107 (R Z2220 u75 75) 107) u123 123),Z3456⟩,⟨⟨(R u80 Z810 80),Z4147,(R u80 Z810 80),(R u80 Z810 80)⟩,Z1519,Z2380,Z3706⟩⟩,⟨⟨⟨Z148,Z3923,Z148,Z148⟩,Z1053,Z1874,Z2800⟩,⟨⟨Z348,Z3997,Z348,Z348⟩,Z1212,Z2045,(R u128 Z3216 128)⟩,⟨⟨Z645,(R Z4077 u124 124),Z645,Z645⟩,Z1394,Z2276,Z3505⟩,⟨(R u80 Z829 80),Z1606,Z2488,Z3764⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3941,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1087 18),Z1903,(R Z2908 u119 119)⟩,⟨⟨(R u1 Z420 1),Z4021,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1259,(R u107 Z2091 107),Z3322⟩,⟨⟨Z665,(R Z4099 u124 124),Z665,Z665⟩,Z1432,Z2332,Z3591⟩,⟨(R u82 Z901 82),(R u34 (R u1 Z1668 1) 34),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,Z964,(R (R Z1770 u43 43) u51 51),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z305,Z3963,Z305,Z305⟩,(R (R Z1155 u31 31) u55 55),Z1955,Z2977⟩,⟨⟨Z517,Z4045,Z517,Z517⟩,(R u18 Z1305 18),(R u98 Z2145 98),Z3417⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4132,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,(R (R Z1499 u95 95) u125 125),Z2365,Z3644⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3908,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1021,(R u34 Z1815 34),Z2776⟩,⟨⟨Z333,Z3981,Z333,Z333⟩,Z1190,Z2019,(R u59 Z3080 59)⟩,⟨⟨Z621,(R Z4063 u124 124),Z621,Z621⟩,(R u59 Z1345 59),Z2235,Z3463⟩,⟨⟨(R u80 Z814 80),Z4152,(R u80 Z814 80),(R u80 Z814 80)⟩,Z1529,(R (R Z2456 u47 47) u64 64),Z3735⟩⟩,⟨⟨⟨Z194,Z3927,Z194,Z194⟩,Z1063,Z1881,Z2878⟩,⟨⟨Z365,Z4008,Z365,Z365⟩,Z1216,Z2052,(R Z3228 u125 125)⟩,⟨⟨Z650,Z4083,Z650,Z650⟩,Z1404,(R (R Z2302 u47 47) u61 61),Z3524⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u34 (R u18 Z2551 18) 34),Z3773⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3945,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1095 18),(R u34 Z1910 34),Z2922⟩,⟨⟨(R u1 Z426 1),Z4026,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1268,Z2100,Z3327⟩,⟨⟨Z671,Z4104,Z671,Z671⟩,(R Z1446 u124 124),Z2338,Z3602⟩,⟨(R u82 Z907 82),(R u98 (R u65 Z1694 65) 98),Z2647,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z974 18),(R u107 Z1781 107),Z2745⟩,⟨⟨Z310,Z3967,Z310,Z310⟩,Z1167,(R (R Z1983 u47 47) u55 55),Z2998⟩,⟨⟨(R Z536 u43 43),Z4049,(R Z536 u43 43),(R Z536 u43 43)⟩,(R u82 Z1316 82),(R u98 Z2154 98),Z3427⟩,⟨⟨(R u80 Z752 80),Z4137,(R u80 Z752 80),(R u80 Z752 80)⟩,Z1503,Z2370,Z3680⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3915,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1032,(R u98 Z1836 98),Z2782⟩,⟨⟨Z340,Z3985,Z340,Z340⟩,Z1197,Z2028,(R Z3097 u64 64)⟩,⟨⟨Z631,Z4067,Z631,Z631⟩,(R u59 Z1357 59),Z2242,Z3488⟩,⟨⟨(R u80 Z818 80),Z4161,(R u80 Z818 80),(R u80 Z818 80)⟩,Z1534,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3745⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3932,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1070,Z1888,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R Z379 u16 16),Z4012,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1223,Z2056,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z654,Z4088,Z654,Z654⟩,Z1412,(R Z2324 u111 111),Z3540⟩,⟨(R u82 (R u65 Z866 65) 82),(R u128 Z1645 128),(R u98 (R u82 Z2577 82) 98),Z3799⟩⟩,⟨⟨⟨Z261,Z3949,Z261,Z261⟩,(R u82 Z1109 82),(R u34 Z1918 34),Z2946⟩,⟨⟨(R u65 Z452 65),Z4031,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1277,Z2109,Z3337⟩,⟨⟨(R Z694 u16 16),Z4109,(R Z694 u16 16),(R Z694 u16 16)⟩,(R (R Z1470 u31 31) u61 61),Z2343,Z3616⟩,⟨(R u82 Z914 82),(R u34 Z1723 34),(R Z2670 u51 51),Z3832⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3896,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z986 18),(R u115 (R u107 Z1792 107) 115),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z319,Z3972,Z319,Z319⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2008 u111 111) u119 119),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨(R u80 Z604 80),Z4053,(R u80 Z604 80),(R u80 Z604 80)⟩,(R u82 Z1325 82),(R u98 Z2163 98),Z3445⟩,⟨⟨(R u80 Z806 80),Z4143,(R u80 Z806 80),(R u80 Z806 80)⟩,Z1510,Z2376,Z3688⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3919,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1044,Z1852,Z2789⟩,⟨⟨Z344,Z3991,Z344,Z344⟩,Z1201,Z2041,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z637,Z4072,Z637,Z637⟩,(R (R (R Z1390 u75 75) u95 95) u123 123),(R u107 Z2254 107),Z3495⟩,⟨⟨(R u80 Z822 80),(R Z4165 u124 124),(R u80 Z822 80),(R u80 Z822 80)⟩,Z1542,(R u128 (R u80 Z2477 80) 128),Z3760⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3937,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1076,Z1898,(R u128 Z2902 128)⟩,⟨⟨Z406,Z4017,Z406,Z406⟩,Z1228,Z2063,Z3317⟩,⟨⟨Z659,Z4095,Z659,Z659⟩,Z1423,(R (R Z2328 u111 111) u125 125),Z3560⟩,⟨(R u18 Z894 18),(R u128 (R u80 Z1652 80) 128),(R u115 Z2623 115),Z3806⟩⟩,⟨⟨⟨Z275,Z3954,Z275,Z275⟩,(R u82 Z1120 82),(R u98 Z1932 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z480 u2 2),Z4035,(R Z480 u2 2),(R Z480 u2 2)⟩,Z1288,(R u34 Z2125 34),Z3372⟩,⟨⟨(R u80 Z701 80),Z4113,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1478,Z2356,Z3620⟩,⟨Z948,(R u98 Z1732 98),(R u115 Z2683 115),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3861,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u115 Z961 115),(R u98 Z1740 98),Z2719⟩,⟨⟨(R Z296 u66 66),Z3960,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z1943 98),Z2966⟩,⟨⟨(R Z510 u66 66),Z4041,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1299 18),(R u34 Z2135 34),Z3399⟩,⟨⟨Z724,Z4129,Z724,Z724⟩,(R (R Z1496 u95 95) u125 125),Z2362,Z3639⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3903,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1009 82),(R u34 Z1810 34),Z2762⟩,⟨⟨Z330,Z3978,Z330,Z330⟩,Z1186,Z2014,(R u59 Z3074 59)⟩,⟨⟨Z618,Z4060,Z618,Z618⟩,(R u82 Z1334 82),(R (R (R u107 (R Z2221 u75 75) 107) u111 111) u123 123),Z3458⟩,⟨⟨(R u80 Z811 80),Z4148,(R u80 Z811 80),(R u80 Z811 80)⟩,Z1525,Z2381,Z3710⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3924,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1057,Z1875,Z2804⟩,⟨⟨Z349,Z3998,Z349,Z349⟩,Z1213,Z2046,(R u128 Z3217 128)⟩,⟨⟨Z646,Z4078,Z646,Z646⟩,Z1395,(R (R Z2297 u47 47) u61 61),Z3506⟩,⟨(R u18 (R u1 Z833 1) 18),Z1617,(R Z2512 u51 51),Z3765⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3942,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1088 18),Z1904,Z2912⟩,⟨⟨(R u1 Z421 1),Z4022,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1262,(R u107 Z2093 107),Z3323⟩,⟨⟨Z666,(R Z4100 u124 124),Z666,Z666⟩,Z1437,Z2333,Z3594⟩,⟨(R u82 Z902 82),(R u34 (R u1 Z1669 1) 34),(R (R u115 Z2644 115) u123 123),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,(R u107 Z1777 107),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z307,Z3964,Z307,Z307⟩,Z1156,Z1958,Z2978⟩,⟨⟨Z518,Z4046,Z518,Z518⟩,(R u18 Z1306 18),(R u98 Z2148 98),Z3418⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z4133,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,Z1500,Z2367,Z3651⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3909,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,(R u98 Z1826 98),Z2778⟩,⟨⟨Z334,Z3982,Z334,Z334⟩,Z1191,Z2020,(R u59 Z3081 59)⟩,⟨⟨Z622,Z4064,Z622,Z622⟩,(R u59 Z1350 59),Z2236,Z3464⟩,⟨⟨(R u80 Z815 80),Z4158,(R u80 Z815 80),(R u80 Z815 80)⟩,Z1530,(R (R Z2457 u16 16) u47 47),Z3738⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3928,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1064,Z1882,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z366,Z4009,Z366,Z366⟩,Z1217,Z2053,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z651,Z4084,Z651,Z651⟩,Z1406,Z2311,Z3525⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3774⟩⟩,⟨⟨⟨Z244,Z3946,Z244,Z244⟩,(R u82 Z1103 82),(R u34 Z1912 34),(R u59 Z2927 59)⟩,⟨⟨(R u65 Z440 65),Z4027,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1271,(R u107 Z2102 107),Z3328⟩,⟨⟨Z676,Z4105,Z676,Z676⟩,Z1447,Z2339,Z3613⟩,⟨(R u82 Z909 82),(R u98 (R u65 Z1695 65) 98),Z2664,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z981 18),(R u115 (R u107 Z1789 107) 115),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z314,Z3968,Z314,Z314⟩,(R Z1176 u95 95),(R (R Z1984 u47 47) u55 55),Z3001⟩,⟨⟨Z565,Z4050,Z565,Z565⟩,(R u82 Z1319 82),(R u98 Z2157 98),Z3428⟩,⟨⟨(R (R (R Z776 u75 75) u95 95) u111 111),Z4138,(R (R (R Z776 u75 75) u95 95) u111 111),(R (R (R Z776 u75 75) u95 95) u111 111)⟩,Z1504,Z2371,Z3682⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3916 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1038,(R u98 Z1837 98),Z2783⟩,⟨⟨Z341,Z3986,Z341,Z341⟩,Z1198,Z2031,Z3177⟩,⟨⟨Z632,Z4069,Z632,Z632⟩,(R u59 Z1361 59),(R Z2247 u43 43),Z3489⟩,⟨⟨(R u80 Z819 80),Z4162,(R u80 Z819 80),(R u80 Z819 80)⟩,Z1535,(R (R Z2461 u16 16) u64 64),Z3756⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3933,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1072,Z1892,(R u128 Z2896 128)⟩,⟨⟨Z386,(R Z4013 u124 124),Z386,Z386⟩,Z1224,Z2059,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z656,Z4090,Z656,Z656⟩,Z1413,(R (R Z2325 u111 111) u125 125),Z3542⟩,⟨(R u18 Z887 18),(R u128 Z1647 128),(R u98 (R u82 Z2583 82) 98),Z3800⟩⟩,⟨⟨⟨Z262,Z3951,Z262,Z262⟩,(R u82 Z1113 82),(R u34 Z1922 34),Z2947⟩,⟨⟨(R Z455 u75 75),(R Z4032 u124 124),(R Z455 u75 75),(R Z455 u75 75)⟩,Z1280,Z2115,Z3339⟩,⟨⟨(R Z695 u16 16),Z4110,(R Z695 u16 16),(R Z695 u16 16)⟩,(R (R Z1471 u31 31) u61 61),Z2344,Z3617⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1724 34),(R Z2671 u51 51),Z3833⟩⟩⟩,⟨⟨⟨⟨Z88,Z3897,Z88,Z88⟩,(R u82 Z997 82),Z1799,Z2753⟩,⟨⟨Z320,Z3973,Z320,Z320⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2009 u111 111) u119 119),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z607,Z4055,Z607,Z607⟩,(R u82 Z1328 82),(R u107 Z2198 107),Z3447⟩,⟨⟨(R u80 Z807 80),Z4144,(R u80 Z807 80),(R u80 Z807 80)⟩,Z1513,Z2377,Z3697⟩⟩,⟨⟨⟨Z141,Z3920,Z141,Z141⟩,Z1048,Z1854,Z2793⟩,⟨⟨Z345,Z3992,Z345,Z345⟩,Z1202,Z2042,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z638,Z4074,Z638,Z638⟩,(R (R Z1391 u75 75) u123 123),(R u107 Z2256 107),Z3496⟩,⟨⟨(R u80 Z826 80),Z4166,(R u80 Z826 80),(R u80 Z826 80)⟩,Z1545,(R u128 Z2478 128),Z3761⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3938 u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1081 18),Z1899,(R u128 Z2903 128)⟩,⟨⟨(R u1 Z408 1),Z4018,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1234,Z2064,Z3318⟩,⟨⟨Z660,Z4096,Z660,Z660⟩,Z1425,Z2329,Z3568⟩,⟨(R u18 Z896 18),Z1659,(R u115 Z2630 115),Z3808⟩⟩,⟨⟨⟨Z276,Z3956,Z276,Z276⟩,(R u82 Z1121 82),(R u98 Z1936 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z481 u2 2),Z4036,(R Z481 u2 2),(R Z481 u2 2)⟩,(R u18 Z1290 18),(R u34 Z2126 34),Z3375⟩,⟨⟨(R u80 Z709 80),Z4124,(R u80 Z709 80),(R u80 Z709 80)⟩,Z1481,Z2357,Z3632⟩,⟨(R u115 Z950 115),(R u98 Z1735 98),(R Z2699 u124 124),Z3855⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
