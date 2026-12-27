import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2577099 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 127008023060679) (lf 3408193) (lf 9518817198302440800262)) (node (lf 120409073885339) (lf 1089990970954113218) (lf 3383707) (lf 120409073885339)) (node (lf 12416589993) (lf 53332555800657) (lf 1597603) (lf 12416589993)) (node (lf 1396146674501730326) (lf 1666395641519816754) (lf 15705071722) (lf 1396146674501730326))) (node (node (lf 2080514055) (lf 50033081278475) (lf 3359063) (lf 2080514055)) (node (lf 53328528793629) (lf 1540279456911474758) (lf 102264782405656) (lf 53328528793629)) (node (lf 7315365933) (lf 1941733) (lf 11677466670) (lf 7315365933)) (node (lf 66524816023577) (lf 1693419988130267192) (lf 128657222615126) (lf 66524816023577))) (node (node (lf 99516339658901) (lf 15906480331) (lf 3514795) (lf 99516339658901)) (node (lf 352291) (lf 53332287348761) (lf 113260167282716) (lf 352291)) (node (lf 1450033) (lf 13282128667113555558440) (lf 12214796342) (lf 1450033)) (node (lf 68723570860061) (lf 3547567) (lf 15704342629) (lf 68723570860061))) (node (node (lf 118209782210711) (lf 14027448525) (lf 3539315) (lf 118209782210711)) (node (lf 30239724216359) (lf 120960977617098) (lf 10603986974) (lf 30239724216359)) (node (lf 133602945179827) (lf 1067481769849749676) (lf 1597504) (lf 133602945179827)) (node (lf 1663171) (lf 3309863) (lf 1663171) (lf 1663171)))) (node (node (node (lf 4764917767) (lf 5436416071) (lf 3547567) (lf 4764917767)) (node (lf 85837127663781805736280084) (lf 6241853525) (lf 100065222246416) (lf 85837127663781805736280084)) (node (lf 129204361732267) (lf 1859683) (lf 14631067738) (lf 129204361732267)) (node (lf 101167352037526) (lf 134156727894194) (lf 119860592590926) (lf 101167352037526))) (node (node (lf 3154370571) (lf 129207314784459) (lf 3539287) (lf 3154370571)) (node (lf 53328528793617) (lf 1540278906820018198) (lf 117657945423896) (lf 53328528793617)) (node (lf 1433647) (lf 7047274535) (lf 102266795671606) (lf 1433647)) (node (lf 1414163272302936090) (lf 1711436585663037532) (lf 126458467762266) (lf 1414163272302936090))) (node (node (lf 30238650343447) (lf 5302214727) (lf 3342691) (lf 30238650343447)) (node (lf 1466531) (lf 66526963769417) (lf 126454307012636) (lf 1466531)) (node (lf 35737416605713) (lf 7315742795) (lf 113262180548666) (lf 35737416605713)) (node (lf 68723570745373) (lf 3391773) (lf 1015909) (lf 68723570745373))) (node (node (lf 84628054252200188107210760) (lf 14027432081) (lf 3408249) (lf 84628054252200188107210760)) (node (lf 127005875364007) (lf 1810525) (lf 128653464518686) (lf 127005875364007)) (node (lf 1089973376486105250) (lf 843855) (lf 827456) (lf 1089973376486105250)) (node (lf 11953940565911115726914) (lf 3359031) (lf 11953940565911115726914) (lf 11953940565911115726914)))) (node (node (node (lf 221195) (lf 7047159881) (lf 3293509) (lf 221195)) (node (lf 1302559) (lf 14564368595) (lf 113259361976336) (lf 1302559)) (node (lf 1053937981860438178) (lf 8929260084949279064226) (lf 15436374118) (lf 1053937981860438178)) (node (lf 66524279136309) (lf 68727597867123) (lf 126457662455886) (lf 66524279136309))) (node (node (lf 5301985311) (lf 1679437) (lf 3490139) (lf 5301985311)) (node (lf 53330676293649) (lf 118761685926086) (lf 128653061865496) (lf 53330676293649)) (node (lf 401455) (lf 127558852821190) (lf 113261912113206) (lf 401455)) (node (lf 102816283967642) (lf 3162371) (lf 827488) (lf 102816283967642))) (node (node (lf 47832446984211) (lf 114363102478534) (lf 3244397) (lf 47832446984211)) (node (lf 1417379) (lf 119311374647496) (lf 10940039198) (lf 1417379)) (node (lf 97318524493969) (lf 129758144315562) (lf 12483076154) (lf 97318524493969)) (node (lf 1441187618913386528) (lf 3490079) (lf 15436054630) (lf 1441187618913386528))) (node (node (lf 32437673631771) (lf 63228026216531) (lf 3539321) (lf 32437673631771)) (node (lf 3288670247) (lf 53332555816989) (lf 12214255651) (lf 3288670247)) (node (lf 12416622771) (lf 1941737) (lf 1015872) (lf 12416622771)) (node (lf 1745097) (lf 3522871) (lf 1745097) (lf 1745097)))) (node (node (node (lf 5033385995) (lf 13490512009) (lf 3342667) (lf 5033385995)) (node (lf 10738720918) (lf 16443449557) (lf 9664692240) (lf 10738720918)) (node (lf 3288703019) (lf 893029) (lf 983075) (lf 3288703019)) (node (lf 66524279136297) (lf 134706483601589) (lf 13825441870) (lf 66524279136297))) (node (node (lf 1812111379) (lf 7315529805) (lf 3375457) (lf 1812111379)) (node (lf 88521223381137) (lf 1777753) (lf 10940022812) (lf 88521223381137)) (node (lf 96768768688294) (lf 127008761233574) (lf 12214640694) (lf 96768768688294)) (node (lf 35738222026781) (lf 3326211) (lf 983136) (lf 35738222026781))) (node (node (lf 47832446984199) (lf 1712209) (lf 3359091) (lf 47832446984199)) (node (lf 1876141) (lf 1558296054712647706) (lf 13087522846) (lf 1876141)) (node (lf 1466419) (lf 13429720636300764741676) (lf 133053390143546) (lf 1466419)) (node (lf 614467) (lf 3227941) (lf 16241361010) (lf 614467))) (node (node (lf 50031738740763) (lf 120410953392339) (lf 3391869) (lf 50031738740763)) (node (lf 7046897705) (lf 68725987057693) (lf 524323) (lf 7046897705)) (node (lf 16443220149) (lf 129757943038128) (lf 1597536) (lf 16443220149)) (node (lf 47834058006599) (lf 3506491) (lf 47834058006599) (lf 47834058006599))))) (node (node (node (node (lf 1589410) (lf 127008023109831) (lf 3440961) (lf 1589410)) (node (lf 120409073901723) (lf 5973385299) (lf 85771570872336) (lf 120409073901723)) (node (lf 12416524425) (lf 1585320401323098144) (lf 13825064995) (lf 12416524425)) (node (lf 1396146124410372118) (lf 1666395641519685682) (lf 16241942642) (lf 1396146124410372118))) (node (node (lf 3154370577) (lf 99740291179273090748661770) (lf 3408215) (lf 3154370577)) (node (lf 35736342749209) (lf 12617969311018801217558) (lf 10201071640) (lf 35736342749209)) (node (lf 11879686315) (lf 2007269) (lf 13087653934) (lf 11879686315)) (node (lf 101716906541208) (lf 1693419988130136120) (lf 14362312790) (lf 101716906541208))) (node (node (lf 117108525703317) (lf 14832771277) (lf 3539297) (lf 117108525703317)) (node (lf 811043) (lf 66526426882121) (lf 119857237147676) (lf 811043)) (node (lf 35737416622125) (lf 15638257833) (lf 12214829110) (lf 35737416622125)) (node (lf 68723839311925) (lf 3383707) (lf 15705350250) (lf 68723839311925))) (node (node (lf 117659959279767) (lf 14027448521) (lf 3309941) (lf 117659959279767)) (node (lf 56628540153895) (lf 120960977617050) (lf 10604027934) (lf 56628540153895)) (node (lf 133603213631667) (lf 876647) (lf 13825065024) (lf 133603213631667)) (node (lf 1728707) (lf 3244331) (lf 1728707) (lf 1728707)))) (node (node (node (lf 110511187435657) (lf 5973352521) (lf 3178821) (lf 110511187435657)) (node (lf 85837127663781805736280076) (lf 7852466261) (lf 102264245534736) (lf 85837127663781805736280076)) (node (lf 129205167038635) (lf 106993846205060452603936802) (lf 786467) (lf 129205167038635)) (node (lf 100617260679318) (lf 134156727763122) (lf 13825212494) (lf 100617260679318))) (node (node (lf 5301854219) (lf 129207314800843) (lf 3359067) (lf 5301854219)) (node (lf 53330676293663) (lf 119311441748167) (lf 10201333784) (lf 53330676293663)) (node (lf 26941189349415) (lf 6913024071) (lf 12214337590) (lf 26941189349415)) (node (lf 1414162721943142426) (lf 1711436585663037500) (lf 128657491050586) (lf 1414162721943142426))) (node (node (lf 47832447000599) (lf 647243) (lf 3211625) (lf 47832447000599)) (node (lf 1859747) (lf 66526963769369) (lf 10469965852) (lf 1859747)) (node (lf 35737416572945) (lf 7315742763) (lf 117660227125306) (lf 35737416572945)) (node (lf 35738222010417) (lf 3359007) (lf 1876092) (lf 35738222010417))) (node (node (lf 7969714099905612644488) (lf 14027399313) (lf 3424633) (lf 7969714099905612644488)) (node (lf 819750800968704162) (lf 53332555817045) (lf 10604183582) (lf 819750800968704162)) (node (lf 7852171315) (lf 843823) (lf 15435874368) (lf 7852171315)) (node (lf 1646787) (lf 3408183) (lf 1646787) (lf 1646787)))) (node (node (node (lf 352267) (lf 14027399367) (lf 3342661) (lf 352267)) (node (lf 2080595991) (lf 14832804051) (lf 119856431841296) (lf 2080595991)) (node (lf 1053944578930204834) (lf 8929278099347788546210) (lf 15704342563) (lf 1053944578930204834)) (node (lf 35737953558569) (lf 66528306159669) (lf 128656685744206) (lf 35737953558569))) (node (node (lf 1187857) (lf 5436448843) (lf 3539291) (lf 1187857)) (node (lf 88521357631641) (lf 118761685926038) (lf 10201530392) (lf 88521357631641)) (node (lf 3154468903) (lf 127558852821158) (lf 117659958689846) (lf 3154468903)) (node (lf 1548349) (lf 3187075) (lf 1876064) (lf 1548349))) (node (node (lf 30238650327047) (lf 13960339658) (lf 3309933) (lf 30238650327047)) (node (lf 1482915) (lf 119311240331416) (lf 100066161770526) (lf 1482915)) (node (lf 11879702697) (lf 129207784521898) (lf 15369453626) (lf 11879702697)) (node (lf 1441187618644951072) (lf 3522847) (lf 133056611369066) (lf 1441187618644951072))) (node (node (lf 50031738724379) (lf 63228026183699) (lf 3187075) (lf 50031738724379)) (node (lf 7046766631) (lf 68725718605853) (lf 12215148598) (lf 7046766631)) (node (lf 12685058227) (lf 1941713) (lf 13826023502) (lf 12685058227)) (node (lf 1876181) (lf 3359035) (lf 1876181) (lf 1876181)))) (node (node (node (lf 5033517067) (lf 14564335817) (lf 3162451) (lf 5033517067)) (node (lf 10671571094) (lf 14832803989) (lf 86871619387416) (lf 10671571094)) (node (lf 7315234859) (lf 958565) (lf 1335416) (lf 7315234859)) (node (lf 66524279136281) (lf 134705476960436) (lf 14362083414) (lf 66524279136281))) (node (node (lf 1812127763) (lf 5436448781) (lf 3408225) (lf 1812127763)) (node (lf 88521290514576) (lf 53332287348821) (lf 102265050841116) (lf 88521290514576)) (node (lf 11812593834) (lf 1908841) (lf 15369420854) (lf 11812593834)) (node (lf 68723839311931) (lf 3350935) (lf 1015904) (lf 68723839311931))) (node (node (lf 100615985504407) (lf 53331750412365) (lf 3391859) (lf 100615985504407)) (node (lf 1876149) (lf 1558296054712582170) (lf 113260301500446) (lf 1876149)) (node (lf 63225878470707) (lf 15906726093) (lf 12483231802) (lf 63225878470707)) (node (lf 680003) (lf 3309861) (lf 1015928) (lf 680003))) (node (node (lf 85232590957988797898440714) (lf 133605092925651) (lf 3416479) (lf 85232590957988797898440714)) (node (lf 11879653543) (lf 105180088500219139439820828) (lf 1335360) (lf 11879653543)) (node (lf 1499191) (lf 1990771) (lf 1876163) (lf 1499191)) (node (lf 98531217785703672605851654) (lf 3522875) (lf 98531217785703672605851654) (lf 98531217785703672605851654))))) (node (node (node (node (lf 319495) (lf 963883583378350274) (lf 3506497) (lf 319495)) (node (lf 102265185861787) (lf 6241820755) (lf 86871082516496) (lf 102265185861787)) (node (lf 1400875) (lf 1585320401323032608) (lf 13825761358) (lf 1400875)) (node (lf 101717107957911) (lf 1666395090623021106) (lf 1597560) (lf 101717107957911))) (node (node (lf 5301854225) (lf 120410416455883) (lf 3424599) (lf 5301854225)) (node (lf 53328528793625) (lf 1540279456911474710) (lf 13087473688) (lf 53328528793625)) (node (lf 15906218155) (lf 1892455) (lf 119858445107246) (lf 15906218155)) (node (lf 1414163272303001642) (lf 1693419987324829752) (lf 14630518874) (lf 1414163272303001642))) (node (node (lf 1237015) (lf 1695823) (lf 3162467) (lf 1237015)) (node (lf 1368227) (lf 66526426882073) (lf 10469769244) (lf 1368227)) (node (lf 35737416622121) (lf 1049465172316979368) (lf 12482773050) (lf 35737416622121)) (node (lf 68723839311917) (lf 3522841) (lf 983141) (lf 68723839311917))) (node (node (lf 1253401) (lf 114912858284177) (lf 3252619) (lf 1253401)) (node (lf 88859811084653856798556166) (lf 120960977551514) (lf 15369224222) (lf 88859811084653856798556166)) (node (lf 837769598330101922) (lf 876623) (lf 14630469696) (lf 837769598330101922)) (node (lf 1859779) (lf 3309867) (lf 1859779) (lf 1859779)))) (node (node (node (lf 109962438246537) (lf 7047094345) (lf 3227973) (lf 109962438246537)) (node (lf 8117288054694580748428) (lf 5973385237) (lf 9664200720) (lf 8117288054694580748428)) (node (lf 129205167055019) (lf 133606435250403) (lf 1335392) (lf 129205167055019)) (node (lf 1515577) (lf 133605831098546) (lf 13825253454) (lf 1515577))) (node (node (lf 3154370567) (lf 981897982156300482) (lf 3391835) (lf 3154370567)) (node (lf 53330676293661) (lf 119311441649815) (lf 15369175064) (lf 53330676293661)) (node (lf 3288719399) (lf 6913024039) (lf 12214362166) (lf 3288719399)) (node (lf 103366643826842) (lf 1711436585662906428) (lf 14630715482) (lf 103366643826842))) (node (node (lf 30238650327059) (lf 647239) (lf 3309929) (lf 30238650327059)) (node (lf 10773348927599370633250) (lf 119311441764505) (lf 10469998620) (lf 10773348927599370633250)) (node (lf 11215841098488869093392) (lf 129758144512202) (lf 119859250413626) (lf 11215841098488869093392)) (node (lf 1441187618913452080) (lf 3408159) (lf 133056342933606) (lf 1441187618913452080))) (node (node (lf 7969822190145161576596) (lf 1728595) (lf 3449251) (lf 7969822190145161576596)) (node (lf 1035927981128999074) (lf 53332555817037) (lf 10604216350) (lf 1035927981128999074)) (node (lf 4094107701) (lf 647215) (lf 15704342592) (lf 4094107701)) (node (lf 1745091) (lf 3424567) (lf 1745091) (lf 1745091)))) (node (node (node (lf 614411) (lf 14564270279) (lf 3342663) (lf 614411)) (node (lf 1288047087694594070) (lf 16443416787) (lf 9664462864) (lf 1288047087694594070)) (node (lf 1053944579064422562) (lf 827491) (lf 15704809578) (lf 1053944579064422562)) (node (lf 35737953558553) (lf 112434528969722038816768052) (lf 133054732320846) (lf 35737953558553))) (node (node (lf 936845490254913676) (lf 7315497035) (lf 3244381) (lf 936845490254913676)) (node (lf 88521357631633) (lf 118761685827734) (lf 10201563160) (lf 88521357631633)) (node (lf 385067) (lf 1044962122311188646) (lf 119858981978166) (lf 385067)) (node (lf 35738222026805) (lf 3227907) (lf 15435874400) (lf 35738222026805))) (node (node (lf 47830836371463) (lf 13960339654) (lf 3285391) (lf 47830836371463)) (node (lf 1417385) (lf 1794139) (lf 102265185058846) (lf 1417385)) (node (lf 11879702673) (lf 1941613) (lf 126456320278586) (lf 11879702673)) (node (lf 1597507) (lf 3178789) (lf 15704457322) (lf 1597507))) (node (node (lf 32437673615379) (lf 102157552558725185994768402) (lf 3219847) (lf 32437673615379)) (node (lf 3825606697) (lf 68725987057749) (lf 12482723875) (lf 3825606697)) (node (lf 16443154611) (lf 1941681) (lf 14362894422) (lf 16443154611)) (node (lf 1026937276964864194) (lf 3391803) (lf 1026937276964864194) (lf 1026937276964864194)))) (node (node (node (lf 95118293082253) (lf 15638143177) (lf 3277139) (lf 95118293082253)) (node (lf 1318945) (lf 1761367) (lf 10939990040) (lf 1318945)) (node (lf 3288702989) (lf 1876195) (lf 1015843) (lf 3288702989)) (node (lf 66524816023605) (lf 66528305946681) (lf 15369683030) (lf 66524816023605))) (node (node (lf 5570256915) (lf 7315628109) (lf 3440993) (lf 5570256915)) (node (lf 1335331) (lf 53332287348809) (lf 10469507100) (lf 1335331)) (node (lf 11812593830) (lf 66527500755017) (lf 126456051843126) (lf 11812593830)) (node (lf 68723570860085) (lf 3449251) (lf 15435874405) (lf 68723570860085))) (node (node (lf 118208171548823) (lf 53331750412361) (lf 3424627) (lf 118208171548823)) (node (lf 1026919682631073954) (lf 1558295504352788506) (lf 117658348077086) (lf 1026919682631073954)) (node (lf 63225610002451) (lf 15906726061) (lf 12483264570) (lf 63225610002451)) (node (lf 811075) (lf 3326245) (lf 811075) (lf 811075))) (node (node (lf 102815008792731) (lf 133605361377491) (lf 3506557) (lf 102815008792731)) (node (lf 11342766217) (lf 121510733455517) (lf 1597475) (lf 11342766217)) (node (lf 1396146674501828646) (lf 64329148424243) (lf 15435874371) (lf 1396146674501828646)) (node (lf 118211393167559) (lf 3350935) (lf 118211393167559) (lf 118211393167559))))) (node (node (node (node (lf 2617434119) (lf 1035945575462789314) (lf 3522881) (lf 2617434119)) (node (lf 51131384569877) (lf 7852433491) (lf 10939924496) (lf 51131384569877)) (node (lf 90068884478223274941366282) (lf 1585320401054597152) (lf 14362632278) (lf 90068884478223274941366282)) (node (lf 101167352135846) (lf 134156727894226) (lf 1597564) (lf 101167352135846))) (node (node (lf 5301985297) (lf 129206509478091) (lf 3490135) (lf 5301985297)) (node (lf 35736342749201) (lf 1540279456911376406) (lf 113259898847256) (lf 35736342749201)) (node (lf 15906250925) (lf 57731273482279) (lf 11677728814) (lf 15906250925)) (node (lf 1414163272303001626) (lf 68727329235005) (lf 15369715802) (lf 1414163272303001626))) (node (node (lf 17044108140563) (lf 663631) (lf 3309923) (lf 17044108140563)) (node (lf 1400995) (lf 66526963769429) (lf 15369207836) (lf 1400995)) (node (lf 35737416622097) (lf 1925227) (lf 13087752250) (lf 35737416622097)) (node (lf 68723839311901) (lf 3244315) (lf 1876088) (lf 68723839311901))) (node (node (lf 84628054252200188107210772) (lf 14027448465) (lf 3375481) (lf 84628054252200188107210772)) (node (lf 127005338443943) (lf 120410617757850) (lf 126454441230366) (lf 127005338443943)) (node (lf 1089971177462849698) (lf 876591) (lf 786496) (lf 1089971177462849698)) (node (lf 630857) (lf 3211569) (lf 630857) (lf 630857)))) (node (node (node (lf 109962438312073) (lf 5436416009) (lf 3260741) (lf 109962438312073)) (node (lf 8117414157133615939732) (lf 6241820693) (lf 13087408144) (lf 8117414157133615939732)) (node (lf 837765199746654370) (lf 8634112179769926238370) (lf 15435874339) (lf 837765199746654370)) (node (lf 35737953558581) (lf 2007157) (lf 15369617486) (lf 35737953558581))) (node (node (lf 5301854215) (lf 1053962173263995074) (lf 3440987) (lf 5301854215)) (node (lf 53330676293657) (lf 118211661586583) (lf 126454038577176) (lf 53330676293657)) (node (lf 3288719399) (lf 128108608413863) (lf 13087719478) (lf 3288719399)) (node (lf 103366643761306) (lf 1711436585126035516) (lf 14630748250) (lf 103366643761306))) (node (node (lf 47830836371475) (lf 114363102478534) (lf 3342697) (lf 47830836371475)) (node (lf 1384611) (lf 119311441666201) (lf 10603487262) (lf 1384611)) (node (lf 11879702701) (lf 129758144512170) (lf 12483035194) (lf 11879702701)) (node (lf 1441187618913452064) (lf 3440927) (lf 15436021862) (lf 1441187618913452064))) (node (node (lf 1269787) (lf 63228026200147) (lf 3506553) (lf 1269787)) (node (lf 1384489) (lf 68725987057755) (lf 11678277678) (lf 1384489)) (node (lf 3825639445) (lf 1648375744579616814) (lf 983104) (lf 3825639445)) (node (lf 1679561) (lf 3506487) (lf 1679561) (lf 1679561)))) (node (node (node (lf 2885902347) (lf 15638012103) (lf 3162443) (lf 2885902347)) (node (lf 10738720922) (lf 14832836821) (lf 9664659472) (lf 10738720922)) (node (lf 1417261) (lf 860261) (lf 16241680498) (lf 1417261)) (node (lf 66524816023607) (lf 112434676543674628493180980) (lf 13825409102) (lf 66524816023607))) (node (node (lf 936845490254913672) (lf 6241787981) (lf 3318163) (lf 936845490254913672)) (node (lf 88521357598865) (lf 118211594469526) (lf 86871887822876) (lf 88521357598865)) (node (lf 385063) (lf 127558852591782) (lf 12214599734) (lf 385063)) (node (lf 35738222026797) (lf 3293443) (lf 15704342624) (lf 35738222026797))) (node (node (lf 47832447049751) (lf 13893189830) (lf 3309935) (lf 47832447049751)) (node (lf 1876137) (lf 1558296054712647754) (lf 10603724830) (lf 1876137)) (node (lf 11879686289) (lf 68726792478765) (lf 128655343566906) (lf 11879686289)) (node (lf 581699) (lf 3195173) (lf 15704490090) (lf 581699))) (node (node (lf 32437673615371) (lf 102158438020455122562727954) (lf 3375485) (lf 32437673615371)) (node (lf 7046832169) (lf 68725987057741) (lf 12483584058) (lf 7046832169)) (node (lf 16443187381) (lf 1908913) (lf 14631329882) (lf 16443187381)) (node (lf 1630279) (lf 3440955) (lf 1630279) (lf 1630279)))) (node (node (node (lf 2080514059) (lf 1663051) (lf 3342675) (lf 2080514059)) (node (lf 35736342749213) (lf 48934106587159) (lf 100065759117336) (lf 35736342749213)) (node (lf 7315267629) (lf 1908965) (lf 1335420) (lf 7315267629)) (node (lf 66524816023593) (lf 1693419988130267224) (lf 126458199326806) (lf 66524816023593))) (node (node (lf 5570453523) (lf 14027432139) (lf 3490145) (lf 5570453523)) (node (lf 319523) (lf 66526963769431) (lf 13087506460) (lf 319523)) (node (lf 11745444006) (lf 66527500754985) (lf 128655075131446) (lf 11745444006)) (node (lf 68723570860077) (lf 3514795) (lf 15436914790) (lf 68723570860077))) (node (node (lf 118209782161559) (lf 53331750412305) (lf 3506547) (lf 118209782161559)) (node (lf 1368103) (lf 120410684874907) (lf 119857371365406) (lf 1368103)) (node (lf 102816619602099) (lf 15906480301) (lf 548928) (lf 102816619602099)) (node (lf 1630403) (lf 3162407) (lf 1630403) (lf 1630403))) (node (node (lf 120407194837147) (lf 981902380739748034) (lf 3539325) (lf 120407194837147)) (node (lf 15637749927) (lf 121510733389981) (lf 1335363) (lf 15637749927)) (node (lf 1396146674501828630) (lf 1666395641519816786) (lf 15436636262) (lf 1396146674501828630)) (node (lf 127007486189767) (lf 3375425) (lf 127007486189767) (lf 127007486189767))))))
set_option maxRecDepth 65536 in
private def p2577099 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94a2eec21b03e9 0x12041e545df84b2 0x2542f0c3ff0797 0x12be16584ae8bc7) (w 0x101a2f2c0790129 0x12bc2da44078782 0x11b423544af8b9e 0xcc22f4c4030bcf)) (q (w 0xb3c0fa45eb861a 0x17b6236843c859f 0xe8c183846b88d6 0x17c61e584388bdf) (w 0xfca2f9c48108cd 0x10dc1ed43f38902 0x7a42fac0cd0822 0x17ce2f983e88bef))) (q (q (w 0x95a2fcc22b05c1 0x9f417045fb83ee 0x177611f85dc8bfb 0xefc23745ff84aa) (w 0xf4e1e083d28c03 0x4fa301c105069d 0x96412a4605821a 0x182602b85e48c0f)) (q (w 0x12522ffc5ff04ad 0xa053c0ab014e 0x65c0be460b8192 0x7360dd81cc8c1b) (w 0x592307c1770735 0xfcc1ff461182e2 0x6ec0e781a50c27 0x119420646158156)))) (q (q (q (w 0xbee17d81e9086a 0x10ea206c0e90665 0xa21ac47908f6 0x11da30bc5750a0e) (w 0x110421f43c38786 0xfb230cc405087f 0x11ec20043bd877a 0x120421543ed88f2)) (q (w 0xfe230dc4390857 0x11ec1fa461d877e 0x10c230fc3cd07eb 0x13dc001461d8c3a) (w 0x142400144f78a8e 0x10ac23b45098aee 0x147c2c380028c43 0x158427d80028c47))) (q (q (w 0x14342bc800289f7 0x1896101824e8a1b 0xb82167c2cd059d 0xfa2313c1e103c6) (w 0x17cc0c043e98902 0x180630083a28c53 0xffa315c5e90745 0x5640d3462d87d2)) (q (w 0x18c61df83ee8c5f 0x1092319c3d10302 0x18de1e7863588da 0x12042104639854e) (w 0x18ee1de83ce8843 0x13ce29784f30005 0x62a300c601084d 0xafc2a0463d81d2))))) (q (q (q (q (w 0x10e2299c5370a66 0x11ec23c463f8842 0xefe1df83d088f3 0x14dc2b381970b71) (w 0x167428380dc87a3 0x167620581e88a0f 0x147e2e5851f01b9 0xeee06683bb07b9)) (q (w 0x5be0f4816f0be9 0xf7618e83230711 0x62a2fac61903a1 0xada320c0c50192) (w 0x4f2321c1df03c6 0x11ec216464581d2 0x952323c423085b 0x77c10346498406))) (q (q (w 0x192e0748336840f 0x136a326c0e9027d 0x1332327c4e706d2 0x158a328c1bb0372) (w 0x1486290865386da 0x19560ef81e50671 0x13be27785230005 0x148e32186410005)) (q (w 0x14162b985050005 0x190618e8323070d 0xd7e130835f06f1 0x149c32bc3670b6d) (w 0x16ec17985a48a4f 0x51c0e94659898a 0x1176236845c828f 0x120422c446d87ee)))) (q (q (q (w 0xeb41f681ce8903 0x116c23d83ea8cb7 0xf0e1e184588cbb 0x17ea1b0c32106c1) (w 0x184c0d34459843e 0x11cc1d845fb839e 0x198616583a28cbf 0x116a331c39109d5)) (q (w 0x65c2b6445b88f6 0x198c27646658baa 0xecc1d880008cc7 0xece1c883828763) (w 0x199e0c085f30749 0x12ca089c1230225 0x6a20cac195032e 0x98c0fa44b38c26))) (q (q (w 0xf061e083fa8cd3 0x19821fdc22b0699 0xc7418846618336 0xfcc23b43118196) (w 0x19b60cb84d68cd7 0x69a07dc0fb0275 0x78c173466f82b6 0x11cc20d467183c2)) (q (w 0x105e23984168837 0xa339c3910b31 0x8ac17346758b0a 0xcd619d83348cef) (w 0xb9a33cc19b0add 0x80c12b467b84fa 0x18a631483a08cfb 0x95a33fc1fd049d)))))) (q (q (q (q (q (w 0x1274001468183be 0x784340449d894a 0x432f840a8d03 0x33c001440b83d2) (w 0x197e0c68186819f 0xc0a187c31d061d 0x8ac12745f58bea 0x18ae31581ce8d07)) (q (w 0xc1a007c219001d 0xc1a10cc2a70c7e 0x1c404a45f18be2 0x7d413c822c8c7f) (w 0x80c15b422d83c2 0x1a1e17782da8d0b 0xc0a07dc0fb027d 0x3230dc2d90c36))) (q (q (w 0xff420c400d8206 0x40e00082230772 0xe2205bc0b70131 0x1fc04b441982c6) (w 0x1a2e02e80b68d13 0x5fa318c631084d 0x17b4181468d8c76 0x17c404a4425884a)) (q (w 0x17c631c80948bdb 0x7a231cc25d060d 0xfb41d744138826 0x1a4621a83a88d1f) (w 0xea2213c441084d 0x27404b469388ee 0xfc620483f08d2b 0xe1c1c681750735)))) (q (q (q (w 0x25234cc30d0d2f 0x10dc231469b80ae 0xe5e0f483970822 0x1a7621e86350549) (w 0xb6a0bcc1790359 0x17c16941ad80f2 0x7a2169c2b1056e 0x110421844118822)) (q (w 0x110602b817e8863 0x73a34fc05b0131 0x19ac1d645e98bd2 0x1a8e0d0862a8d43) (w 0xc3a188c1e50621 0x3240b4430f8196 0x3ae06280ea82d3 0xc4a13fc1e304fd))) (q (q (w 0x77c10243138196 0x59e0648166840b 0x442087c0c7021d 0x78c1404111818e) (w 0x3b606280ec8503 0x183a0b2c0c902c9 0xc8c1cd460f8646 0x45606381148737)) (q (w 0x1772117c1e1045d 0xc7c1a245dd83c2 0x3260648610868b 0x41a089c0c70225) (w 0xc5c1a041078182 0x88e0ec82228683 0xd621cac31b0729 0x76c13b43598632))))) (q (q (q (q (w 0x9d60ed827484ef 0x7ea05fc0bf01c9 0x30c18540e583ae 0x75e28d86748187) (w 0x2081c1d90205 0xee400041fb876e 0x61da80008617 0x3321dac3d50199)) (q (w 0xf6406643b787ae 0x3361ed80cc8773 0xdba0f4c40f03d1 0x11ec1e4436f88ae) (w 0xf1620483c48793 0xf7a1eac4730889 0x11d41db43d788e6 0x62328000876f))) (q (q (w 0x7a21dcc4650771 0x10dc0fd41e988aa 0xf6621b841083f7 0xa185c3fd0615) (w 0x34c00140c5818a 0x32e065800281a7 0xa05ec0bd0005 0x34400140c7818e)) (q (w 0xf6e27f800281a3 0xa1efc4d10005 0x145c00143fd8a22 0x103e25c80028813) (w 0xa208c5150005 0x140406e4003890e 0xc540ee80c281bb 0x7760f2830e8187)))) (q (q (q (w 0x32a187c31d0625 0x13f405e40cb83ca 0x7560ea83da817b 0xf7a06ec57b01b9) (w 0x15fc1fe431389b2 0xf6e2c18408862b 0x10421efc4bf081d 0x123c00143fd8b02)) (q (w 0x3260c280c88007 0x73a0c2c66b0755 0xcfc2fb44098372 0x1bc04b433d867a) (w 0xe2414a838c867f 0x103e0e283ba852b 0xb62208c30b0891 0x70403983ad0c42))) (q (q (w 0xd641ec8452886f 0xedc2258340888b 0x104620880c28897 0x40a195c32b06fd) (w 0xbcc21b4235846a 0x10de037869a85e7 0x17d2229c45d085d 0x3e41a04455815a)) (q (w 0x119605781ce88af 0xd321acc45106b1 0x80415a4451861a 0x806100833688e7) (w 0xcde1cf84570745 0xe041bf803f04e9 0x115e0f38336807f 0xeb423ac4350605))))))) (q (q (q (q (q (q (w 0x73c30c830288f7 0x12e61f080be890f 0x12fe19c82170665 0x1152268c69d0605) (w 0x5cc0b344558372 0x18ba0b3c1b1035e 0x5ce171838b00de 0x6be17f82fd03e9)) (q (w 0xbfe1dc83e3020d 0x5a21f1c0eb0665 0x5a60c5818902e2 0x73a27ec2910bb9) (w 0x6ec0e844ff8376 0x144604e80988a03 0xe1a121c24303e9 0x8ac129451584fe))) (q (q (w 0x146e10183308a2f 0x3922bdc2910bf1 0xc2c081841503ce 0xb6400480190076) (w 0x2615282a105ae 0xf9a00cc125021d 0x88a01dc14d076e 0x19f2081c59d082e)) (q (w 0x6bc172414d8456 0x26138800883cf 0x145a111c2970af5 0xeb21b9c34d06e6) (w 0x8ac1b943b7886a 0xf9e22c82d686e7 0xc0a20bc3910759 0x8ac2ef443588d6)))) (q (q (q (w 0x11ae1be817e88b3 0xe561ec84630729 0x19a2231c227049d 0x98c33f457b84c2) (w 0x177613382548b07 0x10e4210842b0011 0xafc18340098606 0x17de0fb86068bbf)) (q (w 0xa9204bc0b3012d 0x9c4150460784e2 0x18861c8862a8c23 0x18be16b86470551) (w 0x61a334c61d0351 0x11d41d4467582b2 0x14fc1b285308cff 0x8ec146816e8d3b))) (q (q (w 0x22c04480f5023a 0x22e0d085408113 0x4f208ec30d06a5 0x7041d7416f82aa) (w 0xa361b4853c8477 0x1502347c68f0a01 0x68424346a58722 0x1dc18544878596)) (q (w 0x70c0e746a780ea 0x5141da46a9833a 0x12cc28041438286 0xa441c341458376) (w 0x9429842998532 0x1aae0aa813a8967 0x4fa14cc30d0531 0xeaa07dc0fb01da))))) (q (q (q (q (w 0x44c09f434b8696 0xe441db4113827a 0x8be11f822e876f 0x8fe16e86470541) (w 0x17fa323c0ff01d9 0x98c12742ab8556 0xcec06f866684c7 0x90a333c3310672)) (q (w 0x84c17382e50526 0x592109c25704a6 0x90e1c6838702ea 0x8be12b822f04a9) (w 0xa4e12a84fd0569 0x9f41c381750719 0x5d40b2838c82eb 0x3a40c4417584fa))) (q (q (w 0x31c062813e8313 0xce407f80ea89fb 0x641a640eb8662 0x80c19c401986a6) (w 0x1ab610180ea81ff 0xe0a236c46d0705 0x56c0be438382b6 0xc7c28d85be8d5f)) (q (w 0xa4c34246b1863a 0xaaa149c2030cfa 0x85c15a42ab8522 0x182c0c34217843a) (w 0xd3c12083528cfb 0x9c01884848d67 0x136c0118490804f 0xc42704027804e)))) (q (q (q (w 0x1ad602b82a48923 0x159c26b80a90919 0x123617c83028153 0x13ba1aec35d069d) (w 0xa5430746b7804e 0xf0c20b460f8712 0x9c41c882f28787 0x10d621a83a285e7)) (q (w 0x133235cc30d0671 0x186a178c2ef05e2 0xbe42d7461b85de 0x1652178c2f10986) (w 0x109430344c38ce6 0xbc61788658884b 0x7d21aec10906b9 0xbbc26f426b84d6))) (q (q (w 0x87410a85ea8cb3 0xe2414a839a843b 0xafc16284aa8713 0x166c16584a8858b) (w 0x12a629186168737 0x141209cc1050271 0x166e06285238d02 0x29c24280b109c1)) (q (w 0x12160828350814f 0xc3a259c4b30911 0x78c062430f83ca 0x1aee03086168ce7) (w 0xe6a053c0a70151 0x190434b40a9858a 0xe5618d8394858b 0xaaa081c1d90205)))))) (q (q (q (q (q (w 0xc5c19e41d983c6 0xcf606e860a8557 0x18021cdc0af090d 0xb8a243c6110722) (w 0x8142f5460185d2 0x84e11582128bd7 0x1262197c32f0c8d 0x1302320c59904be)) (q (w 0x8fa241c48304be 0x8fe12981f7043e 0xd3a01ac01d0069 0x31433e44c1821e) (w 0x90612083608c8f 0xf6a1b0c1630c1d 0x75c31186978722 0xcd60fb83348d7b))) (q (q (w 0x18020c3c0e9030d 0xedc181460184da 0x1afe0ad817e876f 0x6aa0bcc1790831) (w 0xb84037826d08da 0x11741e742e185ca 0x1b06076813c88db 0x162a361c0570301)) (q (w 0xdd41a744918922 0xe0e138838286eb 0x1b161b683670b25 0x7940f181ed0589) (w 0x19a633482da858b 0x103a363c2f507b1 0xdd409d440f8386 0xbdc17a84128277)))) (q (q (q (w 0x18e6164863886eb 0x4f2363c2f70d8d 0xdde20680e906ee 0x1812364c007017d) (w 0x6441dd460581be 0x9b41bf41918332 0x19f6074867c86ff 0x16862d083630b3d)) (q (w 0x19d6074818d0ce9 0x44a365c2670a2d 0x1dc1d846cd81d2 0xd661dc83588d9f) (w 0xd6e1ad822706a1 0x9fa13ac2750709 0x4f214ac38d052a 0x14c1d840e781ce))) (q (q (w 0xf5e1eb83b48773 0x1b461ff83f30cdd 0x3860cc80e102f9 0xee2367c0750d9d) (w 0xf5406143b9809a 0xe4c1c046d3876a 0x1b5622380cd0186 0x7ea16fc2df06a5)) (q (w 0xd4236bc02d0052 0x9aa093c123024e 0x104047426984d2 0x176c17785ac811f) (w 0x73c1d383a284d7 0xd8c1fe435188ce 0x97c2cb43a7862a 0x97e1818305057e))))) (q (q (q (q (w 0x600083c700f5 0x37c096813d09dd 0x52c0e9407b8282 0x15c346869a825b) (w 0x1a3617783ac878f 0x86236cc4210d69 0x7e60fc82bd04ba 0x125a36dc0230931)) (q (w 0x97e12f8303057e 0x120e26584830bbd 0xbe42ed86410bbd 0x109212fc25f0906) (w 0x22c24f442585de 0x19e4251408b832a 0x3740634483832a 0x12641778492893f))) (q (q (w 0x190632c84ec8927 0x1352013c091004d 0x51232cc5490062 0x51603c8131026a) (w 0x19e60f281df0661 0xd236ec62d0d85 0x1b740e9403582ae 0xd236ec0ab02af)) (q (w 0x10c04646df84ce 0xafc1d2404385fa 0xa6c035408d832e 0x65c2cb406b852e) (w 0x65c0eb42978a62 0x9c41c242fd89e6 0xbbc2d546e182b6 0x28425e46e38bae)))) (q (q (q (w 0x48e091849e8dcb 0xb4214ac33d0529 0x28431f42918522 0x126401284ec8143) (w 0x2ac05284a285a3 0x2ac057849a814b 0xa5606582948937 0x129e25382cb0b2d)) (q (w 0x114608e812508a1 0x18fe25a82cb0bb5 0x181e30386370bc9 0x15f42e682ef0011) (w 0x15f62d485d10a1e 0x18de2ae80790b5d 0x136a2ffc1e10bfd 0x17fc12b46e786da))) (q (q (w 0xbe40e083b68bff 0x1bae11580188dd3 0x1bb62cb8025092d 0x1272377c0c706a5) (w 0x57c0bc46f180b6 0x5e618c844482bf 0x79a1acc31906b1 0xc341c341e78ce2)) (q (w 0x496092849e870f 0x11162a582bf0a9d 0x1262179c2f30989 0xd8c2e84499804a) (w 0xd8c2e6449f8bae 0xda42c5454b8ba6 0xda42cc45d38b6a 0x1a5e34b83aa8de7)))))))) (q (q (q (q (q (q (q (w 0x168e2dd82bf0b45 0x1bd62ab83630aa9 0x16ae2d483630b55 0x7b60ef81ed05a5) (w 0x69a169c2ef0b51 0x1bcc2e846f780e2 0x75c15f850c8de7 0x11142ad46f98a0e)) (q (w 0x96012848a888b 0xd9c277448b8a92 0x7ac0f181ec8df7 0x29424d84d683d7) (w 0x7740af838883db 0x77602f84a882bf 0xb1406583610c8d 0xbbc23a868c86c3))) (q (q (w 0x12a634084fc8937 0x185a128c26504a1 0x16c189426580be 0x1f603e83de8dfb) (w 0xb9413682e909a1 0xacc30b42e785ce 0x135a268c2b9057e 0x99424e46e58dca)) (q (w 0x1bf637e849c8dff 0xb6c16c82870205 0x7760ee849c8207 0x33c06980650345) (w 0xa740f581dd0c8e 0x2b405584b683bb 0x2ac26d42878dca 0x2ac27346e58ac6)))) (q (q (q (w 0x2ac18944e78ad6 0xd8c2b6470189f6 0x14961b585248e07 0x1642381c7030ad5) (w 0x92412b859306c6 0x184416b81f7043e 0xc0c21c84210856 0xbbc24f425784e2)) (q (w 0x152c2d082bf04ae 0x167c15f857c84af 0x7741b5836d06ce 0x784305454b89de) (w 0x15f608681b106a6 0x7742a5831104ae 0x6c4086815e84af 0xdac2e8415f82c6))) (q (q (w 0x6c61b0825682c7 0x95e0d885250b51 0xc4412b857d0b55 0x57c29242578362) (w 0x57e0d885a904ae 0x1552096c19f0259 0xda42a441b186d6 0x6ec24d42578aaa)) (q (w 0xdac18a43618722 0xe222a5c4ef0a4b 0x155606580d30c16 0x13dc1ed83610c45) (w 0x57c30b82bf09f6 0xb142aa415f83ba 0x57e284815f06c3 0x152a2cfc36b09dd))))) (q (q (q (q (w 0x15f618883a70afa 0xb941aa82e90cfd 0xda428245a1869a 0xe442d0822b062a) (w 0xba423a86968b43 0x8ac1a682e506aa 0x17340dd83690b2a 0xe9c18885a10ab2)) (q (w 0x84c2cc447589f6 0x11d42e885cb06d2 0x57c2be8671074e 0xafc0ee861688eb) (w 0x15ec12a447588ea 0x11d433885548ab3 0x15ec127415f82be 0x185c138861a88eb))) (q (q (w 0x1bc28483db0c46 0x15f415f86168afb 0xeda2bec15f03ba 0x185c0e382f9057e) (w 0x7741ed862309f6 0x57c2be808107be 0x77631386ee8103 0x11ec28282e90456)) (q (w 0xc540dd839106d2 0x13dc1ed862309f6 0x31c16f447b8622 0x185c37f81eb09a2) (w 0x15f423d82bf0596 0xc440af83a70102 0x2b403e408186c2 0x1bf404c407d89f6)))) (q (q (q (w 0x24404e84fb015e 0x7ae05683de82bf 0x1aaa005c00b040d 0x57c38041098212) (w 0x57e0eb80818102 0x93a103c3630ba9 0xac2127c1df03c2 0x68a158c1e303be)) (q (w 0x182c323818b00b6 0x68e06980cf018a 0x31416fc0cb01fd 0xe9e037866e86c3) (w 0x11ee0f281e30485 0xb62241c4830a55 0x1b942c544d180f2 0x16dc055856c8afb))) (q (q (w 0x1b14277459589d2 0x16ae1b2856c8b43 0x158a2e5c3690ad5 0x55432245ab8b56) (w 0x172e2e585628b9b 0x186e2cc83650bad 0x138219fc0b5067d 0xa1c2b384c5013e)) (q (w 0x162c1b285b6813f 0x13163198094850f 0x74a0cec19d0769 0xd942ab46278116) (w 0x54407346338a92 0x16e405584ea81cf 0x130e261859682a3 0x19fe2cb83650ba9)))))) (q (q (q (q (q (w 0x19ae0d3866b082d 0x10e434bc2470609 0xb6e12582db0856 0x62c0c681590bf5) (w 0x13ba0c5c0e90312 0x1cc33445fb8062 0x1b9601184ee80e7 0x102a112c2250c49)) (q (w 0x102a01ec285007a 0x51a142c28f0072 0x252147c443080e 0xe602380670072) (w 0x11e10d82150d05 0xb5a10ac0f1081d 0xce210dc423085a 0x187c34d42d781d2))) (q (q (w 0x22e04584828817 0xc0a14bc2970ac5 0x3dc225440f85de 0x1afc1ce83828847) (w 0x10cc1f880570d6a 0x9c4217845d0c6a 0x6a41aa8484873b 0x104a11dc1c10476)) (q (w 0x67215ec2bb057a 0x7440e781490296 0x6762f181ce8297 0x86a216c1bb0cd1) (w 0x151210dc61104e2 0x159a217c55b032e 0xd2c0d240a5814a 0x1afa1a5c3f508f2)))) (q (q (q (w 0x13fa225c2a70c62 0x9da241c6bf0c5a 0x9de15382a90506 0x332141c24d054d) (w 0x53c19e4485836a 0x28e05180a4829f 0x2960f684ab09c2 0x7b60e883ed0d19)) (q (w 0xd3a19ec64109c1 0x93c2b943ed821a 0x1096212855c849f 0xa821bec37d0d19) (w 0xc0a2f1c1f704da 0x9b436c4631857e 0x19603280a28c83 0x13f2051c2b106c1))) (q (q (w 0x30417f40dd81ba 0x108e18b842285ff 0x40a01ec1db0079 0x4400041038636) (w 0x4615f84348003 0x18c20edc66d09a5 0x6842ad44d38c32 0x1e42a446698942)) (q (w 0x15ba336c4db0b12 0x76c275415182a2 0x10be21785288d07 0x166236cc19709fd) (w 0x71c2ae46ef85de 0x16220e3c6510976 0x54c0a744bb8dde 0x165c1b485ce829f))))) (q (q (q (q (w 0x1a3e0dd868e82a7 0x4961a6812506a5 0x56c16e861d0355 0x56c2ec461d84e2) (w 0x17660d481ab0376 0x9f430580cb0719 0xc1c12e8374871b 0x46417f46ef8606)) (q (w 0x1bf60d381a5002e 0xbea044c20b0111 0xcbc12a423d847a 0xc14044830285f7) (w 0xffc21c81d1039e 0x6e41e683cb0792 0x9ec16682b28113 0x14dc1e384e0865f))) (q (q (w 0x88c02381f48793 0x18163028544808f 0xf4c1f885e50302 0x110c20785708dff) (w 0x22c2b782cb0dfe 0x128c295804900ca 0x1afc00280008dff 0xfc404a80390302)) (q (w 0xe8c23883d3078a 0x157c2b88391091a 0x12403282cb09f2 0x60435f86048003) (w 0x201cc04907e2 0x15bc37f80390886 0x6251808b0a56 0x11c433083910ae1)))) (q (q (q (w 0xa410782848073 0x1a40338181000a 0xf4c1e283f1012a 0xc1c18182370072) (w 0xb2c27c855f0ad2 0x602014c04900ca 0xa422183f1026e 0x128c024800109de)) (q (w 0x6045852b0ade 0x15c2014c6a10351 0x1aaa01cc4bd0382 0xe441c14065818e) (w 0xa6410e81f480d3 0x53e0b0814e8117 0x5862db83630b69 0x70627f85e10bc9))) (q (q (w 0xd4a054c0a90d45 0x204076420f8196 0x101c1a840ed81fa 0x191a07ec4290842) (w 0x186427f421d831a 0x25401086ce846f 0xa160cb86dc8043 0x4f214cc1710c79)) (q (w 0x7fc13142cb85f6 0xa9c2fb830684c7 0xf3c1e586350872 0xa0e210828285f7) (w 0x53e0c3814f0c89 0x10b21a8c6b907b5 0xbb42ce438385de 0x4ac0d2442d85d6))))))) (q (q (q (q (q (q (w 0x1282095c15b0d5e 0x81c2e7448d8092 0x157e13585b8840f 0xa0e02b82830871) (w 0x16642c481450a91 0x6ec0d345898062 0xe641c345e180f2 0x63c37e43878d32)) (q (w 0x8621ccc0f502b6 0xf6a10cc24d048e 0xe2c1ed427d84fa 0xc3618683da8717) (w 0xf6a187c37b061d 0xdec140427b84f6 0x17de33d83da8503 0xf6a188c37b0621))) (q (q (w 0x5cc1ed46058d32 0x145628a83da82e7 0x5a20bac17507b5 0x183c1ed416986f6) (w 0xe261c483da8c1f 0x1af22f5c5eb07b5 0x10641ed461986f6 0xb1616283da8833)) (q (w 0xf6a121c24307b5 0x11441ed411d823a 0x15562aa83da88a3 0xf6a2fec5fd07b5) (w 0xdec261447b88f6 0xa5614a83da8987 0xf6a0b3c37b02cd 0xe341ed43dd87ba)))) (q (q (q (w 0xdee1bd85d8871b 0xf6a045c08b07b5 0x53c1ed432f865e 0xe1e1c383da829f) (w 0x6921edc3650a09 0x2bc24e4185830a 0x105c11e83aa8bb3 0x47c1dd423d8722)) (q (w 0x9041bc463d8756 0x90613382530596 0xb2e23883a50cfd 0x158c1bcc5e90741) (w 0xde22f4c2970b2e 0x340354379832e 0x5f2006c29b00da 0x14f2035c17f0d92))) (q (q (w 0xcda0bec53f06c6 0x14e436386a5089a 0x1b8214dc5410a5a 0x1a219bc6af0cba) (w 0x7ac27d43c38786 0x14b605884fa83d7 0x104229fc0030a1a 0xaa4370805900a2)) (q (w 0x884124842708ba 0x6ac30e83f907ee 0x73a028c15b04e2 0x71c01c4059832e) (w 0x88626980588073 0xdac2e183ed09dd 0x926190831d06c6 0xfea208c3e90d5d))))) (q (q (q (q (w 0x14921fdc321063a 0xc7c18e84ef07c6 0x1bec2e143e381ae 0x170c1fd858e884f) (w 0xfee27786fb06da 0x170c1b284a90b1d 0x134e190831d07da 0x1be410d43fb87f6)) (q (w 0x494358821f0a0e 0x1bec1b685c30b1e 0x36c2df833103ee 0xc7c06c80d7063a) (w 0xdac27785b305de 0x35c28f83fb0b4e 0x134c27780db01b2 0x163c12486b08663))) (q (q (w 0xf8c1f685c306ca 0xfec19884190a2a 0xc840f98323063a 0x12b404b84e483e7) (w 0xe6c0378079098e 0x169c177838300e6 0x494082821f0456 0xda42e1858f069e)) (q (w 0x16cc190831d06c6 0x36c06b84fb0376 0x35c28f81f30aa6 0x1ce2e380db01b2) (w 0x7cc19084c1084d 0xf7204bc31d01b2 0x692092c0db02ca 0xd2c1fa85c30c06)))) (q (q (q (w 0x18640ad86af07d6 0x103429d82fd024a 0x16fc19980df012e 0xc8418f831d00e6) (w 0x13ec0f985530376 0x36c06c80d70a3e 0x25e380850c80e7 0x152a06bc4fd09dd)) (q (w 0x36e0f180d989fa 0x19cc06d80cb0671 0x33c140829481b7 0x78c06980d1055e) (w 0x1bec1fe412581b6 0x1bc326821302cb 0x75c37c80810be2 0x34430b80cf018e))) (q (q (w 0x13ec28680ab01a6 0x4940fb81e300e6 0x11418980db055e 0x4962d185da81b7) (w 0xe601c81c70a89 0x71e24a84930609 0x156206dc0db00c5 0x9ec0f9c2af03c6)) (q (w 0x4ea124c07301b6 0x4ee1b080c70622 0x4ec27780230005 0x36c124831303c6) (w 0x600084d68277 0x36c15785dd0275 0x36c13c81f28277 0xabc11741f380e6)))))) (q (q (q (q (q (w 0x36e06d81f30276 0x2d41ef413b8d76 0x5040018087006e 0x74c232814700ce) (w 0x101c1e284390606 0x3c15184290842 0x16c136804503ee 0xb0425484ef019e)) (q (w 0x182c32f80af0276 0x19cc37884fb03c6 0xa007c25501b6 0x9641338307051e) (w 0xb04057865f001e 0x1bc427d860b09de 0x36c0f184a90ce6 0x167a007c50d0276))) (q (q (w 0xb342ff405b8952 0x7d2033c073055a 0x1cc167408780e6 0x36e039822c816b) (w 0x6ba09dc0730c09 0x1cc149414780e6 0x76603981d8835f 0x79a0f9c0730af5)) (q (w 0x1cc23a41e780e6 0x8b6039826883eb 0x22a109c0730425 0x1cc023408b80e6) (w 0x1ce0398386808f 0x7d2117c1710c1d 0x8ac05182030446 0x17e42c1814683eb)))) (q (q (q (w 0x6ba111c27d0456 0x6e437b406180c2 0x25403786768373 0xb8a007c045001e) (w 0xb7a06dc22901b6 0xe4c211422981d2 0xb92124c3a50746 0x8ac2fb4085810a)) (q (w 0x1584058848e84d3 0x1a4420740b18af2 0xbac1cb427985de 0x11ca140c1d505da) (w 0xa3e32180870116 0x22c147827b0565 0x190c063408b8c86 0x22e186808b0d66))) (q (q (w 0x185c13dc045035d 0x5fc31d8094851f 0x80610b82008527 0x6e207dc10501f5) (w 0xa02050c0a10c3e 0xc0c207816b041a 0x179c21c83a3074a 0x17b414983cf0796)) (q (w 0x7540fd416b812a 0x8360ea830a83f7 0xf620f4c1d503d1 0x7542ce421783aa) (w 0xa8e0ea84128503 0xe52156c1d50761 0x75400442c183aa 0xb3e0ea86a68013))))) (q (q (q (q (w 0x5e2155c1d50555 0x754363417983aa 0xb960ea837485bf 0xee2185c1d50dad) (w 0x75415e431d83aa 0xc7e0ea86ee857b 0x82044c1d50111 0x754216402183aa)) (q (w 0x8f60ea823c8643 0x5fa028c1d500a1 0xe2c1f8817f82b2 0x1c020eac38f0886) (w 0xd141af407d80fa 0x5760ae81828647 0x8320eec0cb03b9 0x91c18343318056))) (q (q (w 0x44e08984ee8667 0x43c06a81270645 0x7bc130835b0c4a 0x11ac1d140d5844e) (w 0x5bc0124127832e 0x69400b81a6804b 0x69e36881d0802f 0xc0a0f7c01305fd)) (q (w 0x108421f82a50c02 0x772113c3ff080a 0x2bc27d43238456 0xe2968002815f) (w 0x1962b080650a41 0x151c039833f00a1 0x3a428481e30a5e 0x15d406e8105021a)))) (q (q (q (w 0x1aac0b7868909fa 0x13bc345810901ce 0xf7c28280bd06da 0x127404e8325068e) (w 0xc0578065015a 0x188c243855480a3 0x33c0eb86f905fa 0x1b7c27d80d30a12)) (q (w 0x7dc101861703d6 0x1a7c13382550a2e 0xc04e80510d02 0x1c04001c0af093a) (w 0x151405584d480a3 0x2b608680ea80cb 0x1362057c47b018d 0x37602280570136))) (q (q (w 0x188c03486710aed 0x116c0d5806f0b0a 0x39e0ad83eb07ea 0x2cc286843f04bd) (w 0x26405b83f9013a 0x1bc26c84a50356 0x11406e80570096 0x41406f80e70306)) (q (w 0x12e063868102b6 0x32c02581df0671 0x13dc27980af018e 0x6408a404b82f6) (w 0x60c2f9839e8033 0x190c15880450572 0x37c2c286230722 0x185c33c83390676))))))))) (q (q (q (q (q (q (q (q (w 0x77c065815b0096 0x62025c0c709ee 0x32c025852f05ae 0x6606381e103be) (w 0xb5c08a8451021d 0x77c0658019015e 0x1bea00cc0c703c2 0xff406581df05ae)) (q (w 0x12e06380190216 0x7841a683710cf1 0x32c0ef82d70222 0xf6a025c04b018e) (w 0x32c05683fd0d02 0x12c00c80c703be 0x12e29180c68033 0x6600c831506d2))) (q (q (w 0xcec1c8851b0c35 0xfa423383a50746 0xc9c1c04099861e 0x2be0248292815b) (w 0x12ec379836905a5 0x2be0cd80ae816f 0x2ba06ec2990311 0x184c02c40af82b6)) (q (w 0xc7419040e78cde 0x172421f802b0c72 0x1a5a075c2ef0a3a 0x108c1d04109887e) (w 0x424202846f03a6 0x159403c85448213 0x43624884ee8217 0x43e0bb81710715)))) (q (q (q (w 0xe02088c2af06a1 0x28a070c0e10da6 0xe22033c1af00ce 0xeca08ac0cb0c16) (w 0x16d20b8c2d908a6 0x1942a7417789ce 0x4fc080812280cb 0x176427d4101827a)) (q (w 0x48e286851100ba 0x15f209ec6ab09dd 0x1442d5413f86ca 0x48e091809680a3) (w 0xada043c1fd010d 0x112a0cdc2b503b2 0x964180825503ee 0xa9c1048306835f))) (q (q (w 0x76617b82e5057a 0x15c1f480050305 0x5fe0bf838a83c7 0x4618181d50021) (w 0x1a20c1c15b0305 0x159a0eac60908da 0x6ec31040018002 0x7f611b840e83d7)) (q (w 0xe44004832b0c21 0x120421082ef04e2 0xcca104c40f0872 0x49c15242378506) (w 0x49e2f383bd0c6a 0x148212fc4250a99 0x153a141c4ef0b12 0x374080425f84be))))) (q (q (q (q (w 0xe6206ec0e90312 0x8dc2a441018396 0x111412f41cb888a 0xe942f986ae846f) (w 0x15c0c1425f8676 0x126c0dd84f88307 0xa6615f83910412 0x1572152c0570c0d)) (q (w 0x153c2a6844504f2 0x443208438854f 0xabe02b84f28023 0x372158c3d700d5) (w 0x32430742b5808a 0x92064c30d0116 0x324102402581d2 0x3a40a782d7097e))) (q (q (w 0x6ec33740c9861a 0x8162b785410bb6 0xb6a0c5c0450315 0x5a215bc5b90abe) (w 0x19d42f0405f80be 0x17941e683f50382 0xb4c2e6849885a7 0xdb4277802509f6)) (q (w 0x961b684ef056a 0xad614386e305b5 0x70c0e282c90211 0xe44177865b086a) (w 0x15142ad842f0aba 0x426192854f09ea 0x74c35780f10561 0x6d4075840507de)))) (q (q (q (w 0x65c0738293036e 0x14742e4854302b6 0x1e41b682db05de 0xac60dd80e681d7) (w 0x1e407585bb0a6e 0xb6617782da81d7 0x3ac16dc5670ae2 0x940848079056e)) (q (w 0x92c16e4025864a 0x1e42e684f3073a 0x29c032815104e2 0x24401281230c2e) (w 0xb4a012c36d09de 0x3ae03c81bb0316 0x13ec06486330c36 0x72c30b410989de))) (q (q (w 0x151c2aa41518a9e 0xb642a1418b804a 0x44412141cb8a6e 0x13142d180df0116) (w 0x17242dd830d02d6 0x15c04586168223 0x704088408b808a 0x22e0cb80790116)) (q (w 0x4461b282450569 0x72c088808b05b5 0x4240c58079056e 0x22e122836d004a) (w 0x4260f8827f0275 0x8bc148806300d9 0xd0c14a80730082 0xc341ae81090bd6)))))) (q (q (q (q (q (w 0x48c04e80a50b2a 0x22c05385cd013e 0xd941228091004a 0x96284836d09de) (w 0x165c29886d90b31 0x129a020c5630a92 0x2d4250405f80be 0x199c324804904c2)) (q (w 0x151c05182030572 0xf22024c5290ab6 0x14cc15f815b032e 0x1ce11f825480db) (w 0x52c09681b70909 0x7c20382ad03f6 0x99c2ef84890886 0x13c02a807304b2))) (q (q (w 0x181c29b853909e2 0x1e4048806d054a 0x39c298401f84e2 0x166414181bb01d6) (w 0x158c2a4866d0b2e 0x8c41ac404f8122 0x70c334819f016a 0xbbc24d8121086a)) (q (w 0x28c15c854f04f2 0xd1c2ad84f50a8e 0x1114177800880ab 0x15430b84f50a9e) (w 0x156c1c88325068e 0xbbc1a4821a8013 0x111415381f70c2e 0x3a416b80ff0a9e)))) (q (q (q (w 0x2418785570df6 0x15142ad855d0722 0x13ba02ac025009e 0x176c036c14501d6) (w 0x99c36d408b8ade 0x13bc0a2825501d7 0x42627d82030452 0x1cc06e80eb09dd)) (q (w 0xafc14c8607008a 0x16ea039c27100f2 0x185c039856700da 0x175a039c3470212) (w 0x1bea036c56d00da 0x1cc187806d06ee 0x9402780550116 0x185c02b823680ab))) (q (q (w 0x1574004830f0092 0x13c2a28529085e 0xa3a004c055004a 0xfe41df85e50c12) (w 0x12603c8541040a 0xb3405a81f308c5 0x1ce2c384b500db 0xac42b0806d0945)) (q (w 0x80c27980af00e6 0x7542b8406d8146 0x7e30b801f0a56 0x1ce0cb80990c19) (w 0x37c03980670945 0xc3c0ad80af01fe 0x28c03682b909e6 0x2403c8049003e))))) (q (q (q (q (w 0x26012804f00aa 0x155200fc0c501fd 0x14240048025858a 0xae406f825e8013) (w 0x12605180ff0a36 0x260048091012d 0x99c0aa80350481 0x111202ac6fb009f)) (q (w 0x185a036c2b90146 0x1ce15c82bf0146 0x125a045c65909dd 0xeec15e40998dca) (w 0x96c17b8304815f 0xd4021822c81bb 0x122a00ec0b9003a 0x15241b684ef0b9a))) (q (q (w 0x3a432a84fc806b 0x10e2e680910d6e 0x76401fc0c3007d 0x24c1678449083e) (w 0xbd401681350352 0x120423c843f075a 0x100420283f30842 0xd1c16a81d107fe)) (q (w 0x130c2cc81310376 0xdb42c685030b16 0xc9401a804309de 0xb7c226402d8012) (w 0x14c0fd40358682 0x7ec1f2404380ea 0x41e02980eb820e 0xf8436a865d00d5)))) (q (q (q (w 0xac4049848280d7 0x24425982d1032e 0x24e016848b0dda 0x120c1b780770085) (w 0x14c414b85990562 0xc9437680930a06 0x10e245802d068e 0xa2410884790479)) (q (w 0x9c02140938802 0x111c20d803e804f 0x18e416382170502 0x179c21f83a301ba) (w 0x100c202829d0902 0xc940e9815107fe 0x15242a8800905aa 0x10e2ad83910a9e))) (q (q (w 0xde416480f70069 0xd61c886210cb6 0x834084c2e50609 0x14c31c802b048e) (w 0x179c314843d009a 0xec07b80f10742 0x70c27a85510066 0xd41b6855d038a)) (q (w 0x153c2ae83910086 0x15242ad8529085e 0xb41a383250aa2 0xbc0fd4043804e) (w 0x9b41c280c3088e 0x3de1a382e905c6 0xa2c08d825d02f1 0x17d41d6868f060a))))))) (q (q (q (q (q (q (w 0x10fc0d280dd01ee 0x1d41f9848108f2 0x1004202806f00ee 0xd1c28081a707fe) (w 0xeba088c1bb02b6 0x117423b811f01ee 0x63c1fb83f30076 0x56c1a380f50202)) (q (w 0x1d403b806f0376 0x120c08c810681ef 0x1dc03a80f70c2a 0x3de088815b068e) (w 0x107c17a80c304e9 0x13410683050892 0x1a6c015802f048e 0xefc21f845d012a))) (q (q (w 0x3dc10283f907ee 0x14642e2834705aa 0xc42a0815b0bb6 0x107401f40f78b2e) (w 0xb7c0f482bf088e 0x37431c82f50536 0x11e42f3843f082e 0x100420184050902)) (q (w 0xfe1c8853907fe 0xbc12382cf0211 0x10fc0d486390203 0xeac23f847d0782) (w 0x3d401d811f0232 0xfc354850109fe 0x13c42a181bb0722 0xd1c16a83250a72)))) (q (q (q (w 0x36e06d81e6807f 0x36c037813906f5 0x185c2668201028e 0x11040dc80df008a) (w 0xfa41f9860d0d7e 0x65c0ad81d307fe 0xba404740db8b0e 0x91c00e83050a3e)) (q (w 0x92431f80b90b0e 0xfa421f84670c72 0x3bc07886af07de 0x6cc0db81b50076) (w 0x14740cb8033064a 0x1c4266806f0b92 0x4640fd806a803b 0x1afc0d2800701e2))) (q (q (w 0xffc1f483f30c1a 0x1dc03a801d00b2 0x65c0ad8347064a 0x3aa00ec5c90a3a) (w 0xfac1fa837b0056 0x14c01d80f10d5e 0xa4c0db81b5009a 0x172406d801d01ce)) (q (w 0x55401983470a3a 0x760cb815b09de 0xc5c015c20d05c9 0x1d406080530592) (w 0x18841bc865b00ee 0xe4415886150906 0x65c00e806b8376 0x3dc018803f02b6))))) (q (q (q (q (w 0xb401380330086 0xf200ec3250012 0x14c1d982c905ee 0x1204310865b00ee) (w 0x56c0dd82b10906 0xa5c261859907fe 0x163428180410a62 0xcc19280f7003a)) (q (w 0x2401680270086 0x196c0388092803b 0xac436c862106f2 0x14dc1e881bb0722) (w 0x742d885b90b76 0x2416a802d0086 0xafc02f8616803b 0x32404540278b2e))) (q (q (w 0x544294402d8122 0x74004838d005a 0x3242fd402d8a8e 0x40434d4033803a) (w 0xffc20283cb087e 0x18f201fc1f90a02 0x3d40c782bd0582 0xffc21c81cf01ba)) (q (w 0xaec1e683cb08f2 0x107c21082768087 0x404167843900bf 0x1a6c017824d00ea) (w 0x6ec01f82190086 0x171428c85410bb6 0xafc10c403f83f2 0x185c01982af007e)))) (q (q (q (w 0x2416a82c5071a 0x17a019c02d003a 0xbc1268075059e 0xabc36c819d07fe) (w 0x13bc064853707a2 0x16ec30b81bb0062 0x7400482d5071a 0x16e42858579005a)) (q (w 0x26200ec5050066 0x161433e802d8d96 0xce0748168805f 0xffc1e5800f005a) (w 0x176c017818d09fe 0xe41db402d8ab6 0xbe19182e9028e 0x8ac01fc14703b9))) (q (q (w 0xcc09884ee8087 0xba422a8089001e 0x10c266808500e2 0xbc2ae851d0b92) (w 0x2440fa8617057e 0x1a04286822b04c6 0x3e00e8009005a 0x79c037840b0409)) (q (w 0x185c02b80a10996 0x15042dc81f502b6 0x98c00785850ab6 0xb600e80090456) (w 0x49c17383cf086d 0x14a40fa861700ae 0xbe115854700da 0x56c0cb806f078d)))))) (q (q (q (q (q (w 0x6ec01c854303ce 0xedc11085428067 0x7741748033057e 0x8ac131814d0c2e) (w 0x74004800f005e 0x15c241402d805a 0x7d430b802f8b76 0x153c2bc853707a2)) (q (w 0x3c004801d005a 0xb602b8126801f 0x8ac007804b0239 0x13ec004801d048a) (w 0xfc0ff8250801f 0x2ac286401d8456 0x1442b34033801e 0x2400e800f0066))) (q (q (w 0x29c019809f0ac2 0x13ba007c091001e 0x47c0bc401d85ae 0xeac06e863905ea) (w 0x11e421f8501082e 0x11c4234846f080e 0x12c2019c3910376 0x68415f818904ca)) (q (w 0xcc1d0839f031a 0xc3c206833b06ca 0x5641a540338722 0xe7c0c68469030e) (w 0xcc2c9802703d6 0xcec30d81bb0722 0x19fc187840d01d2 0x9e36284ef0c66)))) (q (q (q (w 0xae2e085130055 0x56c0cb806b0c35 0xa1c31980270d3a 0x1652013c00f0cfe) (w 0x2440138033827e 0xb1c18f4027801e 0xe606e86390546 0x9e00780270b55)) (q (w 0xfe27981970091 0x1754024c6cd0df5 0x146340821c8097 0x7ac36686fb0bad) (w 0x185c15f84f700a2 0x12c1878681003e 0x12c36685268097 0x7e2c2801e8097))) (q (q (w 0x78c0fd84b90305 0x69c1ff807707d2 0x2ba028c15b03a2 0xc141d7823906ae) (w 0x125a02fc47f0886 0x50408b81490482 0x76402f830280d7 0xf2c1e986350872)) (q (w 0xed401d8021079e 0x14642e2806b0776 0x176c0dd80570baa 0x862a0818f0326) (w 0x840d3807500a1 0x6ec2a085190326 0x15c2ed84830bb6 0xd9c37d801f0c2e))))) (q (q (q (q (w 0x156c2dc85d50a82 0x9c025830f064a 0x1234333401f801e 0x151c0518203016a) (w 0x8540ec4021844a 0x8430b80570d86 0x101c1f8843f03a6 0x11c4237825901fa)) (q (w 0x18841d185ef086a 0x14a4217855d0722 0x154427a854f00da 0x3c013804b061e) (w 0x177a010c01f0012 0xb421e8631035e 0x65c279402d80ae 0x3c013801f0096))) (q (q (w 0x7ac01685428077 0xbc29b402d857e 0xfc30b803b005a 0x12c187801f0042) (w 0x165200fc00f004e 0x27401380550092 0x2442ca80a7013e 0x7e27d801f001e)) (q (w 0x452010c00f0c65 0x53c074810f0caa 0x2400785a104fa 0x178c0b94027803e) (w 0x18c419d82e90c96 0xfcc210843f0596 0xffc2028407071e 0x186c0dd84ff0c56)))) (q (q (q (w 0x1b14277814f031a 0x7c0078009057e 0x75c01386170042 0x432013c00f050e) (w 0x24401380ab0d9a 0x1341984027801e 0xe4080819d00a6 0xd9431c85c10a26)) (q (w 0x101421f81bb032e 0x13cc30d85050db2 0x9c0eb800f0042 0x244019800f050e) (w 0x8bc08a4021801e 0x3c0b2814f0196 0x9e010801f0d02 0x18c2016c0cb02e9))) (q (q (w 0x4602b82bf0022 0x1bc017c2fb0d35 0x3f435a826d05c6 0x15c15f81970aba) (w 0x15c017403385d2 0x89c27f8622805f 0x65c019802f00de 0x185c0088057057e)) (q (w 0x842798197005a 0x2400f81d7004e 0x1141c7817e8023 0x9f415c86850746) (w 0xb0c1d2402d8146 0x9dc05f80e501e6 0x7ec20a841f07c2 0x1403b8075059e)))))))) (q (q (q (q (q (q (q (w 0x185c02b869b0d86 0xfa421085e7005a 0x1b641ff84030796 0x14dc1e883670b76) (w 0x442db854f0a16 0x91400782d5064a 0x7c0eb80270042 0x13c29340058012)) (q (w 0x244053809f013a 0x8401380050156 0x7ba002c4fb001e 0xfcc30681ab01c6) (w 0xa34020400987d2 0x11fc0cb84070102 0x54c1c884170cb6 0x4612b86f30376))) (q (q (w 0xd200fc0810ba5 0x143c29e8111032e 0x860dd83690b7a 0x56c19483e90c19) (w 0x164429885e907fe 0x2dc00f80210082 0x174c1c881bb0022 0x1412b86f302a6)) (q (w 0x17841be84d0803f 0x10041f9842b08f2 0x40a010c1bb07fe 0x1a3400a820b0466) (w 0x11dc0d6840f060a 0xfe41f98431087e 0x9ac03c815f040a 0x6ec12280050b5a)))) (q (q (q (w 0xc441b9855b0bb6 0x82200ac347000a 0x9e27a8617088a 0xfdc1de807b0c19) (w 0x56c1a9810506f6 0xdec07881ee805b 0x56c1f883c10c1a 0xbe07381b7036a)) (q (w 0x10cc0d6821f0059 0xffa016c347005e 0x260cb81d30012 0x85c06680ef0d81) (w 0xbac15583a50592 0xbc016847105da 0x6d40db80090282 0x150c0ad819701ce))) (q (q (w 0x14741b584ef0102 0x16bc2e886370b92 0x541a380050622 0xbfa004c4f7003e) (w 0x4c08c86a9033e 0xa4010865b0a72 0x1e417781ed0562 0x1042010c1bb0722)) (q (w 0x1b641bc83ff0652 0xe442d48535032e 0x51401040298376 0x1400480810052) (w 0x13dc00f8015068e 0x7c002831106e6 0x1424f80098a1a 0x140048206802b))))) (q (q (q (q (w 0x14c1a5802a803f 0x100403b80750422 0xde40f584830cb6 0x56c0cb86d90562) (w 0x7c1c8808102fa 0x2437a80150376 0x140048161000a 0x42a00ac5710013)) (q (w 0x172c2b0806f0426 0x7e00480050e06 0xea402980130469 0x11dc04a81ab0d0e) (w 0x12041e983c10862 0x4e177846108be 0x6e00d819905fd 0x11fc1e080fb0355))) (q (q (w 0x1a1a010c2ef0752 0x10ac35781ab0036 0x110c21c83f10782 0x56c33581bf037a) (w 0x82c0bc401b85de 0x6c18283030472 0x4c1c0832d0042 0x5c40df827304de)) (q (w 0x204295815b0cd6 0x15142b484f905de 0x13bc1b483630722 0x1a4a009c56b06d6) (w 0xb840d582e907e6 0xd54040852b02b6 0x8ac1a9834d020a 0xc4400f80130aca)))) (q (q (q (w 0x15bc00a83910a8a 0x1400487030b96 0x177a004c0090ace 0xc641d5401388b2) (w 0xcbc04340158636 0x204286401b8336 0x260048024803f 0x99c01b800b04a9)) (q (w 0xdac2e984ef02aa 0x2440bb80a5014e 0x2ac091809d000a 0x3b42b3400b8012) (w 0x13bc0aa816f006e 0x172c1b580a704ce 0x274005856f0ad6 0x1604880050012))) (q (q (w 0x2f4004c2bf0411 0xd4a005c1d70a12 0x8600c81e103ca 0xe4435780ad0741) (w 0x4a4375402982b6 0xb625484ee8057 0x352017c1290d59 0x4a40b240338252)) (q (w 0xde0918616806b 0xe618486e10619 0xd3408283550309 0xda01dc22b06a6) (w 0x137c19e865b0786 0x193a01fc4ed0376 0xc44331803f0076 0x135427681bb02b6)))))) (q (q (q (q (q (w 0x13ac0bd868309ae 0x13642aa4049800a 0x4a024c049000a 0x88420282f1087e) (w 0x65c26686510812 0xec34685a88097 0xc440ad83910052 0x1bc174823a8077)) (q (w 0x88c13485fd0992 0x6a027c57f0456 0x16a420784af00ba 0x15fc30b8033009e) (w 0x4c0fe85a88037 0xdac01d801b057e 0x120423c85e7087e 0x100c20283e907e6))) (q (q (w 0x1b640dd83ff0802 0x12401681630362 0x1bcc00dc4fb032e 0x143c003803c8067) (w 0x5c1d982f70592 0x7ac24180290d5e 0x65c0ad80110562 0xffc24083f307d2)) (q (w 0x11e400a84030bce 0x1e0dd86d90802 0xcc00380210aa9 0x1e27d801b04ae) (w 0x1c2da805b0ba5 0x6409e80b0800f 0x1c292801181ae 0x1c0168152800f)))) (q (q (q (w 0x1e00385cf06d6 0x1141f983a70135 0x6ec27f848307fe 0x10ac1f382a8802b) (w 0xfa00bc4390842 0x13b200dc4eb0cc6 0x13ac0ed807303d6 0x3c26b84d502f6)) (q (w 0x3c1894029800e 0x543114033800e 0x7ac3114015832e 0xcc00a84f68077) (w 0x159a00ac1d709f6 0x4400a40338006 0x23406f83348023 0x179c30682a10072))) (q (q (w 0x100c1f484210902 0x4bc19b401587fe 0x6d40a183d50186 0x9c400a805903a6) (w 0x65c0ad8325068e 0xf0409581cc802b 0xe60dd840707e2 0x38201ec3090055)) (q (w 0x110c21c83f10902 0x126c20781bd037e 0x7d42b885650722 0x15a427c8325068e) (w 0x98c0f3403f82b6 0x12f4024c22b00fe 0x15c414c86e90aca 0x194c039803f0c2e))))) (q (q (q (q (w 0x441a3856706da 0x3c26b856f0a8a 0x145c2a6403f800e 0x10d42f782ef04b2) (w 0x1524036855d0722 0x13e2ad842f0a9e 0x3c270802909b5 0x4cc3064029800e)) (q (w 0x6ec1f483f3034a 0x5ec020859907fe 0xae401d404186da 0x16ba01dc1970146) (w 0x49402580150092 0x185c2dd851d0b92 0xa7c23083b2802b 0x540f584830072))) (q (q (w 0x65c020803b0c2e 0xdb4014815b000e 0x5ec02781d70022 0x441b6803f000e) (w 0x194001854e802b 0xce01984d68053 0x29c00d86cb0af9 0xe0401e85a48037)) (q (w 0xe4401c846100d2 0x6c001858b0b76 0xdb40ad8037032e 0x5400880290066) (w 0x16e2008c007001e 0x3c00884eb0006 0xe0108015000e 0xc0bd847b0aa9)))) (q (q (q (w 0xd942cd81128007 0xe001803507fa 0x9c2ae400789e6 0x3e2ad854f0a9a) (w 0x16e42dd82f30b49 0x173c04085b48023 0x56003802d06d6 0x13a2002c0050625)) (q (w 0x7940d1401b86ce 0x9e002802d0056 0x5600280610029 0xa600381a30009) (w 0x914014800b0b0d 0x5430b8027068e 0x2cc34f402b800e 0xcc05484aa8067))) (q (q (w 0x442dd81bb0722 0x3c30b802b0ace 0x9c1a38005002a 0x940eb8245000e) (w 0x1c01a802c800f 0x68c133824e800f 0x1c27982450a7e 0x75a002c003000a)) (q (w 0xda42bf4007803e 0x14bc0ef81e5003a 0xa400285730006 0xa4002857306da) (w 0xa002c0830007 0x1f4001400f82ce 0x99c0e340038a1a 0x1340ae401184b2))))))) (q (q (q (q (q (w 0x6043168626802b 0x760ca81370262 0x111c15980c306fd 0xe8c18580450572) (w 0x12042f380150302 0x74c1ff840307d2 0xd1c1928563052e 0x5601885970a06)) (q (w 0x185c2b1829702ad 0x130c09b8131002a 0x1b9c06b80d90062 0x5606b86c501ae) (w 0x19c000c01d0001 0x7606c801501ae 0x77405d80470019 0x99c13081f300c6))) (q (q (w 0x8ac13180430a2e 0x36413d801c801b 0x34000401d802a 0x7400a80d901ae) (w 0x16ec14285da8003 0x242b7400d8ae2 0x7e27c85650ace 0x962d282850b59)) (q (w 0x95410f81f70c5d 0x8c00b801104a6 0x157c0cb81568023 0x7c01282710022) (w 0x402b8245001a 0x4c400e861700ae 0x541a380d7026e 0x15b433286dc8003)))) (q (q (q (w 0xd9c09b81310cae 0x35c187802f0c2e 0x606c80150002 0x6441ac844f08ad) (w 0xe7c0b681c901f2 0x179c1db84350752 0x10ec21e82f908f2 0x10c15f8013096e)) (q (w 0x1374270866309d6 0xc9411581f504c6 0x13b427184cf002a 0x361a3800101b2) (w 0x914270800909d5 0xd1c27684cf002a 0x3426f801d09ba 0x35c000801b0002))) (q (q (w 0xc406b400189e6 0x1b9c06b40098a0a 0x1c1b080098012 0x6410740018002) (w 0x2c28640078456 0x91400386170c46 0x2400080d706ce 0x25c06b836707fa)) (q (w 0x1e063800e8003 0x1e00381a30001 0x2606b836d0a09 0x147c07f800b0c2d) (w 0x34c06880c5062a 0x1428680cb019e 0xdb400480070002 0x1606b836b06ce))))) (q (w 0x400280030d29 0xe01080018aaa 0x15cc00183650b01 0x1a0400040038002) (w 0x6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2577099 : (runProg 5 (evenMask 217) (s2577099,get4 s2577099 0) p2577099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h55 h59 h61 h67 h69 h73 h95 h120 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577099 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1780,Z3615,(R (R u1 Z18 1) u2 2)⟩,⟨Z654,(R Z2116 u73 73),Z3881,Z654⟩,⟨(R u82 Z1007 82),Z2446,Z3992,(R u82 Z1007 82)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2934 u59 59) u61 61),Z4094,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u7 Z305 7),Z1867,Z3716,(R u7 Z305 7)⟩,⟨Z781,(R (R Z2191 u47 47) u59 59),Z3924,Z781⟩,⟨(R u18 Z1094 18),(R u98 (R u82 Z2586 82) 98),(R Z4019 u96 96),(R u18 Z1094 18)⟩,⟨Z1413,(R (R Z3093 u59 59) u64 64),Z4119,Z1413⟩⟩,⟨⟨Z497,(R u98 Z1937 98),Z3763,Z497⟩,⟨(R u18 (R u1 Z836 1) 18),Z2230,Z3949,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1182,(R Z2670 u56 56),(R Z4048 u124 124),Z1182⟩,⟨Z1510,Z3339,Z4143,Z1510⟩⟩,⟨⟨Z557,(R u120 Z2040 120),Z3841,Z557⟩,⟨Z922,(R (R Z2323 u111 111) u125 125),(R Z3972 u112 112),Z922⟩,⟨Z1265,(R Z2804 u126 126),(R Z4066 u96 96),Z1265⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3505,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u34 Z1800 34),Z3620,(R u1 Z103 1)⟩,⟨Z694,(R u34 Z2128 34),Z3901,Z694⟩,⟨Z1053,Z2488,Z3998,Z1053⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2960 u123 123) u125 125),Z4104,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u7 Z314 7),Z1886,Z3724,(R u7 Z314 7)⟩,⟨Z786,(R (R Z2196 u47 47) u59 59),Z3929,Z786⟩,⟨Z1129,(R u55 Z2601 55),Z4034,Z1129⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z3198 u61 61) u64 64),Z4127,(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨Z518,(R u55 Z1970 55),Z3774,Z518⟩,⟨(R u82 (R u65 Z864 65) 82),Z2240,Z3955,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1196,(R u55 Z2703 55),Z4053,Z1196⟩,⟨Z1520,Z3452,(R Z4151 u126 126),Z1520⟩⟩,⟨⟨Z590,(R u120 Z2053 120),Z3859,Z590⟩,⟨Z961,Z2329,Z3976,Z961⟩,⟨(R Z1286 u73 73),(R u63 (R u55 Z2823 55) 63),(R Z4071 u96 96),(R Z1286 u73 73)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3572,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R u34 Z1813 34),Z3639,(R u7 (R u1 Z205 1) 7)⟩,⟨Z724,(R u98 Z2145 98),Z3906,Z724⟩,⟨(R Z1072 u69 69),Z2538,Z4006,(R Z1072 u69 69)⟩,⟨Z1398,Z2966,Z4108,Z1398⟩⟩,⟨⟨(R u7 Z320 7),Z1905,Z3739,(R u7 Z320 7)⟩,⟨Z797,(R (R Z2217 u111 111) u123 123),Z3935,Z797⟩,⟨(R u55 (R u7 Z1139 7) 55),(R (R Z2641 u119 119) u123 123),Z4038,(R u55 (R u7 Z1139 7) 55)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3317,(R Z4133 u112 112),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z528,(R (R Z2006 u71 71) u111 111),Z3813,Z528⟩,⟨(R u82 Z902 82),(R (R Z2270 u112 112) u124 124),Z3962,(R u82 Z902 82)⟩,⟨Z1214,(R (R Z2750 u119 119) u125 125),Z4057,Z1214⟩,⟨(R (R Z1630 u31 31) u64 64),Z3465,(R Z4157 u126 126),(R (R Z1630 u31 31) u64 64)⟩⟩,⟨⟨Z621,Z2076,Z3864,Z621⟩,⟨(R u18 Z971 18),Z2333,Z3983,(R u18 Z971 18)⟩,⟨(R u82 Z1316 82),(R u128 (R u120 Z2896 120) 128),(R (R Z4078 u96 96) u126 126),(R u82 Z1316 82)⟩,⟨(R u98 Z1736 98),Z3579,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u98 Z1829 98),Z3670,(R u1 Z212 1)⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u98 Z2157 98),(R Z3917 u126 126),(R (R (R Z775 u71 71) u95 95) u111 111)⟩,⟨(R u18 Z1077 18),(R u34 (R u18 Z2560 18) 34),(R Z4013 u124 124),(R u18 Z1077 18)⟩,⟨Z1403,Z3001,(R Z4113 u126 126),Z1403⟩⟩,⟨⟨(R u1 Z411 1),(R u34 Z1917 34),Z3758,(R u1 Z411 1)⟩,⟨Z814,Z2223,Z3942,Z814⟩,⟨(R (R Z1176 u71 71) u95 95),(R (R Z2646 u119 119) u123 123),Z4042,(R (R Z1176 u71 71) u95 95)⟩,⟨Z1503,Z3327,(R (R Z4139 u112 112) u124 124),Z1503⟩⟩,⟨⟨Z532,Z2011,Z3833,Z532⟩,⟨(R u82 Z912 82),(R (R Z2299 u47 47) u61 61),Z3968,(R u82 Z912 82)⟩,⟨Z1235,(R Z2776 u56 56),Z4062,Z1235⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3491,(R Z4166 u126 126),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z634,Z2091,Z3874,Z634⟩,⟨(R u18 Z985 18),Z2345,(R Z3987 u96 96),(R u18 Z985 18)⟩,⟨(R u82 Z1332 82),(R u120 (R Z2908 u119 119) 120),(R Z4086 u112 112),(R u82 Z1332 82)⟩,⟨Z1751,Z3595,Z1751,Z1751⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z1789,Z3616,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨Z660,(R u34 Z2119 34),Z3896,Z660⟩,⟨(R u82 Z1010 82),(R (R Z2458 u47 47) u64 64),Z3993,(R u82 Z1010 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2935 u59 59) u61 61),Z4098,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u7 Z308 7),Z1875,Z3718,(R u7 Z308 7)⟩,⟨Z783,(R Z2192 u47 47),(R Z3925 u96 96),Z783⟩,⟨(R u82 Z1103 82),(R u98 (R u82 Z2587 82) 98),Z4021,(R u82 Z1103 82)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z3094 u59 59) u64 64),(R Z4123 u126 126),(R (R Z1446 u96 96) u124 124)⟩⟩,⟨⟨Z498,(R u98 Z1942 98),Z3764,Z498⟩,⟨(R u18 (R u1 Z840 1) 18),Z2231,Z3951,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1184,(R u120 Z2680 120),(R Z4049 u126 126),Z1184⟩,⟨Z1513,Z3341,Z4144,Z1513⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R u120 Z2043 120),Z3848,(R (R Z564 u67 67) u73 73)⟩,⟨Z926,(R (R Z2325 u111 111) u125 125),Z3973,Z926⟩,⟨Z1274,(R u63 (R u55 Z2817 55) 63),(R Z4067 u96 96),Z1274⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3521,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨Z185,(R u34 Z1810 34),Z3632,Z185⟩,⟨Z695,(R u34 Z2131 34),Z3902,Z695⟩,⟨Z1058,Z2511,(R Z3999 u112 112),Z1058⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2961 u123 123) u125 125),(R Z4105 u112 112),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u7 Z315 7),Z1892,Z3733,(R u7 Z315 7)⟩,⟨Z787,Z2198,(R Z3931 u112 112),Z787⟩,⟨Z1130,(R u55 Z2606 55),(R Z4035 u96 96),Z1130⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z3199 u61 61) u64 64),Z4128,(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨Z522,(R u55 (R u7 Z1974 7) 55),Z3794,Z522⟩,⟨(R u82 (R u65 Z866 65) 82),Z2242,(R Z3959 u124 124),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1199,(R u55 Z2704 55),Z4054,Z1199⟩,⟨Z1617,Z3460,(R Z4152 u126 126),Z1617⟩⟩,⟨⟨Z613,(R u120 Z2056 120),Z3860,Z613⟩,⟨(R Z964 u67 67),Z2330,(R Z3979 u124 124),(R Z964 u67 67)⟩,⟨(R u18 Z1297 18),(R u63 (R u55 Z2824 55) 63),(R Z4073 u96 96),(R u18 Z1297 18)⟩,⟨(R u98 Z1730 98),Z3574,(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R u98 Z1826 98),Z3641,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z735 7),(R u98 Z2148 98),Z3908,(R u7 Z735 7)⟩,⟨(R Z1074 u69 69),Z2539,Z4007,(R Z1074 u69 69)⟩,⟨Z1399,Z2969,Z4109,Z1399⟩⟩,⟨⟨Z353,(R u34 Z1906 34),Z3741,Z353⟩,⟨Z804,(R (R Z2219 u111 111) u123 123),(R Z3938 u124 124),Z804⟩,⟨(R u55 Z1142 55),(R (R Z2642 u119 119) u123 123),Z4039,(R u55 Z1142 55)⟩,⟨Z1500,Z3318,(R Z4134 u112 112),Z1500⟩⟩,⟨⟨Z529,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3816,Z529⟩,⟨(R u82 Z903 82),(R (R Z2275 u112 112) u124 124),Z3964,(R u82 Z903 82)⟩,⟨(R u120 Z1215 120),(R (R Z2752 u119 119) u125 125),Z4058,(R u120 Z1215 120)⟩,⟨(R (R Z1631 u31 31) u64 64),Z3467,Z4159,(R (R Z1631 u31 31) u64 64)⟩⟩,⟨⟨Z628,Z2083,Z3866,Z628⟩,⟨(R u18 Z974 18),Z2339,Z3984,(R u18 Z974 18)⟩,⟨(R u82 Z1319 82),(R u128 (R u120 Z2899 120) 128),Z4080,(R u82 Z1319 82)⟩,⟨(R u98 Z1742 98),Z3589,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u98 Z1836 98),Z3697,(R u1 Z213 1)⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u98 Z2161 98),Z3919,(R (R (R Z776 u71 71) u95 95) u111 111)⟩,⟨(R u18 Z1083 18),(R u34 (R u18 Z2561 18) 34),(R Z4014 u124 124),(R u18 Z1083 18)⟩,⟨Z1404,(R (R Z3017 u124 124) u126 126),(R Z4115 u112 112),Z1404⟩⟩,⟨⟨(R u1 Z417 1),(R u34 Z1918 34),Z3759,(R u1 Z417 1)⟩,⟨(R (R Z827 u96 96) u112 112),Z2224,Z3945,(R (R Z827 u96 96) u112 112)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2647,Z4043,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨Z1504,Z3328,(R (R Z4140 u112 112) u126 126),Z1504⟩⟩,⟨⟨Z544,Z2013,Z3835,Z544⟩,⟨(R u82 Z914 82),(R (R Z2300 u47 47) u61 61),Z3969,(R u82 Z914 82)⟩,⟨Z1248,(R u120 Z2782 120),(R Z4063 u124 124),Z1248⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3495,(R (R Z4167 u124 124) u126 126),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z643,Z2093,Z3875,Z643⟩,⟨(R u82 Z997 82),Z2351,(R Z3988 u96 96),(R u82 Z997 82)⟩,⟨Z1341,Z2912,Z4090,Z1341⟩,⟨Z1769,Z3596,Z1769,Z1769⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1794 u67 67),Z3618,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z665 u69 69) u73 73),(R u34 Z2122 34),Z3897,(R (R Z665 u69 69) u73 73)⟩,⟨Z1023,(R (R Z2459 u47 47) u64 64),Z3994,Z1023⟩,⟨Z1370,(R (R Z2938 u59 59) u61 61),(R Z4100 u124 124),Z1370⟩⟩,⟨⟨(R u7 Z309 7),Z1880,Z3719,(R u7 Z309 7)⟩,⟨Z784,(R (R Z2193 u47 47) u59 59),Z3927,Z784⟩,⟨(R u82 Z1109 82),Z2594,Z4024,(R u82 Z1109 82)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z3096 u59 59) u64 64),(R Z4124 u112 112),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨Z512,Z1958,Z3765,Z512⟩,⟨(R u82 (R u65 Z859 65) 82),Z2233,(R Z3952 u112 112),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1187,(R Z2697 u124 124),(R Z4050 u96 96),Z1187⟩,⟨Z1515,Z3439,(R Z4149 u124 124),Z1515⟩⟩,⟨⟨Z565,Z2044,Z3854,Z565⟩,⟨Z940,(R (R Z2326 u111 111) u125 125),Z3974,Z940⟩,⟨(R Z1282 u73 73),(R u63 (R u55 Z2820 55) 63),(R Z4069 u96 96),(R Z1282 u73 73)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3524,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u34 Z1811 34),Z3635,(R (R Z190 u66 66) u67 67)⟩,⟨Z719,(R u34 Z2132 34),(R Z3903 u96 96),Z719⟩,⟨Z1064,Z2525,(R Z4000 u112 112),Z1064⟩,⟨Z1394,(R (R Z2964 u123 123) u125 125),Z4106,Z1394⟩⟩,⟨⟨(R u7 Z317 7),(R Z1900 u69 69),Z3735,(R u7 Z317 7)⟩,⟨Z793,Z2205,Z3933,Z793⟩,⟨(R u7 Z1135 7),(R u55 Z2607 55),Z4036,(R u7 Z1135 7)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3200 u61 61) u64 64),(R Z4131 u124 124),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z524,(R u55 (R u7 Z1977 7) 55),Z3799,Z524⟩,⟨(R u18 (R Z900 u2 2) 18),Z2253,(R Z3960 u126 126),(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1205 u56 56),(R (R Z2747 u119 119) u125 125),Z4055,(R Z1205 u56 56)⟩,⟨(R (R Z1628 u31 31) u64 64),Z3462,Z4155,(R (R Z1628 u31 31) u64 64)⟩⟩,⟨⟨Z614,Z2064,Z3861,Z614⟩,⟨(R Z967 u67 67),Z2331,(R Z3980 u126 126),(R Z967 u67 67)⟩,⟨(R u18 Z1299 18),(R u63 (R u55 Z2826 55) 63),(R Z4074 u96 96),(R u18 Z1299 18)⟩,⟨(R u98 Z1732 98),Z3575,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R u98 Z1827 98),Z3651,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z2151 98),(R Z3909 u112 112),(R (R Z747 u31 31) u47 47)⟩,⟨(R Z1075 u69 69),(R u34 (R u18 Z2551 18) 34),Z4008,(R Z1075 u69 69)⟩,⟨Z1400,Z2989,Z4111,Z1400⟩⟩,⟨⟨(R Z403 u71 71),(R u34 Z1911 34),Z3745,(R Z403 u71 71)⟩,⟨Z805,(R (R Z2221 u111 111) u123 123),(R Z3939 u126 126),Z805⟩,⟨(R u55 (R u7 Z1145 7) 55),(R Z2643 u119 119),Z4040,(R u55 (R u7 Z1145 7) 55)⟩,⟨Z1501,Z3321,(R Z4135 u112 112),Z1501⟩⟩,⟨⟨Z530,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3823,Z530⟩,⟨(R u82 Z906 82),Z2276,Z3965,(R u82 Z906 82)⟩,⟨(R u120 Z1218 120),Z2753,Z4059,(R u120 Z1218 120)⟩,⟨Z1659,Z3488,(R Z4160 u124 124),Z1659⟩⟩,⟨⟨Z630,Z2086,Z3868,Z630⟩,⟨(R u18 Z981 18),Z2341,Z3985,(R u18 Z981 18)⟩,⟨(R u82 Z1323 82),(R u128 (R u120 Z2900 120) 128),Z4082,(R u82 Z1323 82)⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3591,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩⟩,⟨⟨⟨Z287,(R u98 Z1839 98),Z3703,Z287⟩,⟨Z777,Z2170,Z3921,Z777⟩,⟨(R u18 Z1088 18),(R u98 (R u82 Z2577 82) 98),(R Z4015 u126 126),(R u18 Z1088 18)⟩,⟨Z1407,Z3087,Z4117,Z1407⟩⟩,⟨⟨(R u1 Z424 1),(R u34 Z1922 34),Z3760,(R u1 Z424 1)⟩,⟨Z830,Z2228,(R Z3946 u96 96),Z830⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2655,Z4044,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨Z1507,Z3333,Z4141,Z1507⟩⟩,⟨⟨Z545,Z2016,Z3837,Z545⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2302 u47 47) u61 61),Z3970,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1251,(R u120 Z2783 120),(R Z4064 u126 126),Z1251⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3496,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z647,Z2102,Z3878,Z647⟩,⟨(R u82 Z999 82),Z2362,Z3990,(R u82 Z999 82)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2922,Z4091,(R (R Z1363 u31 31) u59 59)⟩,⟨Z1777,Z3613,Z1777,Z1777⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z1796 u67 67),Z3619,(R u1 Z102 1)⟩,⟨Z690,(R u34 Z2125 34),Z3899,Z690⟩,⟨Z1046,(R (R Z2460 u47 47) u64 64),Z3996,Z1046⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2959 u123 123) u125 125),(R Z4102 u126 126),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u7 Z310 7),Z1881,Z3722,(R u7 Z310 7)⟩,⟨Z785,(R (R Z2195 u47 47) u59 59),Z3928,Z785⟩,⟨(R u82 Z1115 82),Z2598,(R Z4025 u112 112),(R u82 Z1115 82)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3196,Z4126,(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z513,(R u55 (R u7 Z1968 7) 55),Z3773,Z513⟩,⟨(R u82 (R u65 Z862 65) 82),Z2235,Z3954,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1190,Z2700,Z4052,Z1190⟩,⟨Z1516,Z3445,(R Z4150 u124 124),Z1516⟩⟩,⟨⟨Z588,(R u120 Z2047 120),Z3858,Z588⟩,⟨Z950,(R (R Z2328 u111 111) u125 125),Z3975,Z950⟩,⟨(R Z1285 u73 73),(R u63 (R u55 Z2821 55) 63),(R (R Z4070 u96 96) u112 112),(R Z1285 u73 73)⟩,⟨(R u34 Z1719 34),Z3546,(R u34 Z1719 34),(R u34 Z1719 34)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u34 Z1812 34),Z3637,(R (R Z191 u66 66) u67 67)⟩,⟨Z720,(R u34 Z2135 34),Z3905,Z720⟩,⟨(R Z1070 u69 69),Z2537,Z4005,(R Z1070 u69 69)⟩,⟨Z1395,Z2965,Z4107,Z1395⟩⟩,⟨⟨(R u7 Z318 7),(R Z1903 u69 69),Z3737,(R u7 Z318 7)⟩,⟨Z796,Z2211,Z3934,Z796⟩,⟨(R u55 Z1136 55),Z2630,Z4037,(R u55 Z1136 55)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z3201 u61 61) u64 64),(R Z4132 u126 126),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z525,(R (R Z2005 u111 111) u119 119),Z3800,Z525⟩,⟨(R u82 Z901 82),Z2258,Z3961,(R u82 Z901 82)⟩,⟨(R u120 Z1212 120),(R (R Z2748 u119 119) u125 125),(R Z4056 u112 112),(R u120 Z1212 120)⟩,⟨(R (R Z1629 u31 31) u64 64),Z3463,(R Z4156 u124 124),(R (R Z1629 u31 31) u64 64)⟩⟩,⟨⟨Z618,Z2070,Z3863,Z618⟩,⟨Z970,Z2332,Z3982,Z970⟩,⟨(R u18 Z1302 18),(R (R u55 Z2829 55) u56 56),(R (R Z4077 u96 96) u124 124),(R u18 Z1302 18)⟩,⟨(R u98 Z1735 98),Z3578,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u98 Z1828 98),Z3661,(R u1 Z211 1)⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u98 Z2154 98),(R Z3916 u124 124),(R (R (R Z774 u71 71) u95 95) u111 111)⟩,⟨Z1076,(R u34 (R u18 Z2557 18) 34),Z4012,Z1076⟩,⟨Z1401,Z2990,(R Z4112 u124 124),Z1401⟩⟩,⟨⟨(R Z404 u71 71),(R u34 Z1916 34),Z3756,(R Z404 u71 71)⟩,⟨Z808,(R (R Z2222 u111 111) u123 123),Z3940,Z808⟩,⟨(R u55 (R u7 Z1148 7) 55),(R (R Z2645 u119 119) u123 123),(R Z4041 u112 112),(R u55 (R u7 Z1148 7) 55)⟩,⟨Z1502,Z3325,(R Z4136 u112 112),Z1502⟩⟩,⟨⟨Z531,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3824,Z531⟩,⟨(R u82 Z909 82),(R (R Z2297 u47 47) u61 61),(R Z3966 u96 96),(R u82 Z909 82)⟩,⟨(R u120 Z1224 120),Z2762,Z4060,(R u120 Z1224 120)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3489,(R Z4161 u126 126),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z632,Z2089,Z3873,Z632⟩,⟨(R u18 Z983 18),Z2343,Z3986,(R u18 Z983 18)⟩,⟨(R u82 Z1329 82),(R u128 (R u120 Z2903 120) 128),Z4084,(R u82 Z1329 82)⟩,⟨Z1746,Z3593,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u7 Z302 7),Z1852,Z3706,(R u7 Z302 7)⟩,⟨Z780,Z2174,Z3923,Z780⟩,⟨(R u18 Z1089 18),(R u98 (R u82 Z2583 82) 98),(R Z4016 u126 126),(R u18 Z1089 18)⟩,⟨Z1412,(R (R Z3092 u59 59) u64 64),Z4118,Z1412⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1932 98),Z3762,(R u1 Z426 1)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2229,Z3948,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2656,Z4045,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨Z1509,Z3337,Z4142,Z1509⟩⟩,⟨⟨Z548,Z2020,Z3840,Z548⟩,⟨Z917,Z2320,Z3971,Z917⟩,⟨Z1262,(R u120 Z2795 120),(R Z4065 u96 96),Z1262⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3498,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z648,(R Z2112 u73 73),Z3879,Z648⟩,⟨(R u82 Z1000 82),Z2364,Z3991,(R u82 Z1000 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2933 u59 59) u61 61),Z4092,(R (R Z1364 u31 31) u59 59)⟩,⟨Z1778,Z3614,Z1778,Z1778⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2577099 ok2577099)
