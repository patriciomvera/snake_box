import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3162487) (lf 90119) (lf 90119)) (lf 319523) (lf 13893181639) (lf 1630362445917274154)) (node (node (lf 43433863553039) (lf 10940039198) (lf 43433863553039) (lf 43433863553039)) (lf 96218878664843) (lf 1504246261309030414) (lf 7718330419)) (node (node (lf 17044108140551) (lf 15033172035) (lf 17044108140551) (lf 17044108140551)) (lf 11289920812058490978322) (lf 1728663) (lf 3260675)) (node (lf 8043618172539877081226) (lf 103916399648939) (lf 139103053717661) (lf 3506497))) (node (node (node (lf 2617434119) (lf 83572547584016) (lf 2617434119) (lf 2617434119)) (lf 1482921) (lf 15638012103) (lf 110016824881924623227781164)) (node (node (lf 113810124955787) (lf 12482723875) (lf 113810124955787) (lf 113810124955787)) (lf 4094042157) (lf 53331750395921) (lf 68727597867093)) (node (node (lf 1302679) (lf 123159932829786) (lf 1302679) (lf 1302679)) (lf 7852204085) (lf 16711950537) (lf 3424537)) (node (lf 18144022454287) (lf 4094074909) (lf 123709890896033) (lf 3359055))) (node (node (node (lf 110511187435657) (lf 85772107743256) (lf 110511187435657) (lf 110511187435657)) (lf 1368199) (lf 129206509478091) (lf 16175194347)) (node (node (lf 7674566190327676371080) (lf 16107462768) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1360113478899417102) (lf 132506252353737) (lf 25099698290)) (node (node (lf 1269787) (lf 16107044965) (lf 1269787) (lf 1269787)) (lf 12416606359) (lf 120960977617050) (lf 3227941)) (node (lf 2214846493) (lf 1564859) (lf 15638225095) (lf 3440993))) (node (node (node (lf 13624369291) (lf 138548666662936) (lf 13624369291) (lf 13624369291)) (lf 15637815465) (lf 7315628109) (lf 132507192074449)) (node (node (lf 10403111059) (lf 133052584837166) (lf 10403111059) (lf 10403111059)) (lf 7583703085) (lf 133605361344659) (lf 139104664527069)) (node (node (lf 120407194837147) (lf 138554706460786) (lf 120407194837147) (lf 120407194837147)) (lf 8120639529) (lf 53332555702301) (lf 3522863)) (node (lf 6509830169) (lf 811075) (lf 62129453998121) (lf 3457387)))) (node (node (node (node (lf 1138823) (lf 3342711) (lf 1138823) (lf 1138823)) (lf 1368227) (lf 13893165191) (lf 131407411962027)) (node (node (lf 43432789794823) (lf 113260301500446) (lf 43432789794823) (lf 43432789794823)) (lf 129204227498123) (lf 1071971074416656526) (lf 134706483716275)) (node (node (lf 10268893331) (lf 16241279043) (lf 10268893331) (lf 10268893331)) (lf 133603213615283) (lf 1843413) (lf 3482023)) (node (lf 103914654638235) (lf 855787295844221098) (lf 9298167940976811344028) (lf 3195205))) (node (node (node (lf 13355786375) (lf 95667175669776) (lf 13355786375) (lf 13355786375)) (lf 1876149) (lf 14027399305) (lf 139104127639757)) (node (node (lf 113811198697607) (lf 13825064995) (lf 113811198697607) (lf 113811198697607)) (lf 12684992683) (lf 123709085573325) (lf 136905641320661)) (node (node (lf 10330320810210796666888) (lf 131956025983066) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12685058227) (lf 1117015867118911640) (lf 3277083)) (node (lf 88521357615255) (lf 8389107741) (lf 13060808269526108487714) (lf 3539279))) (node (node (node (lf 2885804043) (lf 95667712540696) (lf 2885804043) (lf 2885804043)) (lf 7046766631) (lf 129206375243915) (lf 1958123)) (node (node (lf 7674638256168252833928) (lf 16644333688) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 105015240155303) (lf 8265082710607389065360) (lf 8121032761)) (node (node (lf 50031738724379) (lf 16643981413) (lf 50031738724379) (lf 50031738724379)) (lf 12819259543) (lf 1810525) (lf 3162407)) (node (lf 53328528793625) (lf 1564831) (lf 16040878279) (lf 3539297))) (node (node (node (lf 95117487743115) (lf 102265050841116) (lf 95117487743115) (lf 95117487743115)) (lf 8560118009301034123400) (lf 15906480331) (lf 1085498367919587536)) (node (node (lf 14161240211) (lf 113262180548666) (lf 14161240211) (lf 14161240211)) (lf 132503030849709) (lf 7852433491) (lf 139104597410012)) (node (lf 120407060603019) (lf 16711622837) (lf 139103322218715) (lf 3211577)) (node (lf 123705863954589) (lf 696393) (lf 16175145161) (lf 3260781)))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (lf 434211) (lf 5436416071) (lf 1071985919098699946)) (node (node (lf 113809185431691) (lf 15369224222) (lf 113809185431691) (lf 113809185431691)) (lf 129205167022219) (lf 53331750412365) (lf 134156727894194)) (node (node (lf 10268893319) (lf 123159127523406) (lf 10268893319) (lf 10268893319)) (lf 133603213598867) (lf 2040033) (lf 3178761)) (node (lf 121508719763613) (lf 1548349) (lf 1843297) (lf 3162439))) (node (node (node (lf 11208417415) (lf 119856431841296) (lf 11208417415) (lf 11208417415)) (lf 11745435815) (lf 1663051) (lf 139104396091565)) (node (node (lf 7600842263877932630150) (lf 15033172003) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 15906250925) (lf 132505178595529) (lf 134706483601589)) (node (node (lf 10805780631) (lf 15033213024) (lf 10805780631) (lf 10805780631)) (lf 12416622741) (lf 1558296054712647754) (lf 3359007)) (node (lf 720663361889681550) (lf 103916399599773) (lf 827491) (lf 3359067))) (node (node (node (lf 9597722763) (lf 119856968712216) (lf 9597722763) (lf 9597722763)) (lf 3825541129) (lf 129207314768011) (lf 1958063)) (node (node (lf 3422740499) (lf 11677491246) (lf 3422740499) (lf 3422740499)) (lf 8781505959783715618958) (lf 63228026183699) (lf 16712114361)) (node (node (lf 50029859659787) (lf 131957099724906) (lf 50029859659787) (lf 50029859659787)) (lf 104465954128022) (lf 53332555816989) (lf 3195179)) (node (lf 18143888220177) (lf 3825606689) (lf 130857454813382) (lf 3309923))) (node (node (node (lf 95118293082253) (lf 123155772080156) (lf 95118293082253) (lf 95118293082253)) (lf 32438747488267) (lf 14027432077) (lf 1085498367650955440)) (node (node (lf 86321931657363) (lf 15369453626) (lf 86321931657363) (lf 86321931657363)) (lf 132503030833297) (lf 16443416787) (lf 1139544861982818492)) (node (lf 102815008776331) (lf 1116994424494424216) (lf 139103053766861) (lf 3506491)) (node (lf 88521223381137) (lf 1876169) (lf 15638012073) (lf 3408241)))) (node (node (node (node (lf 4764803079) (lf 3473789) (lf 4764803079) (lf 4764803079)) (lf 1384611) (lf 5436416009) (lf 68726792478765)) (node (node (lf 96217938927759) (lf 136350046027806) (lf 96217938927759) (lf 96217938927759)) (lf 1417261) (lf 62128917192783) (lf 2007157)) (node (node (lf 10671546515) (lf 131955220676686) (lf 10671546515) (lf 10671546515)) (lf 4094074931) (lf 2039961) (lf 3277077)) (node (lf 8117414157133615939724) (lf 8389107771) (lf 1585320401323032608) (lf 3424585))) (node (node (node (lf 40133852209159) (lf 131951059927056) (lf 40133852209159) (lf 40133852209159)) (lf 11342766215) (lf 99739700883462732043010058) (lf 9298240007368016167084)) (node (node (lf 97317584773263) (lf 1876131) (lf 97317584773263) (lf 97317584773263)) (lf 8707709976289488486540) (lf 132505178595473) (lf 9150688575524852891828)) (node (node (lf 12416393365) (lf 133055940280416) (lf 12416393365) (lf 12416393365)) (lf 16443154581) (lf 121510733439131) (lf 3490079)) (node (lf 855771350710796430) (lf 139100905906333) (lf 1876195) (lf 3539291))) (node (node (node (lf 10403045515) (lf 128653061865496) (lf 10403045515) (lf 10403045515)) (lf 11342766217) (lf 1053962173263995018) (lf 1657386792527921232)) (node (node (lf 10134659219) (lf 11677769774) (lf 10134659219) (lf 10134659219)) (lf 3288719401) (lf 133605361361107) (lf 1711436585663037532)) (node (node (lf 85232590957988797898440714) (lf 133057014022256) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1515577) (lf 68725718605853) (lf 3359023)) (node (lf 53328528777233) (lf 175925618933792) (lf 130857051930790) (lf 3309929))) (node (node (node (lf 1171471) (lf 133051376877596) (lf 1171471) (lf 1171471)) (lf 90067113590792198824411146) (lf 8707854109071898132620) (lf 7852679251)) (node (node (lf 954862087250813074) (lf 136351925076026) (lf 954862087250813074) (lf 954862087250813074)) (lf 1080961228892078224) (lf 16443482325) (lf 3162371)) (node (lf 120409073868939) (lf 1414163272303001626) (lf 123709890928797) (lf 3375425)) (node (lf 725166411895472272) (lf 125358554317000) (lf 1925227) (lf 3539313))))) (node (node (node (node (node (lf 155655) (lf 3211639) (lf 155655) (lf 155655)) (lf 352291) (lf 13893181639) (lf 1630361895557480490)) (node (node (lf 25840603750411) (lf 95668115193886) (lf 25840603750411) (lf 25840603750411)) (lf 129204361732267) (lf 1504245711217672206) (lf 7718199347)) (node (node (lf 1252013892092182534) (lf 1876035) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 12550840499) (lf 1630359) (lf 3293443)) (node (lf 1286173) (lf 103916399648923) (lf 139103053652125) (lf 3522881))) (node (node (node (lf 4764917767) (lf 85771570872336) (lf 4764917767) (lf 4764917767)) (lf 1876137) (lf 13490512009) (lf 139104396091627)) (node (node (lf 113811198697611) (lf 12483584058) (lf 113811198697611) (lf 113811198697611)) (lf 7315267629) (lf 62128917192777) (lf 68727597867061)) (node (node (lf 1237127) (lf 14630559834) (lf 1237127) (lf 1237127)) (lf 4094074901) (lf 15101141145) (lf 3490073)) (node (lf 1288047087694594070) (lf 8389107765) (lf 15101206689) (lf 3408207))) (node (node (node (lf 900812294652502150) (lf 86871619387416) (lf 900812294652502150) (lf 900812294652502150)) (lf 1384489) (lf 113813212455051) (lf 1974511)) (node (node (lf 7674638247921714299016) (lf 16241279011) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1360113478899384334) (lf 123709085524113) (lf 2039929)) (node (node (lf 17044376608779) (lf 16108003440) (lf 17044376608779) (lf 17044376608779)) (lf 12819308711) (lf 120960977551514) (lf 3260709)) (node (lf 53328528793629) (lf 12819325103) (lf 15638225063) (lf 3473761))) (node (node (node (lf 13624500363) (lf 86871887822876) (lf 13624500363) (lf 13624500363)) (lf 12416524425) (lf 7315496973) (lf 132507057856721)) (node (node (lf 12013723795) (lf 136351119769646) (lf 12013723795) (lf 12013723795)) (lf 7583703081) (lf 1089990970819895442) (lf 139104664527037)) (node (node (lf 102814874558611) (lf 138555109113976) (lf 102814874558611) (lf 102814874558611)) (lf 8120639513) (lf 68725987057693) (lf 3162419)) (node (lf 6509830161) (lf 598083) (lf 13282160193960214593576) (lf 3506539)))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (lf 1400995) (lf 13893165191) (lf 1071986469458690250)) (node (node (lf 43433863667727) (lf 119857371365406) (lf 43433863667727) (lf 43433863667727)) (lf 102816082649227) (lf 1071971074416623758) (lf 134706483585203)) (node (node (lf 87421443301511) (lf 16643981379) (lf 87421443301511) (lf 87421443301511)) (lf 12550824083) (lf 2040021) (lf 3514795)) (node (lf 121506840682651) (lf 855787295844221082) (lf 9298167940976811278492) (lf 3227973))) (node (node (node (lf 10134610055) (lf 102264245534736) (lf 10134610055) (lf 10134610055)) (lf 1026919682631073954) (lf 1908937) (lf 139104127639725)) (node (node (lf 113811198828687) (lf 13825761358) (lf 113811198828687) (lf 113811198828687)) (lf 11611234445) (lf 132505178595533) (lf 136905641320629)) (node (node (lf 10330428900450345598996) (lf 133055537627226) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12148170901) (lf 1794139) (lf 3293467)) (node (lf 88521357582479) (lf 95509714816837451367415836) (lf 16309379299) (lf 3162451))) (node (node (node (lf 5033287691) (lf 102264782405656) (lf 5033287691) (lf 5033287691)) (lf 3825606697) (lf 129207314800843) (lf 16040943823)) (node (node (lf 1204243) (lf 16912449571) (lf 1204243) (lf 1204243)) (lf 7010555477762724118670) (lf 8855446076609772716176) (lf 1693419988130267192)) (node (node (lf 32437673615379) (lf 16644874360) (lf 32437673615379) (lf 32437673615379)) (lf 12013854871) (lf 53332555817045) (lf 3211559)) (node (lf 2214846481) (lf 12819226783) (lf 16040878247) (lf 3162467))) (node (node (node (lf 112709673787531) (lf 10469531676) (lf 112709673787531) (lf 112709673787531)) (lf 1400875) (lf 13758980237) (lf 1085498367919587504)) (node (node (lf 14161436819) (lf 119859250413626) (lf 14161436819) (lf 14161436819)) (lf 97318524493969) (lf 6241820693) (lf 139104597409980)) (node (lf 120409073885339) (lf 12416524441) (lf 123709890977949) (lf 3359035)) (node (lf 88521357598865) (lf 11953940565911115726914) (lf 16175145129) (lf 3342701)))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (lf 368681) (lf 7047028807) (lf 1941613)) (node (node (lf 87420906365063) (lf 128653464518686) (lf 87420906365063) (lf 87420906365063)) (lf 6862972516324592599178) (lf 62127843434573) (lf 134156727763122)) (node (node (lf 10268893319) (lf 13825253454) (lf 10268893319) (lf 10268893319)) (lf 8929061900174174208146) (lf 1843353) (lf 3457297)) (node (lf 6936696433977169445004) (lf 4094124085) (lf 53332555735073) (lf 3211591))) (node (node (node (lf 13355901063) (lf 123154966773776) (lf 13355901063) (lf 13355901063)) (lf 11745435815) (lf 58829979639883) (lf 132507057627309)) (node (node (lf 7600842271574514024582) (lf 15033720928) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 12684992653) (lf 114912858284177) (lf 139104933028053)) (node (node (lf 10268893321) (lf 15369764960) (lf 10268893321) (lf 10268893321)) (lf 16443187381) (lf 1558296054712647706) (lf 3408159)) (node (lf 855771900802187414) (lf 139100906021037) (lf 860261) (lf 3391835))) (node (node (node (lf 10403029131) (lf 123155503644696) (lf 10403029131) (lf 10403029131)) (lf 7046897705) (lf 1053962173398221003) (lf 16040714415)) (node (node (lf 5570224147) (lf 113261375242286) (lf 5570224147) (lf 5570224147)) (lf 8781505959233624260750) (lf 12470512450370236071954) (lf 16712016057)) (node (node (lf 50031738740763) (lf 133056611369066) (lf 50031738740763) (lf 50031738740763)) (lf 101167016493206) (lf 68725718605909) (lf 3244331)) (node (lf 2214830105) (lf 175925887434800) (lf 130857454813350) (lf 3342691))) (node (node (node (lf 112710479126669) (lf 15369207836) (lf 112710479126669) (lf 112710479126669)) (lf 58827831894059) (lf 15906611405) (lf 1085497268139327664)) (node (node (lf 99516339626131) (lf 128655343566906) (lf 99516339626131) (lf 99516339626131)) (lf 132503030800529) (lf 1810645) (lf 1139544861982818492)) (node (lf 120407194820747) (lf 1531963) (lf 121510733389981) (lf 3522875)) (node (lf 123705863938201) (lf 1745101) (lf 136905372803273) (lf 3457393)))) (node (node (node (node (lf 1543626759) (lf 3506557) (lf 1543626759) (lf 1543626759)) (lf 1417379) (lf 12101532530700077023240) (lf 68727060930605)) (node (node (lf 113810124972175) (lf 138549069316126) (lf 113810124972175) (lf 113810124972175)) (lf 3288703019) (lf 53331750412305) (lf 68727597867123)) (node (node (lf 1237139) (lf 133054732320846) (lf 1237139) (lf 1237139)) (lf 7852171315) (lf 16711950549) (lf 3211543)) (node (lf 8117414155484147122316) (lf 33539064504349) (lf 193520556703776) (lf 3162443))) (node (node (node (lf 9740205152083120300038) (lf 133050571571216) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11745419399) (lf 99740291179273090748661770) (lf 8855504637150434525356)) (node (node (lf 114910844559503) (lf 15704342563) (lf 114910844559503) (lf 114910844559503)) (lf 1433647) (lf 132506252353741) (lf 9298262528114529304756)) (node (node (lf 12416458905) (lf 136354475212896) (lf 12416458905) (lf 12416458905)) (lf 9002857885867424759956) (lf 120410684874907) (lf 3522847)) (node (lf 1318945) (lf 851282596235411612) (lf 1908965) (lf 3318163))) (node (node (node (lf 11476787339) (lf 131951596797976) (lf 11476787339) (lf 11476787339)) (lf 15637749927) (lf 1053962173398212746) (lf 1657386792527921200)) (node (node (lf 10403094675) (lf 15369355310) (lf 10403094675) (lf 10403094675)) (lf 3288719377) (lf 16309248211) (lf 1711436585663037500)) (node (node (lf 87421711769747) (lf 136355548954736) (lf 87421711769747) (lf 87421711769747)) (lf 3825639449) (lf 68725987057749) (lf 3408175)) (node (lf 6509830173) (lf 581699) (lf 1908841) (lf 3342697))) (node (node (node (lf 43431850270727) (lf 136349911810076) (lf 43431850270727) (lf 43431850270727)) (lf 90068884478223274941366282) (lf 1695823) (lf 7852679219)) (node (node (lf 954862087519273109) (lf 138550948364346) (lf 954862087519273109) (lf 954862087519273109)) (lf 1466419) (lf 14832803989) (lf 3187075)) (node (lf 6862900449933387776138) (lf 1414163272302936090) (lf 139103322218701) (lf 3408193)) (node (lf 1008894837821505688) (lf 1630279) (lf 59930564976683) (lf 3277173))))) (node (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (lf 417827) (lf 1646791) (lf 130307900334283)) (node (node (lf 43432789794827) (lf 102265185058846) (lf 43432789794827) (lf 43432789794827)) (lf 102815948431499) (lf 1071971074416656582) (lf 63228563054643)) (node (node (lf 87421443301523) (lf 15704342595) (lf 87421443301523) (lf 87421443301523)) (lf 12148170899) (lf 14161600663) (lf 3326211)) (node (lf 85837127663781805736280084) (lf 105015911276715) (lf 9298167940976811344076) (lf 3547567))) (node (node (node (lf 9597689991) (lf 86871082516496) (lf 9597689991) (lf 9597689991)) (lf 1482925) (lf 1712329) (lf 132507057873101)) (node (node (lf 96217938911367) (lf 548899) (lf 96217938911367) (lf 96217938911367)) (lf 7315365933) (lf 53331750363153) (lf 112434528969722038816768052)) (node (node (lf 1253401) (lf 15369715802) (lf 1253401) (lf 1253401)) (lf 7852236853) (lf 16711950489) (lf 3522841)) (node (lf 1288047087694594062) (lf 4094009373) (lf 123709823778976) (lf 3457359))) (node (node (node (lf 1138699) (lf 10200834072) (lf 1138699) (lf 1138699)) (lf 3288670247) (lf 129207314784459) (lf 16175194319)) (node (node (lf 7674638256168252850316) (lf 16241680498) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1360112928808026126) (lf 132505178546321) (lf 8121131113)) (node (node (lf 32437673631771) (lf 16241279077) (lf 32437673631771) (lf 32437673631771)) (lf 12416508055) (lf 990912328639266970) (lf 3309861)) (node (lf 18144022437905) (lf 12819325087) (lf 16040927399) (lf 3490145))) (node (node (node (lf 7453250302387237781643) (lf 10940022812) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15637881001) (lf 14027432139) (lf 132507057660081)) (node (node (lf 14161207443) (lf 138550143057966) (lf 14161207443) (lf 14161207443)) (lf 7583703057) (lf 1744981) (lf 139104664395965)) (node (lf 120407060603027) (lf 11511308765289616048152) (lf 123709890978005) (lf 3309875)) (node (lf 88521357631641) (lf 630851) (lf 13282196222757233557544) (lf 3539307)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (lf 1466531) (lf 1630343) (lf 1071986469458690218)) (node (node (lf 87420906365067) (lf 123155906297886) (lf 87420906365067) (lf 87420906365067)) (lf 129205167055019) (lf 1071970524325265550) (lf 133605898215603)) (node (node (lf 10671562903) (lf 16912449603) (lf 10671562903) (lf 10671562903)) (lf 16308986035) (lf 1745049) (lf 3547567)) (node (lf 121508719730843) (lf 855787295844155546) (lf 9298154428528259072156) (lf 3293509))) (node (node (node (lf 11208351879) (lf 9664225296) (lf 11208351879) (lf 11208351879)) (lf 1368103) (lf 1646729) (lf 130307900154029)) (node (node (lf 6420178585566483398790) (lf 14630469667) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 15906218155) (lf 114912858316945) (lf 139104664576213)) (node (node (lf 10330428900450345598984) (lf 136354072559706) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 16443154611) (lf 51133398278171) (lf 3391773)) (node (lf 105014031999119) (lf 103916399665309) (lf 1089999767986790562) (lf 3277139))) (node (node (node (lf 2885902347) (lf 10201096216) (lf 2885902347) (lf 2885902347)) (lf 3288670217) (lf 120410416439435) (lf 16040943791)) (node (node (lf 5570207763) (lf 16912769148) (lf 5570207763) (lf 5570207763)) (lf 8781505959783715651750) (lf 1728595) (lf 16712114409)) (node (node (lf 50029859659795) (lf 16912449637) (lf 50029859659795) (lf 50029859659795)) (lf 12819161239) (lf 53332555817037) (lf 3309863)) (node (lf 53328528793617) (lf 4094107697) (lf 15235342503) (lf 3195235))) (node (node (node (lf 95118293049483) (lf 113260167282716) (lf 95118293049483) (lf 95118293049483)) (lf 32438747504683) (lf 14832771277) (lf 8892402629997261095088)) (node (node (lf 7748434236364146507923) (lf 123157785346106) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849705) (lf 1745107) (lf 139104597278908)) (node (lf 102815008776339) (lf 16711622825) (lf 139103053766869) (lf 3391803)) (node (lf 123705863954585) (lf 1679561) (lf 16712016073) (lf 3285391)))) (node (node (node (node (lf 89070240874630) (lf 3391869) (lf 89070240874630) (lf 89070240874630)) (lf 434217) (lf 4899528713) (lf 68727060930667)) (node (node (lf 96216999387271) (lf 131951999451166) (lf 96216999387271) (lf 96216999387271)) (lf 8633859947400709554314) (lf 53331750412361) (lf 1099011914909499570)) (node (node (lf 1253527) (lf 15369617486) (lf 1253527) (lf 1253527)) (lf 1482805) (lf 2040009) (lf 3490065)) (node (lf 8117288054694580748428) (lf 4094124077) (lf 193520556802128) (lf 3293511))) (node (node (node (lf 13356032135) (lf 15369109520) (lf 13356032135) (lf 13356032135)) (lf 11342766215) (lf 50033081278475) (lf 139104127393965)) (node (node (lf 1187857) (lf 1876003) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 132506252353743) (lf 139104933028021)) (node (node (lf 10805780629) (lf 128657893703776) (lf 10805780629) (lf 10805780629)) (lf 12685058197) (lf 1558296054712582170) (lf 3440927)) (node (lf 855771900802187406) (lf 139100906021021) (lf 893029) (lf 3473755))) (node (node (node (lf 11476770955) (lf 10201374744) (lf 11476770955) (lf 11476770955)) (lf 11879653543) (lf 981897982156300426) (lf 1974385)) (node (node (lf 3422773267) (lf 119858445107246) (lf 3422773267) (lf 3422773267)) (lf 1450033) (lf 14698586323) (lf 136905574121656)) (node (node (lf 50031738707987) (lf 136355146301546) (lf 50031738707987) (lf 50031738707987)) (lf 104465954029718) (lf 51133398294557) (lf 3309867)) (node (lf 53328528777241) (lf 175925887434784) (lf 127558517047462) (lf 3178857))) (node (node (node (lf 112711552868493) (lf 128653330300956) (lf 112711552868493) (lf 112711552868493)) (lf 58827026554891) (lf 14832738445) (lf 1990771)) (node (node (lf 99516339658901) (lf 131953878499386) (lf 99516339658901) (lf 99516339658901)) (lf 797232803100295312) (lf 2007253) (lf 1958079)) (node (lf 120409073901723) (lf 33539064422427) (lf 139103053766813) (lf 3277117)) (node (lf 123705863938193) (lf 1876173) (lf 136905372803241) (lf 3482023)))) (node (node (node (node (lf 2617368583) (lf 3539325) (lf 2617368583) (lf 2617368583)) (lf 1482915) (lf 14027399367) (lf 110016382146554406048989228)) (node (node (lf 113811198713999) (lf 11677319203) (lf 113811198713999) (lf 113811198713999)) (lf 4094009387) (lf 62127843434513) (lf 68727329415253)) (node (node (lf 10671546503) (lf 136353267253326) (lf 10671546503) (lf 10671546503)) (lf 4094107701) (lf 15101239449) (lf 3277079)) (node (lf 8117414157133615890572) (lf 68723570860085) (lf 15101305041) (lf 3244363))) (node (node (node (lf 84122371432583) (lf 136349106503696) (lf 84122371432583) (lf 84122371432583)) (lf 1433767) (lf 99740291233316286277107722) (lf 9298226494919463764140)) (node (node (lf 114910844690577) (lf 15704809578) (lf 114910844690577) (lf 114910844690577)) (lf 26941189349391) (lf 123709085556881) (lf 9298276040562678857908)) (node (node (lf 12416393353) (lf 138553498501216) (lf 12416393353) (lf 12416393353)) (lf 12819308723) (lf 120960977617098) (lf 3178789)) (node (lf 18144022470681) (lf 1135011022429913260) (lf 1941733) (lf 3375457))) (node (node (node (lf 13624270987) (lf 133051108442136) (lf 13624270987) (lf 13624270987)) (lf 12416589993) (lf 1679437) (lf 1657386792527724592)) (node (node (lf 12013707411) (lf 128654538260526) (lf 12013707411) (lf 12013707411)) (lf 7583703087) (lf 14698569875) (lf 1711436585662906428)) (node (node (lf 87421711769739) (lf 138554572243056) (lf 87421711769739) (lf 87421711769739)) (lf 8120639541) (lf 53332555767837) (lf 3457327)) (node (lf 2214797329) (lf 614467) (lf 66528037642313) (lf 3359083))) (node (node (node (lf 25840603766799) (lf 138548935098396) (lf 25840603766799) (lf 25840603766799)) (lf 90068884532266470469812234) (lf 1504246261309063238) (lf 64329148424243)) (node (node (lf 1237015) (lf 13825065027) (lf 1237015) (lf 1237015)) (lf 63225878454323) (lf 16443416725) (lf 3195139)) (node (lf 8043492070650799079562) (lf 1414162721943142426) (lf 123709890863261) (lf 3440961)) (node (lf 1008894837821472912) (lf 43435608825863) (lf 1630362445917470794) (lf 3309941))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3309943) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 811043) (lf 1695943) (lf 130307900334251)) (node (node (lf 25840603750407) (lf 10603749406) (lf 25840603750407) (lf 25840603750407)) (lf 129205167038635) (lf 936862535504150670) (lf 134706483716307)) (node (node (lf 10268893331) (lf 16107044931) (lf 10268893331) (lf 10268893331)) (lf 16308936883) (lf 14094483606) (lf 3350935)) (node (lf 85837127663781805736280076) (lf 7010609527555859234970) (lf 8265136760400524181660) (lf 3178821))) (node (node (node (lf 11208302727) (lf 10939924496) (lf 11208302727) (lf 11208302727)) (lf 1876141) (lf 15638077641) (lf 132507057873069)) (node (node (lf 113810124955783) (lf 1335363) (lf 113810124955783) (lf 113810124955783)) (lf 11879686315) (lf 62128917192721) (lf 139104933028083)) (node (node (lf 31337759301641) (lf 128657491050586) (lf 31337759301641) (lf 31337759301641)) (lf 12416622771) (lf 16711753881) (lf 3244315)) (node (lf 1288047087694561294) (lf 8389107757) (lf 1859683) (lf 3490127))) (node (node (node (lf 1812062219) (lf 10939990040) (lf 1812062219) (lf 1812062219)) (lf 3825541159) (lf 120410282221707) (lf 16175194287)) (node (node (lf 7674638256168252850312) (lf 16643981347) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 105015240155307) (lf 132506252353681) (lf 8121131065)) (node (node (lf 50029859676187) (lf 16242221170) (lf 50029859676187) (lf 50029859676187)) (lf 12819259559) (lf 120410617757850) (lf 3326245)) (node (lf 2214846489) (lf 1564847) (lf 15637995687) (lf 3514795))) (node (node (node (lf 86321394720907) (lf 95667980976156) (lf 86321394720907) (lf 86321394720907)) (lf 15637749897) (lf 14832738507) (lf 132506789224625)) (node (node (lf 12013756563) (lf 12482797626) (lf 12013756563) (lf 12013756563)) (lf 97318524526737) (lf 6241820755) (lf 139104127525053)) (node (lf 102814874558603) (lf 12416622745) (lf 123709890977997) (lf 3326259)) (node (lf 88521357631633) (lf 696387) (lf 16712081641) (lf 3244397)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (lf 1859747) (lf 1646665) (lf 1071986469458493610)) (node (node (lf 96216999387275) (lf 10604027934) (lf 96216999387275) (lf 96216999387275)) (lf 129204361715851) (lf 1712209) (lf 134156727894226)) (node (node (lf 10671562903) (lf 119860592590926) (lf 10671562903) (lf 10671562903)) (lf 16308920467) (lf 1843401) (lf 3383707)) (node (lf 103914654638229) (lf 855786745484361882) (lf 9298167940976408625308) (lf 3342661))) (node (node (node (lf 13355835527) (lf 113259361976336) (lf 13355835527) (lf 13355835527)) (lf 1324080283297005574) (lf 15638012041) (lf 139104396091597)) (node (node (lf 7600770206283894702214) (lf 14631067738) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 12685025453) (lf 123709085573321) (lf 139104664576181)) (node (node (lf 10330428900450345582600) (lf 138553095848026) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12685090997) (lf 50033349713947) (lf 3522845)) (node (lf 7010483411371519295630) (lf 139100906021045) (lf 1876069) (lf 3342675))) (node (node (node (lf 5033385995) (lf 113259898847256) (lf 5033385995) (lf 5033385995)) (lf 7046832169) (lf 129206509461643) (lf 1958095)) (node (node (lf 1812127763) (lf 102266258800686) (lf 1812127763) (lf 1812127763)) (lf 8781505959783715651726) (lf 63228026200147) (lf 136905641238713)) (node (node (lf 32437673615371) (lf 16913309820) (lf 32437673615371) (lf 32437673615371)) (lf 104465954128038) (lf 68725987057755) (lf 3326247)) (node (lf 6509830175) (lf 4094042145) (lf 16040648871) (lf 3260771))) (node (node (node (lf 112710479093899) (lf 119857237147676) (lf 112710479093899) (lf 112710479093899)) (lf 58827831877675) (lf 15906513101) (lf 1085498367919390896)) (node (node (lf 10182981059645553156114) (lf 12483076154) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132503030849681) (lf 14832804051) (lf 139104060407996)) (node (lf 120407194820755) (lf 16711622809) (lf 121510733455517) (lf 3473723)) (node (lf 123705863954577) (lf 1745097) (lf 16712016041) (lf 3375473)))) (node (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (lf 10773348927599370633250) (lf 7047094345) (lf 62129722712109)) (node (node (lf 113809185431687) (lf 133051511095326) (lf 113809185431687) (lf 113809185431687)) (lf 8633913990596238000266) (lf 62127843434569) (lf 133605831098546)) (node (node (lf 10671546515) (lf 128656685744206) (lf 10671546515) (lf 10671546515)) (lf 3825639475) (lf 1646745) (lf 3522833)) (node (lf 8117414157133615939732) (lf 4094124061) (lf 193520556802080) (lf 3342663))) (node (node (node (lf 13745036271623) (lf 128652524994576) (lf 13745036271623) (lf 13745036271623)) (lf 1384615) (lf 58829174300683) (lf 9298240007368016167116)) (node (node (lf 82209907429036952849072136) (lf 1335397) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906218125) (lf 123709085573265) (lf 9298276040563618513076)) (node (node (lf 10268876937) (lf 131956428636256) (lf 10268876937) (lf 10268876937)) (lf 16443220149) (lf 1558295504352788506) (lf 3473695)) (node (lf 855771900802154638) (lf 139100905971869) (lf 958565) (lf 3490139))) (node (node (node (lf 13624254603) (lf 15369175064) (lf 13624254603) (lf 13624254603)) (lf 12416524455) (lf 1053955576194228362) (lf 62129722695761)) (node (node (lf 5570256915) (lf 123156980039726) (lf 5570256915) (lf 5570256915)) (lf 3288719405) (lf 16309199059) (lf 2072701)) (node (node (lf 50031738707979) (lf 138554169589866) (lf 50031738707979) (lf 50031738707979)) (lf 104465551376534) (lf 51133398229021) (lf 3326251)) (node (lf 2214830097) (lf 175925887369248) (lf 130857454583974) (lf 3211625))) (node (node (node (lf 112711552966797) (lf 131951865233436) (lf 112711552966797) (lf 112711552966797)) (lf 58827831861259) (lf 15906480269) (lf 7852679267)) (node (node (lf 117108525703317) (lf 133053390143546) (lf 117108525703317) (lf 117108525703317)) (lf 1080961229026328744) (lf 1745045) (lf 1949886)) (node (lf 120409073868947) (lf 1414163272303001642) (lf 139103322218709) (lf 3350935)) (node (lf 123705863905425) (lf 1876181) (lf 9150666052578913616040) (lf 3506545)))) (node (node (node (node (lf 4764852231) (lf 3383707) (lf 4764852231) (lf 4764852231)) (lf 1417385) (lf 1646791) (lf 110016824868412175078228012)) (node (node (lf 96217938911371) (lf 11678277678) (lf 96217938911371) (lf 96217938911371)) (lf 7315234859) (lf 62128917192781) (lf 68727329415221)) (node (node (lf 10671546503) (lf 138552290541646) (lf 10671546503) (lf 10671546503)) (lf 3825639445) (lf 16711852185) (lf 3375385)) (node (lf 1302559) (lf 68723570860061) (lf 15101304993) (lf 3293515))) (node (node (node (lf 92919001391241) (lf 138548129792016) (lf 92919001391241) (lf 92919001391241)) (lf 11745419399) (lf 120410416455883) (lf 9298240007367613317292)) (node (node (lf 6493974569610265067656) (lf 16107044899) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1360113478899417126) (lf 132505178579089) (lf 991347)) (node (node (lf 6789122479188201341064) (lf 15705350250) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416606375) (lf 990912328639266970) (lf 3195173)) (node (lf 18144022470673) (lf 1135011022027194524) (lf 2007269) (lf 3408225))) (node (node (node (lf 11476885643) (lf 136349643374616) (lf 11476885643) (lf 11476885643)) (lf 11879653513) (lf 7315529805) (lf 1657386792259289136)) (node (node (lf 14161191059) (lf 131953073193006) (lf 14161191059) (lf 14161191059)) (lf 62125695688721) (lf 16309182611) (lf 1711436585126035516)) (node (node (lf 102815008792731) (lf 136355683172466) (lf 102815008792731) (lf 102815008792731)) (lf 3825541145) (lf 68725987057741) (lf 3506479)) (node (lf 53328528744465) (lf 680003) (lf 66528037642281) (lf 3391851))) (node (node (node (lf 43432789811215) (lf 10603487262) (lf 43432789811215) (lf 43432789811215)) (lf 102816082665643) (lf 1504246261309063182) (lf 7718330451)) (node (node (lf 17044108140563) (lf 14630469699) (lf 17044108140563) (lf 17044108140563)) (lf 63225878437907) (lf 1728711) (lf 3227907)) (node (lf 8043618171440365453450) (lf 105016045559979) (lf 139103322218653) (lf 3473729)) (node (lf 1008894837687255184) (lf 1468213065706651654) (lf 1630362445917470762) (lf 3342709))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x259641982df11ad 0x20a24b3c5b50c3d 0x11f24b4c2e505ba 0x10941fc496b8932) (w 0x123420e848892db 0x25c640f873092df 0x207c3bc49738ef2 0x25de4b983d692eb)) (q (w 0x73c4bcc1530345 0x25ee496889911f2 0x1e0a4bec05b0159 0x26061ec897f8e1a) (w 0x1ce41ec870b0f01 0x26160a0838a9307 0x1df4405c80d1015 0x26260a988ec930f))) (q (q (w 0xfe24c5c5ab0ba1 0x207c3ac498d8a2e 0x26460e7859a931f 0x1daa4c9c9710f79) (w 0x129c4124995903e 0x1eec3a24997912a 0x26661f582170f1a 0x1d624cdc1e30b35)) (q (w 0x112c29e499d92ea 0x26861ac8350933f 0x25b24d1c25b0bed 0x2696245896d88ca) (w 0xfe24d3c81f0fdd 0x1cea259c4ad0966 0x54c0d2873b8e1a 0x1e2c40287e69353)))) (q (q (q (w 0x1c5230fc3eb0c3e 0xa3416947158f8e 0x26b64c787ee9357 0x21da4d7c2dd07b1) (w 0x1cda4d8c9290aa2 0x21da4d9c75d0fea 0xe5c43749b5872e 0x42c0db49b787aa)) (q (w 0x26ee0a981a49373 0x269424649bd839e 0x26fe13982c0934b 0x20ca4e0c883110a) (w 0x524e1c1cf0396 0x122a4e2c20d0622 0x7bc0db49c7896e 0x1cf440787629393))) (q (q (w 0x6e23b1c2170602 0xe641e949cb8242 0x273e19986bc939b 0x692013c0270085) (w 0xe444c249d19366 0x1de439b83d5034a 0x1d643ae870f0e12 0xaa415686ea930b)) (q (w 0x27564ca877893a7 0xb0a4ebc6230cd1 0x69c39b87090eba 0x276e276896c93b3) (w 0x27762a185410b4a 0x1a4a4efc23d0ba5 0x25cc0d349e18d4e 0x205c3df49e387ae))))) (q (q (q (q (w 0x43c0db49e5902a 0x27a608781b293cf 0x1c3c40949eb9106 0x27be3e387c493db) (w 0x27ce2cc89f18f02 0x1fd43d249f587ae 0x1c3c3ac82c28f4b 0x27de1eb87598ef2)) (q (w 0x1ef438787a10901 0x1e9e3e387a693f3 0x27b439849fb8ebe 0x27b64c985988e63) (w 0x27f640a88170ef5 0x27fe38587c50b31 0x1f14385878107ad 0x5940b480149403))) (q (q (w 0x281640f87b09407 0x1c2c3b84a078f7a 0x282e40b876c9413 0x28243db4a0d8e66) (w 0x228c50188ea9413 0x22be45780149407 0x280c0b5816302ce 0x283e50288129407)) (q (w 0x52508c8cd0029 0x228c00a48b39166 0x284e25783f89147 0x284a50ac4070909) (w 0x15dc1fc4a138ace 0x10fc2a14a178af6 0x14344c64a198ae2 0x286e11e82cc931b)))) (q (q (q (w 0x1d7250ec9f51119 0xeec375475d8e12 0x89c11485bd0b7e 0x288625483f8943f) (w 0x22e61fc88b90029 0x1ba2511c2fb06f1 0x25b4512c5bd0b7e 0x289e2b485a50a7a)) (q (w 0x1fe2514c46f0dd1 0x1e0e3c1865f0e1a 0x1d82515c3c70ded 0x8f41ab47618e1a) (w 0x28be32886f6945b 0x2052518c57107f1 0x1c2c39c4815902e 0x1da4408873e8e17))) (q (q (w 0xdbc1a84739842e 0x5c405081b49467 0x28de3c383ea946b 0x28e62de85bf0dd5) (w 0x23364a788cd0455 0x1c1e10b87070e8d 0xcfc00a805905a5 0x9fc1c6838901ce)) (q (w 0x16fc34847478782 0xe3a51ec5b91477 0x5c40da8a3f80b6 0x290e4c787bc9483) (w 0x2916104820d06ad 0x5d40b8816d115d 0x292614682cc948f 0x6e2525c62f0cd1)))))) (q (q (q (q (q (w 0x2ac0dc4a4d813e 0x29463538690949f 0x1e82529c5ab0c19 0x295e3de8a55903e) (w 0x257252cc8170f65 0x101c2454a5b8bce 0x297e3d2873694bb 0x18bc3374a618902)) (q (w 0x121402e80ac94c7 0x113429e4a658916 0x8f432885d694cf 0x29ae11e82d294d3) (w 0x29b61cc839710f9 0x29be43c839711ed 0x29c643383a911c9 0xd92539c983034d))) (q (q (w 0x5239cc9490e72 0x291400a4a75913e 0x22ae4558014948b 0x29de2dc85bf0d1d) (w 0x29e62c183b90335 0x1bd412a825b0ce1 0x16ec2df86d494f7 0x1094215867094fb)) (q (w 0x109423284ca94ff 0x1fca540c48b091a 0x183c2d64a838e12 0x15644904a8580c2) (w 0x183a543c871127a 0x18fa544c2a9056a 0x1f72545c5bd08de 0x102c2454a8d903e)))) (q (q (q (w 0xe7c139837a951f 0x2a4e16d83d89523 0x196a54ac75907b1 0x119422c4a97935a) (w 0x15402d80be9533 0x2a76309866a9537 0x43c54fc1e50365 0xf544ba87dc9543)) (q (w 0x151c23384568fbb 0x46400a4aa38a82 0x16f431e4aa5823e 0xc9c197838a954f) (w 0xf544ea83789553 0x2ab640786f89557 0x2abe10b80070e7a 0x5d452380931061))) (q (q (w 0x2ac616a866e948f 0xf5a559c2730589 0x1a55ac2c1133a 0x1fc237cc6fb0df2) (w 0xcc24546fb902a 0x2ade0b788b28fe3 0x1d6a55cc2a7052d 0x1db63b68abb902e)) (q (w 0xdea55ec9d507a9 0x9cc47149d593aa 0x12c41fc4abf91f2 0x1c3638687729583) (w 0x204a3b9c6130dbd 0x29c0db4ac3932a 0x17c0308610958b 0x2b26225848c958f))))) (q (q (q (q (w 0x2b2e02d805d0c21 0x1e82566c6230c19 0x1c243bf47a1934e 0x1fce1ec87098fe6) (w 0x188c37449a78cba 0x15b62b68a30959f 0x2a5c1604a318a7a 0x2b4e27a86b895a3)) (q (w 0x1dbc56ac7f50fc1 0x1bbc19b86e895af 0x2b5e56b837a95b3 0x205c3ef4adb8c02) (w 0x2b7e30986ee95bb 0xb02570c5e90cd1 0x2aec3ef49ad935a 0x2aee27c86ee8fbf))) (q (q (w 0x1eae3c3880f0f55 0x1e1c3cdc80f0f35 0x284a571c3eb0872 0x2ac53a4a138aca) (w 0x10b40644ae5814e 0x237c16d8838885b 0x2ba615d82dd15cf 0x1b7a573c96915cd)) (q (w 0x136c2a34aeb8c2a 0x2bbe30a865c95db 0x123254bca970585 0x2852578c64f080e) (w 0x159c1fc4a158c9e 0xc401a850695e7 0x2bde27983f895eb 0x121257cc46d084a)))) (q (q (q (w 0x89417c4afb8802 0x2bf627a83f885f3 0x2bfe284850f07f1 0x141a580c2af0775) (w 0x7a42d24b038812 0x2c1e29083f8960b 0x2ac2584c41f07f1 0xbec1ab4ab18c26)) (q (w 0x2c3610f83709617 0x28822b2c56515e5 0x26b432e4a21895e 0x211e4238014935b) (w 0x1c3e38788130dbd 0xfac0038aad0f0d 0x1b9419b86bc8f0f 0x86610c8014955b))) (q (q (w 0x6d2260c4c107f1 0xc341ab4af3811a 0x2c46186838e961f 0xe443774b138dea) (w 0x2c5e27a86e8962b 0x6d258cc70d06f1 0x165a58dc08d03de 0xfcc2c54b1d9402)) (q (w 0x129c2cd45898b12 0x2c7e3e387f68b17 0x2c862b884450a85 0x1212591c4f90d1d) (w 0x141a592c64b0896 0x19245294b27883e 0xad4302863a94a7 0x1bb4374868f08d2))))))) (q (q (q (q (q (q (w 0x2cae4c985969653 0x5042a48b2d8346 0x2cbe26d8aed0a7a 0x2cc62a384670a81) (w 0x2cce073838302f5 0x1cca59ac30d0d2d 0x16ac3474b37902e 0x2cee506837a9673)) (q (w 0x150429e806108ad 0x2cfe1d483d4967b 0x2d06196868b0d71 0x1ec231ec4730c79) (w 0x2d0e298870f8e1e 0x126423f8a570b29 0x2d1e30a85fc968b 0x108e01484230085))) (q (q (w 0x1eca5a4c5e70ce1 0x14741fc47b3966e 0x146c5834b378a46 0x130625d84c08a37) (w 0x2c1e21981470a69 0x19c433482b10c79 0x1f843fa87b49697 0x2d3630185310fc3)) (q (w 0x6944c9c9930b35 0x2d4603f849b169f 0x1bda5a9c1450345 0x135422a4b558782) (w 0x6fc4204b5787f2 0x940214b599042 0x141a5adc0c9018a 0x153c29a4b5d880e)))) (q (q (q (w 0x122c0168a6496bf 0x18402c848896c3 0x2d96503859696c7 0xc344674b678a66) (w 0x2dae314860a96d3 0x1f125b6c1eb036d 0xb8c32d47c5963e 0x2dbe1868690963f)) (q (w 0x23522efc5df163d 0x7ac0d74b1f89b6 0x295c23e41af811a 0x78c4144b718b36) (w 0x2dd64c981a296e7 0x1925bbc4990cb1 0x17ac2e94b7980ce 0x12542cd4b7b846e))) (q (q (w 0x2dfe24c88de96fb 0x219a5c0c1c91091 0x15444728b83876a 0xdac1aa4b858a9e) (w 0x73c4414b87846a 0x1e3e3c783ea9713 0x1b7a5c5c1151091 0xe644674b8d93fa)) (q (w 0x2e464bf8b3e971f 0xbc2424b938f92 0xac2464b958912 0x2e3a5cbcb030812) (w 0x165a5c7c883078a 0xe7c1bc4b939726 0x19643e285949733 0xe7c1c488ce9737))))) (q (q (q (q (w 0x1e8432c4b9d8722 0x1a3a5cfc49912d6 0x2e8e2d58ba189ea 0x20a45d2c09b1105) (w 0x2ea624c865c974f 0x17bc5d5c2370ba5 0xcb411586bd175b 0x16ac324868f0d2e)) (q (w 0x2e8c1fc86290c5a 0x1742316c8db113e 0x2e6c2ed8baf89fe 0x28542a788d30932) (w 0x11a4314846f11ca 0x135c26d83f911aa 0x16ac316861311b6 0x73c5b34bb18c92))) (q (q (w 0xf24467888302a6 0xd425d9c6f716aa 0x2ec446f4bb581ca 0x2ec428888d69763) (w 0x1aac18386909763 0x2ee626b83f8976f 0x1b623c5c78b07d5 0x1bec36c4bbb8d8a)) (q (w 0x102c2ec4bbd8cb2 0x17444d185d8977f 0x2f062ed86589347 0x18b25e1c6c70db5) (w 0x16ac32489a309fe 0x2ee25d8cbb111b6 0x18b446d8bb10c4a 0x2e3e0a98b8e8c5b)))) (q (q (q (w 0x1ba25d8c39906ed 0x2e044414bb98d4e 0x5455281091703 0xf045874bc5913e) (w 0x2f1e3688350961f 0x14f25e4c15306f9 0x20a25e5c4450ace 0x123c24e85a503ea)) (q (w 0x2f3e0a98534979b 0x2f4628381150a51 0x1a3a3c6c78d07d5 0xcb435e4bd38b4e) (w 0x2e9a5eac68f0d2e 0x525d3c1cf03c6 0x2a940db815b0126 0x220c433882902ba))) (q (q (w 0x73c0ed81e313d6 0x1662552c89f0376 0x2f6623f8bd794ae 0x126c0e68bdb80fe) (w 0x51c5c188ce97bb 0x1eac1f54b8382a6 0x27e64fc859a8f57 0x9ac1c28bb1119d)) (q (w 0x1f1c3db4bb185f6 0x2f860bc854697bf 0x2f8e46783c51105 0x2f8a3d8c9750f61) (w 0x11524bac1470292 0x2f8e306860b00c6 0x1ba25c5c3631715 0x23922bbc6ad0aee)))))) (q (q (q (q (q (w 0x2f962a4854f0dd2 0xa4a5f3ca170dd1 0x2f525f4c3810552 0xfe423386ef0a22) (w 0x18c5f488db1742 0x16ac34b86490c16 0x2e8644f862d14a6 0x1edc36e8b8f16bd)) (q (w 0x1dc440f87c71026 0xe145d888cf0ed6 0xe1647286f70a9e 0xe123b5cac30db9) (w 0x111423388d50dde 0x2e8446b8ba307f2 0x10c4347869911b6 0x1924305806317d2))) (q (q (w 0x18b452985ab0d2e 0x179c3344385913e 0x6cc02c81b68f6f 0x1fc0d2481f8dea) (w 0x1fc53081a4913f 0x9e12c802694c3 0x1ae2189c20d0625 0x16fc35d46b98b7e)) (q (w 0x16b610785ac8d77 0xa5a149c20b0525 0x82c14a42978416 0x1ade2df86b6852b) (w 0x1af24e7c5bf139d 0x16f431d46bd8b7e 0x17de2dd85f68c77 0x18da31fc5bd0c7d)))) (q (q (q (w 0x16f431c46378b7a 0x2b0e0508ae48c73 0x2ae2569c5bf15a5 0x16fc5a04ab98416) (w 0x2ab627c8aac95cb 0x9ea5a0c20d17d1 0x16cc2f1427b8406 0xffe1ed83fe8bc7)) (q (w 0x10ea21ec3dd0879 0xf7421c443b87ba 0x9f6101827c8873 0x1a922f2c5b30bc9) (w 0x81418046a58b6e 0x18862da86208603 0x134a30ec5b50c39 0x80c13c44d387be))) (q (q (w 0x8be100822e84f3 0x29e22d4c2070b51 0x4445c34a7980ee 0x1d8e1028762970f) (w 0x2a1239cc8c70e71 0x86c3a34a85841e 0x1c0e38180068e8f 0x1a382c705000d)) (q (w 0x1bfc00346fd8dfa 0x1e38080068dff 0x85a380c73d042d 0x1d0410b473d8e7e) (w 0x1d063a182168e7f 0xfaa10bc745042d 0x1e6420d43eb8f12 0x1d0e40186c08837))))) (q (q (q (q (w 0x1b023a2c8070d81 0x200436047899012 0x1cb640b872c8d83 0x106a390c80d0e41) (w 0x1fd4389441b901a 0x1c8e3e387228e27 0x1c9238bc7850e2d 0x1e1439747258f0a)) (q (w 0x1e1640787ca8e5f 0x1d223c8c80f0f21 0x203c3604749901e 0x1e6640887cc8d83) (w 0x1bf23a8c8110ea1 0x204439e46fd9022 0xfae40883ea8e7b 0x1cfa37fc8050dfd))) (q (q (w 0x20143c5473f900a 0x1f1e3f687ce8f17 0x1a3e5c7ed0fd1 0x1fb43a040078fda) (w 0x1cae3dd872a8e83 0x1e7a3cac7bb0f29 0x1eec381479f8f76 0x1e363dd878c8e07)) (q (w 0x1d5a3a7c7770e9d 0x1ddc3b347578eee 0x1c163bb87048ecf 0x52104c2090029) (w 0x83c00a421d843a 0x82e1058014841f 0x52106c20d0029 0x229c00a421b8436)))) (q (q (q (w 0x1eee45b80148eef 0x523e6c8810029 0x230400a47cf918a 0x1fb643280148fd3) (w 0x523fac8c90029 0x209c00a4801917a 0x36006822a802b 0x8aa008c0110455)) (q (w 0xf842d440138026 0x16e42d6422b8b62 0x16b62788ae48b53 0x2a12401c5bf1559) (w 0x7345a8480580be 0x202627683f8900f 0x82c406c2410bb1 0x294c03184df09fe))) (q (q (w 0x18b42d5860b070a 0x1034106480f8c92 0x29643d1481181d6 0x209e0a48b98902f) (w 0x2196008800d0419 0x19ba440c39707a9 0x17c14a48a788e6 0x22f615483be916f)) (q (w 0xe3c1c582a90529 0x231600780e91183 0x1972464c3750c01 0x220a542c3d70e12) (w 0x1ecc0d24aad8792 0xc04381876495cb 0x2e3e116835496a3 0x1a5a591c4ef1645)))))))) (q (q (q (q (q (q (q (w 0x6925ccc69109e2 0x2ec62418ba194be 0x220a5f4c6430ded 0x17422c4beb834a) (w 0xfe222cc48b090a 0x2a9a5f6c8db0a12 0x2fbe33486710562 0x18ea5f8c7b30a6d)) (q (w 0x2fd63768bf3856a 0x1c1a5fbc9690cb9 0x29c41eb4bf9874e 0x283c29a4bfb92d2) (w 0xe7c2ac81490dbe 0x25e4090888297fb 0x3006120820897ff 0x300e1cc870907ad))) (q (q (w 0x2f4a602c559160d 0x14dc2fe8bd3899a 0x204c1d486de980f 0x169c2fe4c09940a) (w 0x2c1a605cbd5151a 0x219c53885590e1e 0x12744d3470f8dae 0x2124414896906c6)) (q (w 0x269e0dd81f303ea 0x2e2c606c4cd16b9 0x25fc5028b3f0a66 0x51c36f881d1026) (w 0x1b5c4338a710ab2 0x2d842eb4c0f91c6 0x2a0c32d84070bb6 0x25a41b183d90efe)))) (q (q (q (w 0x303c0f981f51092 0x6ec471864f1106 0x2e365c683d6981f 0x1b7c135830d1739) (w 0x30462d38b46973b 0x504609c1210365 0x169c34b4c158a6a 0x36419a80f8982f)) (q (w 0x3660d981950332 0x306611587050fa5 0x2d1c044808501fe 0x1cec56a81a50346) (w 0x2c1c0de87b90f6a 0x306e2198559028e 0x18040a0826b1625 0x1e8c39d8add034a))) (q (q (w 0x1fc0e2847f0f52 0x12f40fa85a49627 0x26a43d44c1d8afa 0x714589847f119e) (w 0x2f3460e882900fe 0x212460d88670afa 0x19d444e88d10a26 0x237421988df0c2a)) (q (w 0x2b5460849a98dee 0xea424e8a849627 0x6ec0f7882912d2 0x204c5ce86009823) (w 0x30543da8a0515aa 0x15645fe88cf1822 0x237421988df0c2a 0x203c5f689a91106))))) (q (q (q (q (w 0x11fc40b8536973b 0x6dc2838079099a 0x56c53a840d023e 0x144c06c814102ba) (w 0x2f340f485a508e2 0x220c5ce88670afa 0x237c5f683f31352 0x205e40788dd0866)) (q (w 0x233c1e2870f1105 0x60e219818317fa 0x185452a87ef17ed 0x2ab2387c80f11ba) (w 0x20a4387847f00fe 0x219c2be8bcd183a 0x2fb421988170306 0x203c46e88df0c2a))) (q (q (w 0x1b7c39881a48307 0x1cc62548a148e1f 0x15644ba8c090a69 0x7a42888c0e902f) (w 0x119c2d2881710ce 0x12a437b87310862 0x2fb40c188d30c9e 0x203c46e88df0c2a)) (q (w 0x10cc50a88d28307 0x1c143d747318862 0x9dc2a984d3102f 0x14d429b801b01fe) (w 0x28140d181a506f6 0xf543bc8971132a 0x2d5446781530732 0x19d444e88d1038e)))) (q (q (q (w 0xd8c25d87310c86 0x144c4718849155a 0x203c46e86f70a22 0x60e5f681830c86) (w 0x44009800d14e9 0x25d626686928aa7 0x18d445b49a985f6 0x15ec377838b0712)) (q (w 0x2e865d0847e973b 0x2fde5c18bcd80fe 0x48423f8079036d 0x1de44418a550792) (w 0x25a40ee83d717ee 0x10cc28985a31092 0x1bbc46f88d30722 0x11bc25d84a91052))) (q (q (w 0x203c46e848f097a 0x2fb40c188e50af6 0x1fc24e8ba097ef 0x139c2ee87869813) (w 0x1b2c042801b01fe 0x6940d185350a6e 0x1df44b88a051016 0xe445c183d50ef2)) (q (w 0x236c5f386ef0d32 0x117444e88d111b2 0x2fb40c188e50af6 0x2a3460344e786c6) (w 0x1b8c1ea8779140a 0x2e72603c6130722 0x133460b4b9d861a 0x14dc2fe8c0f85f6)))))) (q (q (q (q (q (w 0x26545028a8d06f2 0x233c1cb83d50ef2 0x51c6038b9d1823 0x139c30989a710ce) (w 0x1cc437b864f11a6 0x23741b185a50376 0x2fdc289884911c6 0x60c4728bed0af6)) (q (w 0x6925cec80f11be 0x1de4245897100f2 0x2e0c46983d5080e 0x1cc437784e70722) (w 0x23741b185a50376 0x144c42488e3101e 0x23945f6857b17ee 0x2d5460844e78306))) (q (q (w 0x234c4d38867028e 0x139c3098469142a 0x6ec3988b9d0dea 0x238c46e83630b4a) (w 0x15ec5fb85131092 0x237c0c188e517da 0x50429b44e7901e 0x1e428381b9099a)) (q (w 0x127423e847f07f6 0x48437b864f11a6 0x1de452a8a050792 0x7bc414896907b2) (w 0x1cc446f84e71106 0x23741b185a50376 0x144c42488e3101e 0x23945f6857b17ee)))) (q (q (q (w 0x261c36544e78306 0x1a641c885db07aa 0x18bc5f386ef0cd2 0x21241b184e70c86) (w 0x2fdc2d285130376 0x23942bd88db11c6 0x60e2888bed0306 0x139e187811706a1)) (q (w 0x26824c3c5e71695 0xb545c649a185f6 0x179c33486710c26 0x2e7656e85fc971b) (w 0x11945fbc4db0a79 0x2fb40c188d50ace 0x17ac15782f4980f 0x18bc334866f0dde))) (q (q (w 0x2e444334c118c86 0x18545a389a70fca 0x48c53a49a78376 0x17042838b918236) (w 0x269c46f86430cd2 0x236c4728bd50b4e 0x11f24d3c8e311ba 0x141c2fe83fb0cae)) (q (w 0x68c34b80fd0b4e 0x195e0a088831666 0x5bc283840d14e9 0x190c33441a98352) (w 0x6a432b88df182b 0x2a3440586cb0bb6 0x1de43be897114aa 0x1a641c8818907aa))))) (q (q (q (q (w 0x234c4d38be70dde 0x10c4223843f08d2 0x2124598853d06c6 0x16940dd851309b6) (w 0xfcc40788dd11b6 0x2fb40c188d50ace 0x60e2888c0711c6 0x141a0d4c4df0a0d)) (q (w 0xfec23e4657881a 0x269e4bf83d4901f 0x23845f6c6bf11c5 0x2e743d14c078306) (w 0x18542198b42973b 0x209c33e85329687 0x25cc1ea48278dba 0x220a60dc1a3182f))) (q (q (w 0xab431f4c1f8346 0x1962611c6111843 0x822612c6e90c26 0x188c5f14c27805a) (w 0x30ae1e48be89853 0x29d2616c093036d 0x14ee29d8b63172a 0x29d24f3c1ed13cd)) (q (w 0x1b6a617c17302de 0x185432c4c31902a 0x30d632586f69867 0x1ba261bc6490ded) (w 0x30e63598bf597ea 0x10c461dc1410a85 0x30fe218853c987b 0x209e2ac8149104d)))) (q (q (q (w 0x14ca3c1c78307b1 0x1bba620c1470ab2 0xcdc35c4c43866e 0x66406d80f8988b) (w 0xfec2834c47833a 0x312e01785069893 0x31163748c450ddd 0x2f94376862d17e5)) (q (w 0x236c1fc86ad0a92 0x134c00f881697e7 0x14d423f827701ae 0x180c23e88cf0a62) (w 0x23742d3830d0866 0x135c1c2868f0d26 0x1ef452a8a05151a 0x13943568bf30b2a))) (q (q (w 0x227446888db07f2 0x205e46f849911c2 0x14da626c1c91105 0x220c0a98991140e) (w 0x1bdc5aa83c9119e 0xffc1f484d2989f 0x35c38287970f5e 0x14c429a801f008e)) (q (w 0x119c3054c5192d6 0x12fc5b983d698a7 0x3156335866905aa 0x315e2fe829f0c41) (w 0x1e0441489ef1335 0x266e3348c55097e 0x266a2a9c8db0aa5 0x154c2f58669091e))))))) (q (q (q (q (q (q (w 0x1bbc35783910772 0x1524321862f17ca 0x2c724cdc55110ce 0x219c16a8c5583b6) (w 0x11b42c183910cde 0x18bc32186e90dd6 0x1eae3d584d298b3 0x1bba62dc4330a61)) (q (w 0xffa5c2c549170a 0x11fc4b58c5d803e 0x2243c34c5f8932 0x31864f785948f0f) (w 0x318e00f87050f2d 0x11fc62f84d1008e 0x1264298853512d6 0x16042c183f898cb))) (q (q (w 0x219c634c6ef18cf 0x2e0e46d81471706 0x133430584310a61 0x31ae1c285ab0c92) (w 0x317623f8c5d08f9 0x7c3cb80d70e09 0x14c429a8c6d809a 0x18045a28c5f12d6)) (q (w 0x2e6c46e85dd0866 0x227446886130c5a 0x13342834c6f8932 0x25ac29883fb18e3) (w 0x31bc63588dd0866 0x205c1f98529022a 0x1ef45468a0514aa 0x12642ca86bf11c2)))) (q (q (q (w 0x239447188df11ae 0x317c1158b9c902f 0xfac3c687930fa2 0x73c0db8882973b) (w 0x1e42d389a30dea 0x27bc23f85fd0b36 0x1fdc1fd8a55151a 0x177432c8b9f0fde)) (q (w 0x23742198115173a 0x236446d86130c5a 0x237c24c88e311a2 0x10cc5b84b9f91c2) (w 0x141c0e788dd07f6 0xf243458883070a 0x8dc1b5835506a6 0x1abc1dc8553022a))) (q (q (w 0x14a45cf8be50dde 0x2fb44708bf307e6 0x15342a5855110ce 0x237c24c88170a92) (w 0x205e47288d311ae 0x165a58bc4f3162d 0x17f43f189ef03c2 0x1a3c4c685a71092)) (q (w 0xfe421986ad09da 0x184c316862f11ba 0x13345d94b9f91b6 0x2954624847c9767) (w 0x154a5f9c5950f7a 0x19bc41482f305e2 0x10cc5f9848f0936 0x1abc5d9838511ba))))) (q (q (q (q (w 0xfe43218c59022a 0x14a446d8b9f162e 0x2fb44708b9f162e 0x205c47288d311ae) (w 0x2c5c6224b9f91aa 0xd8c3ee85fc97e7 0x1a3c42485a703c2 0x1bb41c888db131a)) (q (w 0x10cc3eec6ad09da 0x18b431788dd07f2 0x234c47188db0c26 0x312647288e111aa) (w 0x312458b899b07f1 0x2e7c2a48bed11c2 0x235446b88db102e 0x7841ea481791ca))) (q (q (w 0x312630a86d8973f 0x1872552caa51091 0x17a42e8461d8fce 0x2a9262fc4050c86) (w 0x10142e84aa583c2 0x31d63248be298e7 0x317a63bc3ed17c5 0x109c3354c798b56)) (q (w 0x31e43164c7b8cde 0x2036206880c98fb 0xe1422484df14ea 0x16ac63c860b17c6) (w 0x19244c54c7f8c86 0x25ac6368c5c9317 0x18045a285310a6a 0x176c4c588dd0866)))) (q (q (q (w 0x31bc5cd840f080a 0x126444e88d10c26 0x16ac63b8c6a98db 0x2d12637c52b0c92) (w 0x31bc46e843318a2 0x29545028a8d18da 0x234424c85950f7a 0x2384471847b113a)) (q (w 0x18bc4724c5197da 0x139427483f90db2 0x2f52636c61311b6 0x31f463f4c6f8b56) (w 0x7c06b8c1898ef 0x14d429885fd008e 0x2814546847d08fe 0x10cc2ca87bd14aa))) (q (q (w 0x204c3178c0a9833 0x1eac2728c6d07f2 0x14d429880d7099a 0x238446888d911b6) (w 0x1a8436c4c0b8c26 0x6ec3e888170f1a 0x204c2fe85970456 0x29645028ad50f7e)) (q (w 0x234446c8c0b0f6a 0x31dc46e859111c6 0x1a86309852b11c2 0x73c556caad0ded) (w 0x27bc636c5971817 0x317c2d385fd0fc6 0x306424a84910d42 0x190c44e88d10c26)))))) (q (q (q (q (q (w 0x237c63b88dd0866 0x14ac5f688e118a2 0xfa462e46a188f6 0x1bf43d6879309a6) (w 0x11c00f80d7000e 0x11f423f85350a62 0x16543de8a55140a 0x31fe1e489e89833)) (q (w 0x6ec0e785291106 0x2f42640c5910b2e 0x2e2c18383530b8e 0xbc4365855306b2) (w 0x19a433785db0bd6 0x202c5c5c64311c6 0x13942748c810f82 0x50406b84cd0f56))) (q (q (w 0x234446c85350a62 0x31dc46e84330b22 0x35e23d852b11c2 0x73c44183c91549) (w 0x281457080d69903 0x20a464085970f7a 0x123c24a84910936 0x237421986a11832)) (q (w 0x314446f864318ee 0x14ac23d889d11a2 0x182a06bcbed11c2 0x314632486a18b56) (w 0x13d4640c4d70d1d 0x169c62f83f91907 0x31f446e84330bfa 0x23944cd88db0c26)))) (q (q (q (w 0x8dc2eb4c858a9e 0x3202644c405190f 0x145c4244c818d5a 0xb541ec83631917) (w 0x323632185e90ce2 0x164c64687dd07f1 0x266c2a488db091e 0x2374219854f11ca)) (q (w 0x184c23d852b18ee 0x35c64287e512fe 0x164e4718bed11c2 0x6ec0f08c8b102d) (w 0x1f8c4f785930b36 0x35c2a78591190a 0x11ec2958bed11c2 0xfe42f58c888b27))) (q (q (w 0xee41db86ad0aa6 0x190c2c986ef17ca 0x219c2a488db1336 0x35c2a788e50aa2) (w 0x2f022c9cbed11c2 0x237452a898b0fde 0x12644708b9d18ba 0x234446c83eb0f26)) (q (w 0x2f0635786908fbb 0x17c42a98c77860e 0x23742d5898b0c56 0x103c20287dd0866) (w 0x205a3eec61311c2 0x1fdc4f7859b0376 0x10cc5ce85dd0cb2 0x184c3ee862d11ba))))) (q (q (q (q (w 0x164423d88d111b2 0x15345f688e10a56 0x35c2a788e50a96 0x164c46f849911c6) (w 0x166c52b8c5c8bbb 0x1bd446e8aa50866 0x8dc2f885d71316 0x103c1dc83b70aa6)) (q (w 0xfac3c986ef080a 0x126446888d9081e 0x7c442445f191be 0xf5c1ea896906c6) (w 0xe442cd87c912fe 0x238c40b86ef0376 0x23942a4852b0b22 0x17c42a888670a9e))) (q (q (w 0x164c46f84990bba 0x152c2a888e510ce 0x35c2a4854d0a9e 0x35e23d8bed11c2) (w 0xd522c9c16514e9 0x31e41c245dd8dea 0x111430545f189b6 0x5a453a47938c4a)) (q (w 0x1f7629e854309ba 0x275a40bc46b0181 0x44c5c049d78c82 0x195a52bcbc5023e) (w 0x4f40604aa58246 0x14a41a9846b0276 0x1734414896d167a 0x201c27a85ab083e)))) (q (q (q (w 0x2cc34986970a0e 0x30bc073811b1106 0x5040308aa514ea 0x238426d853d0a82) (w 0x238c23d88db0d7e 0x35c46a85490b22 0x2e0626e8a74827b 0x163a5cec7070fb5)) (q (w 0x165a5e2caed02d2 0x322636e8c8593ca 0x233c4418399039e 0x190c5f48b550792) (w 0xf544f885969917 0x220c1cc81cf191b 0x1f22647cbe90792 0x233a4d3c399134e))) (q (q (w 0x1b1c349830d191e 0x238426d8c8b0d32 0x2e8c6374c8f8d7e 0x2eec32c4ba391b6) (w 0x20545d188dd0c2a 0x16543e187bf1506 0x1b5c64788df0932 0x1afc47084db027a)) (q (w 0x2e8e06b88d511c6 0xfb41f9862f1715 0x2c9c1a685d69717 0x2eee32184050bd2) (w 0x119460886991715 0x15b459e853d18b2 0x165c3e0880b1776 0x2fa41e48883039e))))))))) (q (q (q (q (q (q (q (q (w 0x136c2c888db0be2 0x1014215898a8be3 0x2f4262cc3851717 0xfb41f98431101e) (w 0x323e23d8b3d0a7a 0x324618683c1071d 0x2cbc0a088cf00c6 0x29d40e481a316a6)) (q (w 0x48408d88491106 0x219c283898d01fa 0x15b42b88575080a 0x1cec52a8c59191e) (w 0x12642ca87c90f7a 0x2e8c47285f111be 0x1afc47084db154a 0x1644471847b11b6))) (q (q (w 0x35e09e80d711aa 0x11441f683ef1789 0xd5a09ec4db070a 0xfc13445f18482) (w 0x5e4228854484d3 0x176421085d28a8b 0xe3c1d982948843 0x2f161cb8c549747)) (q (w 0x19a2647c3370d79 0x119c5f14c93891e 0x68a64ac5ab0d42 0x10ac4eb4c9793da) (w 0xe3264dc4251933 0x327e1488c9d82ce 0x3286089810914e9 0x1692651c0e706a1)))) (q (q (q (w 0x232429a4ca58982 0x231607588c49193 0x20a443381d717f5 0x329e2848ca497f7) (w 0x2fba603c50f180d 0x32a61f686430bd2 0x235a655c50f0305 0x197a06bc0d7180e)) (q (w 0xc341a74c0785ca 0x1ffa657c3c1195b 0x2145574cb18e0e 0xb8c07f8cb38202) (w 0x68c0d282a10742 0x25fc39d83d507b2 0x2a7616a8a9c996b 0x32de2b9856f07f1))) (q (q (w 0x182c30884731841 0x32e628a83f89843 0x1b741ac86990da9 0x1efc4bf881507aa) (w 0x2e3424785990f92 0x2ab63248aac9977 0x30ba65dc5e71975 0x1bda29cc539154a)) (q (w 0x32fe3248cbd8792 0x212404681df1051 0x6cc4f581b514ae 0x19724f5c1bb1106) (w 0x1b7a660c47f0f42 0x279436f4cc394e2 0x33162b1839f0b32 0x237a663c62f0dd1))))) (q (q (q (q (w 0xc4a664c4991856 0x332e1ab8355064e 0x166a666c11d0482 0x1e423f87a50f86) (w 0x333e2a181b90862 0x5d4617816f1999 0xf240908ccf185f 0x6ca664ccc911aa)) (q (w 0x220c09083c9185e 0x220c46b8cc90376 0x190c4c34c2f91aa 0x1264664c8df130f) (w 0x219a667c8db091e 0x9e42078cc5196e 0x1f6c3a984370bca 0x1c1c39f8b470bfe))) (q (q (w 0x93c150869f0cee 0x196432e86d90dbe 0x227446c88db0c2a 0x1f0c54187bd151a) (w 0x15242cc87bf102a 0x334429c89ea99a3 0x333c1e48be911be 0x237444180d70d86)) (q (w 0x145406b453991ca 0x33561ac83d899a7 0x14e4669ccd30ad9 0x238446d8aad185e) (w 0x29d229cc8d511ae 0xd45c04aad8232 0x2e0637a85d10ba6 0x2e0430289db0cd1)))) (q (q (q (w 0x236c2a0854308a2 0xfe25c0c5e70dea 0x13fc285853d088a 0x30be37a85d1083e) (w 0xf6466bc3590da9 0x19a416a896d09ea 0x1bd446d86050cd6 0x189425f866899b3)) (q (w 0x27c466c4cdb8dea 0x32e266cc1cf0b36 0x336265cc53d09da 0x32e437a86051926) (w 0x504403882919b6 0x236c2f38b81185e 0x182a302c8d701ae 0x17cc1fc4b818c4a))) (q (q (w 0x145428583f88be7 0xc5c0688cb2985f 0x6941bc82e305c2 0x5041eb83d50346) (w 0x150c4bf873b0e1a 0x264422288490f92 0x73c1cc8c2f0a32 0xf0446f88cf0932)) (q (w 0x234446c88db0c0a 0x14e446b80d7113a 0x1742302c8e511aa 0x17b46394c938bda) (w 0x18163028c3698e7 0xfe2659c97f19a9 0x1bda28fc5270a3e 0x2143c34cb98c82)))))) (q (q (q (q (q (w 0x335631286688f0f 0x19042f38c2f15f2 0x2ca66cc0d711b6 0x314064805b004a) (w 0x2fec53883d705aa 0x212430781c903f6 0x111423984750ae6 0x1f244bf8c2f0a32)) (q (w 0x236c3248af90b2a 0x15240cf80d708f6 0x235c66c88df0932 0x181646a85390c0a) (w 0x2fee3158a890ddd 0x183c30588050525 0x2c8431483c117f6 0x19246178c37088a))) (q (q (w 0x181446a80d711b6 0x235446d860519a6 0x334e1cc83d48c0b 0x137466cc1650a81) (w 0x33763ee844714ea 0x29c44b685631719 0x239466e853d10ce 0x142c46d8c2f0c86)) (q (w 0x2e361cc83d694e3 0x103442481c914e1 0x179c2e8851909fe 0x29c62d480d70c86) (w 0xfec27f8c3f16e1 0x219c2b18cc2987f 0x30fc2ea824119ba 0x205432c8c2f0bb6)))) (q (q (q (w 0x166c3e187bf1506 0x126406b88e511b6 0x29c446f8615039e 0x235447288dd0b52) (w 0x29c6302853911ae 0xc5c04482ff155d 0x1c341ea81a506f2 0xd4a661c97f0e76)) (q (w 0x25b43344cdf85f6 0x30bc285853d0c5e 0x190c2f385d109fe 0x338e24c899099c3) (w 0x30962ed86cd1849 0x339635a83690da9 0xf5c17182771985 0xecc467814506f6))) (q (q (w 0xa6431a86ef0722 0x33744338ce50aa6 0x30942ea8241046e 0x146442481c9187e) (w 0x25fc3868a83185e 0x126467187c90f86 0x236446d8ce111be 0x309606b889d11a2)) (q (w 0x29c2661c7030e99 0x235c46a88e1184a 0x181446e85a90a72 0x7246688cc894e3) (w 0x1b0c66785191092 0x2be447288dd01ae 0x30ba612c8e111b6 0x18145388c250ae2))))) (q (q (q (q (w 0x235c46a80d711b6 0x11145b545398a72 0x1ad41d786ec8c0b 0x2dae4b48b8c94e3) (w 0x14e2612c5db0ba1 0xd5a29cc0d70a22 0xcdc35d4cc98616 0x18ac1dc86ee999f)) (q (w 0x160c65a886699a3 0x236446d83f91706 0xe44377889d11a2 0x197a65ac97f07aa) (w 0x17043054c039806 0x19dc5468b4699bb 0x185432c8bbd0fde 0x176c2f388df0932))) (q (q (w 0x237421988e101ae 0x27fa5dec5390a9e 0xee42a949ff891e 0x54c13c4ce1876e) (w 0x2e0c4414ce39106 0x1744247880e99cf 0x1bba407c6430cd2 0xc740774ce98c6a)) (q (w 0x51c0d0812d0252 0x3be07e81211106 0x1b7400387190a0e 0x133c26883fb082a) (w 0x7c02384cd0cf2 0x2d7c298847d18ca 0x1c9444e88d1168a 0x1ef45028a550f92)))) (q (q (q (w 0x12642ca87bf102a 0x48460f41298a9e 0x337428341a181fa 0x31340d04c1f8c92) (w 0x13342978c1f0242 0x3ac2714c4d8862 0xf240908351183e 0x2d5446781531106)) (q (w 0x19242958c4d0a66 0x170c1aa4c1f8862 0x281460f8128989b 0x1f243de86130e76) (w 0x237c24c85951736 0x176c3698bbd0bce 0x212428585390a9e 0x4a606b88e10a32))) (q (q (w 0x1c6451b841501dd 0x1c37c85070dba 0x133433c84cf09a2 0x14c41fd801f008e) (w 0x205423e847f16be 0x1efc3928a55140a 0x23642ca87c90f7a 0x3be2a7889d11a2)) (q (w 0x140c1e0830306a1 0xe641b485d1119e 0xbcc2a985a9163a 0x19c4178862505aa) (w 0x78446d8c2f0cd2 0x20a428c88490c86 0x123c24c849b11be 0x3be07788e08e33))))))) (q (q (q (q (q (q (w 0xe41fe85e10835 0x1d4c37f878b0e7e 0xdf430d839d04f6 0x1a0c29786d90dba) (w 0x236433c84cf09a2 0x10d4219889d11a2 0x9ee1cc8b1c8073 0x6cc4f581e712d2)) (q (w 0x219c44183c90242 0x14cc0a0814902a6 0x236c617845d0072 0x35c47085191092) (w 0x28143e4870d0f82 0x16543df88150f7a 0x2e3201cc5390a9e 0xb5425f882903be))) (q (q (w 0x237c312866b0cd2 0x25fc5aa88cf0072 0x237432485950f92 0x153c38c80ef0866) (w 0x117428c88490252 0x14e406b88db185e 0x2c745ad89688073 0xe4454481fb05ee)) (q (w 0x160c23a83c903c2 0x1bdc3758af908ce 0x19243148be50dd2 0x237c42488d711b6) (w 0x1d540908ce281df 0x19fc38185070c06 0x7c02384cd09a2 0x11f429a853107f6)))) (q (q (q (w 0x1ef452a8a05151a 0x2d145cd85950c2e 0x7e24c889d11a2 0x15444338ce10dd9) (w 0x237400f81298a92 0x179c2f788df01de 0x239429c85db0d9a 0x236c61788d70072)) (q (w 0x35c47085190a2a 0x106e2668536873b 0xfec07e8a050a0e 0x166c5b88b750f7a) (w 0x20a466d88df0932 0x7844418b83100e 0x192431486f70792 0x30bc01c88e50a72))) (q (q (w 0x1464424851511b6 0x104c63244d181ae 0x1ef452a8a0508fa 0x22744688595003e) (w 0x220c0ad80f8803f 0x6ec0e48199033a 0x154c6708b7100ee 0x21242e88bad07f6)) (q (w 0xfec5b8407799ca 0x8dc0f085d50a5f 0x140c1aa45e199c2 0x1b442a982370baa) (w 0x178437786ed0c6a 0x154443380770dea 0x142c46d8c2f0a92 0x1de67285191092))))) (q (q (q (q (w 0x237c52a862f101d 0x1dc2ca801f0f7a 0x292a00fc8db185e 0x123c24c88df0c86) (w 0x134446e85a9003e 0xe44728539073a 0x35c4708c2f11ae 0x3344433401f91b6)) (q (w 0x3ba03bc5490aa2 0x3be36685e70bde 0xd7c1ad83950e01 0x1c3465a86f906f6) (w 0x2dd43e480ff0202 0x336c46f84990b36 0x2e0c403882901de 0x233c1e481e11106))) (q (q (w 0x234446c8b55186e 0x21242858515113a 0x183c13584350a32 0x236c06b8c2f0c52) (w 0x10cc46e84310c92 0xe44728539003e 0x1b4c626401f91ae 0x3be2608cd48073)) (q (w 0x7e06b8511003d 0x296424c87bf0b29 0x18b42f38c6b11be 0x10d6215854f073b) (w 0x10d446a844518a1 0xe1431684ed07f2 0xe1221ac8db0856 0x13464c5841f09fe)))) (q (q (q (w 0x134229ccbc70d21 0x239406b801f086a 0x17862708696886b 0xe7221ac43511ad) (w 0x1344215862d17ca 0x2ee21cec8d70d4e 0x2e2c46d862d0ada 0x7c21a839d11aa)) (q (w 0x179c5bf439d81ae 0x10d644e88d11832 0x1264268c6151735 0x185c2f388de8c2f) (w 0x237406b861b8bb6 0x32cc36a46798a9e 0x154c2cb86ab0f92 0xb5417882f303c2))) (q (q (w 0x237c41486430ce2 0x306424784990936 0x7c33a889d11a2 0xbc4339471981ae) (w 0x1c6442447538c66 0x237421980d70a32 0x32ea33cc6790a9e 0x109465447558732)) (q (w 0xe7433c88e48f83 0x17bc094467991ae 0x27c42cd4129886a 0x12640f083d5086b) (w 0x266c37688df0722 0x1b5438c83590a92 0x30bc28c88490252 0x2374219867511b6)))))) (q (q (q (q (q (w 0x19e400f80d70d4e 0x17f2094c39d11ae 0x186c46e4679953a 0x1a941f485e48c37) (w 0x1d0439e87fb0fae 0x93c19283e98542 0x205432e86d90dbe 0x16543e187bf1506)) (q (w 0x19d424c86150c2e 0x1a4c19e8be88c2f 0x11a429e433d8daa 0x1d4c2a9471988e6) (w 0x126c339882905e6 0x1a646454753891e 0x186c30b88df067a 0x2374361889d11b2))) (q (q (w 0x185e00f84db01ae 0x239430dc5711771 0x136c61787190c2e 0x235c00f80d711b6) (w 0xe7609488d5073a 0x237c07e849916e9 0x1a3c2e085e70a0e 0x146442481c90d9a)) (q (w 0x2dd407e85068c2f 0x1fee2a08141187e 0x237c19e86ab0ea5 0x72430b87fb0932) (w 0x21240a081611106 0x30bc28c85410e32 0x166a19ec8db09b6 0xcf4433461783c2)))) (q (q (q (w 0x35c00f88e50ac6 0x152409488d511ae 0x1c64617433d873a 0xcf45dc875389b6) (w 0x35c46d839d0a92 0x4a600f812911aa 0xe2a19ec46d07f1 0x30ca1cec30d0782)) (q (w 0x1d4c30d47fb8932 0x18c4375461b985e 0x16ac3248c728ea7 0x25a63d48480901f) (w 0x7c09485210305 0x2a0c603401f81ae 0x12b42ca88290f86 0x110424288df091e))) (q (q (w 0x236c61784070bce 0x7c469864b0bb6 0x12240e48ba481af 0x30bc28c84411092) (w 0x209a094c64b11b6 0x2dac4674521873e 0x26c0f381b4904f 0x14c433f8b4693d7)) (q (w 0x2a342f3873111be 0x7842cb87bd140a 0x235446e88e511c2 0x12ac26888de8cff) (w 0x1464424867f091e 0x7c46988db185e 0x35c46e85db11ca 0x237c24784d08cff))))) (q (q (q (q (w 0x30bc21f85e7142a 0x176c00f88d311b6 0x235c06b88dd0cfe 0x110450a40d791ca) (w 0x19fe46d8c2f09a3 0x77c4bf8b55104d 0x165446f88290f92 0x19fc24784ab095a)) (q (w 0x236c61785191092 0x19fe00f88d30c96 0x1742413c62507f1 0x234c525c64f080e) (w 0x239433f85a9003e 0x267a06bc8d701ae 0x11a4374467f89da 0x28a2544ca1508ce))) (q (q (w 0x7c4698a8915f2 0x1b3446d8c2f01ae 0x154c57c8bfa9453 0x175c2208237142a) (w 0x292c2038ce50b52 0x154e46d8c2f0c9e 0x35c00f88d31452 0x1e45618bea81af)) (q (w 0x2a7615682929453 0x29d2556caad1105 0x10ea5b5c0970122 0xfe221dca370f36) (w 0x69c441479b9872 0x2e960a08a2896ff 0x2ab25deccb70a85 0x2ab607e802b034e)))) (q (q (q (w 0x281429884cd0a0e 0x165c3e487bd0e76 0x1e44c6884903c2 0x122c2188441089e) (w 0x192c46d8407142a 0x2dfa5e3c01f11a6 0x6b603c80fd035a 0x2dfe1fc86291889)) (q (w 0x18445f2c05b0911 0x19fa5f5c64b089e 0x3f40d3467f89e6 0x192c2208b80980f) (w 0x150c26e8ba49703 0x14ea60cc44b133e 0x192c4cf854301d2 0x46c5ae453b8896))) (q (q (w 0xb41fc8a7509aa 0x122c215843f089a 0x101c32788db142a 0x30e621389a2983f) (w 0x1742988a5718e1 0x295e242848b0862 0x1c1a61fc3ef0b0d 0x2fb2171c2e105c6)) (q (w 0x31aa06bc8e101ae 0x1d8a626c80f0c5a 0x313458f4c65862e 0x1ef450280d718b2) (w 0x7c09488d2989b 0x129c414848f0b2e 0x237c46b8c4d0b2a 0x2e261e48b888253)))))))) (q (q (q (q (q (q (q (w 0x2f4e5a38bd30a61 0x196432e824f07d1 0x10fc46a424f864a 0x28542188c2f17a6) (w 0x236446d824f091e 0x28144718675113a 0x1f0c54187bd151a 0x205436c86990dbe)) (q (w 0x234c46e86150f7e 0x2122127c8e5003e 0x1a92192c1e10a32 0x165a1f4c78d0ffa) (w 0x4a412787fd864a 0x238c46f80d711ae 0xfe42208c508253 0x236c4078c810c5a))) (q (q (w 0x7c469824f8b56 0x6b460685308c5b 0x1f2439d848b0e62 0x101c32787bd140a) (w 0x142c0d689a4901f 0x101c32788db16ba 0x2e0e2378b82913b 0x2b0c21284cb1106)) (q (w 0x14cc218848d16d6 0x1ef4502880f0a62 0x2c7c32786f7080e 0x1cec44e84cd09be) (w 0xc9432786f70f92 0x237400f88d311ae 0x35c47181290c5a 0x4a646b88e30ffa)))) (q (q (q (w 0x1cc2192c46715ed 0x1b144648b9b091e 0x2a3440a86d90dbe 0x18543de87bf140a) (w 0x1ed458989a28c5b 0x21243988a570a2e 0x165c2ca81e1091e 0x234c46d84070c5a)) (q (w 0x18b636188df003e 0x16ac4c58c39178d 0x234c203864f11b6 0x2d5446747fd803e) (w 0x1b0c3fe88dd0c5a 0x235c06b812911ca 0x18b600f88d30c9e 0x113444181e1165d))) (q (q (w 0x4545c881211092 0x1ff607e801f11a6 0x203e46a84db16ba 0x234c06b88d70c5a) (w 0x164c2c7462d803e 0x151c1f683ef027a 0x112c1c2899f172e 0x268a09ec4db0c96)) (q (w 0x16ac4c583858856 0x163e203864f11b6 0x1742988b911819 0x193c50a848b0e62) (w 0x2da43494593880e 0x220c35681e112f2 0x4540908bd11092 0x235c5ae842501fa))))) (q (q (q (q (w 0x164c5d98731880e 0x1f243de873b140a 0x193c06b86c311ae 0x235c636801f11a6) (w 0x203c00f88d30c9e 0x1b0c46b858f11ba 0x234c06b862d0252 0x32c43524129803e)) (q (w 0x135c354868e8b27 0x203e23486688c5b 0x12ac32285e7142a 0x234c46d8c2f113b) (w 0x1212464c129003e 0x12ac5604a578882 0x232646488e29583 0x188c64d8b1707f1))) (q (q (w 0x26064c087c89627 0x165a58fc40708b1 0x220c41487bf039a 0x14c45618b6b14b2) (w 0x23545ae84cd09be 0x10c4221843f1942 0x236c2038a15134a 0xfb41f9852907e6)) (q (w 0x4a432280d711ae 0x2324361801f11a6 0x31e463588d49193 0x2d7209ec13d18fa) (w 0x4f458f84db155a 0x2854245807900ba 0x1cec5028645080e 0x7842cb87c90f7a)))) (q (q (q (w 0x236c464898d1092 0x234c09480d711ae 0x3f45ff413d803e 0x1ff446a48c996ba) (w 0x2d7418688cf1192 0x13d439d81e10d26 0xfe43e4884909ae 0x12ac2588595131a)) (q (w 0x235c46d813d091e 0x7c469812901ae 0x1ff64078bee827b 0x2b0c514862f19cd) (w 0x136c26f83f911aa 0x1cec0d6850709ae 0x236c24585970f92 0x7c46986450dee))) (q (q (w 0x203e00f88d3080e 0x135c349834916b9 0x203c25583f90d5a 0x234c32286f711b6) (w 0x424283480f803e 0x23262458b6b09be 0x191437b8b89101d 0x1162407c01f11a6)) (q (w 0x6b45938b1309b6 0x122c2cb87c90e76 0x191437b88db0802 0x234c40784b107da) (w 0x4f437b8b89003e 0x7c46981290c8a 0x166a06bc0d711ae 0x307c24786590f8a)))))) (q (q (q (q (q (w 0x101c52585d90bb6 0x4f62f38a4a8253 0x17f232cc6bf11c6 0x196446944398872) (w 0x1cec60c4659803e 0x166c20487c9091a 0x14ec225848f0fba 0x158c43385490c96)) (q (w 0x235c06b854f11aa 0x4a23eec01f11a6 0x23742d486150c9e 0x235400f88d30fba) (w 0x237c46b80d70a9e 0x13541fc412991ca 0x14ec4cf84ab0962 0x153c46a854911b6))) (q (q (w 0x7c46988d701ae 0x1f742d486588fbb 0x4a647288e10252 0x2c0a32cc2770c05) (w 0x59453a87dd8246 0x152426d8a670a82 0x7c469856310ce 0x23942a788d50252)) (q (w 0x2efa094c8d701ae 0x138466c480f8482 0x90420585d6919f 0x1bcc2378a8891bb) (w 0x30bc36685ef19c2 0x236c35f88e30aa6 0x13b4271455391c2 0x3a40708b5c91c7)))) (q (q (q (w 0x1834227829291cb 0x188c03b8b850c16 0x154c46940778c8a 0x219c0948549003e) (w 0x235c06b88d50aa2 0xe161c285d08aa7 0x2a261f9862f1889 0x123c24689931831)) (q (w 0x152446b853b0896 0x234c203864f01ae 0x5040d0453b803e 0x1232556c54116ba) (w 0xfe421f8a19174a 0x236c55684d509ba 0x109c4c984070c9e 0x292c2ec8c1f091e))) (q (q (w 0x235c203853b0b52 0x4a42a980d70a92 0x14ee00f88d30c9e 0x154e32784031925) (w 0xfe213bc277155d 0x93c2c74aad88de 0x7c46985ab00ee 0x14ec46b88d501ae)) (q (w 0x6845ae40778252 0x1eac0658b6a8343 0x123c25188290916 0x25c43de859b0b16) (w 0x2364266852d0342 0x153429d867511a2 0x101c46b80d70a96 0x2ca20d0c01f11a6))))) (q (q (q (q (w 0x6b424689a50d5a 0x101c37b88db16ba 0x28a45618ce6835b 0x285424583ed08d2) (w 0x93e20388d5163e 0x123c46a8431189d 0x220c5c183f88a5b 0x12345148ac3084a)) (q (w 0x135c26f824f0a5a 0x101c46a88db035a 0x11a45dc8528835b 0x285446483ed07e6) (w 0x162c2478829163e 0x6b44b887bd0b36 0x7c46984070342 0x235406b854911ae))) (q (q (w 0x237c094853b00ee 0x17bc1b686d48343 0x1f2439d8730835b 0x12c4294859b09ae) (w 0x2c7c4c68c2f091e 0x234c46d81a11336 0x14ec06b88d7003e 0x1de03b88d50252)) (q (w 0x1da094c3f30c75 0x1de00f88d30c9e 0x220c245848f16e9 0x3f453a811f0056) (w 0x193c2038b5d11ca 0x136c53385410282 0x14ec06b854911ae 0x1de00f88d300ee)))) (q (q (q (w 0x1da06bc7c50cbd 0x26e20d0c8d71816 0x56c0ae8a75174e 0x73c424888313d6) (w 0x76c43381bb03c2 0x1dc0d086f516e6 0x7e00f88d311ae 0x2fb203bc9c50715)) (q (w 0x23820d0c01f0a22 0x7e00f81a11956 0xf240d0c1170365 0x12c6504837a849f) (w 0x1162296ca1716fd 0x14ee1f6841f1936 0x1f8a2c7caf90dd1 0x11cc33447318f4e))) (q (q (w 0x191429d47ab87f2 0x20a627a86ba8a77 0x35c2cd48678daa 0x234e13585fe9193) (w 0x235e21582610bed 0x9ea46cc5ab1345 0x26042cd427b8a9e 0x237e2b18b9291b7)) (q (w 0x2e324c0c39707ad 0x18424cdc54f13e6 0x178c36549b98b56 0x1b2e4ce82c08bc7) (w 0x28260a5814f0e09 0x28a61ae83a307a9 0xe8c1ea83210db9 0xb5c16c87008643))))))) (q (q (q (q (q (q (w 0xe644ea8b8c94eb 0x5340a887029587 0x15f42bc83f8829b 0x117e22f86209653) (w 0xf52597c5511789 0x298a5b4c39306b6 0x85a531c6f5097e 0xe3a5b5c2d705b2)) (q (w 0xe325b9c38d0652 0x169c6124b7f82d6 0x2e1604a82d09707 0x2e260f182db1335) (w 0x12325c8c5ab1905 0xca43764b938146 0x17062e086689737 0x2ae61688ab905a5))) (q (q (w 0x2e962a180e90a79 0x2e9e0af81e90369 0x14c25d9c5490b2d 0x2f4e2cb8bc7940e) (w 0x65a5f6c3110715 0x672079c0f302c6 0x2d6a06dc19901b6 0x2ffe0648267085e)) (q (w 0x302e15782b10ddd 0x1a8635085ab1845 0xe22606c2330599 0x19ba60cc38d01ce) (w 0x51c0d24c1f855e 0x309620183f89847 0x122a61cc3c30ded 0x1502626c409012e)))) (q (q (q (w 0x16429f4c4f8ada 0x1134242848d15f2 0x38c015820c98b3 0x2b5e56b860298d7) (w 0x1502636c4650991 0xf5a638c3f909e6 0xca41df4c7993aa 0x31f6071820c877f)) (q (w 0x151c2a184ef0679 0x2a6654c848a867b 0x1a5a4edc9db0915 0xa745574c8b89b6) (w 0x31c65988c70955f 0x2142649c23d06a9 0x75c1eb4c9b83c2 0x13b45814ca1872e))) (q (q (w 0x24dc25c88329957 0x2ada658c2dd05b6 0x193c5474ab782e6 0x184454e860a951f) (w 0x1f7e3ef8600953b 0x31c2659c42b0bad 0x4644234cb5964e 0x336620385d899ab)) (q (w 0x1234244841d0679 0x1bac239858699b7 0xf244e54cdd8dda 0x338653e894a9397) (w 0x292a265c46d0995 0x2d72671c5b90b76 0x276e2038af113b6 0x339e27684ff1349))))) (q (q (q (q (w 0x180a4cec99d057d 0x101c2eb4ceb8862 0x333e3728cce99db 0x150a677c3911569) (w 0xe2a678c1610aea 0x47463e4ba39746 0x33ce1e48355069e 0x2a3a67ac5e70ba5)) (q (w 0x100c6594cf7814e 0x29fc4134cf98c9e 0x2c2e1168b0a904f 0x184267dc6a716dd) (w 0x2b4267ec60d08d2 0x22c4124ad185ba 0x1f44174cff8102 0x197a680ccff1112))) (q (q (w 0x159c2a14d03893a 0x57c0d94567888a 0x341e541865a9a0b 0x23a4444814510d9) (w 0x22540a288769a13 0x158c2cb4d0b91ea 0x1904313860c9a1b 0x1fce16e87f29a1f)) (q (w 0x11fa316c62d07f1 0xb7432d4d118932 0x4400687ce9a27 0x344514d15928e) (w 0xe3a68bc8f10022 0x2940db4d1982ea 0x8241664d1b8216 0x3476008800d0416)))) (q (q (q (w 0xb3c1668059184d 0x345e0098d16984f 0x347268fcc19184d 0x347c1c64d1d8026) (w 0x3400887cc9a3f 0x1e8423f4d219122 0x22440098d208f43 0x191c1748c269a43)) (q (w 0x1a445cc89ce9a47 0x349e32382cc9a4b 0x19ac338846f154d 0x126c2198bd8954f) (w 0x34ae2d585d89a53 0xe22696c5ab0ba5 0x95c1664d2f865e 0x7ac6164d3184ba))) (q (q (w 0x2aee55d86b89a67 0x16a269ac0e706ad 0x34de2eb85d50c92 0xb2a697c3271a5d) (w 0x1ada69cc25d04ae 0x129c48c46b79576 0x154443e4abb8936 0x5b44594d3b8a9e)) (q (w 0x6da69ec8ed02e2 0x136c0bf4d3f83da 0x350e28883709a83 0x21a26a2c4c10ce1) (w 0x11fa6a3c8ed0aa2 0x188c3354d4994aa 0x1c1c3e9822a9a97 0x353e219847c9a9b)))))) (q (w 0x6826a8c43308fd 0x5b40d04d5382b6 0x35560908a448343 0x166a6abc23b06ad) (w 0x11a457f4d598936 0x2340498a449ab7 0x19242eb4d5d8242 0x1abf))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(15,1425454),(19,109962371203209),(28,1121524415555158166),(59,73449254151116276611760262),(107,1589832797848731696),(108,4462655056809904600462088117354636),(109,8117414157133615882380),(119,596759038692835038053738905805),(121,66497856896848966259548307),(148,1080994218402029740),(158,136905372745935),(166,122407096840658888262115334),(193,1094498417932353582),(208,855786744276312211),(212,133603951558803),(214,16712106153),(215,57429843189948790758056075),(260,91819019944070),(261,94018043199622),(262,98416089710726),(263,124804368777350),(267,14905419600110310195234),(268,92918531571846),(269,95117554827398),(270,99515601338502),(277,23757471843),(279,161630893957126),(295,87971601793171),(308,70124486732194071539032209),(315,145657469730894100294040714567449183404038),(316,10994520702001000833034),(317,4612122917622981722144),(318,10994736881380184383498),(329,837765199746654346),(330,1053937981860438154),(331,1053944578930204810),(369,15089945614031377539106),(380,1080963428250878096),(384,1378164161628233746),(393,1089973376486105234),(400,14020966716625668972576),(402,125359158288584),(414,8412701700842472407194),(450,9150666055327692898502),(462,133603280773274),(479,1135011021960085660),(500,2434178864865468816033824912195636),(501,14499591248083033849922),(511,179225227747334),(525,1558361475654434842),(528,130857051955366),(529,109412682498185),(534,7674750854956036792460),(538,176478126473248),(540,7343049349592778218679346689310730),(541,2150183031385254387290908018622474),(542,12175328519691929477130),(556,71939720325196013834436806),(559,13429788193594314203180),(600,1562782060006162458),(601,1026937277300465809),(608,1085492869623087313),(613,8855446083207178027152),(616,129206576603341),(617,1522279351851835410),(627,1094479175405002899),(653,136904500322508),(655,136904500150425),(656,940939013525403965817992208413),(662,626472622208501129055070486728),(663,7342241034486023798816),(668,9187573047674373816470),(669,9335137988667957174473),(674,8670960626972128403595),(681,136904365957321),(690,1026944424931451080),(691,1058469622188712090),(694,1139536064883155144),(699,1139544312227045589),(708,1135030266232520860),(709,1585329197751205905),(711,1139544861982884049),(713,2434178864865468816020628893401122),(724,16242262243),(726,136355885244595),(736,8892402629996925550791),(750,131403988910230),(751,1657391190910009385),(752,1094498968963268755),(753,931039717331005828321834893352),(754,1621361843598065704),(760,104465551245447),(761,9187564044325960188108),(763,1117024664621220008),(770,9335124487216131956941),(779,193520556703769),(781,1139547611231715547),(782,14610325769466728251436),(783,2515288693821595292415957181939756),(784,13429788193594314162220),(790,9187573048776301576392),(795,1135039063399416012),(796,1135039063399415980),(797,1080994218401956012),(798,9298226494919463903404),(799,1135039063399170220),(811,14094090375),(812,13355924648406880313355),(828,896341435004942173464487870513),(831,129207314849999),(848,76171292834336229073453258),(850,13724918087124272185396),(859,9150688575525389566132),(860,1117027414004367540),(861,1135041812513849524),(862,1135043461982617780),(864,26106331250),(869,1445681871819456526),(892,14351864145614343323654),(893,3121521),(894,14499438098204019736582),(895,14647012050793696149510),(896,14315123789751604543522),(897,14942159955973048975366),(898,15089733908562725388294),(899,15089887040847405711394),(900,3023169),(901,3514655),(902,3547451),(903,309517654212945806846964482062),(905,3481873),(906,3514641),(907,3547409),(908,130306826453197),(912,3449113),(913,3514649),(914,3547417),(917,3318043),(918,3416349),(919,3547421),(920,2974031),(924,74957828291418468139728920),(925,3547423),(926,14499591230488700059682),(927,14647165183078376472610),(928,14794739135668052885538),(929,26307657842),(930,27112964210),(931,71938023085116997575745670),(932,3186983),(935,3350823),(936,3219755),(937,1139544862318100653),(938,616566986125964340679196237856),(939,3350827),(940,1445681871819423758),(942,3481903),(944,3547439),(945,34458075442046894512341010),(947,3350835),(949,1418702609883824188),(950,2580783),(953,1711498158918041660),(955,80273610948675),(961,4169432579003828797472),(962,3187043),(963,16617053865335653605904364094353457167),(964,27381399666),(965,14647165200672710262850),(966,14942313105852063088706),(967,15052993570294320398402),(968,3187015),(969,8892402629447102718157),(970,3318087),(972,3219811),(973,626472924366164552817562976456),(975,3318091),(976,1661872248267030542),(978,3481935),(979,3514703),(981,596759038582136555363808968904),(984,2842945),(985,2842911),(987,1121528814340243664),(989,80273610948709),(992,138554640253129),(994,3023201),(995,3285347),(997,3285357),(998,711649014735487006),(999,1089951383434608754),(1006,14094557319),(1007,1364650067902414890),(1008,2974043),(1012,1080944184179867760),(1014,702641815480746012),(1016,8781587041617827709063),(1017,1661890388665163808),(1018,1116972981198831736),(1021,111225787599529900205940815),(1022,76171219038350535755956427),(1024,1053922586415644778),(1025,136355885326525),(1026,73148793799839022436278411),(1027,436892596644823057),(1028,125358487208136),(1029,3449209),(1030,15973761159),(1031,130857052004487),(1032,116011832860810),(1034,3416445),(1035,62871706699349633019265160),(1039,1076448282543308939),(1043,72846562349442813128245424),(1044,138554908754100),(1059,684627416971264024),(1074,8412526043962317013138),(1075,9298280542513306992820),(1088,1441184320109936669),(1102,136905372590285),(1103,10551893412126692425745),(1105,837749804301860922),(1107,8892402621749313249456),(1109,927821796849270862),(1111,981864992377716826),(1113,1008886590141939808),(1115,1053937981860438171),(1116,7822338331537795268742),(1118,1135011022027186332),(1120,70729171052474814881284234),(1122,8634026590483600752787),(1124,4169432588351288246304),(1126,1135006073687965820),(1127,1094495670428213395),(1129,1630397080600928354),(1131,136355549880497),(1132,614091710584599346372146692294),(1133,436893148078538784),(1134,130857454657671),(1135,563003283493617693),(1137,133055538421906),(1138,13892804755),(1202,8264925050529462878257),(1203,13429788191944845393964),(1204,1945599024791339022),(1205,12322934001327489499206),(1206,125358554357963),(1207,1071970524325290126),(1208,3383583),(1209,2629919),(1210,134156727500883),(1211,157783945510944),(1212,10551947470165694996502),(1213,708176663915671796788658708502),(1214,6420237140058287759494),(1215,3547457),(1216,1441184319573065757),(1217,157783677075488),(1218,750249094683256096564185391118),(1219,76171514199766513722564816),(1220,8264979067335235330075),(1221,133606435258566),(1222,15302492313),(1223,3383599),(1224,193520556703775),(1225,157786428801056),(1226,3383611),(1227,8855148803293056737310),(1228,2028448957264014187371642338213922),(1229,37782510941179011878223904),(1230,1445681871819456550),(1231,1058466873409683663),(1232,104463671435315),(1233,74962256325244460224544966),(1234,8781677116362912743566),(1235,1589839391898402848),(1236,134156726722611),(1237,71939757092571824667279502),(1238,34156139261147557071765518),(1239,1441214006924009504),(1240,8855419025868775497821),(1241,2482463),(1242,1080949679992578107),(1243,96722109052197495193927712),(1244,1094505567106973866),(1245,10551947470165694996494),(1246,10551974509357457203214),(1247,11142315338119512449038),(1248,747772005199160331514836926478),(1249,123154966257695),(1250,1094477525801844870),(1251,8781663602814647148686),(1252,8301890604519740547214),(1253,10671571086),(1254,1441220604195176496),(1255,1135043461982617785),(1256,1364608281359892494),(1257,139104596893867),(1258,1445688469694529562),(1259,1139543212648366288),(1260,14508844000472858901004302),(1261,1071982069532508302),(1262,8412728728488691105946),(1263,130857454813359),(1264,1139547611231568050),(1265,2213825479221526577166),(1266,3121505),(1267,1013414380434563214),(1268,855771900802187417),(1269,7637807817866666524817),(1270,1292586425543950368),(1271,3514721),(1272,2892097),(1273,1445708812874547232),(1274,3579082725449863135264),(1275,2213825487468333629454),(1276,3579028681705249832974),(1277,2744623),(1278,3121473),(1279,1932159145617358880),(1280,194067829227552),(1281,707150362641645626),(1282,3383643),(1283,2892123),(1284,123615100291544634567647238),(1285,3416379),(1286,2580767),(1287,3121499),(1288,1134987379708313724),(1289,8412728729038447321295),(1290,13960339658),(1291,1139536065151606984),(1292,1139531116141191322),(1293,1071961176731410602),(1294,554644893564286371528526004254),(1295,139103590367388),(1296,1026944424327389391),(1297,1414228693312036890),(1298,16980418780),(1299,9335065931623943520416),(1300,1441220608355901472),(1301,1949871),(1302,104465551450262),(1303,1556655),(1304,9335079442422691348680),(1305,1121500772766523542),(1306,7637807833260030681227),(1307,14315123807345938333762),(1308,16980418748),(1309,133606032556210),(1310,16309330098),(1311,7010605019006818705547),(1312,7010605019007221489803),(1313,2892079),(1314,855766402371502214),(1315,6899798441129872670736),(1316,71939757092571824734462118),(1317,15571108047),(1318,7010550965365929853067),(1319,7637807826662893764758),(1320,1139547611231699122),(1321,133606502391978),(1322,3383631),(1323,8781708639361281138886),(1324,3416411),(1325,1135044010932404336),(1326,130855844044942),(1327,2744607),(1328,24181431293125797785845777),(1329,9335137981519990489233),(1330,589322330480304826479157575814),(1331,990912328639307915),(1332,15570878639),(1333,1071961176664260750),(1334,138548934582331),(1335,1089973374874959933),(1336,1139547609687875765),(1337,2066251526631850164238),(1338,14315123789751940145186),(1339,16309330130),(1340,9334975834338937225364),(1341,1085481872224755879),(1342,16711983288),(1343,132507124703408),(1344,72544330835976965502140558),(1345,3481969),(1346,4169450593402606714912),(1347,9298167939323382202461),(1348,9335169527061703000269),(1349,1135039063399211180),(1350,3383659),(1351,114363101986951),(1352,94905289007684416478355482),(1353,1441182670238515217),(1354,2066251534878657216526),(1355,34156139369233948128624654),(1356,589330188904001239532652576906),(1357,6494024117452704669832),(1358,71939757254709658328088714),(1359,7010478906672380321942),(1360,855771350912155801),(1361,8634062630277010899082),(1362,1720455),(1363,76171219038350535755694252),(1364,855786745954214042),(1365,2213875032012842336282),(1366,1067478470241165512),(1367,16616688737389691836617105506075492358),(1368,1085498366039531569),(1369,11142315338119445266446),(1370,2213825487468602064910),(1371,8265127720761850642528),(1372,589330187870888980417432633482),(1373,1080977166776803345),(1374,173177108365344),(1375,9150422825756194070571),(1376,1085492868750647503),(1377,4611951757196500664346),(1378,7637807818416556523655),(1379,1071985919098314891),(1380,8781708645408595034254),(1381,1071985919098216587),(1382,9335137999664885547178),(1383,1139544862318485724),(1384,4169450606595873783822),(1385,136355885498548),(1386,3481963),(1387,32342381569829139229523994),(1388,139104060407989),(1389,32644945066126123295129626),(1390,3416427),(1391,139102986403949),(1392,1085498367919390921),(1393,2028463814962558657141726528421898),(1394,1562766664964194318),(1395,131953073455153),(1396,131951059410991),(1397,14020088508102268911676),(1398,133605361270938),(1399,13577366650333239574576),(1400,13893189774),(1401,7010483411371519254667),(1402,14094229639),(1403,125359158296776),(1404,15302631633),(1405,1071971074416656585),(1406,134705476894920),(1407,15302664396),(1408,851282596235452572),(1409,115462613680263),(1410,1013430876397363357),(1411,104576031414278396255133725),(1412,125358554316999),(1413,104463671386151),(1414,1116994424494465176),(1415,133603213492374),(1416,1094479175606419610),(1417,1139543212648333516),(1418,139104060407869),(1419,16980476117),(1420,1950091627960090650),(1421,8301890604520008982667),(1422,436899745416740896),(1423,8781704141259279032524),(1424,1139539913039519898),(1425,133605831188693),(1426,1058466322915647686),(1427,14094508182),(1428,1026944424931295389),(1429,157786428899360),(1430,3579082699059637731350),(1431,436899195593818141),(1432,120410617782426),(1433,6973675491067398676618),(1434,133605831098555),(1435,125359426732185),(1436,134156727967954),(1437,1292566082363932698),(1438,8634067138824709456076),(1439,1441220603993653277),(1440,851278747542053002),(1441,309519165923766794971811274812),(1442,4169401060405050687502),(1443,13356005721448725102666),(1444,1121528814340014256),(1445,623994626362167588914137374928),(1446,32342381650910976496189482),(1447,3579028655864109285390),(1448,282270278151781429998077952006),(1449,10551803340134145040406),(1450,1949883),(1451,68916557171886655438127242),(1452,5756068777307792465944),(1453,515043509127709532471063355532),(1454,14094557334),(1455,12765709902292852490266),(1456,589322330480304826479761670288),(1457,1071971074416271499),(1458,190771777732640),(1459,3579082731498653351962),(1460,1441184319908610073),(1461,14905419600110645796898),(1462,7010478904473088565390),(1463,134156727894203),(1464,3579028681705518579744),(1465,855786745685688474),(1466,3579028655864109285398),(1467,13577312604388730871887),(1468,61057026490673648194666635),(1469,132507124908201),(1470,1585320400450560032),(1471,8080529691580627763357),(1472,1085496717980852429),(1473,130855172120675),(1474,71938096822548198350528647),(1475,104464947290247),(1476,37782510941179011878215697),(1477,16309379273),(1478,1441220604195110944),(1479,104465953898535),(1480,16309379285),(1481,8781582535272575656075),(1482,1071971074416656519),(1483,1071972173928284295),(1484,133605831123122),(1485,1139544860908757171),(1486,13318999609771288756258),(1487,1441205211099496473),(1488,24181431311140196295327758),(1489,626468389049454893913838141578),(1490,120960977551507),(1491,8301890619913507414158),(1492,13577312604388260962352),(1493,130857454813353),(1494,136905171419305),(1495,130857454813395),(1496,23879015370781403396653070),(1497,193528878342176),(1498,950363987329302675),(1499,136905506963637),(1500,1139547611231781084),(1501,132505245655231),(1502,8412701696994047139994),(1503,1071980970021011591),(1504,1139544311555596466),(1505,14020088512500382269497),(1506,436899745349632029),(1507,1589821252104241226),(1508,11584965138294637936671),(1509,1058469622188753101),(1510,24181431311140196295327761),(1511,12765561280205473407007),(1512,9150593983438795636934),(1513,3579082731498653696032),(1514,76171477315282266889027794),(1515,1508759207657734176),(1516,29319845686895725909377038),(1517,240188175867049786649616834577),(1518,3579082724901046706193),(1519,3514715),(1520,986403780672577675),(1521,71939794188743398680805580),(1522,8781587041621250498699),(1523,9335151509363786260680),(1524,1974462),(1525,1058470171206344843),(1526,8965973407118686109843),(1527,76171219038350535755956428),(1528,1292583126337929242),(1529,1139547061408858332),(1530,9335151511563212128460),(1531,133605428519114),(1532,123617277192007761833295906),(1533,9335124487215729164461),(1534,4612172457219889520669),(1535,70427603630808318149271692),(1536,11208376458),(1537,37783101295536165739692064),(1538,104576695564619044209549341),(1539,1288112508703596558),(1540,34155069322960886986653713),(1541,139102986313901),(1542,8781505959783715651753),(1543,133597307232307),(1544,76473450412175104293585040),(1545,104464343359642),(1546,132506990739664),(1547,157783945576480),(1548,855787295844155539),(1549,2213861508018545573910),(1550,123708816728209),(1551,8892402629995650326701),(1552,76171182144862937690120394),(1553,10551947455322220896270),(1554,1026937277166223559),(1555,71938096822548198619046034),(1556,626470506440742849764356899020),(1557,1974431),(1558,7010483411371250819207),(1559,16711975116),(1560,1878069771875745852),(1561,13577366650333239771216),(1562,15772278974),(1563,1925310),(1564,15973441711),(1565,120960977551387),(1566,120960976511003),(1567,8265136760399987286172),(1568,12765709898993713274909),(1569,1139545411738632373),(1570,9335169527061367455956),(1571,544757697290793403921059741836),(1572,14020088509751939129436),(1573,115458788417671),(1574,1071971074416189575),(1575,9335079442422691332250),(1576,133606502392010),(1577,8781713157805590683853),(1578,436899745416740893),(1579,7383693401798483610300883088785451),(1580,71939498968771828458766475),(1581,12765628834750780817487),(1582,12323893258702270578760),(1583,16175087817),(1584,235851754471504),(1585,98832305488410670100766730),(1586,34458075464564892649193490),(1587,1139536064882999453),(1588,9335115476166841434269),(1589,98416425296010),(1590,8265082710607321956496),(1591,76171477315286115313942738),(1592,1026941125658214554),(1593,136905171419337),(1594,8707921672962785788108),(1595,139104530219189),(1596,2213875027614258954266),(1597,1085498367919333552),(1598,98416425255046),(1599,87971601793177),(1600,139104530219221),(1601,16309305557),(1602,209463475404832),(1603,130857454583977),(1604,4612208489316651335712),(1605,133605831172274),(1606,436899745416806432),(1607,1135043461982617789),(1608,133603213525146),(1609,104465954103446),(1610,73451025254746527618515150),(1611,29319845686869884500394006),(1612,1139543212648169673),(1613,981868288160776225),(1614,7010609527555322257547),(1615,8670825501939333308555),(1616,1441184319573041169),(1617,855785094673252499),(1618,8892357587952868163744),(1619,1085492869623152800),(1620,1135039612953690313),(1621,117111881121927),(1622,1094479175606534310),(1623,133603213639846),(1624,8265082711149895884847),(1625,130855374209190),(1626,1026941125657837718),(1627,1026942225773822109),(1628,16175161534),(1629,616566986125964340679196246048),(1630,1949855),(1631,1925279),(1632,34156139261164601313984526),(1633,10883876259756947619846),(1634,37782916796570231252451357),(1635,1139544862318362829),(1636,855786744678891667),(1637,8929079917870346059922),(1638,8929079917869876265095),(1639,1103514964445528253),(1640,1139539913106366621),(1641,1441220604195176480),(1642,5866749245605387747352),(1643,136905574121529),(1644,130857052004518),(1645,71939498968770178855420046),(1646,76473561110659443088392348),(1647,101166211055667),(1648,15369437304),(1649,1876175),(1650,139104932921525),(1651,1071982069801410702),(1652,1139531665762648237),(1653,1630414672719790122),(1654,130857454657702),(1655,6973085458485666381838),(1656,1139531115805270173),(1657,101166211129482),(1658,1121528814340161702),(1659,114363102126215),(1660,13893181606),(1661,1139547611231699131),(1662,1071985919098724522),(1663,711647911263723535),(1664,927828394320977935),(1665,13577312602188029493265),(1666,7010605009111549714582),(1667,1914091971288039472),(1668,7600896314770914394139),(1669,8855274911783164182555),(1670,1585335794820972573),(1671,1085496717980573866),(1672,12322934001327489499150),(1673,1657386792527921199),(1674,8929034874177625145458),(1675,8412553066109837049914),(1676,8080529691030267969695),(1677,7010550965916021235847),(1678,589328374482132537426266390696),(1679,71938096876597991620075690),(1680,810742502202261534),(1681,72844791182754471361077394),(1682,9298276039463032791218),(1683,8892186424225972961446),(1684,264948488252807814147404341262),(1685,1094505567106941094),(1686,1094505567107219622),(1687,855786745954214058),(1688,8781505964731517976745),(1689,7010478904473088565383),(1690,855775199068602515),(1691,133056477839526),(1692,7010596010159370477710),(1693,1134992874514653275),(1694,8264857502583775559738),(1695,8301890604519941914766),(1696,73450028905343130795131018),(1697,1013411633064902808),(1698,72846562326920966499369136),(1699,8264979100320718872634),(1700,1860030631871332366),(1701,9335137999664885596336),(1702,34458075653716626754568226),(1703,12322906976431257542726),(1704,12322906976431257542670),(1705,855771900802211987),(1706,855771350173827206),(1707,855781797480546439),(1708,1585320400450224145),(1709,130307430555851),(1710,855771350173884559),(1711,129208187142310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ba6b0c0b10371 0x34ee69d886f0ac6 0x5c40da805b0719 0x6d4635838a9ac7) (w 0x359635386ea98d7 0x18ea635cd6318d5 0x19344d54d6388e6 0x25d634c89749357)) (q (w 0x359e1f683ef0b19 0x224a543cd3b150d 0x358c3764d3b8c2a 0x130c1fc4d638dd6) (w 0xc416844c3897a 0xba46904d698056 0x15b42c34d6b85da 0x13e4633846d142e))) (q (q (w 0x35be0b485429adb 0xfcc2644d7188a2 0x24404b87cc9ae7 0x35de24c85989aeb) (w 0x35e6168805b052d 0x97412b821f1a62 0xbc41798d209af7 0x2dfe1da8b7e9afb)) (q (w 0x32a61f784c11951 0x19c431882551a41 0x1e443804d7f8cd2 0x94400c83ff063a) (w 0x2dc24083d907ae 0x263c38a87a70ef2 0x222468082c30ebe 0x17a46bf848f1582)))) (q (q (q (w 0x21fc44883ef081e 0x190c412822d111e 0x188c6218ace8033 0x1c563218ae084a3) (w 0x6444147918c62 0x31ec0f182d505d2 0x131441286430bae 0x8943c88427083a)) (q (w 0x1bba00cc6310532 0x1d8a20ec6eb1ada 0x92c18f80cd0d06 0x2d9c1ea818506f2) (w 0x1f244bf872f0e1a 0x15440a48599143a 0x33644681db111e 0x1ab429e846507f1))) (q (q (w 0x190c335418589b6 0x1afc44c831f8bce 0x336066888a8e5f 0x1b9435681850982) (w 0x224420e8391091e 0x2f9c2b680cc830b 0x1cbc44b81850dd2 0xee4157888510c6)) (q (w 0x123c20e83910766 0x33631882991122 0xabc0c2c6430cdd 0x34a2397c0cd0c62) (w 0x75c44988891a02 0x2094441860f142a 0x19bc6be82e9054e 0x222c431864308ce))))) (q (q (q (q (w 0x15b463383f9111a 0x1bbc2a484f9142e 0x2244066872f0dd6 0x2232066c631044a) (w 0xfbc3c880190982 0x5ea00cc891019a 0x190c33840cd80c2 0x2be42fa825d0e5f)) (q (w 0x1b8460a4a1d9122 0x224457c8a1d0daa 0x18bc61746e18bea 0x2b3e44886e9143b) (w 0x1b52570c6230dd5 0x305635a8be7865e 0x305437588911439 0x1b846904a1d8d6a))) (q (q (w 0x174a370c5e7143a 0x1a9c2d486431afe 0x166a50ec9d7159e 0x130444681e31402) (w 0x224420e8b170722 0x19944128425091e 0x280650e82d51afa 0x1f244bf8cd707a9)) (q (w 0x1bb41c881e10b36 0xfe4421888d0d66 0x19ac317851f0a36 0x109424788911402) (w 0x1b842f38643143a 0x1ad45f386f29403 0x1ad45f386ec943b 0x1b862f386e11402)))) (q (q (q (w 0x14d2500c4331115 0x13141fc4acf8866 0x30560b5854097cf 0x30ba621c3b70dd9) (w 0x15c43744d2988d2 0x99421585f69adb 0x8541804d7f8da6 0x1c0c3a68765045e)) (q (w 0xddc1bd801d01aa 0x263c4ca82bf0582 0x360613983d30ef2 0x2654160804706f5) (w 0x36043bc8d83931e 0x360a6c0c27307a6 0x9cc2ff4d8384e6 0x361e2a7888a9b0b))) (q (q (w 0x34826c4c5ef0ba5 0x184435082ad16f6 0x362e2d5864918a2 0xadc15a819b10c5) (w 0x226c309863f17fa 0x363e20687cc9b1b 0x1f326c8c063061e 0x1a5c6c9c40d09be)) (q (w 0x36462d580631b22 0x363c07380e31969 0xfe45cc845109b2 0x19246c88cfd080a) (w 0x22126c7c5ab1122 0x34846878d8d061a 0xfe45cc8b230c1a 0x16ac448864919fa)))))) (q (q (q (q (q (w 0x87c5bd863e9b1b 0x1a3c35884fd1b1a 0x115403084d71902 0x10141fc8d8f1116) (w 0x10c46c8860d19fa 0x101c2d586491122 0x1a3c3588d8a88ab 0x16ac1f984d71902)) (q (w 0x18a427f8bd489fb 0x314444884fd07f2 0x30a22ac5ab08aa 0xb1415f8d0105aa) (w 0x1274338889489fb 0x30c4128cff0902 0x1156202845499ff 0x174c01a830f0f99))) (q (q (w 0x1a5c22a86490d9a 0x1a3a6c5cd930b56 0x362e2d58d8b1b26 0x348431589d314a5) (w 0x1a9c3488307175a 0x34a26c6c5ab0c92 0x192430686111122 0x16ac22a8d8b0512)) (q (w 0x11541838bad1a42 0x2c225d6c5ab0c92 0x27ec27e4d2999fa 0x220c12a825919fe) (w 0xa3c02a8d211516 0x8b4444826b055a 0x19244488d2884b3 0x13f62d58bad1732)))) (q (q (q (w 0x2b2c20383fb04b1 0x17bc2e9806318a2 0x362c27e82891a42 0x2eb434886ab1b1a) (w 0x209c32485ab08aa 0x34842f785d304aa 0x13f4031828918a2 0x2eb43488b990d56)) (q (w 0x192444884551b16 0x17a41fc42598b56 0xfb435044558c4a 0x1aac35784550bee) (w 0x348418386911732 0x2244031828918a2 0x16ac32485d904b6 0xa4a27ec2591316))) (q (q (w 0x2a2e11e83510782 0xc3c5d6c2410f99 0x15243774cff8bb2 0x362e26f86969a53) (w 0x16ac32484fd19fe 0x176427e8bad04b2 0x13f612c85ab0c92 0x96c3158c771a41)) (q (w 0x183412c898b0bb2 0x2eb632485ab09fa 0x209468082df152d 0x33fc565844f0186) (w 0x1764116898b0bb6 0x1834309861104b2 0x220c32485ab09fa 0x10bc35e8691047a))))) (q (q (q (q (w 0x96c2fb83ef084e 0x225412c898b0bb2 0x18fc15b82b1044a 0x13f43068bad19fa) (w 0x18b2217c6490b56 0x33f412c898b0bda 0x22442d5864909fa 0xc1c5cc442f885e)) (q (w 0x10bc68784551a42 0x262c2ec825b1122 0x16ac27e860d04b2 0x1840c042598c92) (w 0x13f62258488885f 0x19c2316c64f0ded 0xee437948838c8a 0x109c2fb4a9798ce))) (q (q (w 0x45c69a824e975b 0x343e219895699ff 0xc4a69ac05b0599 0x36361aa834f01c6) (w 0xb426c7c64d0ded 0xfb459b4d359a6a 0x364e12c88969b23 0x13d44134d958d7e)) (q (w 0x2912413caa70daa 0x4844e5817102da 0xfac002822e954f 0x17943ea87d70e92) (w 0x2212002c5b30492 0x22321f5c3c10792 0x1f5e4e1882503c6 0x166a4e1c56b13b9)))) (q (q (q (w 0x11bc57e49dd8932 0x109457c841d0dda 0xe5c0ed89f495fb 0x365e287856493eb) (w 0x11dc03983bb0ddd 0x333e27c8cce9b33 0x1e4a31ec5bd0c79 0xf145d347938c82)) (q (w 0x1ede32187b6974f 0x6824d5c3c31355 0x26c6ba41a1878a 0x139e1e484e69aeb) (w 0x3ca52bc64b14ad 0x4c43240f3875a 0x366e3288c0c90cb 0x34ca68dc3cb1a35))) (q (q (w 0x19046a5410b8216 0x33261e08cc89a67 0x355a66cc64f19b1 0xf246ae4d4b8246) (w 0x20162dc88049aaf 0x115229dc4250a75 0x29dc5ea44558b7a 0x33360058ccc97ab)) (q (w 0x10ea1f4c5b707d1 0x89c54b443b87ba 0x2a9e1e28aa6952f 0xd4a077c64101dd) (w 0x1d46cc4a8b9516 0x32ee3218cba80eb 0x2c7a6a5c3c71a95 0x193c4ed4b1f8c9e))))))) (q (q (q (q (q (q (w 0x1a8632486a093b7 0x236264ac6491929 0xf0c68f48d98c92 0x1d623a80749a3f) (w 0x345a31dc2ad0c75 0x1af43484d1791e2 0xac62546bd9732 0x357611d8cca9897)) (q (w 0x3666004800b02f5 0x29ae32883c714d5 0x165a6cec44b19b5 0x16f45f14d9f93de) (w 0x16ec2de866a9b43 0x369619483509b47 0xd5a6d3c15b049d 0x17da6d4c117061e))) (q (q (w 0x93a6d5c5d30842 0x6d26d6c1171946 0x18c1494daf82ba 0x2da6d8c60d0c16) (w 0x2e742f2407b80f6 0x36ce2e58690973b 0x24426dac3370da9 0x27226dbc833093a)) (q (w 0x28c3e649c98132 0x8f41a74db98152 0x183467e863e9b77 0x4400987f48c7f) (w 0x328a6dec94b001a 0x10cc3014ca3822e 0x19a423b8bee9b7f 0x34d401580ae9b83)))) (q (q (q (w 0x283c36e4dc385a2 0x3841c54c419882 0x371e08a83509b8b 0x180a6e4c30d1a49) (w 0x18c437747e18fc2 0x373611b8cac9b97 0x1d4e31886b70ea5 0xe226e7c57d15fd)) (q (w 0x83a165c2cb067e 0x16e400680110026 0x374e18188649ba3 0x446eac0130411) (w 0x1aee27886ba9baf 0x376641d849d1235 0x1bda3bac7410ee9 0x136c3474ddb8ca6))) (q (q (w 0x377608087048d1f 0x2bba6efc16b0a85 0xb3a37dcaeb0df6 0x374a167c64705de) (w 0x37861c7838d0762 0xe226f1c6490c1d 0x58c1c34de5861a 0x37a601983549bcf)) (q (w 0xc34656803106a1 0x8d46e98350995b 0x4941b840318062 0x37b6171878e9bd7) (w 0x2bda375c6b70dd5 0x1ae257bc507083e 0x4a66b186eb0252 0x1bae016802b06a9))))) (q (q (q (q (w 0xd426f7c23b05a5 0x8dc6e94df18236 0x1b726f9c35106aa 0xd524bac53312ea) (w 0x9644494df58246 0x324a6fcc8971bef 0x34c46e84dfb8242 0x3742697c3c31a5e)) (q (w 0xe2a698c36906da 0x18c5764dfd875e 0x47c66a4dff80be 0x44009884699ab) (w 0x380642b800d10ae 0x4c008800d1001 0x9fc60c4e03927e 0x4c006820a9833))) (q (q (w 0x4400688aa9c0b 0x21ba703c9150026 0x6944dd8e09828a 0x9cc3ef89be9c17) (w 0x9cc0a288748fbf 0x1ccc505837706f2 0x1a9c36a4e0d9c16 0x2b6e1398ada9c1f)) (q (w 0x384648884331241 0x2b32704c1531c11 0x9ac1664acd8c82 0x385669a88a29c27) (w 0x22ba70bc0811235 0x38663f688b30aa2 0x44009800d1165 0x7640ea88209c37)))) (q (q (q (w 0x5240a9886283b3 0x387e0a388689c3b 0x388616089b31375 0x386a711c0110029) (w 0x290c1604e1b9266 0x34560098d149487 0x389616089fb08fd 0x734713c07d1c41)) (q (w 0x190c2e94e2984e6 0x220e25c88829c57 0xc92716c4db1969 0x136c2a08aed0856) (w 0x38c604584829c5f 0xf5a719c4f5139d 0x9242f24e3585ba 0x38e604589109c6f))) (q (q (w 0x65c0c980730b09 0xb6c03e8a729c77 0x38fe2a983f89c7b 0xc0435287670ffd) (w 0x97417b46a58636 0xea42ac8c408ecf 0x310618686928fff 0x182632886090529)) (q (w 0x14d2586c2251619 0x192c27e44b18962 0x3906511835689fb 0x1afc1c9835d1b01) (w 0xadc15880c49c87 0x54c03e81a49c8b 0x389e1398e269c8f 0x1e32724c97f173d)))))) (q (q (q (q (q (w 0xd8c5cf4e4b8ab6 0x2fe61d18bf89c9b 0x1e3a635cc6b0365 0x392a727c55f0ab6) (w 0x4441aa4e4b8abe 0x19d46c64e518482 0x1a6c3518d4c9ca7 0x2efe11f8bbe8d37)) (q (w 0xafc160801d045d 0x3956251859a9a9b 0x2b8a4f5c15f13d5 0x153c2af855b0932) (w 0x27bc5758aef1caa 0x1dfc3c088151506 0x3532571c3d70ef6 0x2a3a72bc7010e92))) (q (q (w 0x118430f4a8f812e 0x187e2a7859888c3 0x1dea72cc79707fd 0x5745794c319862) (w 0x2e562258b949cb7 0x323664486c71919 0x2a341bd8c3d0c05 0x53c37c4c3d932a)) (q (w 0x397e2f386d49cbb 0x18726c4c2331b11 0x2ac41eb461d8e7e 0x11043074ab18dbe) (w 0x131c3384e618c4a 0x1894222860e9cc7 0x399e60e8b369ccb 0x14d2734c2e51a05)))) (q (q (q (w 0x25d2735c6df0bf6 0x187a4bac81514b2 0x12a459b461f894e 0x39b61e58a2e966f) (w 0x158c1bc8d9f0ee1 0x34ca737c39f028a 0x184c6944e718bd6 0x2a0c4f7865d0b32)) (q (w 0x37b2694c77f0f02 0x1ecc5834ded893e 0x31ee63d856c9ce7 0x383a73ac9710349) (w 0x2bf42d24e778bde 0x39ee0a283789cf3 0x130a73ec55113e9 0x9da73fc5a50a3a))) (q (q (w 0x1a9c376426f84de 0x25bc265848884ef 0x3a0624787b68997 0x19bc53f847307f1) (w 0x3a0e1158d8494ff 0xfe272ec14b1cb9 0x367c3f14e858c5e 0x3a2616a82c29d0f)) (q (w 0x3a2e04380830e05 0x1792746c6ad0dd9 0xa9432e865b082e 0x19043374e8f8542) (w 0x131c2d24e918c46 0x13cc53f4e9383de 0x3a564d982c094ff 0x3a5e2a7815312e9))))) (q (q (q (q (w 0x28ba74ccd2506a1 0x17c66d4e9b878e 0x2daa66dc6111596 0x288c74b4e9d9c96) (w 0x10cc5e74a2382a6 0xa9c158860e9d2f 0x360c57186009d3f 0x1de454682730c2a)) (q (w 0x2b8e1cc82dd07ae 0x19bc33886330be5 0x18ce25f8be68be7 0x31925f3c27306ed) (w 0x31961bd837701aa 0x3126c1c0fd12f1 0x35a463e4ea180e2 0x8f4649834f1a6a))) (q (q (w 0x10ac6334d69878e 0x2eaa751ce0f04ee 0x16ac63b4bab84ca 0x3a9e26287149d4b) (w 0x19c2754c4990cbd 0x196a262c5e9098a 0x1ad46b14eab8d92 0x3a9e7538c689ac7)) (q (w 0x3ab6194832f069d 0x25d2757c08b1375 0xc3c2f04eb18ab2 0x3ace1188d8c8bc3) (w 0x39fa75ac08b1c41 0x1db41bd41f783ee 0x19aa3b6c273137e 0xa2c64e4827904e)))) (q (q (q (w 0x220e2f58882993b 0x22f61c588bd071d 0x1bfe37f872702b1 0x1c9e0d389b30589) (w 0x69273fc9750e65 0xb6c55a4eb792e6 0xeae3ba83aa9d73 0x1b723bac0550335)) (q (w 0x1f44f14ebb8a9e 0x3afe1d4886c9d7b 0xc7a760c31f12b9 0xb4a761c2b5055e) (w 0xb6c75e4ec58152 0x20bc24c88389d7b 0x51c5964abb9576 0x3b1e2f785d6965b))) (q (q (w 0xb42764c0870299 0x22c0d34ecb84ba 0xbac11882d09d9b 0x217c35f885c9d9f) (w 0x3b4e35f894a9da3 0x5f2702c0111c09 0x1bba76ac0130022 0x3b5e63383f90c5e)) (q (w 0x3b661d983af1c35 0x85a76dc7090cb5 0xf5c1b0835d074a 0x21921d2c2dd135e) (w 0x2daa76ec2f105e6 0x15445964edf829a 0x26164c282c4965b 0x2ad268ac9471a29)))))))) (q (q (q (q (q (q (q (w 0x2ea2770c2db0102 0x8241a74ba985ba 0x3b963e28d769dc7 0x35c6bb4ee79752) (w 0x10cc5af40d78932 0x20fc2a7883096bf 0x361e6c3889a9dd3 0x3bae43b83a912b9)) (q (w 0x3bb643b81471251 0x35dc777c9f1135d 0x3bce7398c229de3 0x3bd62b0855d0f1d) (w 0x323277bc5490b31 0x1cec6114ef98ac6 0x1de40a08e749df7 0x6600c86e09dfb))) (q (q (w 0x21b2370c3b91b95 0x36326e5c90f0292 0xd641aa4d8d846e 0xdd41604eff845a) (w 0x3bfc1ec4f0187ae 0xaf41bd4eff8586 0xaf63c0877107ae 0x5f2750c2f11d41)) (q (w 0x3baa781c0090016 0x175a782c3d5135e 0x37f2783c25504c2 0x3226fec0111ba6) (w 0x5dc4554f09891e 0x1afc41e4f0b82f2 0x388a787c83b1e1b 0x652711c00d0026)))) (q (q (q (w 0x4fa2b7c56f01ee 0xb6c713413f81ea 0x5a40b288aa9e23 0x3b8e1068ee29e27) (w 0x246a55fcabf12a9 0x10346af4f158d7e 0x1c6e38d81029e2f 0xb1278cc54f1919)) (q (w 0x2ec2101c2030402 0x220a78dc3db07ba 0xc545b5488385e6 0x3c7e03380c09e3b) (w 0x208a790c6bf1275 0x83a791c1db03c6 0x109c20e4f258482 0x109e6998e910c46))) (q (q (w 0x3c9e48b86151231 0x6ba794caf90329 0x4c3f441af82ba 0x21b2795c011001a) (w 0x23fc4cc4f2d83b6 0x2662797c923115a 0x266645f8941120e 0x3cc64ab854f124d)) (q (w 0xace1de82b30329 0x3b9a799c6ab1cbd 0x2f2279ac5490c26 0x70c5964bc984e6) (w 0x3cde31787b6965b 0x2f3a79cc551160d 0x381279dc2730fc2 0x3cfe1308f3d854e))))) (q (q (q (q (w 0x70c77dcefb0f71 0x51c6044f419e72 0x9cc4aa4c098866 0x5145484f4391f2) (w 0x23e44b1887b1132 0x23d413989509e8b 0x3bee77d8c049e8f 0x3d26474808b1109)) (q (w 0x26b613586131359 0x216a7a5c81315d5 0x7844214f4d83c2 0x344574f4f839e) (w 0x3caa7a8c0130022 0x12644c94f2b9286 0x3d464928f509ea7 0x208a711c8351c45))) (q (q (w 0x7660ec884103be 0x247a0efc56310f5 0x21da7aac86d0ac6 0x258a7abc95d0ac6) (w 0x22c61141df83be 0x247a7acc87d123e 0x75443b4f5b9e4e 0x3c9c36f4f5d90b6)) (q (w 0x1ecc5674f5f923e 0x13ec07c47b3834a 0x294227dc1930332 0x188c6d84f6190ca) (w 0xac5874f638c82 0x3d9e3248b549ecb 0x141a7b4c46700c9 0x54c4974f6b8b9a)))) (q (q (q (w 0x11b42c24f6d91f6 0x3dc61f985289edf 0x3dce08d8123041d 0x30a7a2cf4512a9) (w 0x126c41d44238846 0x39bc43d4f759236 0xe127bbc8f912c6 0x255a7bcc40719c6)) (q (w 0x29127bdc8fb04e6 0x36327becccb0482 0x16ec2e84d8d8442 0x3e0635f895a9eff) (w 0x352278acf151239 0x37526a4c7bd0936 0x243a6eac011001a 0x68c0458f4902a6))) (q (q (w 0x107c2944f83834e 0x193c4d24f858a0e 0x351c4754f87880e 0x3e261fd8bd09a8f) (w 0x28540c2846908b1 0x23aa0c2c4070c8a 0x1fd222cc869028e 0x129c5774f8b82ca)) (q (w 0x2d4c4bc886e9f1b 0x8dc13085d29f1f 0x3e4e10586109f23 0x24a24e8c9d10581) (w 0x1bac7714f9595d6 0x3e5e0d981b702ba 0x139c7cb811d1dc5 0x2340b981b49f2f)))))) (q (q (q (q (q (w 0x3b8c1208cf2836b 0x18dc2378e4499e7 0x47461646378c72 0x355c09081b6985b) (w 0x3e6605089da9c8b 0x136c0b98a771c59 0x3e7634685d49f37 0x16405888e51489)) (q (w 0x3e860b7824e9f3f 0x2fc06284290085 0x6cc7cf81b68853 0x20448e4f9f8242) (w 0x385c41d4fa3907a 0x36e60558db89c2f 0x324a527c3cb149d 0xf046f24c93878e))) (q (q (w 0x33560878cd49bcb 0x2dea717c5bb1c5d 0x19244dc4b7b8c86 0x33361e48ccc9373) (w 0x328a654c3f11951 0xf046564ca38792 0x27261e589c8995b 0x37ea4efc65113bd)) (q (w 0xf0c60c4dfb8796 0x131632184c49833 0x3b12730c64b1cc1 0xf1c7674ec58ca6) (w 0x396e0f38e5a9d9f 0x3ba7d2c3c91859 0xf2467f40ef87ea 0x36b61e48dac99ff)))) (q (q (q (w 0x37ca071c0e31b89 0x19446974dc58782 0x35a63288d689a5f 0x3782635c3c518d5) (w 0xcbc6d24de18782 0x2e762d98b9c9b4b 0xc23a9c2250ea5 0x81c34d40318782)) (q (w 0x18762da861c840f 0x3af2230c5b508c1 0x72c71e469b8396 0x6fe0df8c089be7) (w 0x39ba108c2111c85 0x84c7474c098386 0x17ce11385f29c7b 0x2b22413cda3104d))) (q (q (w 0xfc46c84ac98c96 0x390e1e48e449b23 0x29fa103c5b7040d 0x76c46f4a7f9b46) (w 0x1d56321875491bf 0x35ca722c49b08fd 0x45c1054d7387de 0x238c6254e6f823a)) (q (w 0x3af61568e049d1f 0x1646d686eb1489 0x3e9e09081b3036e 0x22ca7d4c6151269) (w 0x52443e4fab9cb6 0x3ebe0e288229f5b 0x21da5accb591085 0x3eba7d8c895037a))))) (q (q (q (q (w 0x32920decb59037a 0x385c4df451d8a3a 0x10b62168b5a9f5f 0x29227d9c5690b49) (w 0x832524c2310c9a 0x19446d54fb58616 0x19343064fb7847a 0x3ec67d8885a9f73)) (q (w 0x3aca7bbcf771275 0x193c7bc4eb38442 0x3ef61cf8e7a9f77 0x2bfa7dfc08b0ed9) (w 0x350462544bd897a 0x1a526a0c0590016 0xc3c28385cd1c66 0x350452284df19fe))) (q (q (w 0x4840d981b700b2 0x35fc7ce83568d2b 0x29146258241081a 0x369c0d9815d036e) (w 0x16926a0c1211f4e 0x350434a4e33897a 0x1cec6c146959f4e 0x360e5918bd49a83)) (q (w 0x1d8c3a58003045d 0x3612001c2050e7a 0x91400185b10b6a 0xdec16282a10632) (w 0xe13989bf1792 0x1cdc5058add0eba 0x224a102c1530e66 0xbec5e442459382)))) (q (q (q (w 0x218c0e888248633 0xb320dec1bd16b2 0x281c56741d19af2 0x3874704888a8b63) (w 0x46c1a28e148b6b 0x81475743458246 0xc2c6f849c18116 0x18fe105863e940f)) (q (w 0x46c34984f51f09 0x7ea5acc4df061e 0x35e606380c300ce 0x212a6f8c2dd057d) (w 0x79c1274e1583c2 0x3f064f789dc9f3b 0x29127e1c391070d 0x37247714fc5822a))) (q (q (w 0x2db27e3c3c1041e 0x112c5d24b6d8132 0x153c6428eba9f93 0xd5c0758cca9f97) (w 0x3f3e24c8d4e9f9b 0x3f461c683b31bf9 0x32ba7e9c09903fd 0x16476a82311a72)) (q (w 0xe3c1d783b302f2 0x8c6186828b1bca 0x34e67e882851bf9 0xfe26fec6130de1) (w 0x33ba50cc4011432 0xe3c1c58ed584d6 0xe2c185820a9fa3 0x218a7eac3c1071a))))))) (q (q (q (q (q (q (w 0x1fb27ebc17102ce 0xf5a7ecc16d02be 0x25fc4d7499d933a 0x3f761b18eee9fb7) (w 0x23243e486c91fb5 0x2a727edc2dd0b36 0x355254ec44b0c96 0x6da7efc3c902de)) (q (w 0x13a421d4fe18792 0x3e1221dc5350a66 0x134c08184e5024a 0x1c1400387af0e3a) (w 0x25e44dd801b01a6 0x2d9c3e484cd0e76 0x4960a985910b2e 0x197a7f1c6530919))) (q (q (w 0x1a4a7f2c3d90d92 0x46c6644fe789ae 0x3f167e288469fd3 0x3b8c10c821d1bd5) (w 0x73c4314deb9f8a 0x73c4444fc583b6 0x3fb62ba85409fd7 0x1f327f7c3b51fa9)) (q (w 0x3f140b18ff1839e 0x3fd602080c09fe7 0x272a6edc3c71bb5 0x45c5274ff7813e) (w 0x3fee4bf8e349ff3 0x2f926c7c3c71b1d 0xe646464be580c6 0x1bda7ffc54f1ffb)))) (q (q (q (w 0x2a82800c3c70c8e 0x35043e450038792 0x3032092c597024a 0x303632383c705da) (w 0x350656682a91ec5 0x3a72373c6e718f5 0x126c4154c7b9452 0x2ed60758bb49d3b)) (q (w 0x12125cdc32d1735 0xf1c00f50059582 0x3f7e0b98fdea00f 0x402607380e90d2d) (w 0x402e0f181e11041 0x40364498acf1111 0x3f660b881db1fb1 0x3fce7e281671fe5))) (q (q (w 0x1612807c1db0fd9 0x73c44850119646 0x405607e8ecca027 0xde280bc11b1c59) (w 0x1e043b883d51342 0x40661e0862c9343 0x2c9280dc2fb17cd 0x328280ec44b067a)) (q (w 0x2ae280fc27313aa 0xf1c11d80a90ca6 0x35761e38d5c8477 0x2c65584e31605) (w 0x32ae0058e8e9607 0x1a342eb8d7f06a5 0x3f9a747ccd90c9e 0xb5469a46ad8d5a))))) (q (q (q (q (w 0x362e1878d8a9fcf 0x14f25d1c30b1745 0x4341b85021888e 0x8241068ee306ae) (w 0x3b8e1e4821d0432 0x408e2dd85bd0cd1 0x409622381790a85 0x1d664d782dd0eb1)) (q (w 0x6a21c2cf7f0709 0x6a62d4820f1ee6 0x28fa7bfd0211679 0xf24553830d02e2) (w 0x21b47de88e8947f 0x17c29f4fbd9112 0x2eac6c650219572 0xf247218f9e9b1b))) (q (q (w 0x384e16a8e12a04f 0x2d72814c44115fd 0x252c1fc502b81fa 0x16a2816c5110a1e) (w 0x40be7dd8a150896 0x40c650a8467163d 0x2082635c17518d5 0x136c5e5503383ae)) (q (w 0x1424512852d15fe 0x2db60878b6ca06b 0x40de1f984d91679 0x40e60e981dd1045) (w 0x210281dc0a10361 0x77442d5033a066 0x86c31f503d9072 0xea4575463f841e)))) (q (q (q (w 0x41060ee8014a07f 0x23cc47a903f11f5 0x5c43f4503f90d2 0x250c1fc504382da) (w 0x411e38483d2a08b 0x2c6a824c0df01f1 0x40e4819504b82e2 0x212c0e98868a067)) (q (w 0x247c567892ea09b 0x3eb4497504f92ae 0x2af655e837a9f5b 0x21027cacf95124d) (w 0x9cc712505183ae 0x92c3a050538866 0xc8414d85b70f5a 0x1b7427484d3171a))) (q (q (w 0x3abc48b429b87aa 0x1de41398971124e 0x2ac23a0c3d71586 0x1de4399881514da) (w 0x7044114ab192e2 0x54c29950558396 0x2d2c2f48b28a0af 0x2bba5a5c5a12046)) (q (w 0x35cc7b747a18f42 0x243c714882e9edf 0x38a64888889122e 0x24d27f5cfeb1221) (w 0x78c4185059839e 0xc5c0688762a0b7 0x25e41bc824b05c2 0x1cec3868b8d07aa)))))) (q (q (q (q (q (w 0xe647af881d12fe 0x244c48c890f02a6 0x283c57542e19112 0x38444468399179e) (w 0x1d8e49b8921126a 0x224a507c1cf1115 0x2054735505da0b2 0x334c3bc877b140a)) (q (w 0x2ca41b18dcb157a 0x143c1cc891d109e 0x245448785110a26 0x15244888917123e) (w 0x39ae5028ace957b 0x21f282fc2d51719 0x1ee44bf905f1302 0x260616a8e1d159e))) (q (q (w 0x227c00f82ef1061 0x38241cc8ab10e82 0x417e16a888b125e 0x227c00f82ef106d) (w 0x255c1cc8ab10e82 0x417c70e89811126 0x408c53f8b2905aa 0x26062a4859d0a1e)) (q (w 0x2ca442781d310d9 0x244448a85130a1e 0x10cc70e84b09563 0x222c0e0886ea0bf) (w 0x9cc536905f20c3 0x224c0e08874a0c7 0x6f4177801f20c6 0x143c8118a7f1652)))) (q (q (q (w 0x6f62a4859d0a26 0xbbc2cec273003d 0xe640a98a7f0962 0x384444687d708da) (w 0x161449e8921126a 0x2ac42798549037a 0x418e0e38840837b 0x10cc0a4839f0961)) (q (w 0x13a430c8592a0cb 0x1b7c12588bf1282 0xc846698aeb1d76 0x10cc298827b0732) (w 0x1ef450287c912fe 0x164e2cb87bf102a 0x206a30cc3991f29 0x186424c906798c2))) (q (q (w 0x3fac13d50699252 0x41ae2c8891f121e 0xb8648f8feb05c1 0xa6a7ffcfff0b25) (w 0x415c1cc837b01a6 0x224c45d815312f2 0x1c3450288151ffe 0x1ef43df897f0e76)) (q (w 0x2baa069c5970f92 0x73c44a849920ce 0x41a4069905d0732 0x20471240d38b22) (w 0x24a474b88948537 0x42c0ad88a29177 0x43c41581b3035e 0x3a5e0dd8e1503c6))))) (q (q (q (q (w 0x16ac2398b230b19 0xf2c37b458d992a 0x9cc8324b238c8e 0x9cc1cc8ee09fff) (w 0x417a833c9271062 0xbec73f505f84e6 0x22c0e08e0d1d5e 0x387482f889310ea)) (q (w 0x54c4124e0d8732 0x10cc1cc84b11dc2 0xb6c3a04e7f84e6 0x224c41b81530732) (w 0x36823a0d0671cfe 0xfbc2c24da18b72 0x303c2984e7f87da 0x10cc1398be70c06))) (q (q (w 0x303e5468a05132a 0x1de4607827b1269 0x166282fc399171a 0x352624d80811a92) (w 0x402c42981dd1065 0x20bc16d8e28a017 0x24723a0c7d70e82 0x82a714c911191a)) (q (w 0x419e1ab8095061e 0x1a4c23684ef0b09 0xbec34c86130cde 0xde436e86df05de) (w 0x9cc3868813003e 0x2b3c25887b9140a 0x152482c81530866 0x41b65078920a0b3)))) (q (q (q (w 0x32542d584732021 0x1de44b88eaea023 0x27b444f506f803e 0x11b445350718936) (w 0x41ce045801e914f 0x3d7a6c1c5a71b05 0xf2434a50758732 0x41de74d801e8d2b)) (q (w 0xb8471481bb0d29 0xb861cc83730cea 0x38a611485b90d79 0x222442781c90b2d) (w 0x303c40950799222 0xfec5c1507b95d6 0x2a0c6a785fd0ff6 0x204c40c8a55151a))) (q (q (w 0x10cc57586150932 0x2e0e1b78dc68ff7 0x1ccc511ca0b1445 0x1c3418c8690a0fb) (w 0x2b3c79d87b90b4e 0x225218cc1530866 0x2ac455e4d3b9a76 0x2af661586949563)) (q (w 0x3cee1b985110b3e 0x2ac432181bd1301 0x383483b49818b22 0x163455885491e76) (w 0xf244c04ab18b22 0x1dec40a861917d2 0x21bc1b181d3167e 0x1634558892d10a2))))))))) (q (q (q (q (q (q (q (q (w 0x186628985110a92 0x2d0c2e886431285 0x133427f8399127e 0x249448a8a77192a) (w 0x373c2dc85bb0b7a 0x418a30cc5490c32 0xf2483549818382 0x2fa43218a7f05aa)) (q (w 0x11b42a4891105c2 0x186480884f30b0a 0x1b1c4098eba85c3 0x21fc4498d81181e) (w 0x41640de88871132 0xb5433a839920be 0x1614236864314fe 0x1524808874109e6))) (q (q (w 0xb841e49001003e 0x1a520dec61917d2 0x1d8a34ac37303ca 0x6f434a80d381a6) (w 0x162433a854905c2 0x39fc27985292022 0xf2450741bd8c32 0x2fa453f82d5163a)) (q (w 0x41a4170c6430a92 0x6f448789210732 0x13cc2c2846d0a92 0x32120dec6192022) (w 0x2444427907503c2 0x1d067d489368d2b 0x1d8e49b907b1269 0x164c6078f4b1e99)))) (q (q (q (w 0x7844cd45938cea 0x254442c849905ba 0x164e1cc87630b26 0x7a3b1d0691241) (w 0x1d8c2c98ab19cda 0x14644c3869501a6 0x152480881bd0d86 0x161423683f50cea)) (q (w 0x224a069c61909e6 0x369c72141bd98b6 0x272c0c581b68b27 0x24a230cc1210792) (w 0x254234ac90f0932 0x10cc5a347639176 0x28142c6904e9177 0xd8c0e983d50ef2))) (q (q (w 0x3eb443e854914da 0x144c6e7896310c2 0x316e069894f0a22 0x2d960e78b65179d) (w 0x226c0f283731579 0x247c4ab843316ca 0x14a4808892f127a 0x13cc73f85890a92)) (q (w 0x261a0f2cc5b01a6 0x1e44e54abd929e 0x226c55e895d168a 0x413c219814102a6) (w 0x2814497891f12ae 0x21840f085970f7a 0x79480885490a32 0x34c4a7893d15f2))))) (q (q (q (q (w 0x3abc44940d398b6 0x26820f2ce1d159e 0xe5c2584abd872e 0x38441398bcf8292) (w 0x7a62dc93510e2 0x7044464c85a002 0x6f2706cfc510e2 0xbbc16841bda0ae)) (q (w 0x11cc64085869e77 0x30fa7a5cc950b56 0x126444a4c3f87da 0x16f464a4fa99112) (w 0x244418c888c9f5b 0xde27e2c9351242 0x318c62e504f9c3a 0x353c0ab81551a22))) (q (q (w 0x21fc449900d0866 0x55624c81bd07be 0x4920abc50f142d 0x14d44548e0b0096) (w 0x1cec50281e5201a 0x2d9c3e487bd07be 0x30ac7068e1d0b2e 0x7c33a854918b6)) (q (w 0x34c50f81572002 0xe5c17041e586e6 0x3d2c0f2892110de 0xdcc50f8af902ae) (w 0x1a1c7e241e581a6 0x2fa462f8bbb0792 0x24cc6339001003e 0x34c0f2857f0a92)))) (q (q (q (w 0x26ec0258b6485c3 0x23f44548889024a 0x165c3e4873b0cea 0x13345dd8be88097) (w 0x281402581bd024b 0x26347a785970f7a 0x30ac2c1854918ce 0x24fc18c8890837b)) (q (w 0x30ac0de85bf122a 0x15241709001003e 0x2c4a0dec1e501a6 0x3612170c6411b42) (w 0x7c2d38613151a 0x400462f87150f7a 0x319c4c68c9b0b2e 0x2494490892715f2))) (q (q (w 0x15fc2c182e1037a 0x6f6069854903ca 0xb344bf82d507a5 0x8f43dc826b06b2) (w 0x12c41e38c930ca2 0xe5c00f8115159e 0x316c2948e110292 0x30fc49a891110e2)) (q (w 0x55a0f2c4f30a92 0x34c0f28319943e 0xf244d041e586e6 0xe5c2cb804b13de) (w 0x12e6e5886d1e5a 0x272c4118d8b1aad 0x35240a081490b4e 0x10cc56782730c06)))))) (q (q (q (q (q (w 0x254416e8b2e8e2b 0x2a3438a4a1f90ea 0x1c562cb87bd140a 0x5045a289b50961) (w 0x6ec7f089e900f2 0x10cc08a83c90e2a 0x16c42cb471584e6 0x287c38a8e0d1c3a)) (q (w 0x4540258e9b003e 0x14a40de854903ca 0x34c18c84f3187e 0x34c18c8f4b06e6) (w 0x454649404b86e6 0x7c4bf83d506b2 0x2f142cb82dd0f92 0x21bc49481db072e))) (q (q (w 0x30fc294804b1242 0x34c1b985490632 0x3892025c1bd09e6 0x186403c8d571b6e) (w 0x71c4e041e59222 0xb7413981e5111a 0x38445ac8a69003e 0x214c4888675126a)) (q (w 0x2634215841f1716 0x6f4499893718ce 0x34c02585830afe 0x165c777801e83cb) (w 0x213c0f0836314d2 0x290a2d8c91d1232 0x2d9c2ca8b1d06ea 0x13345748abb2016)))) (q (q (q (w 0x186457b80791aae 0x1d8a30cc5490242 0x29545028eaf02aa 0x165c3e487bd0e76) (w 0x7c2a486191e9e 0x107c5ac85b114d2 0x14a41f8840f0856 0x30020aac4f30a92)) (q (w 0x17540dd9013103e 0x13fc2198bd3070a 0x24fc266850109be 0x16e42dd891514ee) (w 0x6f42a48155131a 0x34c02585830afe 0x2e2c294415583ca 0x3eb44c641e589e6))) (q (q (w 0x160c2bf815503ca 0x7a0aac0d30096 0x21441b18ef114d2 0x2634215841f1936) (w 0x24b4490892918ce 0x160c0aa8925121e 0x15240de804b0afe 0x9cc83b404b81a6)) (q (w 0x21c470881490962 0x1eda0aac511126a 0x13cc2c3847308da 0xdea0dec04b0a22) (w 0x1ef43868c0f1b96 0x3d320f2c2730f92 0x165c2ca8f2d0932 0x7960f28a1e881f))))) (q (q (q (q (w 0x387482789a90a65 0x1ef450287c90e1a 0x103c0f2801f1cda 0xe440aa8519037a) (w 0x144435384f319ba 0x5562a480d30096 0xb740f2cd69003d 0x2e7c1ac81bd1252)) (q (w 0x165c16a87c912fe 0x33741c88549163a 0x75406986a709e6 0x248428c885110de) (w 0x556025851102aa 0xe442988e490f71 0x28e426683590866 0x29dc53e893f10ae))) (q (q (w 0x319c4998925122a 0x1444069854902aa 0x55602585150a32 0x6f616e81e11639) (w 0x14440698f4b02a9 0x6f400f41d58096 0x28e4822864d0722 0xb844998da110ae)) (q (w 0x5540ea858318ce 0x12c28885190a2a 0x12e2a480d309e6 0x1de45028b0707d5) (w 0xd8c2a48be9167e 0x21a447c884b209a 0x34e47488f311f6 0x34c0aac64316a9)))) (q (q (q (w 0x34e2c4804b0a26 0x2a345ea85a71175 0x40fc5a18813099a 0x23ec43488f50752) (w 0x28ba0dec8e911e6 0x25d43bd41d58786 0x22547768363167e 0xb864ad887710b6)) (q (w 0x50469d808b1fa1 0x20544ba8f5f0dbe 0xb8416e83d70ef6 0x226c7398f5885c3) (w 0xb8448f887d12ae 0x409c09085f085c3 0x2c3450343eb8342 0x3c0c02f820b052a))) (q (q (w 0xb841c88de50716 0x2d5437a830d07d6 0x12c0de81d50306 0x34c2cf8d670a92) (w 0x412c41042e18b12 0xf140e981d7108e 0x3f5c58d9038881f 0x67c20788410fda)) (q (w 0x74c431440f878a 0x24c819442b9086 0xf14207811f036e 0x2604215440f8342) (w 0xf0418683eb0857 0x16240ea859f05c2 0x152402580d3037a 0x6f675f891e81a7))))))) (q (q (q (q (q (q (w 0x14242c4851301a5 0x23aa069c58d0b12 0xb86069804b02aa 0x6ec71a81d50305) (w 0x21bc1d485891ace 0xd646b444b1925e 0x60c1eb83d505aa 0x25fc2c48d671c6a)) (q (w 0x21bc1d48f95103a 0x60e4948549125e 0x279c0878a470365 0x75c4458851078a) (w 0x12c40c181c103a6 0x24a47ca881d12fe 0x23ac2c4854905c2 0x24bc43783a90096))) (q (q (w 0x30e2069c58d01a6 0x28fc52241838c8e 0x34a170c3c50242 0x2d2a069c5890a22) (w 0x10cc6a444b18c86 0x23cc00f882b11da 0xfd44c3458d91d2 0x39fc27985290b0a)) (q (w 0xc2413f88648a53 0x167e24d8bda8613 0x53203bcc9d00ed 0x3e0c0d28b6b0202) (w 0x1f244bf873b07b2 0x32341b183a30b2e 0x3d24476884b11f2 0x228447788e7110a)))) (q (q (q (w 0x18661ce88ea8b63 0x14a409d81311925 0x12c4279858508da 0xe742c6413181a6) (w 0x7c409886190a92 0x13cc2c2846d0a52 0x62c0c881bb0096 0x23c2098c0d30962)) (q (w 0x15f465483f90306 0xd1483341838af2 0x35a469382d11a6a 0xbbc321823d078e) (w 0x2c8c442859f1056 0x10cc0c188ed0a92 0xf2c5b6418b91e6 0x73c0f188851056))) (q (q (w 0x23a4476818b1c2a 0x62e02580d30306 0xf0c1c683090715 0x2c341458d2e8613) (w 0x46c08a8dc91f8e 0x8f46a58357195e 0x62c1a2c3c3061a 0x12c481189868963)) (q (w 0x34c0c186431ede 0x8fc5c244b18096 0x58c1058c268af3 0x1a4a2bec3c302ce) (w 0x34d41c0820b09be 0x167e1e182331b36 0x23346de8c8d1c35 0xe442a488030b3e))))) (q (q (q (q (w 0x15f403b83b1075a 0x18f418f86198786 0x15e42be80770762 0x60c32184b105de) (w 0x34c0c583c30096 0x34748098e1a8963 0x18f418f88030b3e 0x15f403b83ad0762)) (q (w 0x12c43eb82ef0af2 0x190c0c583c31646 0x62e02580d30306 0x24947b789870689) (w 0x32ea258c04b11d6 0x15f430c80770722 0x283c25882ef0af2 0x23ac49083c31646))) (q (q (w 0x15240c1818b125e 0x60e32180d30096 0x16340c5cca91651 0x12c0aa854911e2) (w 0x345a258c18301a6 0x38ea2bec2f105e6 0xc1c07a833b09ea 0x13bc57b433b86ce)) (q (w 0xcec2be88a707f2 0xe4408a87b30282 0x22147a485b1191a 0x190c2a488f90b26) (w 0x60c00f84b10262 0x39fc47d88e911e6 0x34c478818b11da 0x2be44c3433b8096)))) (q (q (q (w 0x12c478833b0963 0x16364e288c08677 0x167e1208123161d 0xe7402f81630415) (w 0x11b429445b19bca 0x14a627985190b0a 0x323219dc1550675 0x24b42cf85b10722)) (q (w 0x2484258858591d6 0xcec492892f0316 0xcee069804b0a92 0x62e0aa88f10315) (w 0x73c44283c91d2d 0x98c54d44b191da 0x28fc6e6825d0fae 0xec4460838f1c0a))) (q (q (w 0x38a42d8818d075a 0x12c41e0830d0b3e 0x60c0c5833b0262 0x62c294804b01a6) (w 0x14e2098c0d30096 0xf1455041838a02 0x177c103418b82be 0x2b5440988bb0db2)) (q (w 0xe9c3da8a051506 0x18542198b430a62 0x126463087e2840f 0xcec6c188ba8677) (w 0x81c2668dcf11da 0x23cc47d88f511f2 0x81e2a488f111d2 0x16c219dc5b91b9d)))))) (q (q (q (q (q (w 0x12c62cf8b6f1006 0x754103433b8676 0x14e66808ab48a53 0x2a6c00f8ae90fae) (w 0xfac3b3826304d6 0x6a46578c911ba2 0x6341d683b10322 0x16c42e485cb0722)) (q (w 0xf04186859f16aa 0x4c4103833b0a52 0x211a0c6c04b01a6 0x12644a841919cb6) (w 0x81c0c684b08677 0x63609880d30096 0x1fbc6bb83cf15dd 0x12643f18a8d13de))) (q (q (w 0x13473587ee840f 0x1d5c171827915de 0x2d1c300822b0fa6 0x12641d383a3040e) (w 0x23b421987fb0c2a 0x23cc47788fb11ea 0x194415d88a111d2 0x152433a851103aa)) (q (w 0x19441198ec684f3 0x103411f85d8879f 0x82c1c443eb8ca2 0x327403b89c502c6) (w 0x19446c440778786 0x4c402582788963 0x81c37d4279831a 0x7c45d82dd0932)))) (q (q (q (w 0x23cc47d88f511da 0x10cc19d420791d2 0x16c219dc4830902 0x9e42d382070b3e) (w 0x4c4069818d0a22 0x24f2294c5490096 0x8dc1a745df8e82 0x37441e0830d1a62)) (q (w 0x14a41d883ad0c33 0x34c28885a7040e 0x6342a4804b0262 0x146470a420784f2) (w 0x23b400f86151dce 0x23a447988fb11ea 0xc340c18b348a53 0x9e410385290782))) (q (q (w 0x12c2a4818d0a22 0x24946e741838262 0x163451f8a0e831b 0xd142cf85851406) (w 0x15240c689210782 0x3b920c6c8eb125e 0x176c0af8b77141e 0x8fc1e785d70612)) (q (w 0x19444928077081a 0xb342d388d280ef 0xb5411984b1151a 0x3e5437d8f511026) (w 0x1dc1c883ad0762 0x249c30a86510786 0x326a03bc9290932 0x23547738a0f0316))))) (q (q (q (q (w 0x634288892100ee 0x23ac49389290c2a 0x15240c1890f125e 0x1de09880d30096) (w 0x1da098c28b0415 0x373c0694183a022 0x34e0c1804b11e2 0xf5416a83911a3d)) (q (w 0x34c7b380768307 0x13bc27c8c4080ef 0x6360e5889e81a7 0x81e16e8f490581) (w 0x3d02119c28f1ee5 0x8fe47488851e92 0x319a13cc583185d 0x1dc02588f11716))) (q (q (w 0xd165c583f88613 0xf0e43181d71049 0x24da0c1c18307b1 0x2262258c87703b6) (w 0x224a277c93b039e 0x3f4c0dc44f99402 0x6fc44645298366 0x21c449a89371066)) (q (w 0x76458e41bf9242 0x6fe06481bf15d2 0x8fa0eccdd11ec1 0x1616800801f1856) (w 0x13cc1fd84cd17a1 0x2954502896b0a62 0x161447a8d770f7a 0x76c47484330a92)))) (q (q (q (w 0x21a418c8c3f11da 0x12c47988eb00ee 0x38540928bd28a63 0x41da092c8ed0a2e) (w 0x212c70a83631de2 0x23e409288f50a2e 0x319c479843311da 0x23ac47485310afe)) (q (w 0x1dc025854911e2 0x2dbc2df8156824b 0x14c42dc81568a63 0x41e2298c12500ee) (w 0x247448c884f1fba 0xe7402f8de48b0b 0x7ec0df85848b1b 0x974131836b1c1a))) (q (q (w 0xecc6d98011195e 0x16341c886e5075e 0x167c1708deb003e 0xf0403b85491d36) (w 0x11b41fa8b55061a 0x554069858708ea 0x6a2069c1250a62 0x2c0078d8b0b92)) (q (w 0x34e0928b5501a6 0x32b414a898d1619 0x379451c858d1a96 0x34c2c183b50b62) (w 0x34e03b8125061a 0x4967a5831900ed 0x34c18480d300ee 0x6a47b380d28353)))))))) (q (q (q (q (q (q (q (w 0x1f241c88ffa81a7 0x2fa42cb8cdd11ea 0x7c11f83c909e6 0x34c35385491d36) (w 0x21a40ed88eb00ee 0x1444479804b11da 0x34c13c804b01a6 0x49402588f100ee)) (q (w 0x23c413c412580ee 0x1dc069804b024a 0xebc1d986188097 0x33ec2cf820f0b1a) (w 0x12c3538c4109be 0xf0a025c07701a6 0x46c1054077a0aa 0x34e1e383571a96))) (q (q (w 0x2aaa092cf771131 0x324c1ab835905f6 0x37ba0d4c23d078e 0x97468a41bf8056) (w 0x9e601a8de8847f 0x19ba184c4330fbd 0x21a218cc6271d3e 0x23ac47488f31de6)) (q (w 0x12ec3318be28787 0x68c4bc8e1e8977 0x161603f81a68a63 0x23844a982df1f5d) (w 0x1944324864f12b2 0x254a05ac0b50c86 0x30ba2c3c5fb1abe 0x6522e4ca15095a)))) (q (q (q (w 0xb944f145fb80ce 0x1643e7461980fe 0x18f60db81b301d2 0x2642331c9471b9d) (w 0x166a372c78113de 0x256238ac4990f92 0x25cc669474197d2 0xb540f247579376)) (q (w 0x4064537476386b2 0x38d43b183d48ecf 0x376c00f476387ae 0x18d458a89f68fbf) (w 0x238470b82c28ff7 0x161a401c22d047a 0xb04240847f07f6 0x176c401891b1c2e))) (q (q (w 0x29545418e690cba 0x246c3bc877f131e 0x161e41d82e51bb2 0x23dc6c08c3512a5) (w 0x8b41aa8cc906b2 0x29c47087cf13ee 0x1e405580a10356 0x6ec1e488c31212)) (q (w 0x3c3c0f482db0ece 0x26c053863d11c2 0x251c4ed8b5d0156 0x6ae28881210792) (w 0x2fa44ac858720ed 0x3f823b3c3c90356 0x23840f789f700f2 0x484116823d1006))))) (q (q (q (q (w 0x33fc72148038356 0x200c3b3881383de 0xd8c1ec8779131e 0x14444af851310ba) (w 0x21e40ad8d568ecf 0x74c7f081b31076 0x21743b381bb03ba 0x1d9e09083c90a26)) (q (w 0x200e1e482e50e81 0x173c2e38d4512b1 0x238428382dd0a12 0x3e944e488130c7a) (w 0xb54401883b03de 0x18f609083c9128e 0x390c6d381a114dd 0x8f47cf480383de))) (q (q (w 0x204e1e4800b19fe 0x1f3c7be81751955 0x3f840d980591026 0x1d9c40181210792) (w 0x161c4ac48138c7a 0xf640ea88e117d2 0x7b4537885d06c6 0x200c40981bb03d2)) (q (w 0xf240d5863d0ece 0x8ba0d5c51112be 0x1d345868dd30486 0x8b4381835506ae) (w 0x69416182c1009a 0x3fc0808971131e 0xf646f9877901fa 0x161e0e5807d05b6)))) (q (q (q (w 0x9745d58a490b51 0x324c1ab8b0d1ba6 0x29ca31ec23d0ca2 0xa2c16a8a6b00f2) (w 0x48c08d87cf1a6a 0x194411e863d01fa 0x21741b18587003e 0x257c4618909128e)) (q (w 0x6ac44b85110396 0x161e2888f0f0a26 0x8f461b8b0d03a1 0x2a4c16a801f1ad2) (w 0x1d743bc80b507b2 0x225c0e5873712e2 0x21741b188f70356 0x3b2a05ac51112be))) (q (q (w 0x3c5ae8371015e 0x332c7e683270016 0x194411e8c9306ae 0x8b47e68cb48ecf) (w 0x1de40a0898f0586 0x391c54981a51256 0x1d9c470807d05b6 0x6ac44b81cb128e)) (q (w 0x257c42e836311ee 0x1d9e2888f0f016a 0x24ac401c44d15e1 0x25e43e7891b00f2) (w 0x48c08d8585034e 0x144c05a876701fa 0x3c3c0e5858711ee 0x2d60d588970a22)))))) (q (q (q (q (q (w 0x5044a9856715fd 0x391c0d289bf1256 0x2a4c3bc8971131e 0x257c4a3885d06c6) (w 0x1f41e088f70396 0x238416d81ab112e 0x144478780b5078e 0x51475b8ca0816b)) (q (w 0x2d628980b48b0f 0xb5416e8e6312b1 0x171c48d808b152a 0x71c05a84070b9e) (w 0x257c1b181ab112e 0x144411e88e1045a 0x238416e87408b8f 0x276c48d4741847a))) (q (q (w 0x1d0454a80790116 0x6ac44b81c7128e 0x257c289885d06c6 0x144411e88e1045a) (w 0x246c32789c68e83 0x122a3b3c0790116 0xe1c53748138122 0x31c06181f500a6)) (q (w 0x7d4537481f8722 0x14402c842d070e 0xf540138391103e 0x25643bc84c5098e) (w 0xb5416e897104d6 0x1d9c54a81a70e4e 0x3f408d834b0f9e 0x8dc47085c70e82)))) (q (q (q (w 0x2d4116823d0482 0xd8c0d58897038e 0x14444af851310ba 0x7d433185a4870f) (w 0x365c495442d816a 0x6ac44b89471846 0x71c4d790768b8f 0x257c1b181ab112e)) (q (w 0x125c1ff47418a22 0x10c423f848307ff 0x40bc2a187971236 0x50c080892b0e0a) (w 0x308c2e38141019e 0x25c452a81a5034e 0x10b443c87410ef2 0x21740e388c31212))) (q (q (w 0x14440d588970a26 0x50e25e8be912b2 0x10b605a894700f2 0x50e05a89470285) (w 0x22c3b384071235 0x3df418280d2897b 0x16a44d5828f1ee6 0xbbc1738dab1a2a)) (q (w 0x19447678a6b05a2 0x10b40a184bd003e 0x6ac44b8511070e 0x198c7194143816a) (w 0x6940a2887903ea 0x23dc1ec877912e2 0xf1c47084bd0782 0xd8c0d58897038e))))) (q (q (q (q (w 0x2d40a1851310ba 0xe1e288895f128e 0xf52216ca7f194d 0x21e453781451d6e) (w 0x2564263842d03ea 0xd8c1c382d505ba 0x12f4289885d038e 0xf041e388f711c2)) (q (w 0x225c05a81430dea 0x251c288895f0356 0x22c52e891a816b 0x251c4ed414380f2) (w 0xe1e04584808357 0x19cc32282f11ee9 0x1b3c35d86310cd2 0x15342cc442d891e))) (q (q (w 0xa0c16644bd8922 0x165c4f789a08b8f 0x1aee08d87ce8cc7 0x28c0d38f751325) (w 0x2d449c8079011e 0x1d062a48aea8d9f 0x28c535806315e1 0x1aee09186ba8ecf)) (q (w 0x1bc44b047678ece 0x35c24c85491806 0x181c756832d11ee 0x16a40068dd312b2) (w 0x176415385db0bce 0xcc0df8a69079e 0x194411e834f18fa 0x35a416a83c7128e)))) (q (q (q (w 0x24e46fd8897039e 0xce3b3891b016a 0xa3c2d485030bb1 0x194411e86cf14d6) (w 0x2d449c8897039e 0x324c6fd80fd0066 0x6fe4a38c2e8067 0xde40a28529112d)) (q (w 0x29bc5cf8779132a 0x3740df8a7910f2 0xbec1a0831301ce 0xd641e380b51272) (w 0x21741b683691a2a 0x6fe47b803306de 0x8f41e386bb06ad 0xf620dfc1bf065b))) (q (q (w 0x25441d43cf9a52 0xf3c16a82e50596 0x2564762891b0932 0x306419f8d230f9e) (w 0x9fc1d98389071a 0x34541ac83c7037e 0x21740f0836d06d2 0x2d449c803306de)) (q (w 0xecc3288746837f 0xdb41b48d150012 0x3dd469442cb8066 0xba417383d912b2) (w 0xda468a835905aa 0xdbc42e81e106da 0xcfe05a89390066 0x345414083c71435))))))) (q (q (q (q (q (w 0x1944019836d06d2 0x29aa19fc1bf067e 0x6fc140833f0146 0xcc1b683691a2a) (w 0xf3e0a281a4867f 0x29ac03c809f112e 0x2e7c43c877912e2 0x23dc19f83910772)) (q (w 0xd640df82810596 0x7841b683691a2a 0x24e4019836f10ba 0xa0453541bf816a) (w 0xcc1b683691a2a 0x21e41c884fa8503 0x21740f08b3f07aa 0x3dd421a80b51272))) (q (q (w 0x164028809f03fa 0x3c140808f0146 0x21740f0836906b2 0x2d449c803306de) (w 0x166a04fc1bf12c2 0x2a404a82819eea 0x27bc05a893903c2 0xb944ac42cb8f02)) (q (w 0xba428585f2867f 0x26442c5848f12b2 0x345444b80af0ca6 0x21740f0836d06d2) (w 0x2d449c803306de 0x10d641d878113de 0x78421a8ff90501 0x24e4019836f10ba)))) (q (q (q (w 0x1f3c3c089ef016a 0x125472587448503 0x246c44b89910b2e 0x24244a2809d0132) (w 0x2d449c81e10d86 0x6fc4b0878113de 0x13ee019836f10ba 0x5bc7ba8a870b31)) (q (w 0x10d414080ab02b6 0x27bc16587cf09f6 0xdbc42e81e10f02 0x6fc05a89390066) (w 0xc2c6f34281813e 0x349c19f883a8597 0xb2c3e7802d012a 0x21e447b839104fe))) (q (q (w 0x2cfc66983d505aa 0xd641e3828107b2 0x7841b683691a2a 0x24e4019836f10ba) (w 0x27c0df8961016a 0xbec196428194d6 0x334c3bc899506ee 0x9ac13f88f70732)) (q (w 0x6fc4b0809f0502 0xdb41b48d1506b2 0xcc1b7885d03c2 0x3782019c0b51272) (w 0x974759409f82d6 0xd8c53941bf878e 0x45444b8f4f10ba 0x24e46498dfb01fa))))) (q (q (q (q (w 0x29ac03c895f016a 0x8f432882cd05aa 0x29ca140c3c70066 0x48408a88971e9e) (w 0xb2e05a893901fa 0x20ec0f184a711b5 0x345417482e712b2 0xb2c1ab825d064e)) (q (w 0x1e416a828106b2 0x2d449c8a6b059a 0xa0611e8651078e 0x258211fc2a7047d) (w 0xe64196c19b18ce 0x374073842114de 0x23dc66585a906ee 0x9fc14182ab0552))) (q (q (w 0xa041358651128e 0x8f41e3835705f6 0x12643368958867f 0x101c2cd891b091e) (w 0x9942d48a690c0e 0x27bc19f8d151756 0x24e43bc8781132a 0xc9c11f8651016a)) (q (w 0xf1c11e835506ae 0x31a44b0433f8502 0x29bc303840519a6 0x18f42d48a6911ee) (w 0x251c1b58bab04ca 0xf541c886510502 0x8f41aa8359067e 0xcb221ac3c70066)))) (q (q (q (w 0x334c06e80e70842 0x23dc6658a6f0b52 0x345413f82830556 0xcfc1ea8391086a) (w 0xd641408651128e 0x8f41aa8357064e 0x26441d42ab878e 0xaac0e781e3112e)) (q (w 0xd5c193823f05a2 0xf1c05a893906aa 0x266140823d0ca2 0x246c03f82ef1075) (w 0x2bc41b18a731f6e 0x3d3c0df85a905aa 0x34d4031889710ba 0x45402d828b051e))) (w 0x26407e86bb0242 0x257c328823d0502 0x2d449c83c70066 0x67)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,492781045625923436016862688574027442896910),(2,4427691501835755520039),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(12,1139547611096924190),(15,1425454),(19,109962371203209),(24,8412557571908487667847),(25,16241778802),(28,1121524415555158166),(37,133605495619790),(58,9334975841487306236045),(59,86871888756769),(61,673463562802440916150167601159),(79,8412701688745696755869),(90,16242188402),(102,7490215850328657715346),(105,801736952416354442),(107,34155991763780352463994912),(108,4462655056809904600462088117354636),(109,8117414157133615882380),(113,855787295843999891),(119,8892389116998885998797),(121,8117409665079062012051),(133,855771350643646599),(146,5111781306086415294320222111416352),(148,626472622208523650349258932396),(152,842269349062525062),(158,136905372745935),(159,55617266144289887205113992),(161,73148793673675548626509839),(166,122407096840658888262115334),(170,1974459),(171,139103523578077),(193,96722847061618768717742112),(194,8892384605701536342192),(197,102815008792729),(198,1288072926217846801),(200,470465275522736452533602009112),(208,102815075917971),(212,6457035998731757158426),(213,1089984919344627826),(214,16712106153),(215,57429843203459589640167563),(218,8080529676185585721483),(222,1135020366264647741),(223,1089973376284745897),(232,589330187870888980967792672934),(234,1532079),(236,76473745663674068514472104),(239,9298275991627162722397),(242,12349472814),(251,1026944424863801489),(257,166029410197518),(258,710612040883680386502258581518),(259,747778050270980265728945807402),(260,91819019944070),(261,94018043199622),(262,98416089710726),(263,124804368777350),(264,36573953943844320935542831),(267,14905419600110310195234),(268,92918531571846),(269,95117554827398),(270,99515601338502),(277,23757471843),(279,161630893957126),(280,5132051337498747635123476327792779),(281,1058470718747271319),(285,8634008573885262413959),(290,747786512751789650465547075598),(295,87971601793171),(296,1139543212648267957),(300,133606434652190),(308,70124486732194071539032209),(311,17780452848009533727295386665674227718),(315,1139547611231649980),(316,109414159155335),(317,4612122917622981722144),(318,10994736881380184383498),(329,837765199746654346),(330,1053937981860438154),(331,1053944578930204810),(333,24181431311148993462222865),(345,5111711970866114490478215791067284),(350,129357276573792385525563407),(357,8928904237895077199886),(359,8892186423675881398414),(368,1094477524459733126),(369,15089945614031377539106),(380,1080963428250878096),(384,1378164161628233746),(388,267427390608980068933149515790),(393,1089973376486105234),(396,8892402629445894619309),(399,136905372827824),(400,14020966716625668972576),(402,125359158288584),(413,827016490425324027076103684110),(414,8412701700842472407194),(418,1094503917369852108),(450,1117024664956977350),(451,12322785372643577421855),(462,133603280773274),(466,8194885798074592952539619394846749),(469,2515266397298923014271456770277404),(479,1135011021960085660),(481,38884340952089902338576044580126580750),(487,10551803340134145040398),(500,297140974714950986839901093940),(501,15168036999),(511,12027786087352043626502),(519,68008977156269820473442337),(525,1558361475654434842),(526,9335115476167445512380),(529,515043206896254624415253381260),(531,9335137998015148032176),(532,435805674616520401644369838214),(533,86871888822305),(534,338961949969565497618431674703008246800465),(535,8043694749126906568850),(540,7343049349592778218679346689310730),(541,470970237928200221631537325737655631298570),(542,12175328519691929477130),(554,1085497818096672980),(556,8043618171433854951451),(559,13429788193594314203180),(560,307042076882487431396084695084),(600,1080987066341130273),(601,1026937277300465809),(605,4888650044971741516217177683402958),(606,12986944727088460570656),(608,1085492869623087313),(609,1026944424327389329),(610,132504641470609),(613,594283158208386356740013293710),(616,129206576603341),(617,1522279351851835410),(627,133603012108435),(631,1117015863494377505),(636,8634058098081557733406),(638,1058466322915647630),(653,136904500322508),(654,8892357587952867737753),(655,136904500150425),(656,940939013525403965817992208413),(662,626472622208501129055070486728),(663,7342241034486023798816),(664,86445058993852977741291542),(668,510079054068383986708266696736),(669,1139543211507310793),(674,8670960626972128403595),(681,136904365957321),(690,1026944424931451080),(691,1058469622188712090),(694,1139536064883155144),(695,66196547657538609962229900),(699,1139544312227045589),(700,8781505959783715446919),(702,8892168412026620747834),(706,10551893412126692392977),(707,17833426870879088896253966),(708,1135030266232520860),(709,1585329197751205905),(710,133603280773259),(711,1139544861982884049),(713,87971601817745),(718,95664692748331),(719,16308985991),(724,16242262243),(726,136355885244595),(728,1094478076094685318),(730,981871590654828571),(736,8892402629996925550791),(739,71939757092565777353384102),(740,1121521665434009745),(750,131403988910230),(751,9298240005718076661856),(752,133605831172243),(753,931039717331005828321834893352),(754,1621361843598065704),(760,104465551245447),(763,1117024664621220008),(765,66496823744058005491163275),(770,9335124487216131956941),(772,1076485117055426698),(779,193520556703769),(780,34155069259910492203434001),(781,1139547611231715547),(782,277331515939561726010775109666),(783,106390084321065885076029457),(784,13429788193594314162220),(790,1695934),(793,1085492868750647441),(795,76171182140358783877128334),(796,1135039063399415980),(797,1080994218401956011),(799,76171182144862932320731270),(811,14094090375),(812,13355924648406880313355),(817,470462553225762767510398304282),(828,896341435004942173464487870513),(831,129207314849999),(839,134156727894235),(842,8855419053355559501905),(845,270241818246037521),(848,9298253519816232632522),(850,4427745561524495081490),(854,139104530112690),(859,9150688575525389566132),(860,1117027414004367540),(861,133051041529970),(862,9298276039463032750258),(864,26106331250),(869,1445681871819456526),(880,1139543211641249949),(882,176478126473247),(883,626470506440711321818253205680),(885,104465953841287),(892,14351864145614343323654),(893,37783101309053563100954672),(894,14499438098204019736582),(895,1825580289944514897476308764278790),(896,14315123789751604543522),(897,14942159955973048975366),(898,15089733908562725388294),(899,15089887040847405711394),(900,3023169),(901,3514655),(902,3547451),(903,309517654212945806846964482062),(905,3481873),(906,1945617167941230624),(907,3547409),(908,130306826453197),(909,1765424249612419078),(912,3449113),(913,3514649),(914,3547417),(915,14206428078128464511811598),(917,3318043),(918,3416349),(919,132506722107568),(920,2974031),(924,74957828291418468139728920),(925,3547423),(926,14499591230488700059682),(927,14647165183078376472610),(928,14020520860263969022012),(929,26307657842),(930,27112964210),(932,3186983),(935,3350823),(936,3219755),(937,9335169527061702738093),(938,75264524164657480039096352),(939,37782289436121743336136718),(940,4169216388078565064718),(942,3481903),(944,3547439),(945,175929444237344),(949,1418702609883824188),(950,32340979549718945017839630),(953,1711498158918041660),(954,66497856824778177679360139),(955,80273610948675),(961,4169432579003828797472),(962,3187043),(963,16617053865335653605904364094353457167),(964,27381399666),(965,14647165200672710262850),(966,14942313105852063088706),(967,15052993570294320398402),(968,1139543210836172973),(969,1085496717980950733),(970,3318087),(972,3219811),(973,626472924366164552817562976456),(975,3318091),(976,309519165923712745178675937294),(978,3481935),(979,3514703),(981,596759038582136555363808968904),(984,2842945),(985,264946977058585738679398121486),(987,136905372827856),(989,80273610948709),(992,138554640253129),(994,3023201),(995,3285347),(997,3285357),(998,711649014735487006),(999,1089951383434608754),(1003,123155906691105),(1006,14094557319),(1007,1695790),(1008,1562807901146923050),(1012,1080944184179867760),(1014,702641815480746012),(1016,8781587041617827709063),(1017,1661890388665163808),(1018,1116972981198831736),(1021,5131994385304989229477482086006798),(1022,76171219038350535755956427),(1023,4612208486017445126173),(1024,1053922586415644778),(1025,120410415939723),(1026,8929296118144344219787),(1027,436892596644823057),(1028,125358487208136),(1029,3449209),(1030,15973761159),(1031,130857052004487),(1032,116011832860810),(1033,8781587041620981850251),(1034,3416445),(1035,62871706699349633019265160),(1043,623997044324505297010300420268),(1044,138554908754100),(1059,684627416971264024),(1074,1026919683100868776),(1075,9298280542513306992820),(1088,1441184320109936669),(1089,132505044066449),(1102,136905372590285),(1103,10551893412126692425745),(1105,837749804301860922),(1109,927821796849270862),(1111,981864992377716826),(1113,1008886590141939808),(1115,1053937981860438171),(1116,7822338331537795268742),(1117,109412398870107956041179215),(1118,76169337240741745947541658),(1120,70729171052474814881284234),(1122,8634026590483600752787),(1124,4169432588351288246304),(1126,1135006073687965820),(1127,1094495670428213395),(1131,136355549880497),(1132,74962367014719950161510598),(1134,130857454657671),(1135,68725986754589),(1137,133055538421906),(1138,13892804755),(1202,8264925050529462878257),(1203,13429788191944845393964),(1204,1945599024791339022),(1205,12322934001327489499206),(1206,125358554357963),(1207,1071970524325290126),(1208,3383583),(1209,2629919),(1211,157783945510944),(1212,10551947470165694996502),(1213,708176663915671796788658708502),(1214,6420237140058287759494),(1215,3547457),(1217,157783677075488),(1218,31572958151211215525087793496098856974),(1219,76171514199766513722564816),(1220,8264979067335235330075),(1221,133606435258566),(1222,15302492313),(1223,3383599),(1224,193520556703775),(1226,3383611),(1227,8855148803293056737310),(1228,594245071879327059109264850984),(1229,37782510941179011878223904),(1230,2213825487468602114080),(1231,1058466873409683663),(1232,129362073137086264737267738),(1233,74962256325244460224544966),(1234,8781677116362912743566),(1235,1589839391898402848),(1237,1058448728514674830),(1238,71635164107590728847581198),(1239,1441214006924009504),(1240,8855419025868775497821),(1241,2482463),(1242,1080949679992578107),(1243,96722109052197495193927712),(1244,133606435012778),(1245,10551947470165694996494),(1246,10551974509357457203214),(1247,11142315338119512449038),(1248,282282671080404632231871774751),(1249,8412728727934975844506),(1250,1094477525801844870),(1252,1013406134097330321),(1253,10671571086),(1254,1441220604195176496),(1255,1135043461982617785),(1256,14508844018487257410519054),(1257,139104596893867),(1258,1445688469694529562),(1259,1139543212648366288),(1260,14508844000472858901004302),(1261,125358218330254),(1262,1585329197751590944),(1263,15571108015),(1264,1139547611231568050),(1265,2213825479221526577166),(1266,3121505),(1267,1013414380434563214),(1268,855771900802187417),(1269,7637807833259963555985),(1270,1292586425543950368),(1271,3514721),(1272,2892097),(1273,1445708812874547232),(1274,3579082725449796026397),(1275,2213825487468333629454),(1276,3579028681705249832974),(1277,2744623),(1278,3121473),(1279,1932159145617358880),(1281,707150362641645626),(1282,3383643),(1283,104466155503763),(1284,123615100291544634567647238),(1285,3416379),(1286,2580767),(1287,981871586695659553),(1288,1134987379708313724),(1289,8412728729038447321295),(1290,13960339658),(1291,1139536065151606984),(1292,76472970792327787375550618),(1294,9335174027362191507637),(1296,1026944424327389391),(1297,1032515439619671655611281924127),(1298,16980418780),(1299,9335065931623943520416),(1300,1441220608355901472),(1301,1949871),(1302,104465551450262),(1303,1556655),(1304,9335079442422691348680),(1305,1121500772766523542),(1306,7637807833260030681227),(1307,14315123807345938333762),(1308,16980418748),(1309,133606032556210),(1310,16309330098),(1311,1094477524459675782),(1312,7010605019007221489803),(1314,855766402371502214),(1317,15571108047),(1318,7010550965365929853067),(1319,932341340804694166),(1320,1139547611231699122),(1321,133606502391978),(1322,3383631),(1323,1058460275534569670),(1324,3416411),(1325,1135044010932404336),(1327,2744607),(1328,24181431293125797785845777),(1329,9335137981519990489233),(1330,589322330480304826479157575814),(1331,990912328639307915),(1332,15570878639),(1333,11745443982),(1334,138548934582331),(1335,1089973374874959933),(1336,1139547609687875765),(1337,2066251526631850164238),(1338,14315123789751940145186),(1341,1085481872224755879),(1342,16711983288),(1343,1085498366912757936),(1344,72544330835976965502140558),(1345,3481969),(1346,4169450593402606714912),(1347,1135030266030686301),(1348,9335169527061703000269),(1349,6789203554428263776394),(1350,3383659),(1351,114363102011527),(1352,94905289007684416478355482),(1353,1441182670238515217),(1354,2066251534878657216526),(1355,9335151509361906786461),(1356,589330188904001239532652576906),(1357,6494024117452704669832),(1358,71032730817082911062605962),(1359,7010478906672380321942),(1360,855771350912155801),(1361,8634062630277010899082),(1362,1720455),(1363,102815008669830),(1364,855786745954214042),(1366,1067478470241165512),(1367,16616688737389691836617105506075492358),(1368,1302574),(1369,11142315338119445266446),(1370,2213825487468602064910),(1371,8265127720761850642528),(1372,589330187870888980417432633482),(1373,1080977169931051089),(1374,129362073137085713169489946),(1375,9150639005139001606187),(1376,1085492868750647503),(1377,4611951757196500664346),(1378,7637807818416556523655),(1379,1071985919098314891),(1380,1058466322848465038),(1381,1071985919098216587),(1382,1139543212648317098),(1383,12765628834750780792858),(1384,4169450606595873783822),(1385,136355885498548),(1386,3481963),(1387,32342381569829139229523994),(1388,139104060407989),(1389,32644945066126123295170586),(1390,3416427),(1391,139102986403949),(1392,1139544862318485692),(1393,2535581007247792759327057645002784),(1394,1562766664964194318),(1395,131953073455153),(1396,131951059410991),(1397,14020088508102268911676),(1398,133605361270938),(1399,13577366650333239574576),(1400,13893189774),(1401,7010483411371519254667),(1402,14094229639),(1403,1026942225169875094),(1404,15302631633),(1405,1071971074416656585),(1406,139103523446972),(1407,15302664396),(1408,851282596235452572),(1409,1089990970483851399),(1410,1013430876397363357),(1411,104576031414278396255133725),(1412,125358554316999),(1413,104463671386151),(1414,136351858401432),(1415,133603213492374),(1416,1094479175606419610),(1417,1139543212648333516),(1419,16980476117),(1420,1950091627960090650),(1422,436899745416740896),(1423,1053962173532463308),(1424,1139539913039519898),(1426,1058466322915647686),(1427,14094508182),(1428,1026944424931295389),(1429,157786428899360),(1430,436899193714614294),(1431,436899195593818141),(1432,120410617782426),(1433,6973675491067398676618),(1434,133605831098555),(1435,1026944424126046361),(1436,134156727967954),(1437,1292566082363932698),(1438,8634067138824709456076),(1439,1441220603993653277),(1440,851278747542053002),(1441,309519165923766794971811274812),(1443,13356005721448725102666),(1444,1121528814340014256),(1446,32342381650910976496189482),(1447,3579028655864109285390),(1448,282270278151781429998077952006),(1449,10551803340134145040406),(1450,1949883),(1451,68916557171886655438127242),(1453,515043509127709532471063355532),(1454,14094557334),(1455,104576695564622343550132250),(1456,589322330480304826479761670288),(1457,1071971074416271499),(1459,3579082731498653351962),(1460,1441184319908610073),(1461,14905419600110645796898),(1463,134156727894203),(1464,3579028681705518579744),(1465,855786745685688474),(1466,3579028655864109285398),(1468,61057026490673648194666635),(1469,16175087785),(1470,1585320400450560032),(1471,9335038894081582645405),(1472,1085496717980852429),(1473,136901949800601),(1475,104464947290247),(1476,37782510941179011878215697),(1477,16309379273),(1478,1441220604195110944),(1479,104465953898535),(1480,16309379285),(1481,8781582535272575656075),(1482,8781708645408662216839),(1483,1071972173928284295),(1484,133605831123122),(1485,139102986346675),(1486,36271648728982117673140258),(1487,1441205211099496473),(1488,24181431311140196295327758),(1489,626468389049454891713472651402),(1490,120960977551507),(1491,1013412731167154318),(1492,13577312604388260962351),(1494,1117024664621293736),(1495,130857454813395),(1496,23879015370781403396653070),(1497,193528878342176),(1498,116011228922003),(1499,136905506963637),(1500,1139547611231781084),(1501,132505245655231),(1502,8412701696994047139994),(1503,1071980970021085319),(1504,1139544311555596466),(1505,14020088512500382269497),(1506,436899745349632029),(1507,1589821252104241226),(1508,94904624852840169098043423),(1509,1058469622188753101),(1510,24181431311140196295327761),(1511,3394610777814538207261),(1512,9150593983438795636934),(1514,9298276039463033012434),(1515,1508759207657734176),(1516,29319845686895725909377038),(1518,3579082724901046706193),(1519,3514715),(1520,986403780672577675),(1521,71939794188743398680805580),(1522,1071971074416402571),(1523,11585037196439035723823),(1524,1974462),(1525,1058470171206344843),(1526,8965973407118686109843),(1527,76171219038350535755956428),(1528,1292583126337929242),(1529,1139547061408858332),(1530,9335151511563212128460),(1531,133605428519114),(1532,15089999657227509891106),(1533,9335124487215729164461),(1534,4612172457219889520669),(1535,70427603630808318149271692),(1537,37783101295536165739692064),(1538,104576695564619044209549341),(1539,1288112508703596558),(1540,4612122900030191558685),(1541,139102986313901),(1542,132502896591017),(1544,76473450412175104293585040),(1545,104464343359642),(1546,990912328639144093),(1547,157783945576480),(1549,2213861508018545573910),(1550,123708816728209),(1551,8892402629995650326701),(1552,76171182144862937690120394),(1553,10551947455322220896270),(1554,1026937277166223559),(1556,626470506440742849764356899020),(1557,1974431),(1558,855771900802113671),(1559,16711975116),(1560,1445724207648178236),(1561,13577366650333239771216),(1563,1925310),(1565,120960977551387),(1566,1022604971449958754996294475818),(1568,134156727763131),(1569,1139544860908757149),(1570,9335169527061367455956),(1571,544757697290793403921059741836),(1572,14020088509751939129436),(1573,14094033031),(1574,1071971074416189575),(1575,9335079442422691332250),(1576,133606502392010),(1577,8781713157805590683853),(1578,436899745416740893),(1579,7383693401798483610300883088785451),(1580,71939498968771828458766475),(1583,16175087817),(1586,6368958896100940945220405467365416),(1587,1139536064882999453),(1589,986391685037818015),(1590,8265082710607321956496),(1591,76171477315286115313942738),(1592,1026941125658214554),(1593,136905171419337),(1594,8707921672962785788108),(1595,139104530219189),(1596,2213875027614258954266),(1597,3568289393054962089273142158938154826444587040),(1598,98416425255046),(1599,87971601793177),(1600,139104530219221),(1601,16309305557),(1602,1974318),(1603,130857454583977),(1604,4612208489316651335712),(1605,133605831172274),(1606,4612231007314788188192),(1607,1135043461982617789),(1608,133603213525146),(1609,12349464726),(1610,8966180598542350631118),(1611,29319845686869884500394006),(1612,1139543212648169673),(1615,8670825501939333308555),(1616,1441184319573041169),(1617,101165741334675),(1618,8892357587952868163744),(1619,1085492869623152800),(1620,1135039612953829577),(1621,133055537864839),(1622,133603213639815),(1623,133603213639846),(1624,8265082711149895884847),(1625,130855374209190),(1626,1026941125657837718),(1627,1026942225773822109),(1628,16175161534),(1630,1949855),(1631,1925279),(1632,34156139261164601313984526),(1633,10883876259756947619846),(1634,37782916796570231252451357),(1635,1139544862318362829),(1636,102815478497427),(1637,8929079917870346059922),(1638,133053390512263),(1639,134706416558269),(1640,1139539913106366621),(1641,1441220604195176480),(1642,87421308977176),(1643,136905574121529),(1644,15168299174),(1645,589330491504476601853754818699),(1646,76473561110659443088392348),(1647,101166211055667),(1648,15369437304),(1649,1876175),(1650,139104932921525),(1651,1071982069801410702),(1652,1139531665762648237),(1653,1630414672719790122),(1654,130857454657702),(1655,6973085458485666381838),(1656,1139531115805270173),(1657,855785094941655178),(1658,1121528814340161702),(1659,114363102126215),(1660,13893181606),(1661,1139547611231699131),(1662,1071985919098724522),(1663,91270203826323),(1664,927828394320977935),(1665,13577312602188029493265),(1666,7010605009111549714582),(1667,1914091971288039472),(1668,7600896314770914394139),(1669,8855274911783164182555),(1670,1585335794820972573),(1671,9298212923638247186507),(1672,12322934001327489499150),(1673,1657386792527921199),(1674,1089970077414260850),(1675,837768498281513018),(1676,8080529691030267969695),(1677,788217906391621767),(1680,810742502202261534),(1682,9298276039463032791218),(1683,8892186424225972961446),(1685,1094505567106941094),(1686,1094505567107219622),(1687,8375664084311025746090),(1688,136904432885932),(1689,1139543212648366256),(1690,8781505959783715618955),(1691,133056477839526),(1692,76472970661709651668844683),(1693,8855491084563197567006),(1694,8264857502583775559738),(1695,8301890604519941914766),(1696,76473450479738993235148974),(1697,1013411633064902808),(1699,8265123232005697019962),(1702,11143157505202449629224),(1703,12322906976431257542726),(1704,12322906976431257542670),(1705,855771900802211987),(1706,855771350173827206),(1707,87420973490319),(1708,1585320400450224145),(1709,130307430555851),(1710,8929061897423448850567),(1711,129208187142310),(1712,4178646848161312463326219821203590),(1713,76473745650166568704188588),(1714,1139547611231781052),(1716,12349472943),(1717,8892141388779454971934),(1718,1139544861982810317),(1719,990912328102027403),(1720,1058466873409249419),(1721,1008923428546789520),(1722,932325396946477086),(1723,12987016787981905813536),(1724,4543774787472882811956385713053832),(1725,71939720199083128163524777),(1726,8892141388778314014750),(1727,16108036281),(1728,2312459633934187398382209150083106),(1730,13355929156955920621615),(1731,9298140884736309698590),(1733,16309305491),(1734,8929296112644303306921),(1735,1925295),(1736,15101141145),(1737,129203220398110),(1738,129203220455454),(1739,125359426871515),(1740,837756402579759239),(1742,71939757263726204840788110),(1743,235851754471456),(1745,132507124932784),(1746,104466289696918),(1747,87971601817747),(1748,1094479174197043347),(1749,9150666055327558205606),(1750,101165808476307),(1751,7010483411371720556683),(1752,71939794188743396533059756),(1753,1099011915781652647),(1754,1121523863249158325),(1755,8265069165717538734161),(1756,932341339932188702),(1757,104465954128047),(1758,1116991675178483832),(1759,13355924648408021327914),(1760,76171219038350535755956365),(1761,4827723574395753611402740665344144),(1762,1026923531727110294),(1763,104465954128025),(1764,9298276039463032807609),(1765,8043708243427744768027),(1767,125359426871453),(1768,124806650757288),(1769,1026923531391565992),(1770,1026919682631073959),(1771,8412526040113757872262),(1773,1695919),(1774,1012654900665982928595003260938),(1775,990912328102273181),(1776,8412557564211637756058),(1777,129758144315562),(1778,133603280773290),(1782,18777373921608059924081185396179214370),(1784,1360149213027319846),(1785,252227419736555537),(1786,104465954029703),(1787,133601266843678),(1788,86869069873182),(1789,12349464735),(1790,1139544860908814445),(1791,133605361016971),(1792,810742502202212376),(1793,1053941280395296874),(1794,1026919682631098536),(1795,927840490828922958),(1796,981870484633411611),(1797,86446239585456102966550542),(1798,123155906789409),(1799,1139547611231748280),(1800,8265123242997524987979),(1801,8781505959233354866731),(1802,837753100084658209),(1804,67707889381477186628796509),(1805,1008905284121591904),(1806,711654509138894875),(1808,225322920576877649162462814222),(1809,810742502202146832),(1810,24181431311148993462222862),(1811,264946673646399610962649014289),(1813,132506722255014),(1814,1094500068474699926),(1815,133606300934298),(1816,12322780866295170981919),(1818,1441214007192444960),(1819,1621361843598065703),(1820,8265069139324829949967),(1822,13578425000094364835885),(1823,9187505493681439891660),(1824,94907687350176405386649626),(1825,87971601727633),(1826,12322861933837510909966),(1827,86441553675605619815735313),(1829,122408351372412926619615298),(1830,1441218407722090521),(1831,123315045737123898500644930),(1832,104465953923207),(1833,7010600518707471237235),(1834,1585329197751541792),(1835,6125535304028468298201679662481442),(1836,224305204486150),(1837,855771350912082059),(1838,117570471193471488694116358),(1839,136905574195384),(1840,1085496716705767594),(1842,8892402629446632841386),(1843,1026944420635943057),(1844,1657386792259280913),(1846,1433759),(1847,94018915721354),(1848,1139543212647907497),(1850,1860004240370647054),(1851,1139547611231355049),(1852,9335079445721897205920),(1853,11584825526706189361181),(1854,3579078221850168655901),(1856,136905372827729),(1857,109420847483397865002721327),(1858,9335137999114659856584),(1859,199567870754848),(1860,1360184397399375886),(1861,122406174417886809864421391),(1862,1139544311153205436),(1863,73451098929117437065740438),(1864,1139543212648169648),(1865,1085491220019667089),(1866,1292559484488859662),(1868,76171477315281164961202326),(1869,175),(1870,6862837367098044964922),(1872,72845455256526777952116878),(1873,76473745663674069051441309),(1874,139104530292917),(1875,76473450484243692306800785),(1876,13577312602189237706800),(1877,13577348635934797013040),(1878,104466289696934),(1879,86441553765684210439553055),(1880,1032515441575152628214060523546),(1882,225328965611808598279024017439),(1884,2213820981119524413454),(1885,14020088509750865256508),(1886,1067478468093370536),(1888,9298280539211013521520),(1889,136905372442797),(1892,1002758937318736161087940681743),(1894,10551893420373096783894),(1896,136355683434520),(1897,16644874355),(1898,6973639401789924311054),(1899,76473450448206100000374941),(1900,9335061411529963667552),(1901,1445717610041507888),(1902,8892357563211104788625),(1903,16617195810009183742623961019127652358),(1904,2914855805465093472273),(1905,1116980128561315974),(1907,34156139337732942140399648),(1908,9298140877039728304144),(1909,1135039057962598461),(1910,8855419025868774957083),(1912,34155733486838174024327200),(1914,123314123386407213708361757),(1915,1585388571379499040),(1916,4612231007312640475165),(1917,309517351944682983435171766286),(1918,1445740694684819470),(1919,792372906052462594783298453518),(1920,792372901218956279758641651726),(1922,96723363809133159824875552),(1923,130855172710569),(1924,6493974569610130817105),(1925,8080601748622762098766),(1926,136349106462736),(1928,32342123247850964247633937),(1929,8080601732130087682126),(1930,136355683876942),(1931,129208186880135),(1932,4612231007314721079328),(1933,2914887322415409610766),(1934,14905784418068741873698),(1935,62870046285209169762017416),(1936,136354475171936),(1937,85771571437601),(1938,124805778129034),(1939,8855491110951476633678),(1940,68916483177718935928864908),(1941,1080962878159519856),(1943,539769061058762446553242501160),(1944,9298212975316300472413),(1945,1121529914052772021),(1946,71637008782007447731953696),(1947,1139547611097333965),(1948,104576031436796394391986205),(1949,72846562137740641131700366),(1950,1026919682966642856),(1951,1049464069583937707),(1952,32342344752912628957028366),(1953,9150639005135377129515),(1954,6369300612288459074867893543829551),(1955,8855491099955487432747),(1956,7600896314764337471503),(1958,1080947480969617441),(1959,86871619936289),(1960,981883686357368922),(1961,1292595221972508704),(1962,9298086840441269624910),(1963,9298239962829606887517),(1965,9298240005716868702286),(1966,8855139800492855271457),(1967,940910601039015841510602686524),(1969,76473450479738993033724076),(1970,1094477524929470599),(1971,1925307),(1972,66800715464475091397607563),(1973,124808663982230),(1974,9298140900131283918875),(1976,1117015866649149592),(1977,15234949258),(1978,8929151952371149709393),(1980,1117024664956977359),(1981,9298212957725321977899),(1983,8634067138824709456011),(1984,136355548913776),(1985,5801308950768048777592174132060182),(1986,9150593983438795243670),(1987,125358554341518),(1988,9150593983438795636807),(1989,74961481197161656525832312),(1990,111225787599529899735777297),(1991,86446239585456102966550550),(1992,130857051758761),(1993,71939757254709655643439238),(1995,73449254133087035031003274),(1996,1026934525165486219),(1997,1094495116645810315),(1998,716158662750658705),(2000,120407261962387),(2001,9150512881256066572303),(2002,87971601719431),(2003,104465953980575),(2004,8855364983771751915550),(2005,554654567443053818895821488224),(2008,8855148809893817745441),(2009,1139534415481405600),(2010,102816350814342),(2011,1117024664151253160),(2012,1062978719843737770),(2013,136355549823183),(2014,777488611213829415970521333810),(2015,264943046905883795369207521306),(2016,1932106369059119136),(2017,7010605019007892537405),(2019,76171477315259721531342982),(2020,1058466873409659027),(2021,4612208489316584226848),(2022,8929174495662886404246),(2023,100949475383920686996774982),(2026,846779544618745990),(2028,6899798441129268748321),(2029,4464621025927287398432),(2031,120407194820742),(2032,87971601760398),(2033,932356186829086862),(2034,111232981865750740873904160),(2035,8781505959233355604017),(2036,12550717587),(2037,1008919576832491553),(2038,1139531116342124698),(2039,9334894760749350076550),(2040,5829828728713110102049),(2041,6899793937529641377825),(2042,62871558931738411075223692),(2043,96217939001483),(2046,4612231007314788180000),(2047,309517351981630540618521763869),(2048,1974447),(2049,87421711761561),(2050,72846562308897770688823494),(2051,1564718),(2052,133605830647955),(2053,123155504037921),(2055,5756041752418271895585),(2057,125904685375521),(2058,10552217697139460145183),(2059,1094500068474699923),(2060,1695931),(2061,11585361481450796834863),(2062,71032804604059206840533146),(2063,264937304471297597586343673873),(2064,2654107219478794404028812678106017750018474126),(2065,132507124932816),(2066,990912328303599755),(2067,783714306764193926),(2068,1058471271858823371),(2069,14094557207),(2070,123709286875256),(2072,1053963823471001807),(2073,85772108693537),(2074,76473708734155477493702856),(2075,8966171583096624423118),(2077,7637672709877644050571),(2078,1080947483117223969),(2080,5387097863744825597977),(2081,8855279415932480438384),(2082,1080980472493310064),(2083,202863922315312),(2084,954879131560116373),(2088,702645106968297489),(2089,264946674421302480245042307086),(2091,12765561280206010277919),(2093,981863890114265121),(2094,1053965468711075873),(2096,981871590655082529),(2098,309517351981630540618521722909),(2102,1008926173902356513),(2103,97022716900882642953830431),(2104,29319845682366284873023505),(2105,95662813470735),(2107,46),(2110,710651029405472784137509625887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f404cce95034d 0x225c086885c847f 0x2d449c81cf03c2 0xaae09088968503) (w 0x3eea196c247057d 0x2bc422785a9185e 0x246c03c86bb128e 0xcc47082ab0116)) (q (w 0x22c48d84b9095a 0xcfe155803311c2 0x23dc210c3c10719 0xcfc3278142886b) (w 0xcc470808b1236 0x123c2cd433f8556 0x24432784070916 0x1ef435d80b51272))) (q (q (w 0x3f419f81a712e2 0x2daa27dc2ab0502 0x3934165812b0646 0x2384461874506c6) (w 0x1de439a87210066 0xaac07e81a712e2 0x45442e8281067e 0xb2e4a280b51272)) (q (w 0x21e40b485011fd9 0x152c2ae89611256 0x165c165878d1c96 0x246c2cd84950922) (w 0x24e4484894509f6 0x25c43de86bb016a 0xa0407e833f034e 0x286449542cb8556)))) (q (q (q (w 0x29945b184e50a96 0x392c322878f12c2 0x165c2478f75094a 0x251c35d81230b36) (w 0x67c05a89391212 0x91c18e82170e0e 0xa744618df313b2 0x251434d82db047e)) (q (w 0x1f40d389710f7a 0xcc47082cb1076 0x8fe155828101fa 0x1ef405a858b1271) (w 0x20ec03e81a712e2 0x3f401988e10596 0x166a14ec2ab0502 0xa744ac823f0942))) (q (q (w 0x1f40d389710f7a 0xa0415582cb1076 0x238405a893901fa 0x91c557423f8066) (w 0xb04067804d0042 0x1d840d381a50586 0x6aa123c31d0e76 0x22c48d81ab847e)) (q (w 0xf641eb824700f2 0x23844618909128a 0x166c3e4897f0066 0x3f0a140c0b51272) (w 0xd6416283d504d6 0xc2c6648351045a 0x2440d287cf0282 0xcc4708079012e))))) (q (q (q (q (w 0x251c4ed83c1047e 0x238416d883b047e 0x13745ae429d8066 0x26f43e7892b0557) (w 0x6ac03c80970122 0x2d449c829d11ee 0x238416d883b047e 0x105401d429d8066)) (q (w 0xd6c1ea8323025e 0x1c4453a871d0206 0x8c02786f9000e 0xe1c23f81a5019e) (w 0xa7448d808b1d9a 0x295414082db05b2 0x25fc3b0873b0e4a 0x25142cd87c90f7a))) (q (q (w 0x2d449c88c31212 0x180201dc03311c2 0x10cc22f854b1d0e 0x1c1437f87eb0f1e) (w 0x3fb2027c491092a 0x24ac3a989d3085a 0x13c0228151052a 0xb14116802106aa)) (q (w 0x3a441c6895304d6 0x23dc4b088790782 0xc541c983a30742 0x24e44618909128a) (w 0x123c32a823f016a 0xb5c16a808b0076 0x3b3406787610282 0xe4401988e10e76)))) (q (q (q (w 0x40e11782c4809f 0x1d840458703009a 0x1d2439d8ecd019e 0x9ac1ba8434825f) (w 0x29d40978021058a 0xf541c8804f16d6 0x22c4618909128a 0x3b343b0814105b2)) (q (w 0x246c01988e10e76 0x4be7278c8c809f 0x258433784c51d09 0x25144a38643025e) (w 0x4be05a89391212 0x1341e08b8f0589 0x40472e870311ee 0x1da4272812f06ca))) (q (q (w 0x29d4383873d0f1a 0x230c484894516d6 0xb5c16c82d5047e 0xd64067803311c2) (w 0x190c5a4412f879a 0x4bc1ae895f0503 0x1d8439d8ecd009e 0x23840458f75091e)) (q (w 0x246c24884950066 0xb5405a89390076 0x4be16a8280809f 0x139468a878d1e39) (w 0x18c431783f90bd6 0xb2e33784c50ce2 0x257c3218c7b12c2 0x13c3e48597025e)))))) (q (q (q (q (q (w 0x230c4848945128e 0x3dd4247803311c2 0xec48d8491092a 0x13e16a80b51272) (w 0x24244a289470595 0xb5401988e11186 0x1a8c2f1412f8c86 0x392c38387d906ba)) (q (w 0x257c09789611c9e 0x24e44618909128a 0xb5c16c8655016a 0x165c140803311c2) (w 0x1e0440589ef025f 0x3dd4247804f0efa 0xec48d8491092a 0x13e16a80b51272))) (q (q (w 0x25c440587bd025d 0xb5402781a50e6a 0x23840458f75091e 0x246c24884950066) (w 0x13e05a89390076 0x1f4c77a8e830755 0x1b5c05a89390e0e 0xf5c12387e5063a)) (q (w 0x230c01988e107b2 0x257a097c9451212 0xd7c1b0885d0a3e 0x371447b42cb928e) (w 0xd64165812f072a 0x8fc4a383d907ae 0x4be01988e10116 0x1e3c77a854b02b1)))) (q (q (q (w 0x13400387050e52 0xb044df80cf0042 0x263c76681a50586 0x254c097877912e2) (w 0x251431186310c5e 0x2d449c88c31212 0x184c01988e10116 0x840268704800f)) (q (w 0x69416182c1019e 0x22c4b8898f1d9a 0x2e340aa88f6825f 0x393c09787790597) (w 0x24244a2800712c2 0x125401988e11186 0x24e401d891b0922 0x2582003c04f016a))) (q (q (w 0xf5c1c886ef0596 0x1edc62242cb8a92 0x1e3c72784e512c2 0x1c1658779025e) (w 0x230c48489450a92 0x125401988e1091e 0x24e401d891b0922 0xf62003c04f016a)) (q (w 0x2c743e4897f048e 0x22c02780070b2e 0x230c48489451236 0xcc47080b51272) (w 0x91c03c81aa800f 0x1cec14e8b1d07b2 0x165c3e4897f0ec2 0x24e44618909128a))))) (q (q (q (q (w 0x1c01988e1016a 0x18bc2d48e3e809f 0x23dc5c689610c46 0xa0427a82b11b8a) (w 0x8fc4a387b71cbe 0x258214ec3d906b2 0x10fc495854f0dde 0xd8c42e898d08d2)) (q (w 0x251c14e895f142a 0xec24780b51272 0x225c0278549000e 0xa761eb839107b2) (w 0xfe2165c631183d 0x336467c85a91cc2 0xb04116826b09da 0x251c0a18b5d0586))) (q (q (w 0x191411f803311c2 0x123c14e8779131e 0x50e44b80070076 0x153c4b08e910309) (w 0x2d449c82ab1256 0x24404b87cf047e 0xb5416d81ab1076 0x123c003804f0286)) (q (w 0x225c01988e10076 0x17ac1b58268800f 0x30ac003403b846e 0x1edc1588280800f) (w 0x50e1e4862c809f 0x6ae1398b8d12cd 0xa94134c6c10e01 0xf5c32e831d04a6)))) (q (q (q (w 0x1f0c4bf8a8307b2 0x2514464859b0f92 0xb7405a89391186 0xcc470800712b2) (w 0x94e1298b9c853b 0xa7424c862d1235 0x24e400389590782 0x2b7c32d433f816a)) (q (w 0x1de41ec825306cb 0x256416e88c3131e 0xdd601988e1000e 0x345432d82431739) (w 0x1bb437786b50c26 0xcc47082dd1186 0x9241b243a192be 0x254c1398e57057e))) (q (q (w 0x230c4a283a119a2 0x23dc01988e105ba 0xa742518375057f 0x1c4ac80b51272) (w 0xe4c1ca8a6f0722 0xcfc47b839912c2 0xcb472b43658a92 0xfe411b8cf886eb)) (q (w 0x1ad435986291a2a 0x254c66886ed0dde 0x1d841ec837504e6 0x15241b287f912fe) (w 0xb744618945128e 0x126448d803311c2 0x256405a8939053a 0xe545378391000e))))))) (q (q (q (q (q (q (w 0x23dc1cc89610726 0x1cfa1b2c95f067e 0x149c3f3885d06be 0xafc32d8c670356) (w 0x2a0c1ec825306ea 0x1f243e1897f0ec2 0xe4c4b083650b2e 0x23dc5378399072a)) (q (w 0x25144a38391067e 0xcc47082dd1186 0xa7424f84a312be 0x1c4ac80b51272) (w 0x152c225892a857f 0x242436b84611bc6 0x378a19fc61312a6 0x258413d892b0896))) (q (q (w 0x2d449c8613067e 0x9ac003895905ba 0xcc470827312a6 0x33946688d14867f) (w 0x9ec597896110f2 0xb0c03c84fd1256 0x176c5ce82490486 0x9cc4a9833f0cb6)) (q (w 0xcc47082dd1186 0x246c251848f12be 0x2d449c829d0932 0xd962a4800712b2) (w 0x11c06a801d16a1 0xdec1bb899d156a 0x2c74461890906ca 0x263c16e80b51272)))) (q (q (q (w 0x1dfc5418779132a 0x238400389591c6a 0x7466143658066 0x2ad46a6804701aa) (w 0x761bd8377133a 0x196c2f286c10fa9 0xd9410a801d067e 0x246c25188c31212)) (q (w 0x24e458e829d0932 0x26544c782dd016a 0x38d43bf8a830ef2 0xcc470800712b2) (w 0x84c136801c808f 0xb744618909008e 0x38d43bc8995131e 0xcc470800712b2))) (q (q (w 0x7480c88f6803b 0xa7424c891b057e 0x1c4ac80b51272 0x11e1168a94803b) (w 0xfe442e8cf906c6 0x1e452b898d09da 0x276c5ae84070b52 0x123c24c891b1f76)) (q (w 0x251c00e86c31fb6 0xb7411f80b51272 0xcc470800712b2 0xf6412383d6800f) (w 0x1d8477f401d92fe 0x42c3e7403392fe 0xf240d78aa102b6 0x225c42e88791076))))) (q (q (q (q (w 0x73c0f081db03c6 0x2d449c823f000e 0x2d62bf8e78800f 0x32206ac46f1bc5) (w 0x42e0398195026e 0x3e20d7c6291bc5 0x66427b832b026a 0xe341c580550336)) (q (w 0x2ec2109c167001e 0x12644fc42158116 0x2ea41c88dfc847f 0x1f0c4bf8a8307ae) (w 0x126416e859b0f92 0xa761e08ba2848f 0x2c720d7c441035d 0x2c9215fc55105ba))) (q (q (w 0x3412195c425083e 0x3841c7433f83d2 0x2a647f143658616 0xeae1c887408743) (w 0xe1a1e6c23d0bb1 0x389c446441587f6 0x192216c833126a 0x11345b18be50146)) (q (w 0x117e0a08a4e886b 0x30dc6f182c7063d 0x15ec54444a18b52 0x1540318478894b) (w 0x7bc26185a489cb 0x6c41e580b089eb 0x147e2a48ace89f7 0x149e50b85a11931)))) (q (q (q (w 0x313c21881411741 0x5045d845298a7a 0x168629e8c4f0862 0x17660a98bf11375) (w 0x23aa2f1c1711a71 0x1072298cf8f0a62 0x474665441d8c46 0xf242f145e58016)) (q (w 0x182c2328be28bc7 0x180616e87828be7 0x1972303c2dd1231 0xecc674462d85ca) (w 0xf540e0886c8c7b 0x1d8a336c3910762 0x10cc3d0469b92fe 0x1aee22585468d47))) (q (q (w 0x14766c88b290a39 0x2f72360c54f0b2d 0x260c0d246cf8866 0x1bfe2f5872e8de3) (w 0x12fe03984bf0191 0xf0a388c0f10329 0xcbc6da43c39a8e 0x88411282f68e3b)) (q (w 0x26bc04586ca8e43 0x10fc61246cb85ba 0x1c9625984890916 0x60e146864d0305) (w 0x3e32326c2251ac5 0x7cc28e472985ca 0x1cbe4148e5e8a3b 0x1cd61c588b70711)))))) (q (q (q (q (q (w 0x1e3a39ec15717e5 0x40d23a0c4970926 0x3342a047478a1e 0xf1c51640cd8a7a) (w 0x1da60e088808ecf 0x1df61d783b31e55 0x1e0e0b181670fd1 0x1e861b3836b1e55)) (q (w 0x32ba3e7c391182d 0x48c3f447d3847a 0x41844db47d58236 0x193c244480b91d6) (w 0x24a40a988f4903f 0xf842fe89049053 0x1c245d4483b87ba 0x1bbc154860c8e13))) (q (q (w 0x21e62258cda90bb 0x205a453c7791c69 0x2314551481788ca 0x38d245bc00f02ee) (w 0x9ac71247098e12 0x15fc0f985a49187 0x235616a8e7091a7 0x236e36a86b31611)) (q (w 0x238649e8d11123d 0x227e1728977113d 0x186247bcaf914fd 0xba443246198396) (w 0x246e2f788669213 0x3d3c42981c71119 0xf5c4fe8eba9257 0x25160918fb49273)))) (q (q (q (w 0x146a4a9c2dd15dd 0x15ec31e451b983a 0x35623280d48c7b 0x16a44acc64319e9) (w 0x2c4a4afc34b061a 0xa443118de30892 0xd0453e894512be 0x25860b38de092bf)) (q (w 0xc34181895f0e5d 0x13c4271472f8682 0x257e0ea801e89e3 0x18ea4bac5250855) (w 0x1bbc0cc842108ee 0x25d464f857f02ce 0x6ec090872f128a 0x1bc61744778782))) (q (q (w 0x18ee0b38b290332 0x17b431d81150855 0xc0c186847710ce 0x6ec0908a7d128a) (w 0x45449544778682 0x84a23bc12108ee 0x29f41e08c2f0b06 0x18ee3668d368427)) (q (w 0x25d61f9857119ba 0x140c4ba863b0dd9 0x1ecc494463b985e 0x24824bac89512a2) (w 0x35c44689350f66 0x35c446497592ea 0x25d64ba808b112a 0xd2c18682130c75))))) (q (q (q (q (w 0x84e1a08a7d128a 0x378231dc50117c1 0x219c53e82611e7a 0x59c1818341061a) (w 0xa1415c4261928a 0xae42f788648573 0x11cc31d858904c2 0x2514617846708ea)) (q (w 0xc0c1a0886714fa 0x3e2130c30d0426 0x66c0cc813509ee 0x246a07cc3030616) (w 0xc3410983030682 0x1cdc5418d1288eb 0x246448f81a31e4e 0x18dc57449819112))) (q (q (w 0x25d416a82b903f6 0x5e40298a871302 0x4541c6814100b2 0xa142ed80fd0782) (w 0x1b407c42b990ce 0x11d443282b902ce 0x2514181830d04c2 0xd0453e81210e5e)) (q (w 0x30dc109847712be 0x3bac1eb406d8782 0x84e16e895c81f3 0x1622036c51100d9) (w 0x17bc69c89610c76 0x1b54617851108ce 0x98653e83c1199e 0xae653e9025185d)))) (q (q (q (w 0x24dc43b8b2d1251 0x3b344b888a688eb 0x2444596890e88ef 0x11d623a847710da) (w 0x223443182bf1115 0x3f47068475112a 0xe0413082b90722 0x4844af806d0706)) (q (w 0xc341a089450e5e 0xed448d8de084c3 0xe0c53e830304c2 0xc341a0806d0702) (w 0x361c446406d8a22 0x3b3452f8e3084c3 0x243c16e89388573 0xafe48c891f1222))) (q (q (w 0x38343eb81670bf5 0x404c49943038376 0x2aec6db89368703 0x2bc422785a888eb) (w 0x4064036447799b2 0x24034842880db 0xa361468fb880d3 0x162649a84331741)) (q (w 0x21c231bc54f0d9d 0x24d449e89111ffe 0x18ee54388ed1242 0x7a367c1ef1c85) (w 0x8140d24215842a 0x8dc657420582a6 0x1202453c36d0e5f 0x105c129491b893a)))))))) (q (q (q (q (q (q (q (w 0x2aa470244178cb6 0xe4434d494584ae 0x257e1b48f328d37 0x122a4bac0e70415) (w 0x285a4c0c48d08ca 0x408c7d985a50a76 0x3aea4c1c645096a 0xde433ed0570cfa)) (q (w 0x1ccc5058a59102a 0x264e2a789bb02a6 0x141a4d4c06d06a9 0x26de20384df0236) (w 0x38a4e3c02d1ec9 0x274e1e083650552 0x68c6ff814d121d 0x3f445488fd1112))) (q (q (w 0x25146e88a3a93b3 0xc341e08b110552 0x82a4a2c32f04ae 0x38e1e08de501c6) (w 0x3944e986091669 0x39600783c106ca 0xd441ab89450739 0x40221b2c3c1061a)) (q (w 0x3941ab83650b96 0x2d52072c30d0782 0xc341ab85cb8b96 0xc342f846098782) (w 0x1ffc44445f18782 0xecc487891f10da 0x59c0b881790c9e 0x17c41048dd70b1a)))) (q (q (q (w 0x95c1b28b5501ca 0x1a6459a84cd06ae 0x182434883330b7e 0x17c61e0830d06a2) (w 0x19b478583591959 0x25c47588779121e 0x22240e081a30e66 0x5041c8886d123e)) (q (w 0xecc18683b1117a 0x3f432783c1044a 0x36cc75646098242 0x4842f8466d866e) (w 0x27643a68d4c8fff 0x21c0a08b1104d6 0x25c44c789e30346 0xf4c4278779038e))) (q (q (w 0x8dc657835906d6 0x222445582dd0486 0x193c00f89191c0e 0xc341e0866d0ca2) (w 0x18241c880fd01ca 0x1ffc0aa8b550be2 0x38a304c5f10246 0x17c4304858d0246)) (q (w 0xa760bb829c8be3 0x18c5fa85ad071d 0x15a42a08543204a 0x140c69b45ad82f2) (w 0x87c2f782371b8a 0x191c338460986da 0xf044d4834e8cdb 0xa76007829c8ce3))))) (q (q (q (q (w 0x313a3ffc0a70371 0x19b21f7c3ef09aa 0xdb433845f58bea 0x19148024235846a) (w 0x25162de8ebc8cdb 0x26a664584db1ed5 0x36ea4e9c81314c9 0xb747a349d9878e)) (q (w 0x27f67f68e0c93f3 0x3ba500c1cf1279 0xf0450340ef87e6 0x2866284902c940f) (w 0x2e4a50dc6491a59 0x15c45444a1f8ca6 0xf2e1e58a4c945b 0x15e251dc15b1f39))) (q (q (w 0xbcc01d45798ca2 0x290e2bf8b048077 0x38a523c6411cc9 0xf0469c40e38b1a) (w 0x29365338f7e9493 0x419251fc009147d 0xfb44c64a5d8ab2 0x17961e485e494bf)) (q (w 0x10d218cc6410631 0x368c47b44358ca6 0x1a610f806891ef 0x33ca1f7c3f707dd) (w 0x67c7c14a6f8792 0x7360e6907094ef 0xe82207c1bb081d 0x7042c343a18ca6)))) (q (q (q (w 0x194e32588788b0f 0x3e5a43cc00913a5 0xf0411849d38792 0x12ee33084ba8463) (w 0x2d72085c1f10215 0xa7c0d546619d1e 0xa7e45386088357 0x14a221dc5b70875)) (q (w 0x26c40f45298ada 0x140c2ea45b7896e 0x8dc2e9836d0bba 0xf247d346098bde) (w 0x229e1f88a5e903f 0x1d1a52fc6411851 0x12d425d47478a22 0x198620386608977))) (q (q (w 0x692001c1530005 0x25de03e82db12ee 0x359253cc161153d 0x313253fc6ed08e6) (w 0x2ab42444a898966 0x29ec2eb496f92de 0x356c2a14a9f8bd6 0x21c239ec5690e7a)) (q (w 0x1a146df4aab8292 0x15543c646858a6e 0x12c3744aad8aae 0x251e2df85bd128e) (w 0x1d6c2d28a590a3d 0x147e82989bf091e 0x20e2557c6bf1131 0x18546624acf8102)))))) (q (q (q (q (q (w 0x38440a98bcc95bf 0x21a2584c47b1242 0x15242b185431406 0x11942294b118a56) (w 0x2c26584883288a7 0xcf602c805d0679 0x223258ace1511d9 0x2b942994b1b8b2e)) (q (w 0xe6483e89bc95cb 0x19bc79f86689647 0x17ce67e86250be6 0x23ea159c2b3032d) (w 0x226c4ab892f1382 0xd8c47c4b35923e 0x266c4184b459096 0x23a25a4c82b107e))) (q (q (w 0x2d2e444890f02a6 0x2d467048b3b1c15 0x116670584590349 0x2d6626f83110d2d) (w 0x23b25b2c0590301 0x223448889351612 0x2db602e845a9613 0x2be005800f015d)) (q (w 0x23845bbcd0f125d 0x3832470c91f12ba 0x297a5c2c1bb0332 0x16244884b8f8be6) (w 0x24da2c4c88d1242 0x2e4e44689110d96 0x24dc4198db71799 0x24d4219888d1222)))) (q (q (q (w 0x27425cec9211222 0x2ee25d1cd0115d2 0x2d225d5c277056a 0x11fa5a4c8331576) (w 0x722fec5fd0e62 0x22c08081a51dbe 0x1f241d1873b14ee 0x212c2a786c1191a)) (q (w 0x23a445088e711de 0x38e4446473191d6 0x2f4e2a7891e979b 0x2f6e44a808b1231) (w 0x30125eec10901d9 0x23ea3d8cb3f0f62 0x29b653688690752 0x243a5f0c6af1885))) (q (q (w 0xbb44844bd397a6 0x2f8e16d88309213 0x2f960f880730331 0x197c32d84991eb5) (w 0x182c4a2861097eb 0x13cc57c87aa9803 0x303e16e801e8f57 0x3c8c43881d71065)) (q (w 0x305e24c88f483af 0x1a4a176c2ed0be9 0x17d63578b9b1012 0x37440098b991171) (w 0x17d40088865001a 0x166c24a8e4e8beb 0xd8c44c48098b2e 0x371c0908b9b9086))))) (q (q (q (q (w 0x379260cc35906a2 0x10aa60fc58d052a 0x3aac1e94c25876a 0x207440c897f1506) (w 0x309e60e8afe9033 0x20943eb82731d71 0x1e46dc8d75003e 0x77428988429853)) (q (w 0x9cc16d8c29156a 0x36e46ba801f104a 0x26dc7c38c2980f2 0x221444885091bee) (w 0x30a261ac47b0be2 0x17c44db888514da 0x285c12c889308f6 0x22442b2804b1652))) (q (q (w 0x101c57c848a84b3 0x962614c8910c9e 0x12a12ccc290a1e 0x96644882591b2e) (w 0x30a62f386430f55 0x2abc44b8c350095 0x226c2b283a90a22 0x22445948863142e)) (q (w 0x51c70e8868912f 0x15fc4398a16986b 0x382461a88ea9873 0x30fe1cb886c986b) (w 0x227a62dc273122d 0x3740ca489f8396 0x306a06ec31301ce 0xc4e1a780fd06b2)))) (q (q (q (w 0x70644a81c110ed 0x18b262ed0470cb9 0xb7432e462d893a 0x18f41138afe98c3) (w 0x3be0778afe98c7 0x12a634c36f1ca1 0x192c6ce4c7b95da 0x1bd4315885c9933)) (q (w 0x321e37a8c8690bb 0x326e18f846f0501 0x32760dd8ca50fad 0x21c4446858711d9) (w 0xc3c07087668b0f 0x32ee2d59008993f 0x27561cb89d50ed1 0x1d8a661c1cb12ed))) (q (q (w 0x16047464cc593e2 0x119c50a804a8b03 0x15c631786ef0ae2 0x2eea667cb1f0095) (w 0x1abc3768ccf09b6 0x1e442eb8a7b1ba2 0x2c4c20285e918be 0x1bdc57e857107f2)) (q (w 0x17ca2b8ca390c86 0x273458a45f38f26 0x76c42946ed87b2 0x74c43847919082) (w 0x19fc19583f8962b 0x1dae3b5837a999f 0x34aa582cb291609 0x136c6254cd18c92))))))) (q (q (q (q (q (q (w 0x3376291856499b7 0x19043118c5314bd 0x182c4d6861094bf 0x20e40e588948c23) (w 0x208441a851c935b 0x287a41ac1c70396 0x2e441a24a1f889e 0x237632788dc868b)) (q (w 0x203a629c1530a6d 0x1f400e480f8c9e 0x1f444a4cf385b6 0x1a9c53f4cf59072) (w 0x33e62f388dc94ff 0xfe426c86a90d25 0x193c01583491302 0x23742dd85ed0816))) (q (q (w 0x23742dd89da8693 0x336c32786f70692 0xa4c11280dc8693 0x7f406a847106a6) (w 0x14441fc8d7f0a32 0x366465b899f09aa 0x25c05380a90056 0x2b2480e9019164a)) (q (w 0x90400483490b52 0x33e42f6880f0816 0x2c0a054c8dd0b76 0x9040048f730cc2) (w 0x33e405480dd901e 0x334c4b989788153 0x13660058d5c8693 0x4fa015c02b0fe1)))) (q (q (q (w 0xadc379413f86ce 0x8ea15bc3b9033a 0xb74464423b8012 0x23763258b948fe3) (w 0x25ce70685130855 0xbe2564c6bf000d 0x189c6f142f98442 0x174c1328daa8c4f)) (q (w 0x2c0e35f887a84cb 0x26bc4f8c9f113b9 0x2cde59b85a4964b 0x35425cac09b13b5) (w 0x11d267cc49d0102 0x338c6174d058a22 0x326c6174d0f913a 0x2562688c6431b46))) (q (q (w 0xfe268acdd51ba2 0x2e2c19249819302 0x12c20384852062 0x2e2e3218af9090b) (w 0x1eec3bb8ae31001 0x26023ddca110fd2 0xf324c0c40719c6 0x7b463f43cd8ca2)) (q (w 0xde01b807a9a3b 0xb1203dc3b51bc9 0x282c3ae837d1616 0xdf60d287330e6e) (w 0x23da329c6531539 0x15245ec48f785aa 0x151e2a385410862 0x10c43de8ef70a79))))) (q (q (q (q (w 0x5040d28ba112e2 0x191c79d45478a8e 0x283650683ce953b 0xe82585c3270ecd) (w 0x1d5a1d0cfe300c6 0x12a452b4bd980fe 0xe241578d2e9a3f 0x194411e82cd13b2)) (q (w 0x8f40694d23878e 0x7160e2858481a7 0xa5c10d81071619 0x35a41838908852f) (w 0x15a42a14d2993b2 0x33b63278cec9a57 0xe32696cec30779 0x10c413585430756))) (q (q (w 0xeae30a8b470bfe 0x213c42b84d115fd 0x144435f885e89a3 0x208464e8f108bff) (w 0x2a2406e801f1086 0x212c423823b19ee 0x216442b85f1136e 0x1c428884f0c9e)) (q (w 0x110c21f84670bfe 0x213c5108aff142a 0x2884268850910ae 0x3762848857109e) (w 0xa9c1638f671b61 0x19242d58c3714a6 0x144442f8ac90c4a 0x130457f86250cde)))) (q (q (q (w 0xb1e32488570a12 0x15942398c951591 0x1444768447390ae 0x236427f8c6e89a3) (w 0x144442b86d709a2 0xb1e16385090a1e 0x11241bf8d8f0525 0x16ac3058a5310ba)) (q (w 0x14b431486f70dde 0x192428482c710c2 0x217c06e847b08e6 0x143c42b8aff0a22) (w 0xed482883d6858f 0x1ea4377897f0722 0x204660847f0c26 0xe921bfc2dd093a))) (q (q (w 0x125c55683a58ef2 0x308c5d087b312e2 0x210c215808b028e 0x208460e84f51082) (w 0x2134422843306fe 0xe920a3c85710aa 0xb743cb8795025e 0x14a41ff85a086ff)) (q (w 0x22c1bf8ac909b6 0x213442288430856 0xdfe420885710aa 0x5d466a8e2d0e79) (w 0xa5400b8b7f06fe 0x214445b85ad108e 0x142450b863d028e 0x212442c847b10be)))))) (q (q (q (q (q (w 0x28bc37b864310b6 0x215c57f80dd058e 0x2c3a0a3c5110a1e 0x323c6208db30a02) (w 0xc3407288470b1a 0x51c35f80070b3e 0x144442f85090dee 0x9cc56b41478782)) (q (w 0x21240a085a70732 0x3a6c2188c7117aa 0x1afc0038bf709b6 0x144442f85090dae) (w 0xb1c0a3884b10b2 0xdfe28788570aca 0x2cc0fc821f0845 0x6241dd8b010a0e))) (q (q (w 0x2b6442380e11fbe 0x2a946388a270dde 0x111c232846b08d2 0x1c5fb84db1d36) (w 0x217c2848aff0d7e 0x51c06e847b0a22 0x218428788570aca 0x6ec28f418986fe)) (q (w 0xb744e0808b02a6 0x3a6c1e488491086 0x374288885f0d7e 0x51c42582c710b2) (w 0x20821bfc18910a2 0x123c2618e250102 0x52480f43a590ae 0x13d44208821072e)))) (q (q (q (w 0x210a1ffc857160a 0x16940dd83ff1d6a 0x212413982dd074a 0x212c284837f145e) (w 0x6244288433028e 0x285c163885901ba 0x38021bfc50f10ae 0x2b6433482cb0bd6)) (q (w 0x190c260862f0dde 0x143c50b837f10b6 0xb2e284885715fe 0x3b844208c271041) (w 0x37442b827314ba 0x41dc1cc82c710b2 0x62442881471096 0x329c0dd82cb10c2))) (q (q (w 0x1214564437f90ae 0x215c32184c106fe 0x624288885f0a12 0x20645e18c5c86ff) (w 0x208424e839905ca 0x18545fe8841184e 0xb2c430837f10b6 0x212c0c488510866)) (q (w 0x144442f8857028e 0x37606e82c710b2 0x20644bf83d10ec5 0x51e36386db103a) (w 0x1b6c3bf86c51a0d 0xb1e17d89d88313 0x6261eb88190311 0x28da165ccd1000d))))) (q (q (q (q (w 0x6421bfc54b0a9a 0x6461e48fa51b4e 0x1e421d2ca7f000d 0x402c4298f4f0322) (w 0x15cc61741918376 0xffe645800687a3 0x2472211ca23000d 0x2442239c83d00fe)) (q (w 0xa6a242c889169e 0x24dc48889651c22 0x7c23a89351066 0x55e0ab8ca68537) (w 0x1a268c5690a81 0xbf41bc45298d2e 0x3254003439b8736 0x183421888c28a5b))) (q (q (w 0x278400345ad8c16 0x182e0258bb88bff 0x174424586671759 0x364444b81f68c1b) (w 0x20940e388208c7b 0x7740e588428ccf 0x37cc00f46678cce 0x54c1cc83788d2f)) (q (w 0x31bc3588b388d8f 0x1e461cc89928d63 0x1e5624d89ed0b09 0x24623cbc08f16f1) (w 0x294c0034819959e 0x21062d58bb69043 0x1a26dc4db000d 0x1aac0034307860e)))) (q (q (q (w 0x1abe35780068d57 0x1a348c691000d 0x16ac00346938d26 0x1ae633a86b88b57) (w 0x16a2421c9c5000d 0x1a2400345a98cea 0x1a3634680068d13 0x138a343c687000d)) (q (w 0x1a9c00344e38cea 0x135e26b80068d4f 0x1a270c4e1000d 0x1a2c00344df89be) (w 0xc3618680068d17 0x1a354c6a9000d 0xc3c00343118622 0x201633a8804861f))) (q (q (w 0x2b4a422caed000d 0x2f5400348498cea 0x21765dc800690ab 0x1a44bcb0f000d) (w 0x31bc00345778aee 0x259633a8c449187 0x1a4e2cc81000d 0x139c003498b9316)) (q (w 0x27865cc800689cf 0x333250bcc51000d 0x186c0034a238cea 0x289e33a8bf28c37) (w 0x1a46cc8d9000d 0x2e440034a2f9906 0x233e467800694a7 0x1a52ec6751995))))))))) (q (q (q (q (q (q (q (q (w 0x1a840034a7f99f6 0x1ade33a86b68d43 0x1a544cbed000d 0x29440034aad9a4a) (w 0x2b3e6e4800694a3 0x1a35ec6bd000d 0x19d43a9468f8d1e 0x2b4e65680068ea7)) (q (w 0x1a56bcb6f000d 0x32bc0034aed9bca 0x1cbe3978006961f 0x1a5b7cd65000d) (w 0x19d40944b799782 0x2dfe62080068253 0x1a5c8ce0f000d 0x38bc0034b999bfe))) (q (q (w 0x2ee67168006975b 0x1a13bc277000d 0x3a940034bc19d46 0x2f5663b80069787) (w 0x1a5dbcbb7000d 0x3a6400349b99372 0x2fce33a8f1497db 0x1a59ccb39000d)) (q (w 0x3e6c00349d393a6 0x30766d9800697fb 0x1a620cd8b000d 0x1ab400345e18bc2) (w 0x28b633a8a2c8d5b 0x3f32622c6751955 0x19840034c518cea 0x31767e380068cc3)))) (q (q (q (w 0x1a118c231000d 0x19d46c64c6fa02e 0x28fe51f800698e3 0x1a63bd009000d) (w 0x167c003404b8096 0x320681b80068b3f 0x1a5fbcbf7000d 0x16c4003458d8b1a)) (q (w 0xb8617080068b63 0x1792250c6750941 0x19d425245e58cea 0x320e33a8d36894b) (w 0x6fa645cc91000d 0x1f4c00341bf8cea 0x286e50d80068fa7 0x1a1cec39d000d))) (q (q (w 0x257c00345f18be2 0x219e33a886692bf 0x1a39ec6750e79 0x38c003436586ca) (w 0x238e33a88e281c7 0x1a4d4c9a9000d 0x19d423b40e581ca 0x271e4e3800688ef)) (q (w 0x13c251eca3d000d 0x26dc00344f18cea 0x96612c8006936f 0x1a5d5cbab000d) (w 0x31ec00341d983b2 0x2f865f0800698f7 0x1a60fcc1f000d 0x17d40034b5996b2))))) (q (q (q (q (w 0x2c8e59180068beb 0x1a5c5cb8b000d 0x160400345718ae2 0x1ee03d80068b03) (w 0x1a648ccbb000d 0x19d426c4345868a 0x325664f800689b3 0x1a64ecda9000d)) (q (w 0x34a40034c9f99b6 0x19d633a8ac89957 0x1a564ce77000d 0x1ac4003460b8c16) (w 0x1e42080068d63 0x23d20fbccdd03ed 0x2ac4ed4841936a 0x1a162198684995b))) (q (q (w 0x3ea551c4db1545 0x4d427b818f066a 0xc4454484df01da 0x42076c1190342) (w 0x32d207dc2eb05ce 0xf2a09ac16f09ba 0x17c3ba418f82ba 0xbae40a86de85cf)) (q (w 0x36e06d81810331 0x1972188c6bf1259 0x128c6f64335882e 0x105e31a8a968797) (w 0x3eaa32ec1e10321 0x12645b846df985a 0x2a261f68f708eeb 0x2a5e13584311bc5)))) (q (q (q (w 0x32be0f481611385 0x1a4a65dc1370181 0xef2660c0e901ce 0x2048294ccb855e) (w 0x33461ac8a72999b 0x1b9a2b5c56b0095 0x89c5d58b6f055e 0x30e437946318c62)) (q (w 0x2aae55589208dcf 0xbc617880710191 0x402a61cc41f1965 0x6ec2bf892b0b26) (w 0x6440f08b149967 0x215c0e98872962b 0x32cc58a857b15fe 0x27f626889fc9967))) (q (q (w 0x336e71a82dd1db5 0x212266ec141169d 0x78c77448498da2 0x540f188b299ef) (w 0x2efe3288bbe99f7 0x2b5a45cce5b1171 0x28642df85b90d7e 0x1b9c4a74d0787ea)) (q (w 0xfc41c88399072e 0x388a373c5bd0b7e 0xb5416d8673098e 0x16ec11382230452) (w 0x3a4c17a46738b7a 0x277c321804b1b46 0x14444a586bf1496 0x16ec11382230b72)))))) (q (q (q (q (q (w 0x18540a38d809a4b 0x251c61b88cd127e 0x22d4288894b0d7e 0x23c437383c91206) (w 0x341c11382290446 0x7c5258d251286 0x303c2dc85bb13be 0x34944a185111f6e)) (q (w 0x250a0a3c2230b72 0x24fa339c2dd0ce6 0x1b9c0a9876d18ea 0x2b5c48a88f10116) (w 0x16e44a586bf1496 0x16f42dd83f50b7e 0x7c2888673124a 0x34842dd85b913be))) (q (q (w 0x8a41138223028e 0x16fc35f868e828f 0x14444a585b9028e 0x22c5538890828f) (w 0x174c2d6824100f2 0xa3400f85bb0c92 0xeea146c5bd0b72 0x16e44ef45ad8aea)) (q (w 0x338c26446738b76 0x191c3348da305de 0x16ec1fa83f10c8f 0x215a373c1470b7a) (w 0x1e041b789ef0c2e 0x3b4c53e835907a6 0x23341cc81471266 0xf4e11482270446)))) (q (q (q (w 0x21cc1e48daf13a5 0x2e341ac81db0702 0x2f9c4ca8779139a 0x51c4998a3d05f6) (w 0x24fc1e9801f0732 0xbd405e80bb1b62 0x19a46d1848f05aa 0x23c42de85bb0b72)) (q (w 0x89c11188cd02aa 0x2ee32186e70452 0x215c11681e11339 0x252c670836f1c56) (w 0x190c6d182d50d7e 0x7c7b1893f04e6 0x24cc11385bb0b72 0x191c1b980bb028e))) (q (q (w 0x16f42dd83f507e2 0xe4451c40bd828e 0x251a05ec0bb017a 0x28e41dd85751496) (w 0x8a41b980bd0dd2 0x16ec11385bf0b72 0x23c205dc0bb0b7a 0x249205dc0bb02aa)) (q (w 0x292c34789151f9e 0xfec6f8875f0f4e 0x16e42e985d1045a 0x51c49985bb0b7e) (w 0x24fc13980bb1286 0x23c42de85b91b62 0x251a05ec227003e 0x28e41dd85750c9e))))) (q (q (q (q (w 0x16fc11480bd0dd2 0x16e44ef85bd044e 0x16b451240bd8b76 0xf4e11382291472) (w 0x35da26cc12309b1 0x27ec6a745ad8a92 0x8b41fd84991be2 0x338c2e985d1122a)) (q (w 0x24cc2dd85b9124a 0x9cc05d8943028e 0x36c449f83d3003e 0x89c2de85b90ce6) (w 0x32cc77843d391e2 0x338c1b78359122a 0x24cc35f894b19c2 0x152405d8943028e))) (q (q (w 0x194451280bd003e 0x19246d840bd87a6 0x277c11385bd0b72 0x22e21e9c5bb0b72) (w 0x388c6d383c91f4a 0x76c0f1838110e6 0x19cc00f8ae30376 0x2f446683d3127e)) (q (w 0xfdc1fa83f111e2 0x8a411189030b5e 0x250c0a38933044e 0x62c43940bd8176) (w 0x7840ed838110ae 0x88e05e81471266 0x254c1c88a39129d 0x1f0c4bf8a831c6a)))) (q (q (q (w 0x24fc11189dd0f92 0x292c48a8499051a 0x51c49985bb0b72 0x2ec4a182dd017a) (w 0x27aa05dc673003e 0x3fc445940bd878a 0x88e3eb8091028f 0x1662113c14118f1)) (q (w 0x12cc2434229978e 0xb54539428d8122 0x25e40a98bf08703 0x15c030819487a7) (w 0xa3605d828c80c3 0x16621f8c1f10bf5 0x14ca1fac8331dd2 0x38321fbca87186a))) (q (q (w 0xfe2030c1bb00c2 0xa3422180571fea 0xa3605d84b30122 0x129c57787c50c3d) (w 0x121e271804a8887 0x16be0378f690331 0x121a2dcc0bb185d 0x17ca2ddc3f30ae6)) (q (w 0xfe22decb810176 0x2ec4b643f98176 0x17ce05d898c8b7f 0x15b22fdc0bb15f1) (w 0x2ec510456d8176 0x191e05d8afe8c2f 0x268a334c0bb16ad 0x2ec26046738176))))))) (q (q (q (q (q (q (w 0x1a3e05d89a48983 0x261a373c0bb1185 0x2ec00947a78176 0x4605d80108027) (w 0x1e6a006c0bb0019 0x2ec589479b8176 0x215e05d8ca68f8b 0x329230dc0bb0c35)) (q (w 0x2ec65b48738176 0x163e05d858e9123 0x32d245ac0bb11b1 0x2ec63348b98176) (w 0x236605d8c589187 0x2192478c0bb13b5 0x2ec51848658176 0x245605d8c4e9207))) (q (q (w 0x130a492c0bb19cd 0x2ec50944c38176 0x24fe05d8ac09267 0x374a192c0bb0649) (w 0x2ec6f049438176 0x252e05d8afc928f 0x2bda018c0bb0061 0x2ec5dc494f8176)) (q (w 0x261e05d8bc092db 0x399a4c6c0bb1d4d 0x2ec70249a38176 0x273605d8f98934b) (w 0x19b24e9c0bb1779 0x2ec524466d8176 0x27ae05d8c6e93b7 0x40a24fdc0bb2039)))) (q (q (q (w 0x2ec76e4a138176 0x159605d85649443 0x2ca2512c0bb1b9d 0x2ec3194a318176) (w 0x172605d85c88c67 0x10722d0c0bb0b41 0x2ec794441d8176 0x2d605d80b49473)) (q (w 0x27a27ac0bb09e9 0x2ec293409f8176 0x178e05d85e28a4f 0x3cf228ec0bb0a39) (w 0x2ec2594a3d8176 0x258605d89608967 0x375214fc0bb053d 0x2ec46d4a498176))) (q (q (w 0xcf605d833c91b7 0x270a39ec0bb0e79 0x2ec4b749c38176 0x76605d81d892df) (w 0x1eaa53ec0bb1dad 0x2ec07747ab8176 0x146e05d851a81df 0x1c92484c0bb1211)) (q (w 0x2ec64c47258176 0x17d605d85f49583 0x2e3a577c0bb184d 0x2ec5c54af78176) (w 0x2bf605d8c2895f3 0x34521a2c0bb0689 0x2ec5824aff8176 0x2c4e05d8b94960b))))) (q (q (q (q (w 0x194a594c0bb166d 0x2ec66746538176 0x55e05d8156966f 0xf420fbc0bb03ed) (w 0x2ec31e43d18176 0x1ac605d86b08c7b 0x109a118c0bb0461 0x2ec65544278176)) (q (w 0x2e2e05d8cac96af 0x4d207dc0bb01f5 0x2ec65741358176 0x2ee05d8d96971f) (w 0x19c22dec6410b79 0xc611283690062 0x38d45cac3910841 0x180c135827311ce))) (q (q (w 0x1c2c3bc81a50282 0x1d6c3af898f15ba 0x242a3adc3e107ba 0x219435f835506da) (w 0x10841c78b730766 0x8b407e83650782 0x10845ca89e28843 0x2dce35f890a8843)) (q (w 0x1ddc47e85f10152 0x14dc47f817702f2 0x296478d83df07ba 0x239c0a081a50e66) (w 0xb0c210875b137e 0xb0413589bf11ce 0x1afc1b244218eb6 0x196c07e8141000a)))) (q (q (q (w 0x1cec3f781a7034a 0x18545a387e5151a 0xb0c4738421121a 0xf841ee875b137e) (w 0xf961f383e307ca 0xf9e2d58b810689 0x314a210c67f0cd9 0xd12336c3df07ba)) (q (w 0x108233fc5ab0f26 0x221a210c44b080e 0xf74336853708be 0xf1468c445f87be) (w 0x20b428d89008eb7 0x221c4b981cb039e 0x12640ed8bd69703 0x15d4480886b12d6))) (q (q (w 0xf741ed85490ad2 0x22c4b98f1a972b 0x1ddc44388fd02ca 0x29340a08fdf087e) (w 0x2ec5e58b3117ee 0x3a6c46884db0c8e 0x31e221fc4db154a 0x21ac1398bb9872e)) (q (w 0x5e40b4897311ce 0x2ef6482814102e6 0x221a5e0c85d1219 0x2e542a08fdf1322) (w 0x12644828b47121a 0x29543de87a315ba 0x10fc480896b154a 0xf8448383db07ba)))))) (q (q (q (q (q (w 0x11444dc4b9589b6 0x16ac2f087771732 0x2e5626d8aa5172a 0x1e45e3cb2b0349) (w 0x221c0e785fb09fa 0x2e5c2a481411fbe 0x192c225899f0d76 0x23f426d843f1202)) (q (w 0xb745de44fd972a 0x14c2fd843511a2 0x1ddc2268a4d108a 0x23f427e89b70fba) (w 0x10d648384db172a 0x299c42285fb16c5 0x136c21a8645089a 0x23441e382ce89fb))) (q (q (w 0x20b45d8808b059f 0xf6c0a08059039a 0x221c0e7843507ba 0xb3a0e6c43f1202) (w 0x1743ca882d0572 0x7344b6884501fa 0xf741ed8887039e 0x2e6421a843f1202)) (q (w 0x2ff20e6c4fd11fa 0x151406642cf8242 0x7342a48a4d1ae2 0x73626d800f059e) (w 0x2a92167c67f0869 0x11942e044fd89b6 0x190c22b85070e32 0x1ddc4db811b0bc2)))) (q (q (q (w 0x10d45fb82cf09fa 0x2f12167c1cd09b6 0x190c473886b11ee 0x24044f5817702ca) (w 0x115e2a48435087e 0x225c4a7857302f5 0x1ddc57a812312da 0x115c16781cd09b6)) (q (w 0x1d459e41cd859e 0x123c0618cb90ada 0x237c5b88a21121a 0xc9c09d81db03fe) (w 0x23f41ab81b706b2 0xa4017827910d6 0x584204841f006a 0x25b42838fdf02ea))) (q (q (w 0x136c0e683c90242 0x10fc48083dd07b6 0xf741144029886a 0x443bb403587be) (w 0x2f843708013001a 0x153c2a8890d10d6 0x20b40f180350a92 0x23fc26086331202)) (q (w 0x27120e6c48f0052 0x21ac5f086e11ba2 0x15242a78551121a 0x1972114c02911fe) (w 0x164411480350a1a 0x239a01ac02911fe 0x303464588d104e6 0x14dc301814104d6))))) (q (q (q (q (w 0x353c3d18a5915ba 0xf7c1f083dd07b6 0x3a42114c02911fe 0x2dec5e18acd147a) (w 0x2ab454542798b56 0xb2a167c225060e 0x20443bb84098482 0x140416786bd061e)) (q (w 0x14b427287b70dce 0x2dec3128cfd039a 0x16ac1a283e714a6 0x239a20fc6430052) (w 0x2c145aa88870cda 0x24044358bdf1952 0x180c2a785590fc6 0xf7c1f083dd169a))) (q (q (w 0xa447f890d0c86 0x9ac21ac41f120a 0x1e45538886887f 0x167c2f884831c62) (w 0x50429b87b50f4a 0x10d413988e71916 0xf6c21f900111a2 0xa447f83df07ba)) (q (w 0x240221ac41f120a 0x73424780350a12 0x101c47e41cd886a 0x17ac11b82290bae) (w 0x241432181cd0453 0x73621a848f083e 0x241220fc5090981 0x190c52980350452)))) (q (q (q (w 0xd620f8901091e 0x23f441681e316e1 0xf6c01a893f0c66 0x107c480848f07ba) (w 0x9cc3f0866c806b 0x5541e488e7110e 0x23fc1f083dd0dee 0x241446886430052)) (q (w 0x28ac0e6803504f2 0x331c2dc40358c86 0x19745b841cd8d4e 0x144448082298932) (w 0x241c1ee83db1706 0x17c418683c1006a 0x2d1c2d58904883f 0x50429b87b515aa))) (q (q (w 0xf841ee836517da 0xf0401a890707be 0x23fc486841f061a 0x4c4535441f8052) (w 0xae441688d1011e 0x221c1c881c70c32 0x484071884d0eee 0x3f408a81230236)) (q (w 0xf741ed85f1083e 0x2342098c035120e 0xed461282310572 0x4840718777110e) (w 0xf6c08a81230236 0x17c407e813107ba 0x107e2e588968463 0x1ddc52483b30b19)))))))) (q (q (q (q (q (q (q (w 0x90420f8b5917aa 0xc341a882570262 0x4c611888970782 0x8c64438b810bb1) (w 0x221c2ec81cb1059 0x132c5c48bc08397 0x185c2598901105a 0x23fc244896f091e)) (q (w 0x4c447380350052 0x284118443591fa 0x23fc1ef83dd00f2 0x23f409888e70052) (w 0x240459188868463 0x17fc2888cbd121a 0x8c43bb830f09be 0x239c01488ff00f2))) (q (q (w 0x23f432580a90262 0x115e22085b8887f 0x23f4325843f086a 0x272c44344358a16) (w 0x2f7c29b866d0282 0x1ddc30182310fc6 0x10d448289b704e6 0x239c1ef83e107ba)) (q (w 0x2a401488ff0262 0x2af4435423191fa 0x63c0a081bb17be 0x4847fb81b708be) (w 0xa447f813111ce 0x24320c7c3c711fa 0x20ec5a3861316de 0x241c1f083dd120a)))) (q (q (q (w 0x26841c88d8f006a 0x1ed45ef80fd15aa 0x2e04336815307a6 0xf7c1ee818f110e) (w 0xa447f813111ce 0x28c11888d1078e 0x8c446889b70eee 0xe820c7c8fd0152)) (q (w 0x28c2038a6b143e 0x221a118c8fd0052 0x23c45ef81210cda 0xf7413986030fc6) (w 0x23fc09888e707c2 0x10d646888fd0052 0x10d4482844f15e1 0x72a118c23111fa))) (q (q (w 0x8c403c80a10122 0xa447f83df07ba 0x28647e813111ce 0x71c48085131099) (w 0xf7c1ee85d9039e 0x4c4473802911fe 0x29c4db87768397 0x23f403c81cb110e)) (q (w 0x3dcc1c241cb8142 0x72c327840711e2 0xd447e818f0142 0x38c474d88d08143) (w 0x23fc33687b50f4a 0x28409888e70052 0x32820c7c3dd07b6 0x20b43dc82e512fe))))) (q (q (q (q (w 0x7a40f7853710d6 0x4844e581b70282 0xd448383df07ba 0xa447f813111ce) (w 0x72e0c788870792 0x296429b81411395 0xf6c480896b0f46 0xa447f83df07ba)) (q (w 0x221c01a89070142 0x304a0c7c1cb031e 0x524435814103d2 0x221c1e483df0a6e) (w 0x120c3d18a590cda 0xf6c050818f00f2 0x239c01488ff07ba 0x2a8411441cb8262))) (q (q (w 0x21ac1e481cb1202 0x19b40a08149110e 0x120c3d18a590a6e 0x239c050818f00f2) (w 0x23fc01a89070262 0xf7c1ee83db0052 0xd65f489068053 0x79c416849b16e1)) (q (w 0xf741ed81b30376 0x2bd2050c1210792 0x56c52e877711c6 0xa40b0815f02ba) (w 0x284098c1210792 0x22742c589068143 0x1f2435f890b0b72 0x2ac46882db0066)))) (q (q (q (w 0x1e401480a111fa 0x79c41681bb1396 0x4841e481310366 0xf6c3ba40a19202) (w 0x23f41e4803507ba 0x284435803583b6 0x3ac3bb40ab9202 0x2ac0548b5d139a)) (q (w 0x48401486bf1216 0x20b416d8a948157 0x23c458988d100f2 0x8b41a883590ece) (w 0x3ae09083c906ae 0x4c6483815511cd 0x76c05580eb0069 0xd648080a110d6))) (q (q (w 0x23c2050c3971cf5 0x1764055c0fd00f2 0x73c1ef83dd07a6 0x3ae4808035110e) (w 0x2854195833d0eed 0x242c0548af10556 0x23fc22580290d7e 0x123c50a418f81d6)) (q (w 0x267c0a08549192e 0x63c07e85010d76 0x240401a8887039e 0x239c07588ff0896) (w 0x1114334854081d7 0x274c4488451031f 0x23fc43581cb8a2a 0x17644858141028a)))))) (q (q (q (q (q (w 0x23f404586bf1762 0xf741ed88e701d6 0x221c0e7802907be 0x241a075c901006a) (w 0x1ea401982dd1972 0xf741ed8e310116 0x240401a8887039e 0x2852114c0eb0782)) (q (w 0x406447e42318bf6 0x8a607582290657 0x73c1ee83db0571 0xcac4808035110e) (w 0x3ae075822901fa 0x23fc3f883d30261 0x21e42ed88d9091e 0x46c2038a4b0eee))) (q (q (w 0xf7c1ee80fd0a02 0x240401a8887039e 0x16a4407864f0576 0xf92098c02901d6) (w 0xd444381cf05ba 0x4f45b942299202 0x23c403c8229120e 0x4c401485a9120a)) (q (w 0x3a2418f413181d6 0x20ec4ac8613045a 0x242c3b08add120e 0x1afc3d487a30452) (w 0x4c447e8e310116 0xf6c07589050b52 0xd4443802907ba 0x180c709865e81d7)))) (q (q (q (w 0x1e8c52a8add0fde 0x241c47e896b0932 0x1afc4858959080e 0x24041f083dd07b6) (w 0xf34328823d078e 0x17e42d489df0bb6 0x4c607588d10052 0x23f201ccf730071)) (q (w 0x29ac03c80a30906 0x4f61ee83db051e 0xf1c66c803919d9 0x3cec4164039847a) (w 0x1fc114c079120e 0xe447e848312d6 0x1ea435f890b027a 0x240401483dd07b6))) (q (q (w 0x8f41e38035110e 0x241407588d10ca2 0x126c11440398262 0xf6c23e848312d6) (w 0x3aa209ec3c707ba 0xf6418a890704a6 0x28f479d83d7072a 0x20b447381bf05aa)) (q (w 0x1fc53589ab05a2 0x73c1f188a500f2 0x4c448283c7110e 0x29543f7803912fe) (w 0x8f4328813d0d7e 0xd448080eb11a2 0xb542e3413d8052 0xc9c1b683d910ca))))) (q (q (q (q (w 0x3f43b38c9306b2 0x1afc485813d034e 0xd444381cf0052 0x194411e83c71202) (w 0x4c448280eb11a2 0x4f601c873b12fe 0xd640c18c5116b9 0x221c0e780291926)) (q (w 0x8f41e38901006a 0x4c448280eb11a2 0x4f447e803912fe 0x336423b8f728263) (w 0x4c407e81a700f2 0xe439d813d11fa 0xa407588d1047a 0x240401a8887039e))) (q (q (w 0x1afc288890a806b 0x1a3a014c0350052 0xd632784070a12 0xd1201cca131429) (w 0x16ac32480eb99fa 0x17dc1f686a08263 0x2edc5ea89e108aa 0x18c50b8c01060e)) (q (w 0x96c2d586490262 0xe1209ec2cb1316 0x1a420c1c5ab0c92 0x192437b83470d9a) (w 0xb3c35e41bf8b56 0x12ec1a6834704f2 0x16ac0df818317d2 0x3ac09e898b0596)))) (q (q (q (w 0xd12075c5ab0c92 0x13fc075413d8c52 0x100c22083f88307 0x14a41e38b40837f) (w 0x6fc29681830dde 0x4f42bb8a1700c6 0x4c407585ab186e 0x13fc28886e68263)) (q (w 0x3002075c13101d6 0x192450d8307046e 0x294c07541318b56 0x4f663b817c81d7) (w 0x21604281510349 0x54601480ff1bb9 0xbda0bec04b0399 0x320c1cb5b055e))) (q (q (w 0x16ac56741bf846a 0x29140e38312839b 0x31745c188470412 0x58c0a083c10f9a) (w 0x167c186815f02ce 0x1ee576807b0722 0x22e2114c1d511e9 0xfe211ac4dd0236)) (q (w 0x30e426a89d3088a 0x96e3248aa50482 0x5ea13cc4d507f1 0x31320bdc543174a) (w 0x164a15cc6450972 0x2cec0d142cb83ce 0x1b044f286d8859f 0x46c15543138a9e))))))) (q (q (q (q (w 0x2c51d8d60864f 0x45c1e4815b001e 0xcf60e3889a8657 0xd121a3c1dd1525) (w 0x10221a6c5ab0c0a 0x310410543d3881a 0x18a450b844907b7 0x19242d5834519fa)) (q (w 0x28bc37343dd87a6 0xf862d584df07bf 0x2e8c68086111051 0x2e14061847515d2) (w 0xef40988f9104ce 0x2b2c07586bd0022 0x364c00f85ab0c92 0x99e4d984588263))) (q (q (w 0x29b415f808b058a 0x323c19c8b8505ce 0x36ac348822d0d32 0x364c0988221060e) (w 0x31ec00f86251396 0x11bc5f58acb00aa 0xa3c1448291142e 0xf84105805f00c6)) (q (w 0x33f413583f307a6 0x3ac32485ab068a 0x18245db801080ab 0xd1467e82890b56) (w 0xf7402a86490b56 0xd1467e83d307b6 0xffa02ac6490b56 0x1545cc896d12ea)))) (q (w 0x19241e9834519fa 0x3b240d140558b56 0x2572098c029034e 0x146442d4289930e) (w 0x94652f8250851f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,60153936233633231935652183663821709326),(2,4427691501835755520039),(3,136904969724018),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(12,1139547611096924190),(14,8782530966338077492384473463119886),(15,1425454),(19,109962371203209),(20,67),(21,1071971074416238727),(24,136901748498567),(25,130873230411597953330577422),(26,15101190286),(27,673463562802440916150704545799),(28,129207717462223),(29,132502493798545),(35,6161464748589556432910),(37,121510666289266),(39,136905372598445),(42,15771811954),(48,67707963380129261694312481),(52,53199119357152700186869899),(54,136901748482199),(58,9334975841487306236045),(59,86871888756769),(61,842266599344005234),(66,10551947481160811274251),(76,14508844018487257410486286),(79,986391134141218973),(80,1414162721943052317),(84,16711803015),(85,13891723279),(87,927828394523099279),(90,1139534413400637597),(93,15101305051),(94,932347937874485393),(102,66499000698567076326113426),(105,97868280324234),(106,129206643695786),(107,34155991763780352463994912),(108,4462655056809904600462088117354636),(109,4462669911486872350414054800588938),(110,15100739608),(113,846779544417386610),(114,131404190081138),(117,129207717544050),(118,7010605008561458274418),(119,132506923630817),(121,8117409665079062012051),(124,96723363809133163582980128),(125,810745251450986635),(129,91284746278112118821732358),(133,544756488992145071750031548561),(146,5111781306086415294320222111416352),(148,626472622134709627167352127603),(151,8377647825138995449960361045000223),(152,1002817873374779577945752330262),(154,120407194779795),(158,68312352300297199169912946),(159,6678442016945168629896),(161,1695903),(163,8264852994036614610977),(166,122407096840658888262115334),(168,15089589791725851959306),(170,1974459),(171,139104395993248),(189,66499000662538279307149450),(190,9335174030110030938226),(193,39881059109978179613914924384286548108),(194,8892384605701536342192),(196,37783396483989134968750112),(197,102815008792729),(198,1288072926217846801),(199,581898317464809291229072408714),(200,123155503128600),(208,102815075917971),(212,6457035998731757158426),(213,7383589410300383433029353218596896),(214,16712106153),(215,1139539912234213546),(218,8080529676185585721483),(222,1135020366264647741),(223,1121499123633455239),(224,1080950782457413665),(226,10551893411576533925905),(229,9187537015030137725082),(230,9298276035062369034354),(232,589330187870888980967792672934),(234,1532079),(235,123155772473377),(236,9335173996571838972018),(239,9298275991627162722397),(242,12349472814),(251,123709756219537),(257,166029410197518),(258,282282671080314553641247957006),(259,747778050270980265728945807402),(260,91819019944070),(261,94018043199622),(262,98416089710726),(263,124804368777350),(264,36573953943844320935542831),(265,1135039055814598703),(266,52591188072104872689000474),(267,14905419600110310195234),(268,92918531571846),(269,95117554827398),(270,99515601338502),(273,67707483562114764608946209),(275,5718760911266417819680),(276,131953140301882),(277,23757471843),(279,161630893957126),(280,14832754890),(281,1058470718747271319),(282,14698102931),(285,1053956124741853319),(287,4169401053257620783118),(290,747786512751789650465547075598),(291,626471412470475264000325443616),(295,87971601793171),(296,76473450479738995181469877),(297,36271648728984866989113378),(300,1013431422797365278),(301,1058466319492661383),(304,9298167939323516395550),(306,9150666055327558344870),(307,91584174453979592094113806),(308,36271980896476234011443234),(311,17780452848009533727295386665674227718),(315,1139547609687883890),(316,120410684883144),(317,4612122917622981722144),(318,10994736881380184383498),(320,136905372598448),(324,616566682050100775016459026544),(326,64080706283422559432220811),(327,136905304703000),(329,837765199746654346),(330,1053937981860438154),(331,614088988509018127526081413254),(333,4868357728522676066388554661232682),(334,9335106464018911838355),(335,16711639209),(341,120410416005267),(345,623988277582909994478114914452),(347,76473561092620302077370516),(348,132505043869831),(350,129357276573792385525563407),(355,12349464627),(357,10671595665),(359,18136064199188913963876374),(368,842260551291682930),(369,15089945614031377539106),(373,1878069771338743868),(374,1121528812326477993),(376,72845455256526777952116872),(380,131953543487632),(384,1378164161628233746),(385,67707963308071667656384545),(388,267427390608980068933149515790),(390,12550824050),(391,12013690994),(392,136354072518746),(393,4612208495364301086752),(396,1085496716772851885),(399,136905372827824),(400,14020966716625668972576),(402,14832722120),(403,14698537107),(405,927837191421534355),(406,11142090152090762821673),(410,7464223873909382364845528995692578),(413,827016490425324027076103684110),(414,1134993975837728793),(415,8301890619913507414166),(418,15772254322),(419,1441182670238457873),(420,37782289436121743336136726),(422,1139541563380818034),(434,102814673191026),(442,6125535305539773151177804836323362),(446,3854029224538993017059935122571278),(447,117269494288334069109948482),(448,6530399621266580619278),(450,1117024664956977350),(451,12322785372643577421855),(461,11585073224685896048666),(462,103366643630194),(464,70730204160225930347110542),(466,1139547608681250930),(469,63145672574335193950828466196945133666),(479,1135011021960085660),(481,38884462676264130927638662805811617806),(485,2292159902540046377448017102250018),(486,15168225455),(487,10551803340134145040398),(488,136904030511261),(489,15771689074),(494,16980467826),(495,9298276035064986484850),(499,132506923425906),(500,297140974714950986839901093940),(501,15168036999),(503,139102919499930),(504,66496713050082214595928203),(506,871585958248666644077842006032),(507,57494222539580762643956300438370402335),(508,14228750536),(511,124259512238194),(519,8301877093721261146145),(522,12323321301549594304543),(523,9335151492319476555933),(525,1558361475654434842),(526,9335137998013873062076),(527,124807120339058),(528,132506923524303),(529,1032479775902164654429017956383),(531,1139543212648005808),(532,435805674616520401644369838214),(533,86871888822305),(534,38884462527692584542482336373040078880),(535,8043694749126906568850),(540,7343049349592778218679346689310730),(541,57491484122092335728539755907505143818),(542,12175328519691929477130),(545,309519165923789312967666040849),(553,1053962173599563979),(554,1085497818096672980),(555,136904969937099),(556,86446239720617418101612558),(560,307042076882487431396084695084),(569,9150512881256066441231),(570,1080987069696835665),(578,554659403109091974702814150670),(579,8154442781860782784658),(592,75264524664628514315952243),(594,9335169526510873321587),(600,1080987066341130273),(601,116562259992721),(606,12986944727088460570656),(607,72845344589573134576918664),(608,132506252378321),(609,123709286916241),(610,132504641470609),(616,1139534415481421978),(617,1522279351851835410),(619,14295916658),(620,102266326540403),(621,14698569842),(623,14161174642),(624,120410684416114),(625,981901281160478835),(627,101165741269106),(631,1117015863494377505),(632,1103501769634365555),(634,1013430876665798801),(636,8634058098081557733406),(637,4178649319810150665435567507980422),(653,136904298438801),(654,132506251927705),(655,37387782831934017577006319188285014030),(656,940939013525403965817992208413),(659,9335137998014946975905),(660,124258908258418),(663,7342241034486023798816),(664,86446239720617418101612566),(668,510079054068383986708266696736),(669,1139543211507310793),(675,542281209391555010140188172302),(681,136904365957321),(690,123709890977992),(691,1058469622188712090),(693,1013431426018943090),(694,139103053766856),(695,66196547657538609962229900),(696,1139543211104501874),(700,855780697968877703),(702,8892168412026620747834),(704,1139527816330846322),(706,10551893412126692392977),(707,554653358480336185025299095566),(708,38884462676264129894350790795062362126),(710,103366643507314),(711,139104597410001),(718,95664692748331),(719,12550463602),(720,42041298039091981039655947453574930446),(724,15705333875),(725,15772442738),(726,12987503185538090393632),(727,507612241893141447603477659787),(728,846779544820039794),(730,981871590654828571),(731,1013423729169129617),(732,2040012),(733,8154411253364453253266),(734,1085496717980836020),(735,14228791499),(740,136903090847889),(748,27506087995559712257204238),(750,131403988910230),(751,9298240005718076661856),(752,124259511984242),(753,1139513521337524363),(754,837760800827433075),(760,12550291534),(761,1671321),(762,76472675576862014193336434),(763,1117024664621220008),(765,1810641),(766,32644945174223510810738702),(767,1139547609016713330),(768,4169432579003828789280),(771,1080977165501472815),(772,16711958697),(773,9335174027361251868786),(774,614090198910676362088974450830),(779,123709286916303),(781,139104932814962),(782,277331515939561726010775109666),(783,106390084321065885076029457),(784,13429788193594314162220),(787,1085496716369961130),(790,1657386792527716369),(792,76473745654672369435123826),(793,132505379938449),(795,37782879903088132489469969),(796,1135039063399415980),(797,5111746643766496111482519551737903),(798,1013396787845799966),(799,76171182144862932320731270),(803,1843404),(806,9335174029561348718773),(809,8670987648569691291822),(811,14094090375),(812,13355924648406880313355),(816,1080977721163694194),(817,470462553225762767510398304282),(819,86871620321313),(824,136901748523174),(825,9150666055327558467782),(826,991347),(828,896341435004942173464487870513),(830,517286689366230118061172669833153459150879),(834,7343088965789655503642497999257626),(835,134705409843314),(836,134705409581170),(837,134704335839346),(838,124808731189362),(840,134155586650226),(841,134154512908402),(842,8855419053355559501905),(843,783657123568599057),(845,238056951914528),(849,309519165923762285324668370958),(850,4427745561524495081490),(851,139104933027954),(852,136905641074802),(853,136905640812658),(854,139102516559986),(855,139104664068210),(856,9298276035063912505458),(859,9150688572223633391731),(860,1117027411990839411),(861,1058466323049865370),(864,1585335794821455904),(867,11585118278274758623263),(869,34155069241904340769439775),(871,123705729630353),(879,554654567479956320289876484192),(880,1139543211641249949),(882,176478126473247),(885,104465953841287),(886,96722330548268457819308080),(888,2066251526631850197006),(892,14351864145614343323654),(893,37783101309053563100954672),(894,14499438098204019736582),(895,132505111232681),(896,14315123789751604543522),(897,14942159955973048975366),(898,15089733908562725388294),(899,15089887040847405711394),(900,34156139337725794039750688),(901,3514655),(902,3547451),(903,309517654212945806846964482062),(904,66496823744058005826723980),(905,3481873),(906,1945617167941230624),(907,3547409),(908,130306826453197),(909,1765424249612419078),(910,136904768463029),(912,131953543487662),(913,3514649),(914,8781636583966265974926),(915,14206428078128464511811598),(916,13577366650333239713809),(917,3318043),(918,3416349),(919,102816686612594),(920,296760455348854359558339797074114439807007),(922,70729171056983362579579052),(924,74957828291418468139728920),(925,3547423),(926,9335169517714377228403),(927,14647165183078376472610),(928,123314603015258981840576578),(929,26307657842),(930,27112964210),(931,1139539913442296027),(932,3186983),(935,3350823),(936,3219755),(937,9335169526508390031475),(938,75264524164657480039096352),(939,37782289436121743336136718),(940,4169216388078565064718),(941,986391134678106271),(942,3481903),(944,3547439),(945,175929444237344),(947,11946811542),(948,1441184320109928477),(949,37783211921946417352228890),(950,32340979549718945017839630),(953,1711498158918041660),(958,9335133469124001595504),(961,8855279414832968810608),(962,3187043),(963,16617053865335653605904364094353457167),(964,27381399666),(965,14647165200672710262850),(966,14942313105852063088706),(967,15052993570294320398402),(968,309519770017737199617038344206),(969,1085496717980950733),(971,61057211016662830317445259),(972,3219811),(973,76473745650166570851860680),(975,3318091),(976,1080965626938466416),(978,3481935),(979,9298280541963685699792),(981,1085498367651061960),(984,309517351944682996629378424861),(985,264946977058585738679398121486),(987,136905372827856),(989,41875550224929795667250472380984057888),(992,138554640253129),(994,139104396075212),(995,3285347),(997,3285357),(998,711649014735487006),(999,157792602619936),(1001,102816686661746),(1002,131951529902192),(1003,123155906691105),(1007,1695790),(1012,1080944184179867760),(1014,702641815480746012),(1016,4169432588351288238112),(1017,1661890388665163808),(1018,1116972981198831736),(1021,5131994385304989229477482086006798),(1022,76171219038350535755956427),(1023,7637807817866465165447),(1024,1053922586415644778),(1025,120410415939723),(1026,8781713153402778771571),(1027,436892596644823057),(1028,1010265462141132823406800551968),(1029,96722109187342873920225336),(1030,15973761159),(1031,15168299143),(1033,8781587041620981850251),(1034,3416445),(1035,7564079388915934544008),(1036,8855364976076176875535),(1039,12349341855),(1040,129758144053362),(1043,623997044324505297010300420268),(1044,8855419042361449373723),(1050,8892344039765488967711),(1056,1080966175620202557),(1057,842271545871089778),(1058,120410080493682),(1060,134702591017075),(1066,9298276030116244635762),(1067,132506252443808),(1070,1139547610761887858),(1074,98968060395688),(1075,9298280537012527595635),(1081,1085491220020101280),(1084,71938761044959085263569035),(1088,1441184320109936669),(1089,132505044066449),(1096,121510733349021),(1099,102815478497394),(1103,4169319978016350355473),(1105,837749804301860922),(1107,1646745),(1109,927821796849270862),(1111,981864992377716826),(1113,1008886590141939808),(1114,9150666053676546179186),(1115,70730241049206080897663123),(1116,120410617364630),(1117,109412398870107956041179215),(1118,76169337240741745947541658),(1120,70729171052474814881284234),(1121,139103053611165),(1122,8634026590483600752787),(1124,4169432588351288246304),(1126,1135006073687965820),(1127,990912325082046578),(1129,1139534414742790297),(1130,1139543212647850033),(1131,136355549880497),(1133,9335174025161289031864),(1134,1058466322915647623),(1136,6774948801943641015287354764525582),(1137,119860928594035),(1138,13892804755),(1144,13892763790),(1153,1139531116342493384),(1156,1085466478256726191),(1162,1139531116342476954),(1165,12322933991431280402446),(1170,130856045371534),(1173,123155906756641),(1177,1013431426891784399),(1180,37783211944481457986469920),(1183,132505379938511),(1185,102816351092904),(1186,130304208887976),(1187,842266600082219162),(1189,16980254908),(1191,121510129402006),(1193,13577366650333239574575),(1196,136905372745894),(1199,136905372377202),(1200,842266600082219147),(1202,9335169523761758765171),(1203,13429788191944845393964),(1204,1945599024791339022),(1206,120406859235442),(1208,3383583),(1209,10604478497),(1211,2213820975621899239441),(1212,10551947470165694996502),(1213,708176663915671796788658708502),(1214,6420237140058287759494),(1215,3547457),(1216,1071973273439895694),(1217,1139543211977072800),(1218,31572958151211215525087793496098856974),(1220,8264979067335235330075),(1222,9335137998562219237521),(1223,3383599),(1224,193520556703775),(1225,2535585955985303143781221217329166),(1226,3383611),(1227,8855148803293056737310),(1228,594245071879327059109264850984),(1229,37782510941179011878223904),(1230,2213825487468602114080),(1232,129362073137086264737267738),(1233,123705595469969),(1234,98967590625448),(1235,1589839391898402848),(1236,986386186137419890),(1238,1080950781652107297),(1239,1441214006924009504),(1240,8855419025868775497821),(1242,1080949679992578107),(1243,13892739186),(1244,129206173646962),(1245,10551947470165694996494),(1246,10551974509357457203214),(1247,11142315338119512449038),(1248,282282671080404632231871774751),(1249,1013430323420307610),(1251,102813934870642),(1252,1013406134097330321),(1253,10671571086),(1255,1135043461982617785),(1256,14508844018487257410519054),(1257,986399382491603098),(1258,2176968025368684634138),(1259,1139543212648366288),(1260,12349489327),(1261,1139513521337483403),(1262,1585329197751590944),(1263,15571108015),(1265,2213825479221526577166),(1267,1013414380434563214),(1268,855771900802187417),(1270,1292586425543950368),(1271,3514721),(1272,1445717609303105568),(1273,1445708812874547232),(1274,3579082725449796026397),(1275,2213825487468333629454),(1276,8855491099951259574315),(1277,8670956116774760267930),(1278,9335038905074752634913),(1279,1932159145617358880),(1280,1135030259721445407),(1281,707150362641645626),(1282,3383643),(1283,12550865043),(1284,123615100291544634567647238),(1285,3416379),(1286,11621714496409299034126),(1287,981871586695659553),(1288,1134987379708313724),(1290,13960339658),(1292,15101165688),(1293,129208186880114),(1294,9335174027362191507637),(1297,102265252798579),(1298,15101304989),(1299,1139547061006073971),(1300,1441220608355901472),(1302,9335169526510470668403),(1304,123709890822301),(1305,1121500772766523542),(1306,7637807833260030681227),(1307,14315123807345938333762),(1308,7711459685072970612876),(1309,87421711704209),(1310,98967926169768),(1311,102815008645234),(1312,7010605019007221489803),(1313,1139534414742806685),(1314,855766402371502214),(1315,1085496717511073962),(1316,98967590600871),(1317,15571108047),(1318,1053963273782313099),(1319,932341340804694166),(1320,1139547610090455154),(1322,3383631),(1323,1058460275534569670),(1324,3416411),(1325,1135044010932404336),(1326,7010600508809853157491),(1328,24181431293125797785845777),(1329,9335137981519990489233),(1330,589322330480304826479157575814),(1332,15570878639),(1333,11745443982),(1334,138550948626493),(1335,101165741260938),(1336,1139547609687875765),(1337,2066251526631850164238),(1338,14315123789751940145186),(1339,708167596529302768272017711126),(1340,8080529675635695755414),(1341,1085481872224755879),(1342,9335137985368885264541),(1343,1139547610090528882),(1344,72544330835976965502140558),(1345,3481969),(1346,4169450593402606714912),(1347,1135030266030686301),(1348,136354475909272),(1350,3383659),(1351,114363102011527),(1352,94905289007684416478355482),(1353,1441182670238515217),(1354,2066251534878657216526),(1355,129758143275051),(1356,589330188904001239532652576906),(1357,6494024117452704669832),(1358,8892186423675612962958),(1359,8892402614601816465577),(1361,8634062628074497851506),(1362,1720455),(1364,855786745954214042),(1365,8265123215508995792923),(1366,9298276030114432434290),(1367,136350045986846),(1368,1302574),(1369,11142315338119445266446),(1370,2213825487468602064910),(1371,8265127720761850642528),(1372,589330187870888980417432633482),(1373,1080977169931051089),(1375,9150639005139001606187),(1376,1058466322848104590),(1377,4611951757196500664346),(1378,7637807818416556523655),(1379,1071985919098314891),(1380,1139547607271809138),(1382,1139543212648317098),(1383,9298276030114566709362),(1384,4169450606595873783822),(1385,102816686334066),(1386,3481963),(1387,134155586723954),(1388,139104060407989),(1389,32644945066126123295170586),(1390,3416427),(1391,309519165923789306921090285597),(1392,1139544862318485692),(1393,2535581007247792759327057645002784),(1394,27808651527870649867649038),(1395,131953073455153),(1396,131951059410991),(1397,14020088508102268911676),(1398,103366643761266),(1399,15100780689),(1400,13893189774),(1401,7010483411371519254667),(1402,14094229639),(1403,626470506440742849764356898996),(1404,132505983991922),(1405,1071971074416656585),(1406,136905372704968),(1407,1121528810447405224),(1408,851282596235452572),(1409,136349911769116),(1411,104576031414278396255133725),(1412,38884462676264130927647717288361721888),(1413,101716973707414),(1414,136351858401432),(1415,102816686588018),(1416,542278794823679445675146977338),(1417,113810125013137),(1418,123155772538913),(1419,16980476117),(1420,1950091627960090650),(1421,12987516721075648200734),(1422,436899745416740896),(1423,1053962173532463308),(1424,1139539913039519898),(1425,37783138157505163081015310),(1426,4169401053256681381920),(1427,14094508182),(1428,1013430876330262681),(1429,157786428899360),(1430,436899193714614294),(1431,436899195593818141),(1432,120410617782426),(1433,6973675491067398676618),(1434,41875428490876228158385511652596768800),(1435,129207314800844),(1436,134156190892146),(1438,8634067138824709456076),(1439,1441220603993653277),(1441,309519165923766794971811274812),(1442,1116994972370288697),(1443,13356005721448725102666),(1444,41875550200192758055287337251053502480),(1445,8043708259925788049435),(1447,3579028655864109285390),(1448,539789007449265794708884676622),(1449,10551803340134145040406),(1450,1949883),(1451,132503500611698),(1454,14094557334),(1455,104576695564622343550132250),(1456,589322330480304826479761670288),(1458,8043618172539877081231),(1459,3579082731498653351962),(1460,1441184319908610073),(1461,14905419600110645796898),(1462,1053962173398212751),(1463,1139547610761625714),(1466,3579028655864109285398),(1467,9298212975317508284491),(1468,1139534962686836850),(1469,16175087785),(1470,1585320400450560032),(1471,134154512982130),(1473,136901949800601),(1474,67707963312575267686416417),(1475,104464947290247),(1477,113811198828694),(1478,1441220604195110944),(1479,123709756268701),(1480,1139547610493157490),(1481,4868332964279510065767543539580960),(1484,120407999996018),(1485,1116979579207491614),(1486,39881586512057762335782982190780121114),(1487,1441205211099496473),(1488,24181431311140196295327758),(1489,4868288383930469227183953877917722),(1490,120960977551507),(1491,1013412731167154318),(1492,13577312604388260962351),(1493,1139547609687761010),(1494,128107802738802),(1495,130857454813395),(1496,23879015370781403396653070),(1497,193528878342176),(1498,116011228922003),(1499,136904365744242),(1500,2176931996571732779034),(1501,132505245655231),(1503,124258706907271),(1506,436899745349632029),(1507,3579082699059637731342),(1508,94904624852840169098043423),(1509,1058469622188753101),(1510,8265069173412978876431),(1511,3394610777814538207261),(1512,9150593983438795636934),(1513,9298140911124588765262),(1516,309512515798592608351102951441),(1517,8855364983772758269967),(1518,7748434236364347834515),(1520,1139531664151781490),(1521,981863889644167215),(1522,66498484090637877469454481),(1523,11585037196439035723823),(1524,1974462),(1527,76171219038350535755956428),(1529,136353267212366),(1530,7464550728467797728579036809797680),(1531,120960977551474),(1532,15089999657227509891106),(1533,9335124487215729164461),(1535,70427603630808318149271692),(1536,8781708649256550039720),(1537,37783101295536165739692064),(1538,104576695564619044209549341),(1539,1288112508703596558),(1540,4612122900030191558685),(1541,139102986313901),(1543,11677868081),(1544,76473450412175104293585040),(1545,104464343359642),(1546,990912328639144093),(1547,8855274878243026100282),(1548,1116997173138366494),(1549,2213861508018545573910),(1550,1099009712664666226),(1551,8633923006042031358066),(1552,76171182144862937690120394),(1553,10551947455322220896270),(1557,1974431),(1558,855771900802113671),(1560,1445724207648178236),(1561,13577366650333239771216),(1562,8043618172539943247899),(1563,1925310),(1564,15973556390),(1565,120960977551387),(1566,1022604971449958754996294475818),(1567,927827290380279867),(1568,15167807602),(1569,1139544860908757149),(1570,119856365101171),(1571,544757697290793403921059741836),(1572,14020088509751939129436),(1573,14094033031),(1576,7785381785300353859699),(1578,436899745416740893),(1579,7383693401798483610300883088785451),(1581,8634004010904221769771),(1583,16175087817),(1584,1657386792527724591),(1585,139103321940141),(1586,6368958896100940945220405467365416),(1588,136901949595783),(1589,986391685037818015),(1590,8265082710607321956496),(1592,8781668097067620573299),(1593,136905171419337),(1595,124255217016946),(1596,2213875027614258954266),(1598,98416425255046),(1599,87971601793177),(1600,8634067138824910782578),(1601,127556637737075),(1602,1974318),(1603,127556637941929),(1604,4612208489316651335712),(1605,102815746965618),(1606,4612231007314788188192),(1607,1135043461982617789),(1608,129203019341938),(1609,12349464726),(1610,96217670508658),(1613,136905372573872),(1614,855775199337013362),(1615,120406120915058),(1616,1441184319573041169),(1617,101165741334675),(1624,8265082711149895884847),(1628,16175161534),(1629,62870046267196970477142156),(1630,1949855),(1631,1925279),(1632,134150821666930),(1633,270241818246070289),(1634,194071386095648),(1636,102815478497427),(1637,1135011022429913265),(1638,264946674421302480245042307089),(1640,6825511497648914481166),(1641,1441220604195176480),(1642,87421308977176),(1643,136905574121529),(1644,15168299174),(1645,4169450606596746240032),(1646,5718927555996428787726),(1647,101166211055667),(1650,139104932921525),(1652,1139531665762648237),(1653,1630414672719790122),(1655,6973085458485666381838),(1656,1139531115805270173),(1657,1072086299601811589398001868817),(1658,8855148803294063091727),(1659,9298140877039728304161),(1660,100949475383917387656323089),(1661,8264798949741574537249),(1663,91270203826323),(1664,927828394320977935),(1665,13577312602188029493265),(1666,1121528262436192337),(1668,7600896314770914394139),(1669,8855274911783164182555),(1670,1585335794820972573),(1671,16712081615),(1672,16712081584),(1673,1657386792527921199),(1675,837768498281513018),(1677,788217906391621767),(1678,123705729695897),(1679,1058469621383405766),(1680,810742502202261534),(1681,1022419931697111210),(1683,8892186424225972961446),(1685,1139534415481356442),(1686,9298280541960665514164),(1688,136904432885932),(1689,1139543212648366256),(1690,8781505959783715618955),(1693,8855491084563197567006),(1694,8264857502583775559738),(1695,8301890604519941914766),(1696,76473450479738993235148974),(1697,1013411633064902808),(1699,8265123232005697019962),(1702,11143157505202449629224),(1703,12322906976431257542726),(1704,12322906976431257542670),(1705,855771900802211987),(1706,855771350173827206),(1707,87420973490319),(1708,1585320400450224145),(1711,129208187142310),(1716,12349472943),(1717,8892141388779454971934),(1718,1139544861982810317),(1719,990912328102027403),(1720,1058466873409249419),(1721,1008923428546789520),(1722,932325396946477086),(1723,12987016787981905813536),(1724,4543774787472882811956385713053832),(1725,71939720199083128163524777),(1726,8892141388778314014750),(1727,16108036281),(1728,2312459633934187398382209150083106),(1730,13355929156955920621615),(1731,9298140884736309698590),(1735,1925295),(1737,129203220398110),(1738,129203220455454),(1743,235851754471456),(1746,104466289696918),(1747,87971601817747),(1750,101165808476307),(1758,1116991675178483832),(1759,13355924648408021327914),(1760,76171219038350535755956365),(1761,4827723574395753611402740665344144),(1765,8043708243427744768027),(1768,124806650757288),(1773,1695919),(1775,990912328102273181),(1784,1360149213027319846),(1785,252227419736555537),(1786,104465954029703),(1788,86869069873182),(1789,12349464735),(1792,810742502202212376),(1793,1053941280395296874),(1795,927840490828922958),(1798,123155906789409),(1800,8265123242997524987979),(1804,67707889381477186628796509),(1805,1008905284121591904),(1808,225322920576877649162462814222),(1810,24181431311148993462222862),(1816,12322780866295170981919),(1818,1441214007192444960),(1819,1621361843598065703),(1822,13578425000094364835885),(1824,94907687350176405386649626),(1825,87971601727633),(1826,12322861933837510909966),(1827,86441553675605619815735313),(1829,122408351372412926619615298),(1830,1441218407722090521),(1831,123315045737123898500644930),(1833,7010600518707471237235),(1834,1585329197751541792),(1836,224305204486150),(1838,117570471193471488694116358),(1839,136905574195384),(1844,1657386792259280913),(1846,1433759),(1847,94018915721354),(1850,1860004240370647054),(1854,3579078221850168655901),(1856,136905372827729),(1861,122406174417886809864421391),(1869,175),(1870,6862837367098044964922),(1872,72845455256526777952116878),(1879,86441553765684210439553055),(1885,14020088509750865256508),(1888,9298280539211013521520),(1889,136905372442797),(1894,10551893420373096783894),(1898,6973639401789924311054),(1900,9335061411529963667552),(1904,2914855805465093472273),(1905,1116980128561315974),(1907,34156139337732942140399648),(1909,1135039057962598461),(1910,8855419025868774957083),(1914,123314123386407213708361757),(1916,4612231007312640475165),(1917,309517351944682983435171766286),(1918,1445740694684819470),(1920,792372901218956279758641651726),(1922,96723363809133159824875552),(1923,130855172710569),(1924,6493974569610130817105),(1925,8080601748622762098766),(1926,136349106462736),(1928,32342123247850964247633937),(1929,8080601732130087682126),(1931,129208186880135),(1932,4612231007314721079328),(1935,62870046285209169762017416),(1936,136354475171936),(1938,124805778129034),(1939,8855491110951476633678),(1941,1080962878159519856),(1943,539769061058762446553242501160),(1944,9298212975316300472413),(1946,71637008782007447731953696),(1947,1139547611097333965),(1948,104576031436796394391986205),(1952,32342344752912628957028366),(1953,9150639005135377129515),(1954,6369300612288459074867893543829551),(1955,8855491099955487432747),(1956,7600896314764337471503),(1958,1080947480969617441),(1960,981883686357368922),(1961,1292595221972508704),(1962,9298086840441269624910),(1963,9298239962829606887517),(1965,9298240005716868702286),(1966,8855139800492855271457),(1967,940910601039015841510602686524),(1969,76473450479738993033724076),(1971,1925307),(1974,9298140900131283918875),(1977,15234949258),(1980,1117024664956977359),(1981,9298212957725321977899),(1984,136355548913776),(1986,9150593983438795243670),(1988,9150593983438795636807),(1989,74961481197161656525832312),(1993,71939757254709655643439238),(2000,120407261962387),(2001,9150512881256066572303),(2002,87971601719431),(2004,8855364983771751915550),(2008,8855148809893817745441),(2010,102816350814342),(2011,1117024664151253160),(2013,136355549823183),(2014,777488611213829415970521333810),(2015,264943046905883795369207521306),(2016,1932106369059119136),(2020,1058466873409659027),(2021,4612208489316584226848),(2026,846779544618745990),(2028,6899798441129268748321),(2029,4464621025927287398432),(2031,120407194820742),(2032,87971601760398),(2034,111232981865750740873904160),(2035,8781505959233355604017),(2036,12550717587),(2037,1008919576832491553),(2038,1139531116342124698),(2039,9334894760749350076550),(2041,6899793937529641377825),(2046,4612231007314788180000),(2048,1974447),(2049,87421711761561),(2051,1564718),(2053,123155504037921),(2055,5756041752418271895585),(2058,10552217697139460145183),(2061,11585361481450796834863),(2064,2654107219478794404028812678106017750018474126),(2067,783714306764193926),(2069,14094557207),(2072,1053963823471001807),(2073,85772108693537),(2077,7637672709877644050571),(2078,1080947483117223969),(2080,5387097863744825597977),(2081,8855279415932480438384),(2082,1080980472493310064),(2084,954879131560116373),(2089,264946674421302480245042307086),(2093,981863890114265121),(2094,1053965468711075873),(2096,981871590655082529),(2102,1008926173902356513),(2103,97022716900882642953830431),(2105,95662813470735),(2107,46)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ce2018c031037d 0x2bda0dfc6b10d5e 0x193c54c425184a2 0x3bac38742bf95e2) (w 0xb9e4ae88950382 0x61c19084630c39 0x1cb477588bf05ce 0x2cfc1258733102a)) (q (w 0x1de407c887712ba 0x61e44a81a512e2 0xc1e0bb81790fd1 0x3e417382a3030d) (w 0x22540d289710ef2 0x61e3b3801e81f3 0x1a4a151cf811921 0xe7c64486990cf6))) (q (q (w 0x240c2a4895d1812 0x2c9c2dc844502f6 0x39c070800f0546 0x70c0bb88f501d2) (w 0x22540b28877126e 0x92c137417b82de 0x1da41eb8b6906f6 0x9be014897f0e1a)) (q (w 0x240c21887670429 0x9bc3e485971eae 0x22fc06581011082 0x39c07081411282) (w 0x70c0bb88f501d2 0x5bc44a816510ee 0x15743c385a0842b 0x1ef42cb85491eae)))) (q (q (q (w 0x2dd44b884950922 0x239448c82150346 0x25442838b2707f6 0x5044a088bf0196) (w 0x21dc0e180e901c2 0xa40b7889502ca 0x23945ed81868387 0x225447a8877079e)) (q (w 0x16440bd81c2842b 0x10c47a3860282f7 0x32545fb85a7003e 0x2f2c4a886bf1882) (w 0x1594288864712b6 0x3a4593817b126e 0x5bc10a873315ba 0x5ee0b2817701ce))) (q (q (w 0x10c403c848d17b5 0x180c1e786f50b9a 0x2b54385835106a6 0x27543b7877106b2) (w 0x25447a385a706f6 0x3840a08c9118ee 0x21dc47a889501ce 0x5bc0e081771082)) (q (w 0xa3a0bbc01f02ca 0x7040708f8102f6 0x1d9c0bb816502de 0x22e2070c0e701c2) (w 0x38400784dd0faa 0xf541258c6481c3 0x5be4bf870d07ae 0x3e20bbc2d51569))))) (q (q (q (q (w 0x4244a7417b9a16 0x70e1c883768213 0x254210ac5231461 0x2102137c9191aa2) (w 0x21dc09d8c55140e 0x2b9c49b80e11362 0x93c0f58105149e 0x2c6209dcd1d2006)) (q (w 0x1f24420814905f6 0x16640ea82290ece 0x26c409d84750162 0x7ac0dc893710ee) (w 0xf2468e90030376 0x24a4007800b049e 0x198a09dc10501c2 0x21dc47a89b103b6))) (q (q (w 0x144c49b41eb9082 0x504821815b03d6 0xf2400580e10276 0x8f464e4105820a) (w 0x26c47ae85968277 0x153c4f98cd283d7 0x11e1ac80468453 0x314481e8ae700f2)) (q (w 0x2d7458988f1176a 0x4141e48b8b003e 0x137c5ae42a386e6 0x2572151c1190546) (w 0x3cac2dc8849082e 0xd641b4836d0452 0x4ec7c085151bf6 0xf2407089290656)))) (q (q (q (w 0x7a423a89370376 0xf246a982a303ce 0x29445bc837083cf 0xa8e0f589368453) (w 0x254400f8ae71b01 0x3e041b180550276 0xa8c45f851112b6 0xdcc42089a113de)) (q (w 0xf2443b81d30292 0x79c08b892910b6 0x4ee01480e1020a 0x3244173c5111f01) (w 0x1de44c78ab312a2 0x1e41ac822d07aa 0x3f846d68cff003e 0x4ec0f789c9049e))) (q (q (w 0x74c4d089ef0546 0x41442d81171082 0x21dc0a483c906e6 0x4ee070892903ce) (w 0x3c00583911fa9 0x79e09d88f502da 0xf543c089ef03d5 0x2a545748a3b03ce)) (q (w 0x281c7f48359045a 0x6e400f81bb00f2 0x38408c8e6d0342 0x23d41e2816d020a) (w 0x3b2082c9370276 0x23d41e2816d05ce 0x2ca2076c1050276 0x12a43234105842a)))))) (q (q (q (q (q (w 0x2d5209dca250b4a 0x123c13741e781ca 0x1e942b585a501d6 0x20e403f818d0e6e) (w 0x24640f3882915de 0x225407089290276 0xccc349413b81da 0x95c58684df1e56)) (q (w 0xc3c07e835106ae 0x2f644db8918831b 0x3b444a80e11252 0x25742bf8baa83d7) (w 0x79c79588f503d6 0x20e40dd836906da 0x7ae1ac813b03ea 0xf040ea818d0d2d))) (q (q (w 0x1bc20c6c0ed112a 0x3a6c00f8ae700fa 0x7ac0c6882900fb 0x3b444a80e106b2) (w 0x7d441c81f30376 0xd8c03e418d8276 0x20a441c885b12b6 0x1f607080ed112a)) (q (w 0x7ae1c883990511 0x7ac4bb89d9003d 0x38447a882900fa 0x7cc0dd80ed112a) (w 0x63409d81f51072 0x3b8400f407d861e 0x7542f8839104d6 0x1f40b1839d1916)))) (q (q (q (w 0x4ec0fa88390376 0xe642d888f480fb 0x7a09dc00b0722 0x6a441c818d92ee) (w 0x225400787d515de 0x7cc08241eb81da 0x20a41cc81ea820b 0x384076889511ea)) (q (w 0x1e841d8819683d7 0x7ce0b180f103e6 0x2a52079c0f31a85 0x3cc0fa8ae719ea) (w 0x8dc512835903e6 0x7c7f48a07045a 0x3ce07681eb03aa 0x3c00581631fdd))) (q (q (w 0x2b9c67a86f083d7 0x350a0f9c895003e 0x363c32883051af6 0xd640f983c70ece) (w 0x38407688951052 0xda10ac00f0faa 0x1c4c13886f91a0a 0x24645d1870112b6)) (q (w 0xd7c1b18737072a 0x391c4bb8035063a 0x7c57380ad03e6 0x32c00582151926) (w 0x23d44948941117e 0x38407688951052 0x3c3ea883910b6 0x3cc4ae81eb0052))))) (q (q (q (q (w 0x14947c0403795de 0x1f201bc07d006e 0xdc4d6851b1f02 0x6a400f403781da) (w 0x191c2bd85a480fb 0x10cc62b8dbe81e7 0x68c042815083d7 0x8ac0f587e50e76)) (q (w 0x1eb43d787c70f96 0x14dc2aa855709a6 0x22fc0658c05160e 0x216c44a8eed10ee) (w 0x10cc07680371f62 0x24a417380eb12a2 0x61a0f5c91901c2 0x68c04580fd061e))) (q (q (w 0x7ac3dc873b1846 0x225477688771252 0xdc7d882e701c2 0x26dc289891901da) (w 0x23c45ed403785ce 0x69403c8767003e 0xd641ea877912e2 0x22540e7830f06a2)) (q (w 0x41c01b893701da 0x24644e0895083d7 0x38449489b700aa 0x24dc0768895039e) (w 0x23d40f9c01f006e 0x41c0f583c1078e 0x257409d8eea83d7 0x23d43b381f28277)))) (q (q (q (w 0x41c187800b0b62 0x4f20f9c1eb0722 0x7cc4208365083e 0x384007810703d6) (w 0x1a941bc410781da 0x2d9c3e484e90e1a 0x4ec2a786c11f96 0x79c47a85ff12ba)) (q (w 0x38449480cb0d86 0x3b444a81cf061e 0x32e26f8037126e 0x1ab44ae813b1e31) (w 0x46c065895b1f0a 0xc3c070892909be 0x24dc0768895039e 0x2f72065c107006e))) (q (q (w 0xa4381410789be 0x4f601487048277 0x1e320f3c0290f15 0xa451b41eb8052) (w 0x856014878e83e7 0x1bf2127c0290df1 0xa41f4426f8052 0x536014814c8513)) (q (w 0x3602151c0291411 0xa472543058052 0x84601482108667 0x2b8a1cfc0291c9d) (w 0xa474543db8052 0xf8e0148e5c87c3 0x3bd21f2c02908c1 0xa400e43e98052))))))) (q (q (q (q (q (q (w 0x4be014812e803b 0xf2a201c0290e81 0xa440443cb8052 0x10d60148cf28813) (w 0x322a014c02906fd 0x1f3c766407b80f6 0xdfe07e812301c6 0xdfc1ea8efd06c9)) (q (w 0xc340918356887f 0x117e26d8af50782 0xc1c3f48b991915 0xdc2183c0e108be) (w 0x16341a882371b4a 0x1fa41e0830d06ae 0x144c28880370b3e 0x73c0c5889488bf))) (q (q (w 0x118649b84b11e9a 0x2f6c4d887b31129 0x5043c1904312a2 0x7541b28055003e) (w 0xc1c49489190b3e 0xc1e22f8461126e 0xc1c22fc47b0be1 0xd6c1b18268860f)) (q (w 0x278c21f824b05ae 0x22545ed8391038e 0x484071801f10b6 0x24640ea8123022a) (w 0x250418380fd08be 0x67c61a41d5917e 0xc1e1e2833e84d3 0x355219fcfd91fe5)))) (q (q (q (w 0x2ec3a3443f8792 0x118e327898088bf 0x2e8a23bc64f0c19 0x238c5ae447d833e) (w 0x122637a8a5c8907 0x7c41282db0489 0x1f5c41a8076848b 0x12c6661801e891b)) (q (w 0x150a25dc0591005 0x113625d844d0462 0x83c2268fc91f25 0x226a25dcba5089a) (w 0x1502265c93d039e 0xf440b44d389b6 0xcf4289886089cb 0x2a9219ec89b1402))) (q (q (w 0x13342ec44e98d1a 0x2ddc7b68bb089fb 0x148e1b688cc8a37 0xec41d6872f1199) (w 0x16c2292cad30b62 0xdac46682a90b3e 0x218403d852506ce 0x1ee0cf81c712e6)) (q (w 0xb82154c41f11f5 0x233412b8fe90b3e 0x1d9a170cc1f065e 0xd9e691828b1cde) (w 0xd940b8816d1e49 0xb84586810d112e 0xb86567830d06ce 0x2b3c58681150551))))) (q (q (q (q (w 0xa2c06942a991f6 0x17c2069c30d1a46 0x233412b889706fe 0x34c00f8c1f065e) (w 0xd64170889b0552 0x23ec0e688fb159e 0x1bc41f0874481a7 0xc7c430821301fe)) (q (w 0x34c60d86c306de 0x84a0e6c8cb06b2 0x25c43bc83d717d2 0x7341a880fd0346) (w 0xad415788bd0282 0xf0418682250762 0x7361c88373003e 0x233419b8c1d16a9))) (q (q (w 0xaa61868b0f046e 0xaa4069832f0a45 0xd420e6c373039a 0xf041868ad301c6) (w 0x247c3658ec08553 0x9ac00f80e30152 0x2bb44a28a3d06b2 0xdcc069836906da)) (q (w 0x17c2170c1cd0552 0x225c11689850116 0x9ac154835905c2 0xc3400f81cd15da) (w 0xb863e981cd8782 0x50460d80fd0ecd 0x9fc1c48c8b0722 0x34c1b4836d119a)))) (q (q (q (w 0xc341b982e106b2 0x2b5a0e6c1cd0782 0x5c40b68f250da2 0x73444d889706ca) (w 0x22f213fc37301a6 0x38c50883b102e2 0xf041868117023a 0xda41b688cd04fe)) (q (w 0x73444d837301a6 0x26740aa821281a7 0xe3c135828b003e 0x8b4508839102e2) (w 0x139c5878ad30552 0xc340e6889b01a6 0x290450840d38782 0xf0418684e715a6))) (q (q (w 0x34c03d889b0376 0x2e9c0f0893c81c7 0x16c08688bd10c2 0xe3c1b28aa91cde) (w 0x1ec44d83c1061a 0x24f2071c0e301a6 0x271c08e88611a7e 0x21f450881d303b6)) (q (w 0x38c0af817102da 0xf04069807b1136 0x34e07e89e280f7 0xde2071c4370cb1) (w 0x216a026c377009a 0x73c0e389371346 0x70644a81c1135a 0x20a41c886bf0739)))))) (q (q (q (q (q (w 0x1e040d18b9f0282 0x72438f872312e2 0x1afc0ea41cd8a56 0x84e29588951052) (w 0x9342a6854b1331 0x1ef41ec85970542 0x10644b883230ef2 0x84c5ba81a31836)) (q (w 0x7240e6812d0256 0x93c380412d912a 0x237422584ba8393 0x73e0e78884839b) (w 0x84e03883b90339 0x151a126cdd11801 0x27b44dd427f8932 0x7a40db42a18a9e))) (q (q (w 0xc7e5448b3685c3 0x277209ac1190269 0x2c2c64943238f7a 0xb741408918865f) (w 0x16a462f436785aa 0xdde17986fe86df 0x2de1ec8127016d 0x49e16a8b6b03c9)) (q (w 0x1f220f2c0ff0275 0x1a54240437f886a 0x9bc38d433b8676 0xf8635f84ee873b) (w 0x37442944198a32 0x139e6a986de886f 0x68469e8af31165 0x23e2291cc2d06e6)))) (q (q (q (w 0x289406c45258d7e 0x84c00940d98a12 0x111c4e9401381e2 0x20fc0f1893c8427) (w 0x16545f48aba83c7 0x33dc2998a050f7a 0x24d2296c4cd20b6 0xb6c3b68533986e)) (q (w 0x14b447688330732 0x50403c8c4b03c6 0x346c00f80a70366 0x62c08f8a790376) (w 0xada0f1c09303ae 0x3434584d7090e 0xd5c55285e50272 0x62c0f18355170e))) (q (q (w 0x2c28981d714f2 0x47c053802d0126 0x4fc0eb40a78376 0x47c0dd80a70a26) (w 0x961e480250126 0x3f82049c8e30a0d 0x960dd811f004a 0x29e0638471017d)) (q (w 0x6cc1ab838318d5 0x24c12083c91446 0x103408f800b0376 0x402c0af840e817f) (w 0x6ec1e28c2d0366 0x414a063c025023e 0x147c41b415f893a 0x774415882f1062))))) (q (q (q (q (w 0x37442b801f15d2 0x402c0258079014a 0x6ec6168ac5036e 0xf240638025023e) (w 0x141c26d80550282 0x9605f811f081a 0x6ec01283c90365 0x2bbc3334025823e)) (q (w 0x944b98513014b 0x1f5c27285f2817f 0x6ec5fb80bf1256 0x24aa063cc9f004a) (w 0x31c51288910a2e 0x2242063c02512e6 0x24ac706811f914e 0x16920dbc0bb004a))) (q (q (w 0x6de0db81e38376 0x6dc4958419018d 0xabc00640c7804a 0x6de064819904ba) (w 0xbc4179813f0019 0x6ec01e80c90226 0x1f5c70685f300e6 0xbda15bc0250a26)) (q (w 0x6dc15786eb190e 0x244e3818101b6 0x324390802f0016 0x1cc0dd80c1012a) (w 0x23b204ac7d71c1a 0x235c04a41b7839e 0x312c62285bb056e 0x32428c80c70016)))) (q (q (q (w 0x6ec01e80c1012e 0x1f5c70685f300e6 0x10aa04ac0250a26 0x254063c92b014a) (w 0x144c3eb4095804a 0xade0128667039f 0x24ac178c5090985 0x25401282b7007a)) (q (w 0xb4c12e8a3c856f 0x44c28342d185a2 0xb4e01280bf1256 0x17f47088433141d) (w 0xb42fb85d50b4e 0xef4053821f00f2 0x417407a86151996 0x138c0c08055032a))) (q (q (w 0x383415b848f0376 0x3fac2388519084a 0x143431981c10966 0x1ba4004833d0fae) (w 0x2c04a85fb08de 0x44c2f9840d05a6 0x29e01280bf1256 0x29c10fc6bf17ed)) (q (w 0x16fc28c84ef0bf6 0x2fc04a892b0a1a 0x8e41a940a7804a 0x9405f892b0226) (w 0x4e420685070d16 0x2fdc0068181032a 0xcdc64786b90772 0x2c00481bb014e)))))))) (q (q (q (q (q (q (q (w 0x14642fd81131c1a 0x14342f984710b7e 0x9404a80bf1256 0x195a053c59f001b) (w 0x377c053818191c6 0x44c706800b001a 0x24ac28685bf0bf6 0x360128095017e)) (q (w 0x103428384e30551 0x16fc089800b1bbe 0x340ce81390a1a 0x17cc23881bb0bf6) (w 0x2fc4958e0d012a 0x87c06d40a7804a 0x16fc238800d014e 0x146428685f309de))) (q (q (w 0x2fc4958e0d0bf6 0x6ec0048025012a 0x13740b2853e801b 0x946b78146804b) (w 0x24ac08f8e0d001a 0x27f419e40259c1a 0x25670684dd02ca 0x51c053c4470be5)) (q (w 0x94495800d012a 0x29e053892a812b 0x47c0cb83290565 0x51c07884dd17ba) (w 0x24ac00681bb014e 0x51a053c6d71c1a 0x254053816902ca 0x960068e0d004a)))) (q (q (q (w 0x25601280a50a26 0x25421581f700ed 0x13d48194025804a 0x2e3c28480958176) (w 0x347ef88b9021e 0x29e0068fde814b 0x29c4e185130129 0x2560dd80a509aa)) (q (w 0x4d48018e432015 0x29601280950376 0x6c4046900f1165 0x29458a81d7021e) (w 0x2540dd8135001a 0x403c55b40a5804a 0x254052817302c2 0x960068025026a))) (q (q (w 0x146435f81db10f5 0x17342944095962a 0x254052c50719fe 0x39c58a810f0376) (w 0x256012817f01d2 0x3c8407480e70149 0x6ec0bf80950a32 0x31fc58a810f004a)) (q (w 0x390a04acb150376 0x6ec0eb8095001e 0x31412f8042812b 0xb2c04a40a78182) (w 0x39e0ae903a817f 0x340dd8da7087d 0x402c08781bb01ce 0x354c0ad84fa81cf))))) (q (q (q (q (w 0x3467d800d0376 0x31fa089d00b021e 0x6ec073811302ba 0x25604a80bf2016) (w 0x36205fc6bf0095 0x4104289815d00de 0x6ec6a9851301ba 0x144c819406f801a)) (q (w 0x364037864681b3 0x36628980dc80df 0x1be04a83c900dd 0x39e0dd804b0b49) (w 0x78c51281d31605 0x144c06e80e70a22 0x191c23580a681cf 0x16dc00681bb0a1e))) (q (q (w 0xbc428980e70136 0x1be0378095004a 0x2560378aef12e5 0x1bc04a85130ccd) (w 0x11c438884e2812b 0x4204dc3f308da 0x70a053c3b9076e 0x7c4a582fb04e6)) (q (w 0xdac11b8c9306a6 0x39c053894a81cf 0x24ac08a81b71c1a 0x44e006806f028e) (w 0x185461986c50db5 0x13bc26583990382 0x44c5f08012823f 0x20543f7811f01ce)))) (q (q (q (w 0x1e8c52a86bf0e1a 0x123c0dd8d4f0f52 0x9483681b71c1a 0x18cc2fd83fb1fd6) (w 0x146427787d70a1a 0x1bc04a892b022a 0x417435f80548027 0x45428c84ef0026)) (q (w 0x4e03780951256 0x26e04d80e909c5 0x194411e80fb1a69 0x2b6c00f83c7065e) (w 0x18545a1826102a6 0x137c82e81470866 0x41b43eb800d00aa 0xe640e084cb099a))) (q (q (w 0x8dc2ee40e78996 0x1a1c053867306d6 0x51c07386e90dde 0x6ec283809b09be) (w 0x146428b8e0d001a 0x14343eb86330bf6 0x45449585f308de 0x4c7f581b7004a)) (q (w 0x4e03780951256 0x24ac3eb84ad0be5 0x1da04ac06f0026 0x25425b8667020a) (w 0x12a009c06f0026 0xfe423382310832 0x143403780251462 0x2b6c64a801e80ef)))))) (q (q (q (q (q (w 0x116c21984790c26 0x5040078c9120ba 0x13bc35f8feb20da 0x14644728391036e) (w 0x1cc0ca819d0a26 0x6ec28b83f900ee 0x1434009806f004a 0x25cc03781cf01e2)) (q (w 0xbbc00f407780de 0x2d9465d409595b6 0x38340dd8b85033a 0x8c405f409b8fae) (w 0x145c009809b064a 0x19c28c84ef004a 0x38340068077028e 0x26e03785130fae))) (q (q (w 0x417430982d50611 0x12c4dc84790216 0x2d947f5801f0d7e 0x88c02e805b011e) (w 0x41b40db801300f2 0x143428b83f9004a 0x51c033851909de 0x1f5c706800d00ee)) (q (w 0x18e205fc06f0a26 0x11e42198613012a 0xfc4030905d0282 0x19c836804b00aa) (w 0x1afc7f587d71c1a 0x4cc09b82af014e 0x118c06080c5007e 0x19c04d8391017e)))) (q (q (q (w 0x6dc0a383f909de 0x145c28c8e0d0fae 0x6ec03b85130a1a 0x4c0378025001a) (w 0x3c7a009c06f018e 0x51c020842500ba 0x211459881091122 0x6ec0b584db09a6)) (q (w 0x1f5c706892b001a 0x3c408340258026 0x340a3884302c6 0x186706892b0026) (w 0x26e2037c5f31255 0x184148806f0892 0x11e42f9406f8026 0x3403282230096))) (q (q (w 0x19c0b38025001e 0x24ac0098e0d00c2 0xb7435140778fae 0x118431c8077091e) (w 0x7c037905d20da 0xec47f580790f2e 0x12c5c283b50996 0x3c00680650446)) (q (w 0x1840338167004a 0x1de70680130fae 0x1dc31982f30191 0xeb407b8011007e) (w 0x12c5c283030762 0x340dd80650446 0x59c00780251256 0x383403080670026))))) (q (q (q (q (w 0xeb40c940658fae 0x1bec265407781ea 0x22c1c883b504c2 0x12c2198e25170a) (w 0x28e407b84b31fd6 0xb54179848f08c2 0x4401f8a9b0182 0xa14145805b003e)) (q (w 0x4174012906d04d6 0x1f5c033807700de 0x24ac706806102ce 0x28e204ac1bb0026) (w 0x30422984b301ee 0x10041fc403f807e 0x16bc02580f7051a 0x441d881990326))) (q (q (w 0x254032805d007e 0x59c033806f00ee 0x4c0dd802500c2 0x963eb8e0d1256) (w 0x144c01284191255 0x5c46094025818e 0x940dd8013078a 0x7744f38e00807f)) (q (w 0x2c410e82190436 0x68473683c5002a 0x340dd8013004a 0x144c577840e802b) (w 0xfc00a8013004a 0x2f48208cd4802b 0xf1400a8a35060e 0x6ec00980250342)))) (q (q (q (w 0x144c2074015801a 0x560098025002a 0x43c291833f0365 0x340dd8b1503ae) (w 0x540098025078a 0x402c0f084e6801b 0x54006818b0322 0x6ec0098025078a)) (q (w 0x4e314885c801b 0x162200ac62f07f1 0x2d3c44a4025979a 0x1864928506807f) (w 0x276a032c24b0659 0x3b3400f406782f2 0x13ac0f5406f8e76 0x4ac2cb84bd024e))) (q (q (w 0x1c7c3de8b6907b2 0x269c36040778ef2 0x26e6bd8370812b 0x942053c57510e1) (w 0x176c3f840bd8b56 0x30627683f8817f 0x2482062c13b0e99 0x31c47db40c79312)) (q (w 0x31c561893c8193 0x3a607087e881cf 0x1d9a078c2d11925 0x3c2207ac297061e) (w 0x152444885990082 0x27e416140f783e2 0x3f403e40fb858a 0x1544595897b1d5e))))))) (q (q (q (q (q (q (w 0x24ec47c887b072e 0x67c70686bf125a 0xcbc078407d84d2 0x2f2078c3c7047a) (w 0x154459540bd8c86 0xf0c0018875126a 0x1d743998add1416 0x67c70684590e6e)) (q (w 0x10c40df8c008007 0xfdc29a84cd16f6 0xc2d580bd150e 0x296400f82690c86) (w 0x67c70684590e66 0x7ac09383d68007 0x2841ac83170ac2 0x2cac5be855d072e))) (q (q (w 0x2484475886f1016 0x1ef410180031246 0x25c4505875d0ef2 0x22c22c87330e6e) (w 0x383423d9001003e 0x11ca03ec07d033e 0x2ec2082c079153a 0x25541e6843307f6)) (q (w 0x1e444b141078b52 0x41465c81068213 0x41e23d83c7047a 0x88417a410b82a6) (w 0x109c570898d0d6e 0x36f2087c6230ea6 0xedc1dc83d711aa 0x2f22089c10f0722)))) (q (q (q (w 0x54c4aa8abf0d0a 0x42208fc01f11f2 0x2b743bc811f0226 0x1ccc4b88a0b14b2) (w 0x42c00f808b1d5e 0x24b449d84ef11f2 0x42603e819f0d7e 0x42e3708ad91ba1)) (q (w 0x2ab2093c48f0a5d 0x4ae2d580550682 0x1e8c00e8add0cf1 0x321c1fd8e310f52) (w 0x345c5bd85eb0b4e 0x12c2198be10dc2 0x54c47788a111e6 0x2f400f808b00fa))) (q (q (w 0x190c08486f708f6 0xfec54f4133a002 0x1b845d8848f1a2e 0x12c2198d5117c2) (w 0x1bdc23d80bd11e6 0x69439b87a50c86 0x1bfc1798836826b 0xfec1c3848f0936)) (q (w 0x1b8470185eb190e 0x270449a804b17c2 0x69439b87a5026a 0x190c05e86f70266) (w 0x22c084807d08f6 0x17ca099d001003e 0x23cc31b882b17ca 0x12c1c8811500aa))))) (q (q (q (q (w 0x23e42a78c8d0e62 0x50406381531eda 0x454398413588f6 0x23b447c88fb00aa) (w 0x4e65918962826f 0x2534430836300ed 0x4543de8b7d1646 0x4e402a812b01fa)) (q (w 0x4541b1843680ef 0x24ec49e80550eae 0x22c23d813700ee 0x23b45af88f280ef) (w 0x25547988ffc8257 0x2cd409589c1126a 0x29643ae820300ee 0x694399873712e2))) (q (q (w 0x7c0458133026a 0x1f423d819f2002 0x5da03bc00d0212 0x4ae377866b0722) (w 0x25fc1c88e4d10a1 0xfe43f285810a1a 0x4ac309862f1b0a 0x22c64385a7080a)) (q (w 0x7c13985eb16f6 0x1b8474d89271ea2 0x190c05e86f717c2 0x832095c47b0096) (w 0xcbc18789091a6a 0x2240d380fd0ece 0x8f41e38643002e 0xde40688c1a802f)))) (q (q (q (w 0x38c00b82a3049e 0x7cc1cf87850456 0x265454689ef16fa 0xf543bc878112e2) (w 0x2d5c6c78359124e 0x23ac1cc8923115a 0x5e497855f0ab6 0x21444b887791c99)) (q (w 0x22607e811514ee 0x2acc01083e306f5 0x25c44c7899514ee 0x7cc7978a290ef2) (w 0xb5c0b787c916fa 0x249c1398ab505b2 0x7c045808900aa 0x32342ad855f002e))) (q (q (w 0x11ec095892f0732 0x24b44758923115a 0x42403b892120da 0x41a00bc19f00fa) (w 0x149c51340778d7e 0x296456e811f0c46 0x7c75787331416 0x5c35f815700ee)) (q (w 0x1fd203bc52502a6 0x48c08d89e31fce 0x8f40d4810501fa 0x21ea03ec643078e) (w 0x296440a8aef0a42 0x330c3998f0d1416 0xe6403e801f1d5e 0x54c23d86bf12c6)))))) (q (q (q (q (q (w 0x3400b852500ee 0x298c56c8b0080ef 0x191c608862f15de 0x400428485710b46) (w 0x22642b86430dee 0x74403f80fd0701 0xdc4586882b065e 0xd6411e851d15de)) (q (w 0x38e32183c71af6 0xd6407187b110d1 0x3962071c8f316ae 0x38c46a8812f0822) (w 0x37cc3d487790202 0x20ac21a834705b6 0x1474577884b168a 0x7c0458efb10d2))) (q (q (w 0x12c04488fb01c6 0x23bc45088f30866 0x5c03b80eb08f6 0x41607e81a881c7) (w 0x2cd43ab836301b1 0x27044aa804b0112 0x38c800801f0116 0x1dc075847b033e)) (q (w 0x1f0451840d9802e 0x25cc26385a50afe 0x3ac06c81bb091a 0x1de00b819f00ee) (w 0x41840e3851d10a1 0x41429840d9833e 0x3f40e240e384d2 0x21441b88831065e)))) (q (q (q (w 0x25c4071851d15de 0xd646bd8cd30ef2 0x36432183c716ae 0x224497839901d6) (w 0x24b435f847b0096 0x41e03b88eb002e 0x2d447708aef1061 0x41c00f808b04e6)) (q (w 0x12c044892f0732 0x249c06c88eb08f6 0x5c49686bf01d6 0x2bc52e401780ee) (w 0x1b1c1ac82c680ef 0x25e43998a0b0692 0x3660a98399020a 0x349c6c780f50415))) (q (q (w 0x8f45ab8d350af2 0x3d61778643078e 0x2cac1e780ab12f1 0x220c78641058aa2) (w 0xedc1dc89771b7a 0x41443d810f0722 0x1afc0a9801f1276 0x12943e241078a4a)) (q (w 0x5c6c78bf3020e 0x42600b8bf2820f 0x36a087c23d19b1 0x11dc40980730172) (w 0x101c58f81852062 0x31e206dc4b90c86 0x36c0c2839105aa 0x21ec7888f0d0972))))) (q (q (q (q (w 0x24ec4aa8abf020a 0x7c2d4819f0d7e 0x43c5bd852502a6 0x36e08385a90212) (w 0x101c0c280b916c1 0x12d4321803519b2 0x43c06d8983020b 0x67c08385a90212)) (q (w 0x41e4f782bc81b7 0xe6400f89930d82 0x23e44b1815301b2 0x36c087c6bf1276) (w 0x36c25a803881b7 0x40c443940398212 0x41625a8509020a 0xe42d480db1bb6))) (q (q (w 0x374201cc19f0212 0xaf206dc6e117c2 0x21b461f85511b3e 0x2d2c47480390006) (w 0x5c488801f033e 0x166c1c881068007 0x2444247894b090a 0x41c1bb8e06820f)) (q (w 0x2d2c00186e117c2 0x20bc0258089033e 0x245c800801f1e22 0x5c01c88e9017a) (w 0x2f62f58c868007 0x4263708be11a2d 0x2d9c59684cd2055 0x4241348d4710d2)))) (q (q (q (w 0x1bdc04488ed017a 0xe457c84070c86 0x2f143f641098006 0x25c16a88b31c32) (w 0x21e424581851822 0x47e2038643163e 0x252c2fa82b5162d 0x3362095c4ab127e)) (q (w 0x25c06d81338412 0x21e4245811f1822 0xf9c044812b163e 0x14ec4db900115f2) (w 0x190c37b8407017a 0xc01c819f0113 0x2f4c64640038212 0xd8c4ea40db923e))) (q (q (w 0x245c43680dd04e6 0x24440758aef0a26 0x7c4bb882f01b6 0x247c1cc891d01b2) (w 0x5c0cf88e91696 0x29aa06dc0030072 0x228c051c0a30742 0x204c45141098476)) (q (w 0xbd208fc4b90572 0x13a41a98f07161a 0x21e45328b611ee6 0x12d40828513030a) (w 0x10d43e486c111da 0x42400f811f1056 0x190c0cf8407136e 0xf9c47d88a111de))))))))) (q (q (q (q (q (q (q (q (w 0xe01c800301b6 0x8ec1e680a3041d 0x1e427e8bd08147 0x122c1f683f30862) (w 0x4262038b1f142a 0x3f45ba8cb10859 0x12e449f84d716ba 0x190c0cf8109091e)) (q (w 0x13a41a9411f82a6 0xbd40568f73161a 0x21e47928f070172 0x4142898857030a) (w 0xf9c32184b5006a 0x2e657c89b7080e 0x26dc051801f023e 0x36c1f3819f080e))) (q (q (w 0xc44001c0030072 0x243c475819f0112 0x28a01cc0170006 0xf9c051c407136e) (w 0x2f8a06dc90f0622 0x1e44578ab50572 0x41600f848b10f2 0x12e42cd837f1061)) (q (w 0x2e44908105091e 0x190c0cf8407136e 0x9cc00f8923115a 0xf9c49380db003e) (w 0xe449783990622 0xc4758017121e 0x8cc5354003801a 0xf1c064401781e2)))) (q (q (q (w 0xe46c785a88073 0x3abc7a98f808193 0x36e5f980c9003e 0x255424c82dd20a5) (w 0x2fcc04586bf1f02 0x36c3248651003e 0xc29283111e42 0x39a4209825281b7)) (q (w 0x1bc41ca83931506 0x1274530889f0e6e 0x11cc41e89bb05ca 0x7a082c8c702a6) (w 0x1de44b88eaf01c6 0x2bbc43d83970ec6 0x2fcc35f895b020a 0xc4406d80030a4a))) (q (q (w 0x2d60fa80b481b7 0x129c071c079169d 0x41649d883d1502 0x276327809d002d) (w 0x165c19a854b07c9 0x7425187c90ff2 0x3dca08fc2dd169e 0x4ae4788af1089e)) (q (w 0x1de408f83930ec5 0x3884378897104da 0xb7409580791376 0x17e4082809d003e) (w 0x54c08785a90dae 0x24b449d84071f76 0x1afc7c08949118e 0x149406d864f0006))))) (q (q (q (q (w 0x4160958fba813b 0x3eec50c8d1f0b51 0x274087c6bf080e 0x27600680db0006) (w 0x11d441c807f007d 0xfe49b8919033e 0xf1c649832f0135 0x25444e0801f0ca2)) (q (w 0x25407e895d07ba 0x67c42d8363025a 0x24dc49488f5013a 0x83a04ac00312b6) (w 0x99404dc4e9011e 0x8f4649876701e2 0x25444e0801f0ca2 0xfc04a811500aa))) (q (q (w 0x32c49488f51232 0xfe04e80031052 0x3ac4a889c120ed 0x246447a8929007e) (w 0x41da01fc09d0006 0x23b424c80959fb6 0x25e206dc8e911f2 0x1944078411f9ea6)) (q (w 0x2e8400f80790257 0x4b60a984331382 0x255209ac0f1003d 0x47c07e812d00aa) (w 0x4de48e893b0932 0xd8c02a8115086d 0x7c4e089af126a 0x25c43bc811f1d36)))) (q (q (q (w 0x47e06d813712f2 0x83437982b11a69 0xc3c344886509d2 0x255c1c882651af6) (w 0x6a4649832f0ece 0x19441e3823d01b2 0x12647ed812d003e 0x26a09cc05502a6)) (q (w 0x1d9c0788265061e 0x7c328823d1926 0x4e449a8b9d1382 0x67c08f80fd00aa) (w 0x36c09b804b02a6 0x85c2a581ea8137 0x128c1b08597023f 0x7c7ed89af093e))) (q (q (w 0x1d8c1ca83931d36 0x22a448987790f7a 0xc0409d87648273 0x20c5e4821101a2) (w 0x245c095801f05ba 0x1e400d80fd00aa 0x25c44ca89bb12f2 0x26c45489110272)) (q (w 0x25204dc0db026e 0x26c49689210d2a 0x26e6c7801e812b 0xfc04e80030129) (w 0x3465778268812b 0xb7453985131689 0x67c74d801f1e92 0xdc206dc095007e)))))) (q (q (q (q (q (w 0x324c1978d7b0a26 0x106a09bc651078e 0xfec415850701a2 0x1ee423f8e31093a) (w 0x3d2416e801d0f52 0x36c07e8137003e 0x23bc45088f30866 0x254075803f033e)) (q (w 0x234c43a40d1813a 0xe5c7bd848f10b2 0x2e347108fe506c6 0x22c4d78e3512aa) (w 0x3a6c00f89c105ba 0x1cdc4b88a830ef2 0x27404a80eb007e 0x3f409540db81a2))) (q (q (w 0x25e400f813980f2 0x34406d8eaf1376 0x36e788801e81a3 0x247c05a8e9b105e) (w 0x51e1c88399187e 0x3f41398137003d 0x25c44ca897906f6 0x245c0a387630ef2)) (q (w 0x67c06888e91696 0x27404a80eb007e 0x340c05a883081a3 0xe6413486c9125e) (w 0x274436587f90722 0x22c139801d156a 0x249c74d801f05ba 0x248c48788eb125a)))) (q (q (q (w 0x3ac01f80d1115a 0x18201fc09d012a 0x8145ba807901fa 0x28c084801f091e) (w 0x101c1c285ab12a2 0x193c47a8829126e 0x20ac04b88a280c3 0x123c253848b10f2)) (q (w 0x16ac051801f1fb6 0x23b420389b7070a 0x208204ac64f11f2 0xdd419a826b0c26) (w 0x1d8c4d783950726 0x25c4541875d0ef2 0x3de2068c2dd0e6e 0x193c04e80030b56))) (q (q (w 0xdd44d74137807e 0x28c00f8abf05ba 0x1de43b183950726 0x252439b89710eba) (w 0x2ac4de4147918e 0x25449d814712f6 0xc04e803f00c2 0x21c2055c137033e)) (q (w 0xe5c21780570336 0x31e457882bf0722 0x81413984f700f2 0x17ec21689350966) (w 0x7c24782dd1fb6 0x101c4db80a30212 0x2540a981370156 0x274001819f00c2))))) (q (q (q (q (w 0x7a02bc03f0c9e 0xd40518079040a 0x18607588f512a2 0x29cc11680fd0cc1) (w 0x7c5a2875905ba 0xd4051851300f2 0x36c41e409581d6 0x258c43d80b51bb6)) (q (w 0x2ae1c88399072e 0x1e407e812b157d 0x26ec4bc80b586f6 0x1d8c3bc8971132a) (w 0x2ae0a989550156 0x37416e83630de1 0x28c2898079003e 0x2540a980ab006a))) (q (q (w 0xc02b80eb00c2 0x22ba02bc03f013a 0x21e42458831012e 0x7c7ed848f094e) (w 0x28543f28cea80c3 0x142403c8617003a 0x9cc0308921006a 0x249c051801f05ba)) (q (w 0x26dc1c285a70b56 0x23ac4968929080e 0x67c02b88ad1246 0xfc327809d0006) (w 0x1f40c64003801a 0x7a01fc145072e 0x10143e48a69086a 0x152444885990bd2)))) (q (q (q (w 0x96c0a0880680af 0x21ec02b8d710fea 0x126c2a384dd007e 0x231c47c893b08e6) (w 0x1afc5f98f0d1292 0xf1c03b812a807f 0xfc0014057847a 0x15243b9860e807f)) (q (w 0x2cc02d8d7108a2 0xd6c383840880c3 0x3a842b7863280ef 0x36f404ac1f100e2) (w 0x217c39c803b062a 0xe64669806100ee 0x44c16c82d712c6 0x1d743bc87bd1e02))) (q (q (w 0x1ccc39b8971102a 0x7c46389490c92 0xfbc4b240978282 0x27da04ec5750c46) (w 0xd7c1ad822f16d6 0x1e044f784088147 0x4ec3a580a319a6 0xe64080815104de)) (q (w 0x206c4f780f68147 0x2cc02880611ae2 0x274c22285f280a3 0x2546de813f0082) (w 0x844fb82d500a2 0x217c1ce803b03e2 0x2744b183990146 0x96c04b81a701fa))))))) (q (q (q (q (q (q (w 0x5140a7814b10f6 0x2fcc324819f0282 0x400400f88c71292 0xff45d840418d7e) (w 0x1e7c09d81eb087a 0xbfc2ae856104e2 0x2cac1bd83d716d6 0x282c1cb839b0142)) (q (w 0x6944b887790e66 0xbf403b873880a3 0x334c1bc82d905ae 0x44c4b18399171a) (w 0x1de43de805110f6 0x69439989711416 0x2fcc2fc852b0082 0x400400f88c71292))) (q (q (w 0x400400f808b0d7e 0x1afc5f988f91276 0x274a01fc03f0006 0x1fd2020cd71031e) (w 0x150412d805189ba 0x32400f40619ae2 0x1840a081a50116 0x21ec2ba832312e2)) (q (w 0x1864ad8649072e 0x256c03089f10ec5 0x149401f80030d7e 0x10542eb406197e6) (w 0x27dc2ed87a9045a 0xb741cc8c03003a 0x231c4ad89630932 0x7c35f808b1292)))) (q (q (q (w 0xfc32486f7078e 0x3c845f980610a4a 0x19241a68002807f 0x16ac26d83de80c3) (w 0xfc030c00300c2 0x286c5638bac807f 0xf4c1ff834b18fa 0x2562d5864900aa)) (q (w 0x25e01f84210005 0x27ec03c848f19b9 0x101c0828a150a2e 0xc49d844b063e) (w 0x38a04bc097007e 0x1afc04b409d891e 0x138464886ba812f 0x26e43298bbf0416))) (q (q (w 0x112c22680970b56 0xa4a01fc003007e 0x1e4c52388050632 0x191c2a184550982) (w 0x192405d80ef0a12 0x111450c4097a002 0x1de40458e748143 0xe640d48763003e)) (q (w 0x14f44b181410a02 0x256c05d845f0a86 0x247447c80a1012e 0x18435f8003007e) (w 0x15944998afa80c3 0x12d408788b4812f 0x73425d84af0816 0x1924030844b012e))))) (q (q (q (q (w 0xfe0068003007e 0x1862d48c5f0ad9 0x19ec03e8abf0ed5 0x258c43d8125028a) (w 0x29b403ec19f0d7e 0xfc001852500c2 0xf3483940618a92 0x21ec2028b2b079e)) (q (w 0x25e35f8bf31276 0x12642b68adf12c5 0x25c49d895510f6 0x149435f8bf31f02) (w 0x152401f85a900c2 0xfc1b740618006 0xf6c1e6801e812f 0x24ec4aa8963080a))) (q (q (w 0x16a435f8f811292 0x15d444880970a4a 0xf8401f800300c2 0x13540014061833e) (w 0x25c62f83f8812f 0x16a40018a2d167a 0x77c49d4097807e 0x25c53686bf00fa)) (q (w 0x1f6030803f0a4a 0x5a42a0821304f1 0x2862828c50812f 0x1445528f8b0a81) (w 0x1dc6694051812e 0x142055c7790f7a 0x16a432186bf101a 0x29ac0318ab880a3)))) (q (q (q (w 0x14403e40b3878e 0x317c001803f00c2 0x2cf2028c03f0b52 0x2d4a030ca2d04f2) (w 0x25c44ca83cf016a 0x5141cb87630ef2 0x194401c407d91f2 0xc8c4c782c08073)) (q (w 0x256c55f808b05ba 0x2d600f891d1276 0xfc2d480390d7e 0x3f45a9405180a2) (w 0x5142b181a91656 0x3402840c98732 0x203c19387f480a3 0xfc001844d0b52))) (q (q (w 0x3364193820881b7 0x36a06ec80f089a 0x14602880db8d7e 0x22c6408f890b41) (w 0x40045dd801f0ada 0x38e26d86430dee 0x20f4239849b0a8d 0xccc2cb40ef923a)) (q (w 0xb5c0b787c90e8a 0x22c2a38ab5092a 0x3bc07a801f157e 0x136c07189630732) (w 0x247449d88f91292 0x67c277800300a2 0x3a6c05a40ef807e 0xfc0cf84ef01de)))))) (q (q (q (q (q (w 0x3747b98b5c816b 0x2d4077c44d09b6 0x3be205ac0510006 0xc07188fb14da) (w 0x23b447480b500a2 0x1f2207bc869007e 0x1742cb8a6b00de 0x2a8c07e85491732)) (q (w 0x280c422896d09a6 0x23a429584db154a 0x23b4001805101ee 0x2e6455c406f807e) (w 0x194411e83c714d6 0x151c03c8f49003e 0x3de474819f09b6 0x7c04582dd0039))) (q (q (w 0x23d424c80f6820b 0xfc47488ed00de 0x19ba037c00300a2 0x15245fb8b3d08d2) (w 0x123c16a87bd0b2e 0x3b342a389e312e2 0x29b4800801f0116 0x136c321803f01c6)) (q (w 0x1672084c00300a2 0x342461f82cf2002 0xfc0cf8109122e 0x2ecc5fb410980de) (w 0x2ec44b884310f7a 0x6a400f808b034a 0x1bc01f80e314da 0x141c1fd896d0282)))) (q (q (q (w 0xc26d810901fa 0x18846c2410f80a2 0x1f9c686822b08ba 0x2b544f787850be6) (w 0xb5c53a884f0e7e 0xd8c1ae876f0ee2 0x27541bd8c7906c2 0x30fc0d4801f04e6)) (q (w 0x244c454891710da 0x3f44b68141021e 0x1bc05a803f0212 0x42602880030caa) (w 0x233c526820f10a9 0x2cac766410f9902 0x15244488b2701fa 0x136c55280e3021e))) (q (q (w 0x15247fe891e8227 0x44c78984d31fda 0xfc0849001003e 0x136c552806f016a) (w 0x2a4205ac0510006 0x400400f8bcd141a 0x4260cf8871028a 0x175c07e822d0e4d)) (q (w 0x9cc2f48405164e 0x43c00f8891179a 0x38c49e81092002 0x2a9405a89351222) (w 0xc01f819f09b6 0x2d6321806f00a2 0x2caa071c0f5003d 0x21dc06683cf0a92))))) (q (q (q (q (w 0x22c2a3849901c2 0xb7463c40f5833e 0x342461f891904e6 0x3d60cf80f5122e) (w 0x2934106820f07fd 0x44e26d8575119e 0x7c26d8aa501ea 0x49601f80031d36)) (q (w 0x3b347af8399123d 0x1f243df873b102a 0x224459380fd0b2e 0x2a9407a810f0a92) (w 0x49474d801f09b6 0x1bc0288003007e 0x5044b64125816a 0xb7404c89d101fa))) (q (q (w 0x41dc0cf8bcd04e6 0x2d40928935126e 0x14401f800300de 0xc02880ef001a) (w 0x21ec5068f4480a3 0x22c7708f0d03ea 0xe64800801f157e 0x1594030885712c6)) (q (w 0x2fcc2d4819f18be 0x2592030c6bf11f2 0xcd44b183ef0c26 0xe541cc83930282) (w 0x7455a89d10ff2 0x22c16e86cb144a 0x1f400f8abf10f6 0x23e4030895b0072)))) (q (q (q (w 0x1afc5f98949118e 0xfc02880030b52 0x26a458683528073 0x33459983bb0236) (w 0x44c56c86ef0a26 0x2cf45528a4d0e32 0x1862b484db09a6 0xc01c8051007e)) (q (w 0x273c1a9406f833e 0x3dcc1878cc11352 0x29340878855019a 0x2a9405d8c8109a6) (w 0xfc037807d89b6 0x67c001803900a2 0xfe030807c8073 0x36c01cc00d0071))) (q (q (w 0xe001803901de 0x2f3a01cc64104a1 0x19f436340518aa2 0x1dec4ca8a05102a) (w 0xf52030c3990ef2 0x4040f2406f9862 0x13447f6887080fb 0x29e2b480a6816b)) (q (w 0x3363db86250b71 0xe441358539003d 0x31b420e80d50942 0x34cc21284c905aa) (w 0xe6311803913ae 0x247c41f8f6d100d 0x2dc2c240d5927a 0x2e34415884b00fe)))))))) (q (q (q (q (w 0x1fe4bf873b0e2e 0x31c06c83990961 0xfd44c888ed1242 0x1fc5c688e8816f) (w 0x35405b87c912fe 0x132464d82d50a32 0xe4066848f084a 0xe600185e7033e)) (q (w 0x275c2c786b30c65 0x142c319407f8c46 0xe400180cd016f 0x311c13382c28073) (w 0x146400f81fd1a02 0x28745248ec305d2 0x11b423882d504aa 0xfcc64d8f370c5e))) (q (q (w 0x8b42f3819f0b72 0xbd206dc00312b2 0x13c1408a7b0592 0xbd41128866824b) (w 0x326c12a82c90686 0x36c37b81250992 0x25642f3864318e6 0x36e00180390b52)) (q (w 0x13c1bb8ce515fd 0x18ea095c0b70bce 0x4de5438a6d163a 0x51e48f808b0a35) (w 0x243c49383991f7d 0xe644fb415791d6 0xc4c4768bcd02b7 0x66c0a0814702ae)))) (q (q (q (w 0x397c34c8339026e 0x184c38e801f0686 0xddc57f82d505de 0x13c14087b71b82) (w 0xfec4ac822d033e 0x2bf437b85e70ba2 0x36c095864318e6 0x2dc00180390b52)) (q (w 0xd1201cc00301b6 0x1e00385ab0b7a 0x97461c87ab0be9 0x13c1408f37024a) (w 0x179c5c886430dee 0x163c212801481b7 0x5635380db1ae6 0x1dec5438a6d05d5))) (w 0xd6419886ed033a 0x36e355871d0daa 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,16644522015),(2,4427691501835755520039),(3,136905372819570),(6,33),(8,98967590600843),(9,9335174026811630264434),(10,76473745654664671981076594),(11,1071985919165587598),(12,1139547611096924190),(14,1072086298937728802744458010638),(15,1425454),(18,38884462676264129894350790796069044250),(19,109962371203209),(20,14315123814493904920648),(21,1071971074416238727),(24,136901748424839),(25,130873230411597953330577422),(26,15101190286),(27,131956496031856),(28,596754806825159971658063413279),(29,132502493798545),(31,614088989948017306906559496306),(32,71032509456153477731557530),(35,6826047434801738416142),(37,121510666289266),(38,1414163272303001611),(39,136905372598445),(40,3579078218551633723421),(42,15771811954),(43,62266542687165628726509683),(48,794795288396265130347641397279),(50,1360118426701742121),(51,1139531114798710923),(52,53199119357152700186869899),(54,136901748482199),(55,4612208495361817772064),(58,9334975841487306236045),(59,479138343840596640478122039811007288967193),(61,138551015473266),(62,14942015839136175546378),(63,9335174030111172001937),(66,10551947481160811274251),(68,626470505702746964032148619323),(73,981893580485443699),(74,15772377202),(75,990912327967809675),(76,14508844018487257410486286),(77,1925166),(78,7711383090885768241178),(79,986391134141218973),(80,7785422319897365758067),(81,93545240256104786068966667597704765575260027308064778),(82,63475173291321633893671026),(83,1139532216457232412),(84,16711803015),(85,560806111901621871709405732570926497923097),(87,927828394523099279),(89,71939720257629922648178830),(90,9335038905074483724316),(91,136905372606609),(92,614091105568197129456938369138),(93,15101305051),(94,132504440266921),(95,8596691698438226960416),(96,14161641672),(98,1328580582980009990),(99,8265123232001669980187),(100,52895116731040055376994333),(101,1080944732324888602),(102,136905372819664),(104,47690821012180783066738541858721644576),(105,5571186952628353622030),(106,623989487689438337707791056927),(107,34155991763780352463994912),(108,6456923425783503126559),(109,1544941850307827735621485624772102806789454484489341075504),(110,15168397519),(112,131956093378672),(113,9150670530334446993454),(114,131404190081138),(115,41875225666774143691723367617107591199),(116,1080984316354281584),(117,129207717544050),(118,131952066846832),(119,14698537074),(120,130853628985486),(121,139103322112160),(122,2676407964510988976102443774890892828753526815),(123,38884361234499504440742496430285127711),(124,41875550036765931051064911796199702542),(125,91282754872004453815599118),(129,91284746278112118821732358),(130,1072108666463707118485828272159),(131,42041379143970384385279411277885866010),(132,40047537142850257550111752039520534559),(133,76473450484243144698560669),(135,41875712484228992996991608041315025010),(137,9335106464016898244722),(143,16617317571327355797035062049118683170),(147,7711635292468055457824),(148,626472622134709627167352127603),(150,3042643723218830972738915113631775),(151,1022662088029581465168818470943),(152,1002817873374779577945752330262),(153,1017927325038231686),(154,130851951198254),(155,41875428505735136145264800164615675936),(156,11744239631),(157,1823976541990764550),(158,1841990940500246534),(159,6678442016945168629896),(161,1695903),(166,14942272545964605792262),(168,15089589791725851959306),(170,1974459),(173,37781108794956482624094222),(175,2292177231887023076820097089806350),(189,41875550106091179337296522289950752782),(190,9335174030110030938226),(192,981867191937851507),(193,39881059109978179613914924384286548108),(195,11946606638),(196,37783396483989134968750112),(208,102815075917971),(213,7383589410300383433029353218596896),(214,16712106153),(215,1139539912234213546),(218,8080529676185585721483),(219,1008908581716049953),(222,1135020366264647741),(228,247603725516224686323537100806),(229,9187537015030137725082),(234,131953945624688),(236,9335173996571838972018),(243,1787984033285242952),(257,166029410197518),(259,747778050270980265728945807402),(260,91819019944070),(262,98416089710726),(263,124804368777350),(266,1837523629186318408),(267,14905419600110310195234),(268,92918531571846),(269,95117554827398),(275,5718760911266417819680),(276,76472896852210410891444338),(277,23757471843),(279,161630893957126),(280,14832754890),(282,14698102931),(287,4169401053257620783118),(290,747786512751789650471989526542),(291,626471412470475264000325443616),(294,8781708636060934045864),(295,1751918947952836614),(300,1013431422797365278),(304,9298167939323516395550),(315,1139547609687883890),(317,4612122917622981722144),(318,10994736881380184383498),(319,542281209981927381692559122446),(320,136905372598448),(324,36272091640008665385730100),(327,136905304703000),(330,1053937981860438154),(333,4868357728522676066388554661232682),(334,9335106464018911838355),(335,16711639209),(336,309514329630138465305336471566),(340,103366643875954),(341,120410416005267),(357,10671595665),(368,8301890604520210350222),(369,15089945614031377539106),(371,131956495769712),(374,1121528812326477993),(376,15101206673),(380,131953543487632),(386,282282669936616426020131954722),(387,1013412731167154326),(390,12550824050),(391,12013690994),(400,14020966716625668972576),(401,1855545175393820704),(405,927837191421534355),(407,12148138134),(409,14942425704640249831496),(410,7464223873909382364845528995692578),(413,6774919089568719059797132448415758),(418,15772254322),(434,102814673191026),(435,9187415410684782321711),(442,6125535305539773151177804836323362),(443,132505111175313),(446,3854029224538993017059935122571278),(451,12322785372643577421855),(463,15053106169082507141192),(466,1139547608681250930),(469,63145672574335193950828466196945133666),(479,1135011021960085660),(485,279804675603033005058632851490),(486,15168225455),(487,10551803340134145040398),(488,136904030511261),(493,309519165923802827065821356064),(500,15052993577442286829597),(501,15168036999),(508,14228750536),(511,124259512238194),(513,15053052125886106181711),(516,123323420671525002857275424),(523,9335151492319476555933),(527,124807120339058),(529,1032479775902164654429017956383),(531,1139543212648005808),(532,435805674616520401644369838214),(538,130869909533786226404089873),(539,10201333784),(540,7343049349592778218679346689310730),(541,57491484122092335728539755907505143818),(543,87420973432966),(545,309519165923789312967666040849),(550,14698537099),(555,136904969937099),(556,86446239720617418101612558),(561,116562125717646),(570,1080987069696835665),(574,594273483849566670856806195226),(577,981898528287768691),(580,8818381428033389215859),(605,71939757227697407822217350),(607,72845344589573134576918664),(609,123709286916241),(610,132504641470609),(617,120960977158258),(620,102266326540403),(621,14698569842),(623,14161174642),(624,120410684416114),(628,124806583345266),(632,1103501769634365555),(636,8634058098081557733406),(654,132506251927705),(656,940939013525403965817992208413),(665,123158053863520),(675,542281209391555010140188172302),(681,136904365957321),(691,1058469622188712090),(694,139103053766856),(702,8892168412026620747834),(707,554653358480336185025299095566),(719,12550463602),(720,42041298039091981039655947453574930446),(724,15705333875),(725,15772442738),(726,12987503185538090393632),(728,846779544820039794),(730,981871590654828571),(732,2040012),(740,136903090847889),(748,27506087995559712257204238),(751,9298240005718076661856),(752,124259511984242),(753,1139513521337524363),(760,12550291534),(761,1671321),(767,1139547609016713330),(768,4169432579003828789280),(771,1080977165501472815),(772,16711958697),(773,9335174027361251868786),(781,139104932814962),(783,106390084321065885076029457),(787,1085496716369961130),(790,1657386792527716369),(792,76473745654672369435123826),(793,132505379938449),(795,37782879903088132489469969),(798,1013396787845799966),(799,76171182144862932320731270),(803,1843404),(806,9335174029561348718773),(816,1080977721163694194),(824,136901748523174),(826,991347),(835,134705409843314),(838,124808731189362),(840,134155586650226),(841,134154512908402),(842,8855419053355559501905),(845,238056951914528),(851,139104933027954),(852,136905641074802),(854,139102516559986),(864,1585335794821455904),(871,123705729630353),(880,1139543211641249949),(882,176478126473247),(888,2066251526631850197006),(899,15089887040847405711394),(900,34156139337725794039750688),(901,3514655),(906,1945617167941230624),(908,130306826453197),(914,8781636583966265974926),(916,13577366650333239713809),(917,3318043),(922,70729171056983362579579052),(925,3547423),(926,9335169517714377228403),(927,14647165183078376472610),(929,26307657842),(932,3186983),(935,3350823),(936,3219755),(938,75264524164657480039096352),(940,4169216388078565064718),(941,986391134678106271),(942,3481903),(944,3547439),(945,175929444237344),(958,9335133469124001595504),(964,27381399666),(972,3219811),(973,76473745650166570851860680),(979,9298280541963685699792),(987,136905372827856),(989,41875550224929795667250472380984057888),(992,138554640253129),(998,711649014735487006),(1002,131951529902192),(1007,1695790),(1012,1080944184179867760),(1016,4169432588351288238112),(1017,1661890388665163808),(1021,5131994385304989229477482086006798),(1022,76171219038350535755956427),(1023,7637807817866465165447),(1024,1053922586415644778),(1026,8781713153402778771571),(1030,15973761159),(1034,3416445),(1036,8855364976076176875535),(1039,12349341855),(1043,623997044324505297010300420268),(1044,8855419042361449373723),(1056,1080966175620202557),(1067,132506252443808),(1070,1139547610761887858),(1084,71938761044959085263569035),(1088,1441184320109936669),(1096,121510733349021),(1099,102815478497394),(1105,837749804301860922),(1109,927821796849270862),(1113,1008886590141939808),(1115,70730241049206080897663123),(1116,120410617364630),(1117,109412398870107956041179215),(1120,70729171052474814881284234),(1121,139103053611165),(1122,8634026590483600752787),(1124,4169432588351288246304),(1133,9335174025161289031864),(1136,6774948801943641015287354764525582),(1137,119860928594035),(1162,1139531116342476954),(1165,12322933991431280402446),(1173,123155906756641),(1180,37783211944481457986469920),(1185,102816351092904),(1187,842266600082219162),(1193,13577366650333239574575),(1196,136905372745894),(1199,136905372377202),(1200,842266600082219147),(1203,13429788191944845393964),(1204,1945599024791339022),(1206,120406859235442),(1208,3383583),(1212,10551947470165694996502),(1214,6420237140058287759494),(1215,3547457),(1223,3383599),(1224,193520556703775),(1225,2535585955985303143781221217329166),(1226,3383611),(1227,8855148803293056737310),(1228,594245071879327059109264850984),(1229,37782510941179011878223904),(1230,2213825487468602114080),(1232,129362073137086264737267738),(1234,98967590625448),(1239,1441214006924009504),(1240,8855419025868775497821),(1242,1080949679992578107),(1243,13892739186),(1245,10551947470165694996494),(1247,11142315338119512449038),(1248,282282671080404632231871774751),(1253,10671571086),(1256,14508844018487257410519054),(1259,1139543212648366288),(1262,1585329197751590944),(1263,15571108015),(1265,2213825479221526577166),(1268,855771900802187417),(1271,3514721),(1274,3579082725449796026397),(1275,2213825487468333629454),(1279,1932159145617358880),(1281,707150362641645626),(1282,3383643),(1283,12550865043),(1285,3416379),(1297,102265252798579),(1298,15101304989),(1305,1121500772766523542),(1311,102815008645234),(1313,1139534414742806685),(1314,855766402371502214),(1316,98967590600871),(1317,15571108047),(1318,1053963273782313099),(1322,3383631),(1323,1058460275534569670),(1325,1135044010932404336),(1326,7010600508809853157491),(1330,589322330480304826479157575814),(1332,15570878639),(1333,11745443982),(1334,138550948626493),(1335,101165741260938),(1336,1139547609687875765),(1338,14315123789751940145186),(1339,708167596529302768272017711126),(1342,9335137985368885264541),(1343,1139547610090528882),(1345,3481969),(1346,4169450593402606714912),(1347,1135030266030686301),(1348,136354475909272),(1350,3383659),(1351,114363102011527),(1353,1441182670238515217),(1355,129758143275051),(1362,1720455),(1364,855786745954214042),(1365,8265123215508995792923),(1366,9298276030114432434290),(1367,136350045986846),(1368,1302574),(1370,2213825487468602064910),(1371,8265127720761850642528),(1376,1058466322848104590),(1379,1071985919098314891),(1380,1139547607271809138),(1382,1139543212648317098),(1384,4169450606595873783822),(1387,134155586723954),(1394,27808651527870649867649038),(1396,131951059410991),(1397,14020088508102268911676),(1399,15100780689),(1406,136905372704968),(1407,1121528810447405224),(1408,851282596235452572),(1412,38884462676264130927647717288361721888),(1414,136351858401432),(1415,102816686588018),(1416,542278794823679445675146977338),(1421,12987516721075648200734),(1422,436899745416740896),(1424,1139539913039519898),(1425,37783138157505163081015310),(1426,4169401053256681381920),(1431,436899195593818141),(1439,1441220603993653277),(1443,13356005721448725102666),(1444,41875550200192758055287337251053502480),(1445,8043708259925788049435),(1447,3579028655864109285390),(1450,1949883),(1454,14094557334),(1456,589322330480304826479761670288),(1459,3579082731498653351962),(1460,1441184319908610073),(1461,14905419600110645796898),(1462,1053962173398212751),(1463,1139547610761625714),(1466,3579028655864109285398),(1469,16175087785),(1470,1585320400450560032),(1471,134154512982130),(1473,136901949800601),(1478,1441220604195110944),(1481,4868332964279510065767543539580960),(1485,1116979579207491614),(1488,24181431311140196295327758),(1490,120960977551507),(1492,13577312604388260962351),(1493,1139547609687761010),(1495,130857454813395),(1497,193528878342176),(1499,136904365744242),(1500,2176931996571732779034),(1507,3579082699059637731342),(1508,94904624852840169098043423),(1510,8265069173412978876431),(1513,9298140911124588765262),(1517,8855364983772758269967),(1520,1139531664151781490),(1523,11585037196439035723823),(1527,76171219038350535755956428),(1529,136353267212366),(1530,7464550728467797728579036809797680),(1531,120960977551474),(1532,15089999657227509891106),(1533,9335124487215729164461),(1535,70427603630808318149271692),(1536,8781708649256550039720),(1537,37783101295536165739692064),(1539,1288112508703596558),(1541,139102986313901),(1543,11677868081),(1546,990912328639144093),(1547,8855274878243026100282),(1548,1116997173138366494),(1551,8633923006042031358066),(1552,76171182144862937690120394),(1557,1974431),(1561,13577366650333239771216),(1563,1925310),(1564,15973556390),(1565,120960977551387),(1566,1022604971449958754996294475818),(1567,927827290380279867),(1569,1139544860908757149),(1571,544757697290793403921059741836),(1572,14020088509751939129436),(1576,7785381785300353859699),(1581,8634004010904221769771),(1584,1657386792527724591),(1585,139103321940141),(1588,136901949595783),(1593,136905171419337),(1596,2213875027614258954266),(1600,8634067138824910782578),(1601,127556637737075),(1602,1974318),(1603,127556637941929),(1606,4612231007314788188192),(1613,136905372573872),(1616,1441184319573041169),(1617,101165741334675),(1628,16175161534),(1630,1949855),(1631,1925279),(1634,194071386095648),(1636,102815478497427),(1638,264946674421302480245042307089),(1640,6825511497648914481166),(1643,136905574121529),(1644,15168299174),(1645,4169450606596746240032),(1647,101166211055667),(1650,139104932921525),(1652,1139531665762648237),(1655,6973085458485666381838),(1656,1139531115805270173),(1660,100949475383917387656323089),(1664,927828394320977935),(1665,13577312602188029493265),(1668,7600896314770914394139),(1669,8855274911783164182555),(1671,16712081615),(1672,16712081584),(1673,1657386792527921199),(1680,810742502202261534),(1685,1139534415481356442),(1686,9298280541960665514164),(1688,136904432885932),(1689,1139543212648366256),(1690,8781505959783715618955),(1693,8855491084563197567006),(1696,76473450479738993235148974),(1702,11143157505202449629224),(1703,12322906976431257542726),(1706,855771350173827206),(1707,87420973490319),(1708,1585320400450224145),(1711,129208187142310),(1716,12349472943),(1717,8892141388779454971934),(1718,1139544861982810317),(1720,1058466873409249419),(1721,1008923428546789520),(1722,932325396946477086),(1723,12987016787981905813536),(1724,4543774787472882811956385713053832),(1726,8892141388778314014750),(1727,16108036281),(1731,9298140884736309698590),(1735,1925295),(1737,129203220398110),(1738,129203220455454),(1760,76171219038350535755956365),(1761,4827723574395753611402740665344144),(1765,8043708243427744768027),(1784,1360149213027319846),(1786,104465954029703),(1788,86869069873182),(1795,927840490828922958),(1800,8265123242997524987979),(1805,1008905284121591904),(1808,225322920576877649162462814222),(1810,24181431311148993462222862),(1816,12322780866295170981919),(1818,1441214007192444960),(1819,1621361843598065703),(1822,13578425000094364835885),(1824,94907687350176405386649626),(1826,12322861933837510909966),(1833,7010600518707471237235),(1834,1585329197751541792),(1854,3579078221850168655901),(1856,136905372827729),(1869,175),(1870,6862837367098044964922),(1879,86441553765684210439553055),(1885,14020088509750865256508),(1894,10551893420373096783894),(1898,6973639401789924311054),(1900,9335061411529963667552),(1904,2914855805465093472273),(1905,1116980128561315974),(1907,34156139337732942140399648),(1920,792372901218956279758641651726),(1922,96723363809133159824875552),(1925,8080601748622762098766),(1926,136349106462736),(1929,8080601732130087682126),(1931,129208186880135),(1938,124805778129034),(1939,8855491110951476633678),(1941,1080962878159519856),(1944,9298212975316300472413),(1946,71637008782007447731953696),(1947,1139547611097333965),(1948,104576031436796394391986205),(1952,32342344752912628957028366),(1953,9150639005135377129515),(1955,8855491099955487432747),(1956,7600896314764337471503),(1961,1292595221972508704),(1962,9298086840441269624910),(1963,9298239962829606887517),(1965,9298240005716868702286),(1967,940910601039015841510602686524),(1969,76473450479738993033724076),(1971,1925307),(1974,9298140900131283918875),(1984,136355548913776),(2000,120407261962387),(2001,9150512881256066572303),(2002,87971601719431),(2004,8855364983771751915550),(2010,102816350814342),(2013,136355549823183),(2014,777488611213829415970521333810),(2016,1932106369059119136),(2029,4464621025927287398432),(2031,120407194820742),(2036,12550717587),(2046,4612231007314788180000),(2048,1974447),(2051,1564718),(2058,10552217697139460145183),(2061,11585361481450796834863),(2064,2654107219478794404028812678106017750018474126),(2067,783714306764193926),(2072,1053963823471001807),(2082,1080980472493310064),(2084,954879131560116373),(2089,264946674421302480245042307086),(2103,97022716900882642953830431),(2105,95662813470735),(2107,46)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x311c1768137003d 0x7f406d8d2d15fe 0xb546e087a7009e 0xfcc3db86130502) (w 0x54003864317de 0x67c06a85190bce 0x23ca06dc003002a 0x20ac47588e90c6e)) (q (w 0x326c4bf82d5171a 0x3544c883f90f92 0x123c6b98b090f82 0x1c0cf801501b6) (w 0x2bfa003c0030072 0xe4027837712be 0x1c05b80070006 0xf1c72940078006))) (q (q (w 0x1d84101801c802b 0x1e466880148073 0x370c00b82d505f2 0x8f402b89df01fa) (w 0x56324819f078e 0x54027c5a913bd 0x210446186ee802b 0x152c57240b78722)) (q (w 0xde412586831332 0x2da405b83d507ae 0x1ccc4b88a0b0ef2 0x125475782990c56) (w 0x3cac42d8bdb0922 0x67c414891911ea 0x1a0c5e440d58d2a 0x10cc39985d91416)))) (q (q (q (w 0x23d44a88bdb1d5e 0x6aa06dc19f1232 0x1ba2092c73f0fce 0x25c431487bd1766) (w 0x20a482281a501b6 0x4ae34a84990116 0x230c20b8c431c0d 0xd9c2dc8b2f10da)) (q (w 0x123c34a812b11d2 0x142c36685ef0bda 0x4ae0018e9b003e 0xd7c1ad81250669) (w 0x1bc4541877904da 0xb7439b897113a2 0x24dc21b89bb0926 0x24c44888921018e))) (q (q (w 0x4965e688ed1162 0x67c74d801f0256 0xc28c80070d86 0x1a5406a80da8257) (w 0x93c014859681ab 0x25c44f7897901fe 0x1de43c08083010e 0x22a45a5884f0de2)) (q (w 0xb744d7891311d2 0xa60cf84990946 0xde2027cd8f009d 0x282c281813799be) (w 0x18a43998d5f016e 0x36c757823706da 0x246447a904501aa 0x1a540018ce51052))))) (q (q (q (q (w 0x2c74136811e816f 0x152c5b340d598f2 0xe543838215099e 0xa41af835b01aa) (w 0x23a44548b4b109e 0x127c25182dd1226 0x1a5405b819f0932 0x67c74d801f024a)) (q (w 0x142c09580070d86 0x2de00185190a2a 0x67c4148bdb169d 0xdd43f581aa81ab) (w 0x20c454884f02a2 0xa9401c8f490116 0x38d463085b3063a 0x35416e87f1135e))) (q (q (w 0x2a0c53b85b908ba 0x1f0c4bf87610e76 0x14640cf89910f92 0x38843148a9681ab) (w 0x16e40128ba105ba 0x24840638937179a 0x7c06a88ed1222 0x2692012c19f1d36)) (q (w 0x2dc01240db8506 0x264a012c003000e 0x23d41cc80d920e6 0x1d8a05bc49912ba) (w 0x247c5e9839900c2 0x2dc030c91911d2 0x41bc3b140b78d2a 0x24f449b839901b2)))) (q (q (q (w 0x47e47689111242 0x35a4166836901b5 0x197c61982d511e6 0xf1c32885db0bde) (w 0x1e411f40db847a 0x29a42d483fb002e 0x41432880db13be 0x16643e487c31506)) (q (w 0x23ac47d88f50a9e 0x41ca06dc8ef1142 0x2574082c2a101b2 0x4e45a741259252) (w 0x3aba095c15316ea 0x4ae095801f1ea6 0x4e61cc86e50ec5 0x36c092812b125e))) (q (q (w 0x36c030890e81b7 0xc012811f016e 0x305c4744025800e 0x2704009895080c3) (w 0x12c74d801f0b72 0xdb456440139232 0x2de5d58be103b2 0x336c01485db19ad)) (q (w 0x184c00f85190722 0x12c3058e9b04ee 0x1a5403080130d4e 0x270406889348027) (w 0x244449089371d5e 0xa647688b11262 0x7c014801301a9 0x2c8a009c6c31d36)))))) (q (q (q (q (q (w 0x257406c801f17b6 0x108c3bd4029833e 0x126448f83990ec6 0x34634a80610052) (w 0x35c00f85db13bd 0x23cc17182070b56 0x22ec19083a704fa 0x2a3440a8763010a)) (q (w 0x8ac4bf87610e76 0x1d443e487bd0f7e 0x1d0c3c485990f32 0x23ec47488f50a9e) (w 0x1b0c0cf88ef1142 0x3f45ba40858006 0x4144ab40d582a6 0x35606a8055025a))) (q (q (w 0x35e06c8c0f1335 0xa406b80d5123d 0x4e44944029810a 0x34401488eb125e) (w 0x1c0128013023e 0x2f412640078006 0x10c41fd854917f6 0x1f2472283870b32)) (q (w 0x20ac247801d0f52 0x1fc4eb8ce505aa 0x190c45088ef1a66 0x4e800801f0bce) (w 0x16e2012c51515f9 0x942a18029888a 0x3461208f16810b 0x165c2b188691406)))) (q (q (q (w 0x5040d289710f7a 0xc2f3852b010a 0xc61b801311f6 0x67c800801f1e92) (w 0x13fc2d0401391d2 0x190c63983fb0ada 0x14f424787fc81ab 0x179c32184ff0a8e)) (q (w 0x16a42e880d5004a 0x3d2406bc6430bce 0x67c2d489df003e 0x4c00185e711d2) (w 0x3dc2be8e9c81b3 0x36e4af88e91a22 0x1a9c31881ad15fd 0x36a07bc95f0c86))) (q (q (w 0x4e001801301b2 0x7406cc7c91321 0x3a6c00f8f4905ba 0x23d445088ef033e) (w 0x4e003801300c2 0x762d480d50ba1 0x1cec06c848f0199 0x50400f808b034a)) (q (w 0x35a030c0852002 0x16a44ef801f0116 0xc00385e700c2 0x119461d810680c3) (w 0x16e400f856d1e6e 0x3c4a06ad0010a2a 0x35e2f3808501a2 0x267406dc2d51a21))))) (q (q (q (q (w 0x8b400f8273020b 0x16a448b895913be 0xe643aa8f5501ae 0x1842f380d5123e) (w 0x4c0018007033e 0x35660582f680c3 0x16e436686291ad9 0x111403a847881af)) (q (w 0x14542dc856d0c52 0x41e672848f08ea 0x145459082dd2089 0x1cec0d281411e02) (w 0x36426a897f0ec2 0x22c00981070a8e 0xc0038e9b003e 0x41e001800701ae))) (q (q (w 0x1ac08fc1fb17fd 0x203406a87e9012e 0x496070856d1d36 0x25c03582d5023d) (w 0x297407e87d50132 0x3d1c09286f50b8a 0x123c23a849901c2 0x3a6c00f808b0a32)) (q (w 0x15b43cd85a90c12 0x47e001819f0bda 0x164029842908f9 0x25c2a18d0b03f6) (w 0x67c7a387e9088e 0x203406a87f1024b 0x1e6c3048e9b003e 0x1c26e80030ada)))) (q (q (q (w 0x17142808a5c81ab 0x151c26e80d50dea 0x14642ed85ed023e 0x1c74d801f0116) (w 0xc03081070b52 0x1fa427f8a4c81ab 0x31cc40685d10ada 0x342c5e3411f81c2)) (q (w 0xee40fd81828257 0x1e6c03a86350dde 0x123c23a84991e56 0x494091837c80eb) (w 0x1bbc1dc8b011a16 0x3cac08f86350dea 0x3394304801f1e8e 0x3a6c28a856d0f36))) (q (q (w 0x28208fc003033e 0x2922091c6f50b9e 0x48c2ea822d0ff6 0x137408f82dd175e) (w 0x15b43cd80750a8e 0x182406a8ce50a2a 0x146404581070b52 0x1c0cf8e9b003e)) (q (w 0x1d603080130006 0x3562a4889102f5 0x3e66858f5701f1 0x1ccc50586d3026d) (w 0x1043ea8141034a 0x67c06a80f9012e 0x296c1cc85ed0bf2 0x22c00b801e81ab))))))) (q (q (q (q (q (q (w 0x19242e180d500f2 0x2b1c610854281ab 0x354406863f08a2 0x331206ac64901c2) (w 0x15244488d7714da 0x253401c87f8820f 0x22c16e8c030cbe 0x35424c9077023f)) (q (w 0x5a06ac0030bb6 0x13644ef87e9011e 0xf446b8408f8c92 0x3e600f808b01f2) (w 0x126407087e9011e 0x3442fc819f08ea 0x3e404780148247 0x17e40cf80e10fd2))) (q (q (w 0x151a00ac00301a2 0x29a400b80a100f2 0x19241e3823d13be 0x16cc01c80d8802f) (w 0x22c047c2dd023e 0x48c00a8017003e 0x184009800301aa 0x2ca00ac00700ea)) (q (w 0x22444f1853f00f2 0x3f443b82d502d2 0x29741cc80c91a6a 0x17b40708a5b0fd2) (w 0x5e11e83c70ca2 0x1e453580b32041 0x28400b8107047e 0x8f426c83cd07f6)))) (q (q (q (w 0x17b42d48651078e 0x224409540178006 0x2f1a050c19f0a92 0x3560cf8d0b1eae) (w 0x1f5412084891019 0x28a06cc0e101d2 0x25c06c40a381fe 0x17b42d480a101aa)) (q (w 0x5c00f808b0006 0x4c0308075002a 0x126408f40a1800e 0x176c00b801f0142) (w 0x1d40308013000e 0x25c40554017802a 0x28c16c82d71d9a 0x216c1cc8045156a))) (q (q (w 0x25047a3895d01b2 0x28604585a9117e 0x23a051c0390e29 0x146404580a10932) (w 0x5c2d489df003e 0x1c0018075002a 0x321a00ac0610026 0x381c698862911b6)) (q (w 0x11442a18bfb100a 0x5e6728c370c92 0x3002014c0291749 0x22ac22880170c12) (w 0x34467286490052 0x14542b6401781ae 0x19ec7de4017802e 0x152444880758dba))))) (q (q (q (q (w 0x5040208d08811f 0xe7c25187f08083 0x3c409e86dd003e 0x3f400d867b05fe) (w 0x68c1bc80790092 0x23c02081a506f6 0x244c0cf85db0bda 0x26544b886491152)) (q (w 0x1d8c3bd88150ef2 0x6e00b891f0732 0x5c48f8515011d 0x35c47aa80748083) (w 0x34402080290c7e 0x1dec4ca88150036 0x247c1cc87630ef2 0x24640cf8649002e))) (q (q (w 0x1bbc31a8e06802f 0x1a045f3401b8c9a 0x1d8c3bc8995187a 0x15b43cd801b0722) (w 0x9cc2d486091232 0x3a6c00f8515122e 0x156c34f83ca8083 0x3d7c36d8c3317ea)) (q (w 0x277c40a8a830bb6 0x1d8c00f877b0efe 0x247c1cc83db0c2a 0x5c2d489170082) (w 0x5445489191226 0x4c003800300c2 0x1c647408546802b 0x400400f85b90116)))) (q (q (q (w 0x32400f401789b6 0x41c43b80f512ba 0x186c04a84db07a2 0x8f405940418006) (w 0x1e4045801f0ca2 0x2fdc52680e904fe 0x136c55280170082 0x5e0018515012a)) (q (w 0x2edc60084450689 0x10632485ab0c12 0x1c0098015002d 0x134c5528f12802f) (w 0x1d542a48f5509b6 0x2c72024c0f7123e 0x1862a48575187e 0x184c67285db19b5))) (q (q (w 0x9dc42e8e070722 0x7c16e80611756 0x18635381ad1d36 0xc6c115804d0871) (w 0x79c14487d10f3a 0x39542af855b0666 0x20544f78f5f0db6 0x1dec3c08995151a)) (q (w 0xe6479387630ef2 0x12448c8061123e 0x10400b89171226 0xc3618013002a) (w 0x109a009c0070a56 0x35045668f63054e 0xa46b88218802b 0x20cc2c385750216)))))) (q (q (q (q (q (w 0x1fc31180d105aa 0x40042f380151a66 0x400400f8bcd003a 0x179c3218911033e) (w 0x32e42d440158006 0x5e2f383c713be 0x189c3328d31104d 0x11445638805019a)) (q (w 0x34401488b300be 0x942f38643010a 0x9cc06d8ab4803b 0x7c5e6801d126a) (w 0x5449e8399002e 0x23b40018007033e 0x35c445940158026 0x2d443880a709ba))) (q (q (w 0x259a00bc141028a 0xcd42dc87eb08ba 0x9b41ad835f0e0e 0x34400b89d10de2) (w 0x1fe436b88b10d86 0x7c49882dd0072 0x5e06b85f91d36 0x53c0a581010391)) (q (w 0x2641ad835f072a 0x9cc5c98ab513a2 0xb744298017126a 0x3a6c00f8519179a) (w 0x24dc49888b1033e 0x196c1718402802f 0x176c34e869f1866 0x16a42ef89df0db6)))) (q (q (q (w 0x24c44588d8f126a 0x2a0c3bd88151222 0x24f41cc87630efe 0x23b40018007002e) (w 0x760098015126e 0x50443881cb1269 0xb740d283cf137e 0x263c00e801f179a)) (q (w 0xe643b1877912e2 0x5449b8017127a 0x23b40038003033e 0x224464040158026) (w 0x20cc14084c50c66 0x9cc55a8ee105aa 0x7c1cc8109179a 0x67c07b9001127a))) (q (q (w 0x5e02089351222 0x2bac218854917ed 0x2a3440a822b168e 0x1d0c3bc877b0f32) (w 0x186c49e83990ec6 0x10449a88ed0d86 0x544768017126e 0x1e00380030026)) (q (w 0x4e2cd86c10d29 0x118a00ac20f0265 0xaac00a40178a16 0xfec641401d889a) (w 0x246c11685db0083 0x23d2024c2c31a06 0x23ac41588fb0c3e 0x20ac16f8442809b))))) (q (q (q (q (w 0x145400b405f91d6 0x258c290892c80c3 0x289442b407591f2 0x21615d80b080ff) (w 0x25f2047c2bb0159 0xaec14a40958576 0x28611e801e8133 0x2d82053c2bb14c9)) (q (w 0xaec46240ab8576 0x2c66b5801e815b 0x409a059cd35003d 0xaec46040b58576) (w 0x3361f5801e8193 0x22da06ac2bb0e69 0xaec43c40d98576 0x38615d829c81b7))) (q (q (w 0xa6a078c2bb183d 0xaec19540f58576 0x3e615d824481ef 0x2e2080c32f003d) (w 0x13c00f40b98576 0x7e02b801e809f 0x18202bc04b10ad 0x1c442410780f2)) (q (w 0x1d52085c1b70213 0x8b4020411f8a9e 0x7bc17880f28083 0x18541d3833481e7) (w 0x27bc2d6885c8247 0x38d438487810c26 0x9dc79a8b6e824b 0x2224092c1250722)))) (q (q (q (w 0x5f2095c88d112a 0x8244ac412d8c36 0x1ca44184133841e 0xc5574137924e) (w 0x2a3c06d80148273 0x193c7ed848f132e 0x198200ac407112a 0x12a405580a70056)) (q (w 0x223401a86471aea 0x1afc20389b7002a 0x3ff200ac8990c9e 0x3bc044889b1b0e) (w 0x221400a88990d7e 0x2e2015c7df0006 0xac44686bf01de 0xc44c87df002a))) (q (q (w 0x13200ac143001a 0x1e404880390f92 0x1f7c47a82dd11de 0x6bc2e480948057) (w 0x1f7c2dc80610882 0x12ea01ac0150152 0x54054844b0462 0x172404740898c96)) (q (w 0x16e403084410056 0x2a43ef888511da 0xae0448035002a 0x278c1c8819914d9) (w 0x3c02c848301fa 0x8c4238808f03fa 0x16e42208a570b92 0x1464030840700f2)))))))) (q (q (q (q (q (q (q (w 0x5405487df05ba 0x264a02cc089006a 0x25744948399020e 0xd400a8059126e) (w 0x9ea02cc02b0112 0x2234445889b05ba 0x2240158059112a 0x3002015c7df006a)) (q (w 0x16ac3048bb708ae 0xae32580150056 0xac01ac5110029 0x281421d402b801a) (w 0x1de449c84a3093e 0xe644cd804502a6 0x20047988927171a 0x48a02cc93512ae))) (q (q (w 0x11340744089863a 0x1524039819a812b 0x37c2cb8391011e 0x31c3b185b9001e) (w 0x120c5ae882908b2 0x69c0a080fd003a 0x1c2c4f78779034a 0x1e407d875f131e)) (q (w 0x154c66c8017045a 0x1f7c00a80a90b52 0x10c458840178056 0x1f9440e8b471892) (w 0x1e4392882a803b 0x1aa400e8039086a 0x17fc34988fb0d32 0xc3c2f084e10b4e)))) (q (q (q (w 0x54054844d1146 0x22843ef82dd0c9e 0x5444f1401d91de 0x1e41d280450722) (w 0x16e43c4884b1146 0x1b0c28c89b700c2 0x5c00a88a10152 0x18404888a280e7)) (q (w 0x1cc47d805f136e 0x2a447988ed003a 0xb7400b802b002a 0x13842ff401d8fbe) (w 0x834348405f861e 0x2a4226805f041e 0x27406d405f8d4e 0x1ce327840700c2))) (q (q (w 0x24d4493880102a6 0x17c3ef802b0152 0xe9202fc015002e 0x1842dc807919de) (w 0xb7402f8273011f 0x5400b801d0fbe 0x22ca02fc017136e 0x11344db80918f76)) (q (w 0x2763ef80150152 0x54c7b6892307b5 0x24413980e700e6 0x54054847b00b2) (w 0x17c04e87df05ba 0x26dc0158017003a 0x20a4039401d802e 0x16600a87df089a))))) (q (q (q (q (w 0x1fa407488290195 0x5c00e893700b2 0x1bca00bc0150152 0xe4424786132062) (w 0x1e44ce88c915a2 0x37411685db0d9a 0x16a466c8a4b00c2 0x9cc44d808f05ba)) (q (w 0x223444983db05ba 0x5c442888f112a 0xd43ef802b002a 0x343c00a4017801a) (w 0x4845ae4015802e 0x560a18014802f 0x7616180410901 0xa4015cd710f99))) (q (q (w 0x1a41dd40358aea 0xa437787cd1602 0x27d438485490c26 0xd443181fb072e) (w 0x339400e80791a02 0x222424c80d701a2 0x1c08582dd111a 0x1a6c3774035802a)) (q (w 0x277431485830f92 0x39f443140418b72 0x295401a888b0082 0xb741918519131e) (w 0x222424c8fdb1132 0x1c0858895111a 0x218a01ac0150136 0x15242b180290056)))) (q (q (q (w 0x176c4f780d11aee 0x266c60187811116 0x226401a889b171a 0x223424c82dd1fb6) (w 0x42c0038889112a 0x364a015c0150136 0xae00a802b000e 0x1ad472986f50ba5)) (q (w 0x1fc412383590bb6 0x12642d4856d164a 0x2fc2ea4035845a 0xd44458d4f07f6) (w 0x263c52a8df1045a 0x226444d83230a2a 0x41dc1398fdb07b6 0x225444688930932))) (q (q (w 0x424003888f1112 0xd600a802b0b52 0x2262003c015000d 0xf6c7ed889b0256) (w 0x225444688930932 0x1c442888f1112 0x54015803520ee 0x355201acab10057)) (q (w 0x24542a184dd00ba 0x11d42cd40418ada 0x1e401987c91aae 0x288c0908fdf1396) (w 0x5416e802b0792 0x288c7ef8235006a 0x316c47440598056 0x173c65e405f802a)))))) (q (q (q (q (q (w 0xf240908a5d0126 0x17c61f8c7880c3 0x1a600a88e91b96 0x1ce65183591649) (w 0x272c03c80330e29 0x18407b806900e6 0x4841e48015186e 0xcc4b4406185ba)) (q (w 0x2a1c5368b1c80e7 0x164030408f85ba 0xca02cc02b006a 0xf2403c8d5715d2) (w 0x1647c040618242 0x2ba40ad895c8123 0x272c03c8d570082 0x3b447a83c91fbe))) (q (q (w 0x26844ff80c28137 0x26d44d8814100a6 0x2ba46ab82cb1396 0x48407683c905aa) (w 0x11d440c807280a7 0x2cbc43b409d9232 0x9c029809d0596 0x24a404983fb0a32)) (q (w 0x288c28a87e90136 0xd40908a5d045a 0xac07688f50792 0x9e0488059002a) (w 0x27dc1168c511171 0x1e4020893d0732 0xf244768ab71396 0x20403940418242)))) (q (q (q (w 0xb7448884751066 0x9cc2994053926e 0x21c4555839718f2 0x24c1fd805280b3) (w 0x10402c80f70596 0x1afc49d8a230a2a 0xf2400a88ed0242 0x9c49b82dd0056)) (q (w 0x2a947ef4027806a 0x25b2020c4db12da 0xb2c0348c3f044e 0x247402f8fdb08ea) (w 0x15416e801511d2 0x9c01580350242 0x194124860080a7 0x1d3c4c78d4d1be2))) (q (q (w 0x3f6c3c48f430646 0x48402a80530932 0xd4013802b05ba 0x106090804080a7) (w 0x1a41ed80b7123d 0x544748913122e 0x266c09b405985ba 0x1f243fc88e1009a)) (q (w 0x2d2404080330f52 0x1264092808f0596 0x10402a804b00b2 0x14c16e83c90242) (w 0x9c00a80350056 0x2ba440c9052809b 0x14443b82cb08ea 0x24a44a88f470866))))) (q (q (q (q (w 0x23d4090804100aa 0x13401380151232 0x2ee2026c0350056 0x3d416588711556) (w 0x10402a893504e6 0x14649b82dd0242 0x8b44ca901b069d 0xc144ce877906b2)) (q (w 0x14e13982dd1c6a 0x13447680510069 0x9e00a802b004e 0x3e840da8fa51dc5) (w 0x11fa015c3c903de 0x127404080330f52 0xb7400a88e91056 0x218c1cb8304806b))) (q (q (w 0x21fc31e8aef1736 0x34040af8824809b 0xb746fc888b009a 0x222435f8d95007e) (w 0x5444c8895110a 0x13683b8003004e 0xac165807510f5 0x3c347d180488057)) (q (w 0x281440a8a830056 0x1dfc4c7899514aa 0x258c5c687790ef6 0x23e400a8bf305ba) (w 0x33c443d402b8d7e 0x414c1cb8431125a 0x3e8c24e8ee11c4a 0x3cc7a189551e1a)))) (q (q (q (w 0x2fcc47c802b186e 0xb741e480150d7e 0xc3c26f80a48057 0xd40f780498d9e) (w 0x23ac07588f30866 0x5447480410242 0x32fc02640358792 0x7bc090804880a3)) (q (w 0x9c83b804d0056 0x1ba434385d48093 0xb42378d7f154a 0x290c05a881f005e) (w 0x3dc0f482e10c8e 0x10402581210792 0x26541168e4080ab 0x524040877913ee))) (q (q (w 0x20dc49383971942 0x8044ce405990ea 0x14e13982dd00a6 0x208c437849d1999) (w 0x1a402c8053072e 0x1a342ea405385ba 0xb45528d7f06ae 0xb8405a881f005e)) (q (w 0x48402980f703d2 0xf2401380150082 0xac01a80510092 0xae0269077004e) (w 0x21041cc805512b9 0x2ba440c8f47156a 0x3e0402086cf01d6 0x13401588f5006e))))))) (q (q (q (q (q (q (w 0x1444013801520ee 0x43a013c00d004e 0x32342a4826109b6 0x221444c889b0732) (w 0xae00a8003111a 0x12c5f086e11a41 0x4e46c9802b0226 0xc01d851d002a)) (q (w 0x12fc2f94035804e 0x44401e813f1afa 0xd60018027006a 0x2f201bc6bf01c5) (w 0x1b846908377024e 0x44c02584f917c2 0x3654321802b0dee 0x223444c802b8d7e))) (q (q (w 0x9c00a888900fe 0x30e4060403b8006 0xf655282411512 0xd4321807f0076) (w 0xac4444035804e 0x223444c8027002a 0xf4001803503ea 0xd40f881f50c86)) (q (w 0x13a4066402b804e 0x2c405780b3041a 0x40409a8187003e 0x9c3218015022a) (w 0x29f200fc0a1200e 0xe642f9889b07da 0x14341398ee10722 0x226401386bf1bf2)))) (q (q (q (w 0x41dc00a8889110a 0xd6001802b104a 0x36543bc898f01f1 0x340401a8b9b1526) (w 0x2264015882520ee 0x9a015c0150006 0x226400f8035806e 0xfc02b401f8006)) (q (w 0x1afc6ca8d59111a 0x9c01a81f9104a 0x27bc00a88891132 0x7c5cd88810f02) (w 0xc0158863110a 0x5044b685b4803f 0x165c38383e8806b 0x1de45be83d506ba))) (q (q (w 0x265416b82d913de 0xd41bd8c790ee2 0x3b84412863d111a 0x1afc6fc811504e6) (w 0x2224447887f1132 0x22144318397002a 0x152458d40358006 0x5042da84d3007e)) (q (w 0x27bc6fc827306f6 0x1e0435f8d95132a 0xd45cd88810ef2 0xac4318397003e) (w 0x5400188851132 0x179c0274003801a 0x1444003401f804e 0x6401340078006))))) (q (q (q (q (w 0xa46b881328057 0x412014c5e701a2 0x16a41398959045a 0xd644d83991126) (w 0x158c130802910c5 0x144444d888d0eaa 0x7c0158035004a 0x1c4428003004e)) (q (w 0x320408f888a803f 0x131c319888d09e6 0x3b844128d7d0502 0x9cc00c889b0732) (w 0x37e46c9895f190a 0x1c4428889003e 0x340018027002a 0xdcc001c0271856))) (q (q (w 0x561d78002800f 0xa00cc3ad0005 0x5d4001401f850e 0x9e0b88002804b) (w 0xa014c16d0005 0xe34001402b8712 0xde1c58002806b 0xa01dc3b50005)) (q (w 0x1c0ac403d871e 0xfe1e08002800f 0xa020c3c50005 0xc2c0014049861a) (w 0x13614280028097 0xa027c3b30005 0x2d5400140518762 0x15644b800280a7)))) (q (q (q (w 0xa02bc0ad0005 0x29fc001405994e2 0x19660a800280bf 0xa034ccc90005) (w 0x2aa400140738342 0x1fe4a1800280eb 0xa040c9470005 0x2c3c001408f95ae)) (q (w 0x26e5bf80028123 0xa04ecf0b0005 0x3d9c00140a19db2 0x29e5038002814b) (w 0xa054c59f0005 0x32400140ab8b62 0x2be0aa8002815b 0xa058cfe90005))) (q (q (w 0x178c001409f813e 0x2de06a80028167 0xa05cc0d90005 0x17c400140bd92c2) (w 0x30614f8002817f 0xa063c6710005 0xd94001406d80da 0x32e07280028193)) (q (w 0xa066c0e10005 0x3c400140d198c6 0x35e51f800281ab 0xa06cc3ab0005) (w 0xc1c00140db8eb6 0x37e20f800281bb 0xa070cfb50005 0x1df400140318062)))))) (q (q (q (q (q (w 0x1ee03d800281c7 0xa072c1d50005 0x19c00140e78552 0x6402889a48007) (w 0x38f410b4019813e 0x295400e40518fb2 0x18043bc85db131e 0x31200ec2dd135e)) (q (w 0xea45424067819e 0x7c52440c585ba 0xd5c01e8075046e 0x29a00fc03f06a2) (w 0xf608d8069008e 0x16e2023cd7f1905 0x3ae2b6807599d2 0x3be050864d1c36))) (q (q (w 0x86c036804d0055 0xfec4718aa50a0e 0x386c0778e111c62 0x277449a80a10c9a) (w 0x30401f87a90f92 0x22c16e803d0a2a 0x405401940a1a0ee 0xfc04580a10e76)) (q (w 0x6a050d07705ba 0x22ac2dc8031009e 0x21b2018c0030ada 0x15242a8801b0076) (w 0xc448785b90b2e 0xb7401c803d0f92 0x244c83b85150182 0x41dc06680308077)))) (q (q (q (w 0x6c15780108063 0x22ac0218d7900b2 0x165c552848f0a92 0x14642dc88e30b36) (w 0x30428a80311222 0x173c2834011814a 0xfc08d80570162 0x4ec07f81308037)) (q (w 0x26bc18e835f00a2 0x25fc39d8a830ec6 0x6c00887c90f86 0x20c0438031121e) (w 0x213c01d80791a02 0x28448988a91222 0x30436185190a2a 0x46052907700a6))) (q (q (w 0x1afc4a480a31275 0xc65f982dd0116 0x3caa008d0770022 0xee071864d01d6) (w 0x3ce443b88c300e9 0x24a44a889190f72 0x1bbc1568034807b 0x21dc0d288c30282)) (q (w 0x24a401e8f410e76 0x246401f85150076 0x38c3268f2b12a2 0x41dc5ed80a50182) (w 0x447c08011126e 0xb0c7e0875e8023 0x741ac80c7045a 0x7616e808b0932))))) (q (q (q (q (w 0xb744fb80890eb1 0xd645fc806e8077 0x924063869d0fb6 0xec11680051c6e) (w 0x318468984970926 0x24d449e80390ff2 0x7445889310bbe 0x7604586c305ba)) (q (w 0xf6120840d1905 0x3d542a180630179 0x36433b86d90a92 0xfc05c88ab013a) (w 0xf40098917123e 0x1fe440e8bf50bb6 0x3d6c06087c90fca 0xf648f86071222))) (q (q (w 0x9ac4f7809f0025 0xe9c04483750fee 0x1d8c4d783a3037a 0x1b0c01e897f0ec2) (w 0x247c45489130182 0x245c48890770c0e 0x440529077003a 0x1022009d0770062)) (q (w 0x412200ec9371282 0x1354074819b18d2 0x19404b801900e2 0x3cac36e85491eae) (w 0x7438383150d3e 0x25c40d281410a2a 0x250401f83d50ef2 0xb5c57480c1117e)))) (q (q (q (w 0x1f2440e907705b2 0x24a200cc95d126e 0x1c1c00c869f1d76 0x1f2440e801d17f2) (w 0x24dc4ae88bf1282 0x6683b82d905ae 0x1c13580010205 0x532000c52b013e)) (q (w 0x4494833b0046 0x1cac3a487bd14aa 0x33c5b58a75003a 0x69c0d283a317f2) (w 0x1cec59f83d51e0a 0x250400c897f0ec2 0x24dc4ae8919117e 0x683b82d90182))) (q (q (w 0x1f2439d807d034d 0x216c1ad807716d6 0x9043f480450a32 0x41ac80c7014e) (w 0x250483b82d705b2 0x24dc4ae8919117e 0x2fe41af828e8003 0x4bc3bc83d707b2)) (q (w 0x401c87c9003a 0x246445f894120ee 0x4c5ed8f8112ba 0x605290770022) (w 0xb7404580d306ad 0xe4400a8e071492 0xfc068807f016e 0x462888000800f))))))))) (q (q (q (q (q (q (w 0xfc39d8c070065 0x1a745fc86da8027 0x38dc12480050fb6 0xec68984970926) (w 0x692002c61512a6 0x844b8822f00ce 0x27dc4f1877904ea 0x4a41c883d7156a)) (q (w 0x34400382210486 0x1afc46389550116 0x144b1400785ba 0x25544638949000e) (w 0x4c35f87f9103a 0x41dc5f982dd0116 0xb9c0088001014a 0x1b428340018002))) (q (q (w 0x1b54001802b09e2 0x17142e78209009a 0x19340638d210482 0x1d8c4d7839106b2) (w 0x14c00d871512fe 0x30444a803f20ee 0x26bc13583748007 0x218c4bf8761013e)) (q (w 0x1fe413083a3074e 0x254c7738709018a 0x304001889b0c2a 0x22347d48fdb1132) (w 0x224c444888f10fe 0x444a82dd014a 0x4557851120ee 0x193c0294001815e)))) (q (q (q (w 0x38405640018002 0xe01f9077089a 0xda000c00d0001 0x1602080db1daa) (w 0xcc03082dd01d9 0x1e03c81210082 0x16c28c808103fd 0x272c05a843f011a)) (q (w 0xd643ac40118182 0x272c1a8822d00f2 0x12c076811700d2 0x11a008c0410022) (w 0x90453789cb005e 0x41dc00880090016 0x60452240118002 0xa400080410242))) (q (q (w 0x44009c027004a 0x1e400240118002 0x460068010800b 0x2fcc3e489dd1275) (w 0x664e580070d7e 0x3e04008800120ee 0xb74002401b8022 0xc04a80e11582)) (q (w 0x7a001d077089a 0x4842d488e30096 0x6c00180171f76 0x62001c0110002) (w 0x3e04020811d0ffe 0x4400090770006 0x9401481808007 0x9c0148ee3023a))))) (q (q (q (q (w 0x3400880010006 0x26401a4003815e 0x7bc04281b8800b 0x3c02080730232) (w 0x255467c892c801f 0x19d47868bf31f02 0x2bc06080070f52 0x1746ab80b31a56)) (q (w 0x3c0208121148a 0x185431640119396 0x258c48e883d12b6 0x1c3fc867512aa) (w 0xd54586807e800f 0x27dc1168b7b06ae 0x258c43d82db0752 0x144400386bf1e1a))) (q (q (w 0x37403c8d570022 0x10409089cb001e 0x400180a50b52 0x50c0004007a0ee) (w 0x159c3234007800e 0xbc00580030126 0x1c020811d0372 0xefc002400f8002)) (q (w 0x37d41ab873d161a 0x37400580090126 0x4740dc802d005e 0x1c288800f0082) (w 0x16001800120ee 0x10400281ed13d1 0x4c00680030002 0x2c9444640018002)))) (q (q (q (w 0x3f40a080c88007 0x2fc83b8ecd034a 0x2fc83b808b0002 0x4b409540058002) (w 0x2ea2003c00120ee 0x41dc69d80e50fe6 0x140406f40098002 0x4024805f0bfe)) (q (w 0xd6411680908017 0x41dc16e89af0586 0x2bc072400f8002 0x1d743bc800f0002) (w 0x14045873712e2 0x4600080bf20ee 0x2bc44a40139256 0x41dc0038c190006))) (q (q (w 0x405f8049007e 0x39a001c0131256 0x2438483590722 0x2fc83b8d3b01ca) (w 0x1ec44680af0002 0x24ac00180130002 0x29341074003814a 0x2ec26d83ff0172)) (q (w 0x3a003c00120ee 0x1cdc4b8875d0ef2 0x2fc83b80050116 0x2db423c40058002) (w 0x1ac04d80c30dc6 0x97426186470a02 0x154048882504c6 0x222c11b8a5519f2)))))) (q (q (q (q (w 0x1f3469082590ef2 0x2a400a89af000e 0x2c06580d51832 0xfc37b80d10d5a) (w 0x1444980bf0092 0x3400080af01ca 0x2ac4314007a0ee 0x6241c883a90152)) (q (w 0x1ec30a85111132 0xb740028893000e 0x41dc00680af01ca 0xe00180a50002) (w 0x95c1144005997e 0x1541a880291e4a 0x41dc06b8121015a 0x402480030082))) (q (q (w 0x1b445564005800a 0xd440148f25011e 0x35c09080ad00aa 0x4024804120ee) (w 0xe0018005014a 0x4001847b017d 0x12401f8b830007 0x3ea47ed40058002)) (q (w 0x11ec44c80af112a 0x1483b8001017e 0x160068011111a 0x1600285130005) (w 0x9c01482411dc5 0x43402a80c91466 0x400280410092 0x6)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h32 h59 h91 h96 h97 h107 h108 h111 h115 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3850,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 (R u1 Z833 1) 18),(R u107 Z1777 107),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z310,Z3962,Z310,Z310⟩,Z1052,(R (R Z1983 u47 47) u55 55),(R u59 Z2927 59)⟩,⟨⟨Z517,Z4085,Z517,Z517⟩,(R Z1259 u27 27),(R u108 (R u107 Z2200 107) 108),Z3323⟩,⟨Z670,Z1478,Z2374,Z3618⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3895,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z907 82),(R u98 Z1828 98),Z2779⟩,⟨⟨Z341,Z3985,Z341,Z341⟩,(R u18 Z1087 18),Z2026,Z2977⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4124,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,(R u18 Z1303 18),(R u108 Z2266 108),Z3434⟩,⟨Z726,(R u32 Z1512 32),Z2476,Z3680⟩⟩,⟨⟨⟨Z185,Z3918,Z185,Z185⟩,(R u115 (R u91 Z963 91) 115),Z1881,(R u127 Z2834 127)⟩,⟨⟨Z401,Z4010,Z401,Z401⟩,(R (R Z1153 u31 31) u55 55),Z2054,(R u59 (R (R (R Z3042 u27 27) u43 43) u51 51) 59)⟩,⟨⟨Z618,Z4145,Z618,Z618⟩,(R u91 Z1370 91),(R (R Z2325 u111 111) u125 125),Z3491⟩,⟨(R u32 Z780 32),(R u127 (R u91 Z1592 91) 127),(R u115 Z2623 115),Z3760⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3939,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1009 82),(R u34 Z1922 34),Z2891⟩,⟨⟨(R u65 Z443 65),Z4031,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1197 32),Z2109,Z3220⟩,⟨⟨Z648,Z4166,Z648,Z648⟩,(R u32 Z1412 32),Z2344,Z3543⟩,⟨(R u32 Z796 32),(R u34 (R u1 Z1669 1) 34),Z2666,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3857,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 (R u65 Z859 65) 82),(R u107 Z1790 107),Z2739⟩,⟨⟨Z318,Z3969,Z318,Z318⟩,Z1059,(R Z2008 u111 111),Z2947⟩,⟨⟨(R u107 Z542 107),Z4097,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1268,(R u108 (R u107 Z2250 107) 108),Z3335⟩,⟨Z700,(R Z1495 u125 125),Z2378,Z3633⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3900,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z914 82),(R u98 Z1838 98),Z2787⟩,⟨⟨Z345,Z3993,Z345,Z345⟩,(R u82 Z1107 82),Z2039,Z2994⟩,⟨⟨(R Z587 u44 44),Z4129,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u82 Z1319 82),(R u108 Z2275 108),Z3446⟩,⟨Z751,(R u32 Z1516 32),(R Z2512 u51 51),Z3688⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3922,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z974 18),Z1888,(R u127 (R u115 Z2843 115) 127)⟩,⟨⟨Z405,Z4014,Z405,Z405⟩,Z1160,Z2059,(R u59 Z3080 59)⟩,⟨⟨Z628,Z4149,Z628,Z628⟩,(R u91 Z1379 91),Z2329,Z3498⟩,⟨Z784,(R u127 (R u91 Z1598 91) 127),(R u115 Z2632 115),Z3764⟩⟩,⟨⟨⟨Z276,Z3945,Z276,Z276⟩,Z1021,(R u98 Z1937 98),(R Z2906 u128 128)⟩,⟨⟨(R u65 Z450 65),Z4053,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1212,(R u34 Z2125 34),(R (R Z3224 u125 125) u128 128)⟩,⟨Z653,(R u91 Z1424 91),Z2358,Z3582⟩,⟨Z807,(R u34 Z1720 34),(R u115 Z2679 115),Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z887 18),(R u34 Z1800 34),(R Z2752 u125 125)⟩,⟨⟨Z330,Z3974,Z330,Z330⟩,Z1069,Z2013,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u91 Z546 91),Z4105,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1280,(R u108 (R u107 Z2255 107) 108),Z3351⟩,⟨Z713,Z1500,Z2435,Z3642⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3908,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u91 Z948 91),Z1852,Z2794⟩,⟨⟨Z349,Z3999,Z349,Z349⟩,(R u82 Z1115 82),Z2043,Z3001⟩,⟨⟨(R u108 Z598 108),Z4133,(R u108 Z598 108),(R u108 Z598 108)⟩,(R u82 Z1328 82),(R (R Z2297 u47 47) u61 61),Z3460⟩,⟨(R Z772 u111 111),Z1534,(R u34 (R u18 Z2551 18) 34),Z3733⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3930,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z984 18),Z1898,(R u127 (R u115 Z2850 115) 127)⟩,⟨⟨(R u1 Z420 1),Z4020,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1180,Z2083,(R u108 Z3113 108)⟩,⟨⟨Z633,Z4158,Z633,Z633⟩,(R (R u91 Z1390 91) u123 123),Z2333,Z3519⟩,⟨Z788,(R u32 Z1623 32),(R (R u115 Z2641 115) u123 123),Z3773⟩⟩,⟨⟨⟨Z287,Z3952,Z287,Z287⟩,Z1037,(R u98 Z1944 98),(R Z2910 u128 128)⟩,⟨⟨Z486,Z4058,Z486,Z486⟩,Z1224,(R u98 Z2151 98),(R Z3228 u125 125)⟩,⟨Z658,(R Z1446 u96 96),Z2363,Z3595⟩,⟨Z814,(R u98 Z1737 98),(R u115 Z2683 115),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3877,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z901 82),(R u34 Z1812 34),Z2762⟩,⟨⟨Z334,Z3979,Z334,Z334⟩,Z1076,Z2019,Z2965⟩,⟨⟨(R u107 Z551 107),Z4110,(R u107 Z551 107),(R u107 Z551 107)⟩,(R u18 Z1293 18),(R u108 (R u107 Z2259 107) 108),Z3417⟩,⟨Z721,(R u32 Z1504 32),(R (R Z2459 u47 47) u64 64),Z3654⟩⟩,⟨⟨⟨Z150,Z3914,Z150,Z150⟩,(R u115 Z953 115),Z1874,Z2801⟩,⟨⟨Z387,Z4004,Z387,Z387⟩,Z1126,Z2047,Z3015⟩,⟨⟨(R u108 Z607 108),Z4138,(R u108 Z607 108),(R u108 Z607 108)⟩,(R u82 Z1334 82),Z2309,Z3465⟩,⟨(R Z776 u111 111),Z1546,(R u98 (R u82 Z2577 82) 98),Z3741⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3935,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z999 82),(R Z1903 u97 97),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4026,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1187 32),Z2096,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z643,Z4162,Z643,Z643⟩,Z1394,Z2339,Z3536⟩,⟨Z792,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u115 Z2646 115) u123 123),Z3799⟩⟩,⟨⟨⟨Z300,Z3958,Z300,Z300⟩,Z1044,Z1955,(R u59 Z2915 59)⟩,⟨⟨(R Z509 u66 66),Z4063,(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1234 u96 96),(R u98 Z2160 98),Z3317⟩,⟨Z664,(R (R Z1470 u31 31) u61 61),Z2368,Z3614⟩,⟨(R Z824 u96 96),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2700,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3852,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 (R u1 Z836 1) 18),(R u115 Z1778 115),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z314,Z3963,Z314,Z314⟩,Z1053,(R (R Z1984 u47 47) u55 55),(R u59 Z2928 59)⟩,⟨⟨(R (R Z536 u27 27) u43 43),Z4088,(R (R Z536 u27 27) u43 43),(R (R Z536 u27 27) u43 43)⟩,(R u91 Z1262 91),(R u108 (R u107 Z2205 107) 108),Z3325⟩,⟨Z671,Z1479,Z2375,Z3619⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3896,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z909 82),(R u98 Z1829 98),Z2781⟩,⟨⟨Z342,Z3986,Z342,Z342⟩,(R u18 Z1089 18),Z2028,Z2978⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4125,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,(R u18 Z1305 18),(R u108 Z2267 108),Z3437⟩,⟨(R (R Z747 u31 31) u47 47),(R u32 Z1513 32),(R u108 Z2479 108),Z3682⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3919,(R Z191 u66 66),(R Z191 u66 66)⟩,Z970,Z1882,(R u127 (R u115 Z2837 115) 127)⟩,⟨⟨Z402,Z4011,Z402,Z402⟩,(R (R Z1154 u31 31) u55 55),Z2055,Z3071⟩,⟨⟨Z620,Z4146,Z620,Z620⟩,(R u91 Z1372 91),(R (R Z2326 u111 111) u125 125),Z3493⟩,⟨Z781,(R u127 Z1594 127),(R u115 Z2624 115),Z3761⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3940,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1010 82),(R u34 Z1924 34),Z2897⟩,⟨⟨(R u65 Z446 65),Z4032,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1200 32),(R Z2115 u97 97),Z3221⟩,⟨⟨Z650,Z4167,Z650,Z650⟩,(R u32 Z1413 32),Z2345,Z3553⟩,⟨(R u32 Z797 32),(R u34 Z1714 34),(R Z2670 u51 51),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R u65 Z862 65) 82),(R u115 Z1791 115),(R Z2747 u125 125)⟩,⟨⟨Z320,Z3971,Z320,Z320⟩,Z1063,(R Z2009 u111 111),Z2948⟩,⟨⟨Z543,Z4099,Z543,Z543⟩,(R u91 Z1273 91),(R u108 (R u107 Z2252 107) 108),Z3337⟩,⟨Z701,(R Z1496 u125 125),Z2379,Z3635⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3902,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 (R Z916 u66 66) 82),(R u108 (R u98 Z1839 98) 108),Z2788⟩,⟨⟨Z346,Z3994,Z346,Z346⟩,(R u82 Z1108 82),Z2040,Z2995⟩,⟨⟨(R Z588 u44 44),Z4130,(R Z588 u44 44),(R Z588 u44 44)⟩,(R u82 Z1322 82),Z2276,Z3447⟩,⟨Z755,Z1525,(R u115 Z2525 115),Z3697⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3924,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z981 18),Z1892,(R u127 Z2846 127)⟩,⟨⟨Z406,Z4015,Z406,Z406⟩,Z1176,Z2063,(R (R Z3097 u44 44) u64 64)⟩,⟨⟨Z630,Z4150,Z630,Z630⟩,(R u91 Z1381 91),Z2330,Z3500⟩,⟨(R u32 Z785 32),(R u127 Z1599 127),(R u115 Z2633 115),Z3765⟩⟩,⟨⟨⟨Z277,Z3947,Z277,Z277⟩,Z1023,(R u98 Z1938 98),(R Z2907 u128 128)⟩,⟨⟨(R u65 Z452 65),Z4055,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1214,(R u34 Z2135 34),(R (R Z3225 u125 125) u128 128)⟩,⟨Z654,(R u91 Z1428 91),Z2359,Z3589⟩,⟨Z808,(R u34 (R Z1729 u2 2) 34),(R u115 Z2680 115),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z890 18),(R u34 Z1802 34),Z2753⟩,⟨⟨Z331,Z3976,Z331,Z331⟩,Z1070,Z2014,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u107 Z547 107),Z4106,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1286,(R u108 (R u107 Z2256 107) 108),Z3395⟩,⟨Z718,(R u32 Z1501 32),Z2450,Z3644⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3909,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u115 Z950 115),Z1866,Z2795⟩,⟨⟨Z352,Z4000,Z352,Z352⟩,(R u82 Z1119 82),Z2044,Z3003⟩,⟨⟨(R u108 Z600 108),Z4134,(R u108 Z600 108),(R u108 Z600 108)⟩,(R u82 Z1329 82),(R (R Z2299 u47 47) u61 61),Z3462⟩,⟨(R Z773 u111 111),Z1535,(R u34 (R u18 Z2557 18) 34),Z3735⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3931,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z985 18),(R Z1899 u97 97),(R u127 Z2852 127)⟩,⟨⟨(R u1 Z421 1),Z4022,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1181,(R Z2088 u43 43),(R u108 Z3117 108)⟩,⟨⟨Z634,Z4159,Z634,Z634⟩,(R (R u91 Z1391 91) u123 123),Z2335,Z3521⟩,⟨(R u32 Z789 32),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u115 Z2642 115) u123 123),Z3774⟩⟩,⟨⟨⟨Z288,Z3954,Z288,Z288⟩,Z1038,(R u98 Z1948 98),(R Z2911 u128 128)⟩,⟨⟨Z491,Z4060,Z491,Z491⟩,Z1227,(R u108 (R u98 Z2154 98) 108),(R Z3229 u128 128)⟩,⟨Z659,Z1447,Z2364,Z3596⟩,⟨Z816,(R u98 Z1739 98),Z2690,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3878,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z902 82),(R Z1824 u44 44),Z2768⟩,⟨⟨Z335,Z3980,Z335,Z335⟩,(R u18 Z1077 18),Z2020,Z2966⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4111,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,(R u18 Z1297 18),(R u108 Z2261 108),Z3424⟩,⟨Z722,Z1506,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3661⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3915,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u91 Z960 91),Z1875,Z2802⟩,⟨⟨Z389,Z4007,Z389,Z389⟩,Z1129,Z2051,Z3016⟩,⟨⟨(R u108 Z610 108),Z4139,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1337,Z2320,Z3467⟩,⟨Z777,(R Z1547 u96 96),(R u98 (R u82 Z2583 82) 98),Z3756⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3936,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1000 82),(R Z1904 u97 97),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4027,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1190 32),(R u107 Z2102 107),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z645,Z4163,Z645,Z645⟩,(R u32 Z1406 32),Z2341,Z3538⟩,⟨(R u32 Z793 32),(R u34 (R u1 Z1663 1) 34),Z2647,Z3800⟩⟩,⟨⟨⟨Z307,Z3959,Z307,Z307⟩,Z1046,Z1958,(R u59 Z2916 59)⟩,⟨⟨(R Z511 u66 66),Z4064,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1235,(R u98 Z2161 98),Z3318⟩,⟨Z665,(R (R Z1471 u31 31) u61 61),Z2369,Z3615⟩,⟨(R Z826 u96 96),Z1746,Z2710,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 (R u1 Z838 1) 18),(R u115 (R u107 Z1780 107) 115),Z2732⟩,⟨⟨Z315,Z3965,Z315,Z315⟩,Z1057,(R Z2005 u111 111),Z2932⟩,⟨⟨Z539,Z4093,Z539,Z539⟩,(R u91 Z1264 91),(R u107 Z2211 107),Z3327⟩,⟨Z694,Z1484,Z2376,Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3897,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z910 82),(R u108 (R u98 Z1836 98) 108),Z2782⟩,⟨⟨Z343,Z3989,Z343,Z343⟩,(R u18 Z1094 18),Z2029,Z2989⟩,⟨⟨Z565,Z4126,Z565,Z565⟩,(R u18 Z1306 18),(R u108 Z2268 108),Z3439⟩,⟨(R (R Z748 u31 31) u47 47),(R u32 Z1514 32),(R (R Z2485 u111 111) u128 128),Z3684⟩⟩,⟨⟨⟨Z194,Z3920,Z194,Z194⟩,(R u18 Z971 18),Z1886,(R u127 Z2840 127)⟩,⟨⟨Z403,Z4012,Z403,Z403⟩,(R (R Z1155 u31 31) u55 55),Z2056,(R u59 Z3073 59)⟩,⟨⟨Z621,Z4147,Z621,Z621⟩,(R u91 Z1375 91),(R Z2327 u125 125),Z3495⟩,⟨Z782,(R u127 Z1595 127),(R u115 Z2627 115),Z3762⟩⟩,⟨⟨⟨Z244,Z3942,Z244,Z244⟩,(R u82 Z1011 82),(R u98 Z1932 98),Z2901⟩,⟨⟨(R u65 Z447 65),Z4033,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1202 32),Z2117,Z3222⟩,⟨Z651,(R Z1418 u27 27),Z2356,Z3560⟩,⟨Z804,(R u34 Z1715 34),(R Z2671 u51 51),Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R u65 Z864 65) 82),(R u115 (R u107 Z1792 107) 115),(R Z2748 u125 125)⟩,⟨⟨Z328,Z3972,Z328,Z328⟩,Z1064,(R Z2010 u111 111),Z2958⟩,⟨⟨(R u91 Z544 91),Z4101,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1274 91),(R u108 (R u107 Z2253 107) 108),Z3339⟩,⟨Z707,(R Z1497 u125 125),Z2380,Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3904,(R u65 Z126 65),(R u65 Z126 65)⟩,Z917,(R u108 (R u98 Z1840 98) 108),Z2789⟩,⟨⟨Z347,Z3997,Z347,Z347⟩,(R u82 Z1109 82),Z2041,Z2997⟩,⟨⟨(R Z590 u44 44),Z4131,(R Z590 u44 44),(R Z590 u44 44)⟩,(R u82 Z1323 82),Z2283,Z3452⟩,⟨Z767,Z1532,(R Z2539 u97 97),Z3703⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3926,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z982 18),Z1893,(R u127 Z2847 127)⟩,⟨⟨(R u1 Z415 1),Z4016,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1177,Z2064,(R u108 Z3111 108)⟩,⟨⟨Z631,Z4151,Z631,Z631⟩,(R u91 Z1384 91),Z2331,Z3505⟩,⟨Z786,(R u32 Z1617 32),(R u115 Z2636 115),Z3767⟩⟩,⟨⟨⟨Z281,Z3949,Z281,Z281⟩,Z1025,(R u98 Z1942 98),Z2908⟩,⟨⟨Z455,Z4056,Z455,Z455⟩,Z1215,(R u108 (R u98 Z2145 98) 108),(R (R Z3226 u125 125) u128 128)⟩,⟨Z656,(R u91 Z1429 91),Z2361,Z3591⟩,⟨Z810,(R u98 Z1735 98),(R u115 Z2681 115),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3874,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z891 18),(R u34 Z1803 34),Z2755⟩,⟨⟨Z332,Z3977,Z332,Z332⟩,Z1072,Z2016,(R Z2962 u123 123)⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4107,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,Z1288,(R u108 (R u107 Z2257 107) 108),Z3397⟩,⟨Z719,(R u32 Z1502 32),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3649⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3911,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z951 91),Z1867,Z2799⟩,⟨⟨Z353,Z4002,Z353,Z353⟩,(R u82 Z1120 82),Z2045,Z3004⟩,⟨⟨(R u108 Z604 108),Z4136,(R u108 Z604 108),(R u108 Z604 108)⟩,(R u82 Z1331 82),(R (R Z2300 u47 47) u61 61),Z3463⟩,⟨(R Z774 u111 111),Z1536,(R u34 (R u18 Z2560 18) 34),Z3738⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3932,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z997 82),(R Z1900 u97 97),Z2859⟩,⟨⟨(R u1 Z423 1),Z4024,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1182,(R u107 Z2091 107),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z637,Z4160,Z637,Z637⟩,(R (R u91 Z1392 91) u123 123),Z2336,Z3524⟩,⟨Z790,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u115 Z2644 115) u123 123),Z3793⟩⟩,⟨⟨⟨Z289,Z3956,Z289,Z289⟩,Z1039,(R u98 Z1949 98),Z2912⟩,⟨⟨Z497,Z4061,Z497,Z497⟩,(R Z1229 u96 96),(R u108 (R u98 Z2157 98) 108),(R u127 Z3261 127)⟩,⟨Z660,Z1455,Z2365,Z3602⟩,⟨Z818,(R u98 Z1740 98),Z2691,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3879,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z903 82),(R u98 Z1826 98),Z2776⟩,⟨⟨Z336,Z3981,Z336,Z336⟩,(R u18 Z1081 18),Z2021,Z2971⟩,⟨⟨(R u91 Z555 91),Z4112,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u18 Z1299 18),(R u108 Z2262 108),Z3427⟩,⟨Z723,Z1507,(R u108 Z2472 108),Z3665⟩⟩,⟨⟨⟨Z172,Z3916,Z172,Z172⟩,(R u115 (R u91 Z961 91) 115),Z1877,Z2804⟩,⟨⟨Z399,Z4008,Z399,Z399⟩,Z1132,Z2052,Z3017⟩,⟨⟨(R u108 Z611 108),Z4140,(R u108 Z611 108),(R u108 Z611 108)⟩,(R u91 Z1368 91),(R (R Z2323 u111 111) u125 125),Z3488⟩,⟨Z778,(R Z1548 u96 96),(R u98 (R u82 Z2586 82) 98),Z3758⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3937,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1007 82),Z1905,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4029,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1191 32),(R u107 Z2103 107),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z646,Z4164,Z646,Z646⟩,(R u32 Z1407 32),Z2342,Z3540⟩,⟨(R u32 Z794 32),(R u34 (R u1 Z1666 1) 34),Z2664,Z3801⟩⟩,⟨⟨⟨Z308,Z3960,Z308,Z308⟩,Z1048,(R (R Z1979 u47 47) u55 55),Z2922⟩,⟨⟨Z512,Z4079,Z512,Z512⟩,Z1242,(R u98 Z2163 98),Z3319⟩,⟨Z666,(R (R Z1473 u31 31) u61 61),Z2370,Z3616⟩,⟨(R Z828 u96 96),Z1753,(R (R Z2721 u55 55) u61 61),Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3856,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R u1 Z840 1) 18),(R u115 (R u107 Z1789 107) 115),Z2733⟩,⟨⟨Z317,Z3967,Z317,Z317⟩,Z1058,(R Z2006 u111 111),Z2946⟩,⟨⟨(R u91 Z541 91),Z4095,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u91 Z1265 91),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3328⟩,⟨Z695,Z1494,Z2377,Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3899,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z912 82),(R u98 Z1837 98),Z2783⟩,⟨⟨Z344,Z3991,Z344,Z344⟩,(R u82 Z1103 82),Z2031,Z2992⟩,⟨⟨Z573,Z4128,Z573,Z573⟩,(R u82 Z1316 82),(R u108 Z2269 108),Z3445⟩,⟨(R (R Z749 u31 31) u47 47),(R u32 Z1515 32),Z2488,Z3686⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3921,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z972 18),Z1887,(R u127 Z2841 127)⟩,⟨⟨Z404,Z4013,Z404,Z404⟩,Z1157,Z2057,(R u59 Z3075 59)⟩,⟨⟨Z622,Z4148,Z622,Z622⟩,(R u91 Z1378 91),(R (R Z2328 u111 111) u125 125),Z3496⟩,⟨(R u32 Z783 32),(R u127 (R u91 Z1597 91) 127),(R u115 Z2630 115),Z3763⟩⟩,⟨⟨⟨Z275,Z3943,Z275,Z275⟩,(R u82 Z1012 82),(R u98 Z1936 98),Z2904⟩,⟨⟨(R u65 Z449 65),Z4051,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1211,(R u34 Z2122 34),Z3223⟩,⟨Z652,(R u91 Z1423 91),Z2357,Z3561⟩,⟨Z805,(R u34 Z1716 34),(R u115 Z2678 115),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R u65 Z866 65) 82),Z1799,(R Z2750 u125 125)⟩,⟨⟨Z329,Z3973,Z329,Z329⟩,Z1065,Z2011,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u107 Z545 107),Z4104,(R u107 Z545 107),(R u107 Z545 107)⟩,(R u91 Z1277 91),(R u108 (R u107 Z2254 107) 108),Z3341⟩,⟨Z709,(R Z1499 u125 125),Z2381,Z3641⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3906,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z941 u27 27) u51 51),(R u98 Z1841 98),Z2793⟩,⟨⟨Z348,Z3998,Z348,Z348⟩,(R u82 Z1113 82),Z2042,Z2998⟩,⟨⟨(R Z591 u44 44),Z4132,(R Z591 u44 44),(R Z591 u44 44)⟩,(R u82 Z1325 82),Z2294,Z3458⟩,⟨Z771,Z1533,Z2541,Z3706⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3928,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z983 18),Z1894,(R u127 (R u115 Z2849 115) 127)⟩,⟨⟨(R u1 Z417 1),Z4018,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1179,Z2070,Z3112⟩,⟨⟨Z632,Z4152,Z632,Z632⟩,(R (R u91 Z1389 91) u123 123),Z2332,Z3506⟩,⟨(R u32 Z787 32),(R u32 Z1620 32),(R u115 Z2639 115),Z3771⟩⟩,⟨⟨⟨Z282,Z3951,Z282,Z282⟩,Z1032,(R u98 Z1943 98),(R Z2909 u128 128)⟩,⟨⟨(R Z484 u2 2),Z4057,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1218,(R u98 Z2148 98),(R (R Z3227 u125 125) u128 128)⟩,⟨Z657,(R u91 Z1430 91),Z2362,Z3594⟩,⟨Z812,(R u98 Z1736 98),(R u115 Z2682 115),Z3826⟩⟩⟩,⟨⟨⟨⟨Z88,Z3875,Z88,Z88⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1811 34),Z2757⟩,⟨⟨Z333,Z3978,Z333,Z333⟩,Z1074,Z2017,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u91 Z550 91),Z4109,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u18 Z1290 18),(R u108 (R u107 Z2258 107) 108),Z3399⟩,⟨Z720,(R u32 Z1503 32),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3651⟩⟩,⟨⟨⟨Z146,Z3913,Z146,Z146⟩,(R u115 (R u91 Z952 91) 115),Z1868,Z2800⟩,⟨⟨Z378,Z4003,Z378,Z378⟩,(R u82 Z1121 82),Z2046,Z3013⟩,⟨⟨(R u108 Z606 108),Z4137,(R u108 Z606 108),(R u108 Z606 108)⟩,(R u82 Z1332 82),(R (R Z2302 u47 47) u61 61),Z3464⟩,⟨(R Z775 u111 111),Z1545,(R u34 (R u18 Z2561 18) 34),Z3739⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3933,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z998 82),(R Z1901 u97 97),Z2871⟩,⟨⟨(R u1 Z424 1),Z4025,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u32 Z1184 32),(R u107 Z2093 107),Z3177⟩,⟨⟨Z638,Z4161,Z638,Z638⟩,(R (R u91 Z1393 91) u123 123),Z2338,Z3525⟩,⟨(R u32 Z791 32),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u115 Z2645 115) u123 123),Z3794⟩⟩,⟨⟨⟨Z293,Z3957,Z293,Z293⟩,Z1043,(R u98 Z1950 98),(R u59 Z2914 59)⟩,⟨⟨Z498,Z4062,Z498,Z498⟩,(R Z1230 u96 96),(R u108 (R u98 Z2158 98) 108),(R (R u127 (R (R (R Z3263 u111 111) u123 123) u125 125) 127) u128 128)⟩,⟨Z663,(R (R Z1469 u31 31) u61 61),Z2367,Z3613⟩,⟨Z821,(R u98 Z1742 98),Z2699,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3881,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z906 82),(R u108 (R u98 Z1827 98) 108),Z2778⟩,⟨⟨Z340,Z3982,Z340,Z340⟩,(R u18 Z1083 18),Z2025,Z2972⟩,⟨⟨(R u107 Z556 107),Z4113,(R u107 Z556 107),(R u107 Z556 107)⟩,(R u18 Z1302 18),(R u108 Z2265 108),Z3432⟩,⟨Z724,Z1510,(R u108 Z2474 108),Z3668⟩⟩,⟨⟨⟨Z184,Z3917,Z184,Z184⟩,(R u115 Z962 115),Z1880,Z2805⟩,⟨⟨Z400,Z4009,Z400,Z400⟩,(R (R Z1151 u31 31) u55 55),Z2053,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z612,Z4144,Z612,Z612⟩,(R u91 Z1369 91),(R Z2324 u111 111),Z3489⟩,⟨Z779,(R Z1552 u96 96),(R u98 (R u82 Z2587 82) 98),Z3759⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3938,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1008 82),(R u34 Z1917 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4030,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1192,(R u107 Z2106 107),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z647,Z4165,Z647,Z647⟩,(R u32 Z1411 32),Z2343,Z3542⟩,⟨Z795,(R u34 (R u1 Z1668 1) 34),Z2665,Z3803⟩⟩,⟨⟨⟨Z309,Z3961,Z309,Z309⟩,Z1051,(R (R Z1982 u47 47) u55 55),(R u59 Z2926 59)⟩,⟨⟨Z513,Z4083,Z513,Z513⟩,Z1254,(R u108 (R u107 Z2198 107) 108),Z3321⟩,⟨Z669,Z1475,Z2371,Z3617⟩,⟨(R Z829 u96 96),(R (R Z1770 u43 43) u51 51),(R (R Z2722 u55 55) u61 61),Z3849⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
