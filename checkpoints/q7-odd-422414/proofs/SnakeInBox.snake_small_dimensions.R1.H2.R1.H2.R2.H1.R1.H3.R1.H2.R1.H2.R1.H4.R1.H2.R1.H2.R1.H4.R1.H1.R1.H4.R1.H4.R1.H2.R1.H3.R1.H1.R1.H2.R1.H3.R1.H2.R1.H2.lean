import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2566957 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 12684992683) (lf 16443416787) (lf 3293523)) (node (lf 7674566190327676371080) (lf 12416622771) (lf 128658297356515) (lf 102264245534736)) (node (lf 10671595675) (lf 35738221912093) (lf 1908945) (lf 786467)) (node (lf 368681) (lf 5436448843) (lf 3244315) (lf 119860592590926))) (node (node (lf 109962438312073) (lf 11142049619144025096206) (lf 1777753) (lf 3309923)) (node (lf 1243039680132513813) (lf 1396146674501730326) (lf 13208337187768711561254) (lf 102264782405656)) (node (lf 121506840682651) (lf 680003) (lf 133605831098546) (lf 128654538260526)) (node (lf 88859811084653856798556166) (lf 5436465167) (lf 3326245) (lf 14630748250))) (node (node (lf 112161729937549) (lf 11879702701) (lf 120960977617098) (lf 3309935)) (node (lf 100615985504407) (lf 66524816023593) (lf 1925227) (lf 10469507100)) (node (lf 87971601793166) (lf 15503794375) (lf 1693419987324829752) (lf 12214829110)) (node (lf 12416524455) (lf 12396576851988690042896) (lf 3424567) (lf 1015909))) (node (node (lf 113810124972175) (lf 12550840499) (lf 121510733455517) (lf 3539321)) (node (lf 119307817394325) (lf 103916399583387) (lf 15906726093) (lf 113260301500446)) (node (lf 53328528777233) (lf 14564270217) (lf 3449251) (lf 786496)) (node (lf 129205167055019) (lf 14698586323) (lf 3522881) (lf 129205167055019)))) (node (node (node (lf 1543626759) (lf 15906250925) (lf 16443482325) (lf 3440987)) (node (lf 7674638256168252833928) (lf 12685090997) (lf 860261) (lf 119856431841296)) (node (lf 14698127515) (lf 103916399599773) (lf 129757943038128) (lf 983075)) (node (lf 1417385) (lf 5436448781) (lf 3522845) (lf 126457662455886))) (node (node (lf 1812062219) (lf 792729753094504590) (lf 66526963769369) (lf 3211625)) (node (lf 99516339658901) (lf 101167352135830) (lf 127008828350631) (lf 119856968712216)) (node (lf 6936696433977169445004) (lf 696397) (lf 66528306159669) (lf 102266795671606)) (node (lf 127005875364007) (lf 114912858267791) (lf 3309867) (lf 15704342624))) (node (node (lf 17043571204103) (lf 11879653521) (lf 1810525) (lf 3391859)) (node (lf 1302679) (lf 101717107875993) (lf 7181262891) (lf 10469769244)) (node (lf 18144022470681) (lf 5973352521) (lf 1711436585663037500) (lf 119859250413626)) (node (lf 11879653513) (lf 114912858284177) (lf 3359035) (lf 15436021862))) (node (node (lf 113260302041231) (lf 133603213631667) (lf 121510666272924) (lf 3391869)) (node (lf 6789122479188201341064) (lf 103366643826842) (lf 1067481769849749676) (lf 126454441230366)) (node (lf 53330676293649) (lf 58829979639883) (lf 3211529) (lf 15704342592)) (node (lf 128655344107691) (lf 16309248211) (lf 3227973) (lf 128655344107691)))) (node (node (node (lf 22541666230281) (lf 1433647) (lf 14564253847) (lf 3318163)) (node (lf 1466519) (lf 16443220149) (lf 1908965) (lf 128652524994576)) (node (lf 120409073901723) (lf 35738222010417) (lf 1666395641519816786) (lf 11677466670)) (node (lf 1876141) (lf 14832738507) (lf 3473695) (lf 13825441870))) (node (node (lf 5033385995) (lf 96218677297294) (lf 119311240331416) (lf 3359083)) (node (lf 17044108140551) (lf 35737953558581) (lf 127008761233574) (lf 128653061865496)) (node (lf 8117414157133615890572) (lf 1876169) (lf 112434528969722038816768052) (lf 119858981978166)) (node (lf 1384489) (lf 114363102445710) (lf 3211569) (lf 15435874405))) (node (node (lf 43433863553039) (lf 63225878454323) (lf 53332555816989) (lf 3309941)) (node (lf 48929945346057) (lf 1531963) (lf 129207851638955) (lf 133051376877596)) (node (lf 35736342749209) (lf 5973286921) (lf 3187075) (lf 126456320278586)) (node (lf 8560118009301034123400) (lf 941365585509941392) (lf 3506491) (lf 15704490090))) (node (node (lf 1187857) (lf 3825639475) (lf 1585320401323098192) (lf 3539325)) (node (lf 1269787) (lf 35738222026805) (lf 843855) (lf 10604216350)) (node (lf 88521223381137) (lf 129206509478091) (lf 3178773) (lf 13825065027)) (node (lf 7315234859) (lf 6241853525) (lf 3162443) (lf 7315234859)))) (node (node (node (lf 110511187435657) (lf 3288719375) (lf 14497235094) (lf 3490145)) (node (lf 1728691) (lf 31339772698647) (lf 7047274595) (lf 85772107743256)) (node (lf 33537319477275) (lf 1441187618913386528) (lf 133605898215603) (lf 11677728814)) (node (lf 30239724216359) (lf 15906611405) (lf 3195173) (lf 126458467762266))) (node (node (lf 9887797121271134789642) (lf 35737416622097) (lf 1558296054712582170) (lf 3342701)) (node (lf 1252030384833748998) (lf 66524279136297) (lf 13282128667113555558440) (lf 86871887822876)) (node (lf 1288047087694594062) (lf 1630279) (lf 66528305946681) (lf 126456051843126)) (node (lf 7046832169) (lf 53331750412361) (lf 3309875) (lf 16241279077))) (node (node (lf 43432789794823) (lf 11289920815357093109794) (lf 68725987057749) (lf 3408249)) (node (lf 84628054252200188107210760) (lf 1414163272303001626) (lf 129758144315562) (lf 100066161770526)) (node (lf 53330676293663) (lf 15638012103) (lf 3285391) (lf 12483264570)) (node (lf 90068884532266470469812234) (lf 14698586323) (lf 3408193) (lf 90068884532266470469812234))) (node (node (lf 82209907429036952849072136) (lf 3825639445) (lf 12986944727638820388896) (lf 86871082516496)) (node (lf 32437673615371) (lf 68723570860085) (lf 1941737) (lf 524323)) (node (lf 319523) (lf 128656686547147) (lf 3375385) (lf 15704342595)) (node (lf 4094009357) (lf 6241820693) (lf 3539279) (lf 4094009357))))) (node (node (node (node (lf 1006706695) (lf 11611234445) (lf 14832836821) (lf 3342675)) (node (lf 7674638247921714299016) (lf 12685058227) (lf 133056343867619) (lf 9664200720)) (node (lf 102815008792731) (lf 68723839311917) (lf 1908913) (lf 15435874339)) (node (lf 434217) (lf 7315497035) (lf 3375389) (lf 13825212494))) (node (node (lf 1006739467) (lf 97318524510351) (lf 66526963769429) (lf 3342691)) (node (lf 10537345173) (lf 1396146124410372118) (lf 128108608643271) (lf 10201071640)) (node (lf 103914654638229) (lf 811075) (lf 2007157) (lf 133052584837166)) (node (lf 100617059377319) (lf 5302214671) (lf 3162407) (lf 827488))) (node (node (lf 112161730035853) (lf 11879702697) (lf 120960977617050) (lf 3342703)) (node (lf 10671562903) (lf 66524816023577) (lf 7315742795) (lf 10469531676)) (node (lf 87971601760398) (lf 15503843527) (lf 68727329366109) (lf 12482773050)) (node (lf 11342766217) (lf 14027448525) (lf 3506487) (lf 1876092))) (node (node (lf 113811198713999) (lf 133603213615283) (lf 121510733389981) (lf 3187075)) (node (lf 119309428007061) (lf 102816351084699) (lf 15906726061) (lf 119857371365406)) (node (lf 53330676293661) (lf 8560262142083443769480) (lf 3514795) (lf 827456)) (node (lf 102266259734699) (lf 16309248211) (lf 3547567) (lf 102266259734699)))) (node (node (node (lf 2617368583) (lf 12684992653) (lf 16443416725) (lf 3490139)) (node (lf 1269909) (lf 12416622741) (lf 893029) (lf 9664462864)) (node (lf 120409073885339) (lf 103916332548268) (lf 1990771) (lf 1015843)) (node (lf 1482921) (lf 7315628109) (lf 3359007) (lf 128656685744206))) (node (node (lf 2885804043) (lf 96768768688294) (lf 66526426767385) (lf 3228009)) (node (lf 117108525703317) (lf 101167352037526) (lf 127558852821190) (lf 10201333784)) (node (lf 8117288054694580748428) (lf 11953940565911115726914) (lf 68727329415221) (lf 12214337590)) (node (lf 100067236446375) (lf 113813078204559) (lf 3326251) (lf 16241279072))) (node (node (lf 43431850270727) (lf 1466419) (lf 53332555817045) (lf 3424627)) (node (lf 1499287) (lf 101717040857240) (lf 13355929156955920744490) (lf 15369207836)) (node (lf 35736342749213) (lf 7047094345) (lf 1711436585662906428) (lf 12483035194)) (node (lf 12416524425) (lf 14027448465) (lf 3391803) (lf 15436054630))) (node (node (lf 113261375783055) (lf 16308953267) (lf 121510263619740) (lf 3416479)) (node (lf 7969714099905612644488) (lf 103366643761306) (lf 876647) (lf 128653464518686)) (node (lf 88521357631641) (lf 50033081278475) (lf 3178765) (lf 16241279040)) (node (lf 128655344124075) (lf 1744981) (lf 3260741) (lf 128655344124075)))) (node (node (node (lf 40133852274697) (lf 3288719403) (lf 14161600663) (lf 3375457)) (node (lf 1728663) (lf 9002857885867424759956) (lf 1941733) (lf 133050571571216)) (node (lf 14698373275) (lf 35738222010401) (lf 1666395641519816754) (lf 11677491246)) (node (lf 1876149) (lf 15906480331) (lf 3490079) (lf 14630518874))) (node (node (lf 5033517067) (lf 1450033) (lf 1794139) (lf 3178861)) (node (lf 30238650343447) (lf 35737953558569) (lf 1908841) (lf 133051108442136)) (node (lf 1302559) (lf 1745101) (lf 112434676543674628493180980) (lf 12214599734)) (node (lf 3288670247) (lf 113813011087502) (lf 3244337) (lf 15436914790))) (node (node (lf 25840603750411) (lf 63225878470707) (lf 68725718605909) (lf 3342709)) (node (lf 48932092846103) (lf 33539064422427) (lf 129758144512202) (lf 10469965852)) (node (lf 53328528793625) (lf 7047028745) (lf 3195139) (lf 128655343566906)) (node (lf 1400875) (lf 1728595) (lf 3522875) (lf 16241328242))) (node (node (lf 44533509398543) (lf 4094074931) (lf 1585320401323098144) (lf 3383707)) (node (lf 32437673631771) (lf 35738222026797) (lf 843823) (lf 11677319203)) (node (lf 88521290514576) (lf 129207314784459) (lf 3277077) (lf 14630469699)) (node (lf 4094042157) (lf 7852466261) (lf 3342667) (lf 4094042157)))) (node (node (node (lf 110512261243017) (lf 3154468903) (lf 118761350283414) (lf 3514795)) (node (lf 945853788618670228) (lf 30239992635415) (lf 57731273482279) (lf 86871619387416)) (node (lf 51131384569877) (lf 1441187618644951072) (lf 134156727894226) (lf 11677769774)) (node (lf 56628540153895) (lf 8707854109071898132620) (lf 3227941) (lf 128657491050586))) (node (node (lf 95118293082253) (lf 35737416605713) (lf 1558295504352788506) (lf 3162479)) (node (lf 10671562903) (lf 66524279136281) (lf 15638257865) (lf 95667980976156)) (node (lf 1288047087694561294) (lf 43435608825863) (lf 1693419988130267224) (lf 128655075131446)) (node (lf 3825541129) (lf 53331750412305) (lf 3326259) (lf 16242221170))) (node (node (lf 43433863667727) (lf 102816619602099) (lf 68725987057741) (lf 3424633)) (node (lf 84628054252200188107194376) (lf 1414163272302936090) (lf 129207784521898) (lf 102265185058846)) (node (lf 35736342732825) (lf 13490512009) (lf 3293443) (lf 548928)) (node (lf 102816082665643) (lf 16309199059) (lf 3440961) (lf 102816082665643))) (node (node (lf 97316511015049) (lf 7852204085) (lf 1859683) (lf 9663963152)) (node (lf 50029859659787) (lf 68723570860077) (lf 1941713) (lf 548899)) (node (lf 352291) (lf 128657491853515) (lf 3424537) (lf 16241279043)) (node (lf 7315365933) (lf 7852433429) (lf 3244369) (lf 7315365933))))) (node (node (node (node (lf 1543577607) (lf 15906218155) (lf 16443449557) (lf 3359067)) (node (lf 7674638256168252850316) (lf 12148170901) (lf 133056612303075) (lf 9664225296)) (node (lf 120407194837147) (lf 68723839311901) (lf 15638077617) (lf 15704342563)) (node (lf 434221) (lf 6241787981) (lf 3391773) (lf 13825253454))) (node (node (lf 1812045835) (lf 97318524477583) (lf 66526426865689) (lf 3359079)) (node (lf 14295441557) (lf 828762948696850582) (lf 128108608643239) (lf 10201096216)) (node (lf 121508719763613) (lf 598083) (lf 68727597867123) (lf 11677925422)) (node (lf 127005338443943) (lf 12322785372643846045710) (lf 3309863) (lf 1876064))) (node (node (lf 1171471) (lf 11879702673) (lf 120960977551514) (lf 3482023)) (node (lf 12282175639) (lf 94300641405253634983526424) (lf 7315742763) (lf 113260167282716)) (node (lf 87421510402190) (lf 126457663258823) (lf 68726792364093) (lf 12482797626)) (node (lf 15637749927) (lf 114912858316945) (lf 3522871) (lf 128658296356966))) (node (node (lf 113811198828687) (lf 16308936883) (lf 121510666338508) (lf 3219847)) (node (lf 119309428072601) (lf 846779546229620890) (lf 130307900154029) (lf 10603986974)) (node (lf 53328528744465) (lf 1663051) (lf 3547567) (lf 1876032)) (node (lf 1053944579064430763) (lf 1794259) (lf 3178821) (lf 1053944579064430763)))) (node (node (node (lf 2617434119) (lf 15906349229) (lf 14564352199) (lf 3539291)) (node (lf 1466517) (lf 16443187381) (lf 958565) (lf 9664503824)) (node (lf 12550660251) (lf 103916332482716) (lf 64329148424243) (lf 100067235512366)) (node (lf 1876137) (lf 6241755149) (lf 3408159) (lf 133054732320846))) (node (node (lf 5033287691) (lf 96768768688270) (lf 14564368537) (lf 3309929)) (node (lf 954862087519273109) (lf 100617260679318) (lf 127558852821158) (lf 15369175064)) (node (lf 8117414157133615939732) (lf 1679561) (lf 68727597867093) (lf 12214362166)) (node (lf 126455515512999) (lf 114363102478534) (lf 3359023) (lf 983136))) (node (node (lf 25840603766799) (lf 32439284441139) (lf 53332555817037) (lf 3506547)) (node (lf 12282224791) (lf 101717040758936) (lf 130307900334283) (lf 126454307012636)) (node (lf 53328528793629) (lf 5436416009) (lf 1711436585126035516) (lf 12483076154)) (node (lf 15637881001) (lf 14027432081) (lf 3440955) (lf 133056611369066))) (node (node (lf 927837191354318991) (lf 16308986035) (lf 53332555800657) (lf 3441021)) (node (lf 7969822190145161576596) (lf 102816283967642) (lf 876623) (lf 133051511095326)) (node (lf 88521357631633) (lf 99740291179273090748661770) (lf 3244303) (lf 983104)) (node (lf 3288703019) (lf 6241820755) (lf 3293509) (lf 3288703019)))) (node (node (node (lf 9740205152083120300038) (lf 26941189316623) (lf 14497235142) (lf 3408225)) (node (lf 1466523) (lf 1499191) (lf 2007269) (lf 9664659472)) (node (lf 981886983952629915) (lf 1441187618913452080) (lf 1666395641519685682) (lf 113261375242286)) (node (lf 125356406571176) (lf 14832771277) (lf 3522847) (lf 14630559834))) (node (node (lf 15944059559947) (lf 35737416622125) (lf 1558296054712647754) (lf 3244397)) (node (lf 30238247673863) (lf 35737953558553) (lf 66527500755017) (lf 10201530392)) (node (lf 17044242358287) (lf 1876173) (lf 134706483601589) (lf 12214640694)) (node (lf 3825606697) (lf 1712209) (lf 3162419) (lf 15704342629))) (node (node (lf 43432789794827) (lf 11289668611578937106466) (lf 68725718605901) (lf 3252619)) (node (lf 48932092846101) (lf 32439015923739) (lf 129758144512170) (lf 10469998620)) (node (lf 35736342749201) (lf 14027399367) (lf 3227907) (lf 133053390143546)) (node (lf 58827831894059) (lf 63228026200147) (lf 3350935) (lf 16241361010))) (node (node (lf 44533509398541) (lf 7852171315) (lf 1585320401323032608) (lf 83572547584016)) (node (lf 50029859676187) (lf 35738222026781) (lf 647215) (lf 12214255651)) (node (lf 88521290481808) (lf 129207314800843) (lf 3326229) (lf 786499)) (node (lf 3288702989) (lf 5973385237) (lf 3359055) (lf 3288702989)))) (node (node (node (lf 109961364504713) (lf 3154468879) (lf 14497136790) (lf 3539297)) (node (lf 1220629) (lf 1396146674501828646) (lf 7047274535) (lf 95667712540696)) (node (lf 85837127663781805736280084) (lf 581699) (lf 134156727894194) (lf 15369355310)) (node (lf 30239724199943) (lf 1695823) (lf 3260709) (lf 133055537627226))) (node (node (lf 112710479126669) (lf 35737416572945) (lf 121510733439179) (lf 3211631)) (node (lf 12282175639) (lf 66524816023605) (lf 15638257833) (lf 100066027552796)) (node (lf 1288046537603203086) (lf 13893181639) (lf 1693419988130267192) (lf 133053121708086)) (node (lf 7046897705) (lf 53331750395921) (lf 3359031) (lf 983141))) (node (node (lf 81605370723237347941498886) (lf 12282405043) (lf 68725987057693) (lf 3449251)) (node (lf 88520954929289) (lf 1414162721943142426) (lf 1941613) (lf 10603724830)) (node (lf 53328528777241) (lf 14564335817) (lf 3326211) (lf 13825065024)) (node (lf 129204361732267) (lf 1745107) (lf 3473729) (lf 129204361732267))) (node (node (lf 114908697059465) (lf 4094074901) (lf 106993846205060452603936802) (lf 95667175669776)) (node (lf 50031738740763) (lf 68723570860061) (lf 1941681) (lf 13825064995)) (node (lf 417827) (lf 128657491869899) (lf 3490073) (lf 983107)) (node (lf 7315234829) (lf 14564368595) (lf 3162451) (lf 7315234829))))) (node (node (node (node (lf 2617319431) (lf 12685025453) (lf 14564368533) (lf 3391835)) (node (lf 7674638256168252850312) (lf 16443154611) (lf 827491) (lf 113259361976336)) (node (lf 12550643867) (lf 103916399665309) (lf 1712305) (lf 16241279011)) (node (lf 10773348927599370633250) (lf 7315529805) (lf 3490077) (lf 15369617486))) (node (node (lf 2885787659) (lf 96218744414351) (lf 66526963769417) (lf 3178857)) (node (lf 12147990677) (lf 101167352135846) (lf 128108608413863) (lf 113259898847256)) (node (lf 121508719730829) (lf 630857) (lf 66528306159701) (lf 11677958190)) (node (lf 127005875314855) (lf 114912858300559) (lf 3244331) (lf 15435874400))) (node (node (lf 17043571204107) (lf 11879686289) (lf 120410617757850) (lf 3359091)) (node (lf 12282224791) (lf 101717107974297) (lf 59930565173323) (lf 119857237147676)) (node (lf 1318945) (lf 1646665) (lf 1711436585663037532) (lf 113262180548666)) (node (lf 12416589993) (lf 14027448521) (lf 3277113) (lf 133056342933606))) (node (node (lf 95668115996815) (lf 12550856883) (lf 121510666338460) (lf 3375485)) (node (lf 119309428007049) (lf 103366643826858) (lf 15906480301) (lf 15369224222)) (node (lf 53330676293657) (lf 50033081294923) (lf 3383707) (lf 15435874368)) (node (lf 128654538801323) (lf 1990867) (lf 3195205) (lf 128654538801323)))) (node (node (node (lf 13745036271623) (lf 8707709976289488486540) (lf 14564352151) (lf 3244381)) (node (lf 1269911) (lf 12685058197) (lf 1876195) (lf 126453501706256)) (node (lf 14698143899) (lf 103915929829532) (lf 63228563054643) (lf 102266258800686)) (node (lf 1482925) (lf 14027432139) (lf 3440927) (lf 13825409102))) (node (node (lf 2885902347) (lf 96768768655502) (lf 14564270233) (lf 3342697)) (node (lf 1237015) (lf 1515577) (lf 127558852591782) (lf 126454038577176)) (node (lf 8117414155484147122316) (lf 1745097) (lf 68727597867061) (lf 113261912113206)) (node (lf 126456052383911) (lf 114363102478478) (lf 3522863) (lf 1015904))) (node (node (lf 43432789811215) (lf 63225610018867) (lf 68725987057755) (lf 3539315)) (node (lf 1253401) (lf 101716906541208) (lf 130307900334251) (lf 128653330300956)) (node (lf 18144022437905) (lf 7047159881) (lf 3162371) (lf 15369453626)) (node (lf 15637749897) (lf 14027399313) (lf 3473723) (lf 15704457322))) (node (node (lf 113261375897743) (lf 1482805) (lf 53332287299617) (lf 3506557)) (node (lf 7969822186296669536392) (lf 1548349) (lf 876591) (lf 10604183582)) (node (lf 88521357598865) (lf 120410416455883) (lf 3457297) (lf 1015872)) (node (lf 3020251149) (lf 7852433491) (lf 3342661) (lf 3020251149)))) (node (node (node (lf 92919001391241) (lf 3288719399) (lf 118761350283414) (lf 3440993)) (node (lf 1728667) (lf 31339772796951) (lf 1892455) (lf 9664692240)) (node (lf 1286173) (lf 1441187618913452064) (lf 1666395090623021106) (lf 119858445107246)) (node (lf 1368103) (lf 15906513101) (lf 3178789) (lf 15369715802))) (node (node (lf 42333143965709) (lf 35737416622121) (lf 1558296054712647706) (lf 3309933)) (node (lf 30238650327047) (lf 66524816023607) (lf 66527500754985) (lf 10201563160)) (node (lf 1288047087694594070) (lf 125358554317000) (lf 134705476960436) (lf 15369420854)) (node (lf 3288670217) (lf 53331750412365) (lf 3277107) (lf 15705350250))) (node (node (lf 25840603750407) (lf 11289920813158069854242) (lf 68725718605853) (lf 3375481)) (node (lf 84628054252200188107210772) (lf 1414163272303001642) (lf 1062978719843958954) (lf 95668115193886)) (node (lf 53328528793617) (lf 14564270279) (lf 3260675) (lf 12483231802)) (node (lf 90068884478223274941366282) (lf 1522266157712302146) (lf 3375425) (lf 1015928))) (node (node (lf 82209907429036952849072140) (lf 4094107701) (lf 1585320401054597152) (lf 85771570872336)) (node (lf 50031738724379) (lf 68723839311931) (lf 1648375744579616814) (lf 12482723875)) (node (lf 88521156264080) (lf 119860593524939) (lf 3211543) (lf 15435874371)) (node (lf 7315267629) (lf 7852499029) (lf 3457359) (lf 7315267629)))) (node (node (node (lf 109962438246537) (lf 3154436111) (lf 14094483606) (lf 3162467)) (node (lf 1243039680132481045) (lf 1396146674501828630) (lf 6913024039) (lf 100065759117336)) (node (lf 85837127663781805736280076) (lf 614467) (lf 134156727763122) (lf 126455514972206)) (node (lf 56628540137479) (lf 5436465227) (lf 3309861) (lf 14630715482))) (node (node (lf 94568470151309) (lf 11215841098488869093392) (lf 121510733373595) (lf 3285391)) (node (lf 1253527) (lf 35737953443865) (lf 1049465172316979368) (lf 102265050841116)) (node (lf 87971601793174) (lf 127007486189767) (lf 1693419988130136120) (lf 12214796342)) (node (lf 11879653543) (lf 53331750363153) (lf 3408183) (lf 1876088))) (node (node (lf 96217938927759) (lf 133602945179827) (lf 105180088500219139439820828) (lf 3506553)) (node (lf 119307817394327) (lf 103916399648939) (lf 13429720636300764741676) (lf 10603749406)) (node (lf 35736342732817) (lf 15638143177) (lf 3350935) (lf 14630469696)) (node (lf 129205167038635) (lf 133605361361107) (lf 3506497) (lf 129205167038635))) (node (node (lf 97317584773263) (lf 7852236853) (lf 133606435250403) (lf 100065222246416)) (node (lf 10404369013426366930954) (lf 68723839311925) (lf 15906513073) (lf 14630469667)) (node (lf 811043) (lf 1679437) (lf 3522841) (lf 1015875)) (node (lf 11879686315) (lf 14832804051) (lf 3277139) (lf 11879686315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcda3ecc3e30829 0xd541d747db86ba 0x19cc31247dd8766 0x162e339858a8c4b) (w 0x1f8609b87df8bae 0x175a3f1c4290d5d 0x1f7c18c47e58ce6 0x1fa607e81368fcf)) (q (w 0xeba3f5c08f05d1 0x1fbe03187ed878a 0xc6c2f0c5650bc1 0x1f243f187a68fe3) (w 0xc6c2b185de8fc7 0x197432d47f38b26 0x1d2a3fbc5db0feb 0x11fc25547f981fa))) (q (q (w 0x1ff621783368ff7 0x185a2d6c6730b59 0x11dc3ffc65b0cba 0x11da401c53f1003) (w 0x162c309480582b2 0x20263398656900f 0x184c2e4c6730b91 0x167a406c2db1017)) (q (w 0x203e0c385ed0c22 0x70415448118656 0x202640485bc9027 0xaa240ac3750881) (w 0xf8c2204817855e 0x206e1c787da9033 0xf2419b481d8762 0x12a415643c5878a)))) (q (q (q (w 0x14821e4c26b0a42 0x15942ca481f812a 0x208e07e81391043 0x8c2412c1d309a9) (w 0x9a4173482783c2 0x50c04781409053 0x9b408682e89057 0x20be05782a8905b)) (q (w 0x4e2418c10f0885 0x20d60ac883381fa 0xa9a40ec81d0765 0x20de0d384af039a) (w 0x20e60ac81550d15 0x165c2dac6630b69 0x51241dc18704ae 0xadc14e483d819a))) (q (q (w 0x1064202851a907f 0x129c25f484187b6 0xbdc18a484386b2 0x211e1468536908b) (w 0xd14424c3c3066d 0x2cc09d484b86aa 0x17242eb484d82a6 0xbdc18b82d7109f)) (q (w 0xdd4367485182b2 0x17a2429c6c70d8a 0x117c195860f0caa 0x183e0d484ac88bf) (w 0x215618c87df0275 0x215e334866b0c29 0x30c09f485988ea 0x50242ec6d710b7))))) (q (q (q (q (w 0x194397485f80ca 0x159c33348618e1a 0x219630d861890c7 0x21a623a88678bbe) (w 0x17022fbc6450bed 0x170615085618ac2 0x1762435c80708e9 0xc64436c6690cd6)) (q (w 0x21c6339860490df 0x158c2e848738c26 0x172e33585ca90eb 0x21d430548778b1a) (w 0x41c084874890eb 0x21ee0b5885a90f3 0x167243ec8690631 0x27c0c385730c7e))) (q (q (w 0x21fe1a183ac813f 0x1c623fec42d0ff9 0x16f2440c78300ca 0x202415045bd8ce6) (w 0x22163fb853e9107 0xa84443c5bd0bad 0x222e12582d89113 0x164c15085630b85)) (q (w 0x223e2b0858e911b 0xab22d7c5650b5d 0x19ac33448918352 0x158e2b185929127) (w 0x1ccc3b082b70f59 0x225603281448b27 0x16da44bc0650459 0x15662ce82590ab2)))) (q (q (q (w 0x65244cc5e50655 0x13cc25c489b8f86 0x61c2af85a0913b 0xcac13c880e8abf) (w 0xbac04a82e68b43 0x216a44fc1db101f 0x125428e48a1821a 0x219c18c48a3891e)) (q (w 0x229e1f28418914b 0x1352454c1e109b1 0x43c09f48ab88fe 0x17d633985f4915b) (w 0x1482457c66b0c0d 0xcf41d848b188fe 0x69425e84ae9167 0x22de0d48230916b))) (q (q (w 0x22e637484f10dc1 0x22ee37084ed0dd5 0x22f617b82f50da9 0x22fe36882f50ea9) (w 0x230635d83050e4d 0x1c44461c4f50eb9 0x231e3f9813a918b 0x232624784950a35)) (q (w 0xdc40ee84e509ad 0xf0c273850889af 0x10b41ee841889cb 0x232e13382a889cf) (w 0x13bc3d448cd817a 0x1e4a468c719119f 0x234e36487af08ae 0x23561e384bb06c5)))))) (q (q (q (q (q (w 0x235e100820d09b1 0xb2a318c6730c61 0xc6a165c2cd0316 0x197432542cd8472) (w 0x191a46cc5cd0c97 0x236e2eb86738ce6 0xc5a46ec16b027d 0x19ac2df48df90da)) (q (w 0x218c32348e18c92 0x11e63ff84788c8f 0x13a2431c101027d 0xa2417448e38926) (w 0x213c16c48e58502 0x198c2a748e7862e 0x61c000859711d3 0x23b6259853c91d7))) (q (q (w 0x14fa477c5270a7d 0x149437748f18852 0x1926335864891e7 0x1da247ac361003d) (w 0x1bc247bc7cf056e 0x153c00048f391e6 0x149428a454f8aa2 0xa8440485408aa3)) (q (w 0x23ee1ff846a91f3 0x23f615a82b70d69 0xc5c47fc84f05b5 0x1d5c0ea87249203) (w 0x1c3415b871083ab 0x24161e383369207 0x23c22b2c5650ba5 0x10a423c85d38576)))) (q (q (q (w 0x23c6057814488f3 0x199a241c48f0905 0xadc18d49078b92 0x242e3ff85409213) (w 0x24360cb81d30461 0x1b72487c1e10459 0xf942234911856e 0x105a48ac1131227)) (q (w 0x110a20bc7fd017e 0x81c11649178226 0x6fc11649198402 0x247612982d89237) (w 0x14fa2fec6630bf9 0x198c2f8491f8a46 0x248629287908be3 0x248e1ad835903a1))) (q (q (w 0x1db2492c24b0551 0xeac20f49278576 0x24ae19e841c9253 0x6b2496c3e3088d) (w 0xd0c1d941ad9026 0x24be19e83369027 0x14f2498c2fd0d81 0x100c19b48839106)) (q (w 0x24d603283ae9267 0x106249bc33d0759 0xe44221493986ae 0x24f608781449277) (w 0xabc15d82ab0e55 0x25060c482ce927f 0xab24a1c0650765 0x199c2a641ad835a))))) (q (q (q (q (w 0x23a42f245678ace 0x14da2f2c32b0002 0x9a415648e98522 0x251e13482ec928b) (w 0x11ca240c48f0901 0xccc23448a5914a 0x7040ca446788ce 0xaa4156828903be)) (q (w 0x11a613482e905da 0x146a4a4c3e30831 0xf7c221894b8812 0x25361ba83ac87bf) (w 0x61a49cc939083d 0x101429b45598ab2 0x11ca4a7c51f0832 0x111a4a8c137100e))) (q (q (w 0x12a4241493b9276 0x2556335858c92a7 0x55416c88770271 0xdac2f2495785ee) (w 0x223c09d436786ce 0xc1418b436b853e 0x2216442831692b3 0xba2274c39909d1)) (q (w 0x159c302495b8222 0xd6c0104567886a 0x181e4aa860692bb 0x255607e84390fd2) (w 0xc4e23983130a7d 0x257e143829105cd 0x4e44b0c80708ed 0x259602783bb12c7)))) (q (q (q (w 0xdda4b3c0f3026d 0x107a4b4c33707b2 0x113c21c496b8686 0x246e48d823092db) (w 0x25be21b887308e5 0x182c288861b0c99 0x15742ea85f292e3 0x1c3a2f9c00106da)) (q (w 0x5bc0a1497384d2 0x25de134851c92eb 0x12b24b0c961026d 0x25ee0d38979897a) (w 0x1a724bec3b908ed 0x1854239497f82a6 0x17be2f7832a9303 0x10144c1c0cb0831))) (q (q (w 0x261e062869c930b 0x26164c2826b0a3d 0x147c4c4c0910831 0x14f424e82a09317) (w 0x19ac32c85bf1206 0x137422785470cd2 0x2bc291871f0e1a 0x101420c87190e4e)) (q (w 0x263e436854c931b 0x1c4417b8167062e 0x1c9c227826d0e1e 0x10b434e82bb09ba) (w 0x26244c6851f0e1a 0x2614392898d0a3e 0x1c7a4c2c7190e2e 0x51c09f498d89e2))))))) (q (q (q (q (q (q (w 0x264e4c687149323 0x110420184091315 0x199c2a34985930a 0x14842028988932b) (w 0x261426689978a36 0x18742f08958930b 0x1c4448186bb1333 0x4fc0a3816b08e6)) (q (w 0x17162f185c49337 0x20fa4cec2fd05b1 0x1c324cfc541093a 0x12b40cb81a70546) (w 0x16fc2718195097a 0x113c2a386690cd6 0x1c6405784dd0e3a 0x101429a85230832))) (q (q (w 0x146c39385210496 0x19a638b898508fe 0x19a41efc09507bd 0x19a64c2847f0a42) (w 0x1b5a4c2c3450829 0x4e24d0c67d00c2 0xcda403c475100e 0x19a638e866909c2)) (q (w 0x1b5a4d1c4210831 0xf6c19b49a582b2 0x46409686ba934f 0x4660a382ef01e2) (w 0x19424d4c4e1134d 0xcac29985ed0c22 0x26b604982a89357 0xcaa4d7c1a70959)))) (q (q (q (w 0x1c744d445e98bd2 0x25fc36b46698cd2 0x19f24bfc0c9017e 0x10e24d4c71102d2) (w 0x31421849b181fa 0xcaa4d9c415083e 0xa1c29b45ed8bda 0x26824dac51b0a42)) (q (w 0x1a724d0c15902d2 0x10a420c89b7817e 0x29c4a749b98842 0x2bc136809b0d76) (w 0x4ec38780f101ea 0x26ee38e88350272 0x1c7408684691335 0x7fc25f850888d3))) (q (q (w 0x10c423481e30312 0x26ec36b80c90832 0x11cc30e85e30b2a 0x11438889a11372) (w 0xdc41e184d9075e 0x1c9438e83370cd2 0x1aea234c719089e 0x58c42e86d70202)) (q (w 0x264a2cac14702b2 0x253a234c72708d2 0x25404781e3031e 0x19a426c893b0226) (w 0x1c5c38e833706e6 0x186c305446988d2 0x18163f286048c17 0x1f9622083751309))))) (q (q (q (q (w 0x134a42ec99908e5 0x4642a5494f86ee 0x1824336847312da 0x267a08cc44f0c2e) (w 0x2666388870d1206 0xc5c4cc82f712e5 0x186c2ef865f0b86 0xb0c0b384730c32)) (q (w 0x10843fe869d0e22 0x1c7428f824b1316 0x1c7c39284690666 0x261a30cc719089e) (w 0x25ce38889030586 0xd941da89a1075d 0x185c08c847108e6 0x25cc29f865b0cba))) (q (q (w 0x261420c87111372 0x148c202840b0812 0x11a438c844f0c32 0xc5a08cc7270e4a) (w 0x196e2a086198fee 0x264c40a84031315 0x1fde23481190e2e 0x1fdc20284090fc9)) (q (w 0x46623481190e2e 0xccc1bb83df0a41 0x11a61a1841487bf 0x134c28d840507be) (w 0xf7e08c866908fe 0x26d23f2c9070a95 0x46423f871d07be 0xf7e02781388233)))) (q (q (q (w 0x210a3fbc1c30041 0x125442348438922 0x14de24a8536908f 0x23a225fc491097d) (w 0x5ec0eb48e98812 0x12e624484b883af 0xdb2299c48d0a65 0x5ec0ec436d863e)) (q (w 0x14c6246853083b3 0x95a12cc17d04b1 0x5f412a425782fa 0x137e24584de84ab) (w 0x6821ebc32107ad 0x5fc23e41a182f2 0x11f6244889c82ff 0x2352273c0bf09cd))) (q (q (w 0x5f441d489d867e 0x2356161893e9077 0xd9a2f9c31f0be5 0x156c0004367863e) (w 0x15762ae80008ab7 0x22a9c5530001 0x155c00045558aaa 0x155e2cb81868003)) (q (w 0x61a2cbc599030d 0x16740c345998b36 0x61e2cf81868b37 0xcaa2cec5e70655) (w 0x18f427b432b8bd6 0x179e32084f68b3f 0x13da2f5c64309ed 0x19ac2c244f78c76)))))) (q (q (q (q (q (w 0x15ee32e857a8b0b 0x15f22b7c6450add 0x186c2c3457d8c36 0x15fe2f1857e8b0f) (w 0x187a2c4c5e30b11 0x198c2d145e38cc6 0x13de33184f68b47 0x165a2a9c6650aa5)) (q (w 0x19942ce45978cca 0x186e32a862a8b3b 0x16622aac6550aa9 0x19542f445998caa) (w 0x631f80008bd3 0xcaa2cdc63f0b35 0x1844300432b8c7e 0x156e308855a8c03))) (q (q (w 0x15d22f6c6110bd9 0x17542d545758baa 0x16ee2ea85ba8b57 0x5fa2aec5d50ab9) (w 0x12120bfc4870646 0x7144214485891e 0x175624a88e8890f 0x269a308c15712c9)) (q (w 0x46230fc1190e3a 0x3dc4ce462b87ce 0x18f6275871e8c77 0xc5a31fc9070a91) (w 0x12dc408464185ea 0x24c0d64643896a 0xba410081e68c8b 0x2bc20c465585da)))) (q (q (q (w 0x16e62ad85b88cbb 0x1482331c3ff1295 0xeb2332c51d0802 0xc0c2af466b86f6) (w 0x23a61e9896a9087 0xd941b4887f0e29 0x24fe1e9851e86d3 0x92c40b494b8496)) (q (w 0xd9e1b3843892cb 0x10d428884c70a8d 0x143421b44c79126 0x152a4c3c54b0c76) (w 0x149422b830510de 0x20ba4c5c15f10df 0x17b4316482f8496 0x137c2f686369327))) (q (q (w 0x12e24cdc1fb1333 0x10624cec5970c52 0x2686221899f811e 0x11122f9c3830be5) (w 0xf4c20c49a781e2 0x115c07b89869377 0x191604c8644930f 0x10d2304c64b0c11)) (q (w 0x1c740ca497192e2 0x26fe0b188a4937b 0x10624e0c1bd0971 0xe8c09c49c38186) (w 0x271e1e98434938b 0xf4c26983650869 0xc5a4e4c11908fe 0x165434e49cb82ce))))) (q (q (q (q (w 0x24c20a49cd82ce 0x137a4e8c41d139f 0x274e2a3854b03f6 0xd9e09c800906cd) (w 0x12aa4eac63509bd 0x152a4ebc3410976 0x1c4439385250626 0x3f41b387e88627)) (q (w 0x27164e2896c86cf 0x9bc18482c91379 0x1c3412a82e90552 0x92c35d855d016e) (w 0x3d407d80af0e1e 0x4ec1b3851301e2 0x208443886730272 0x1b5c4e986710cce))) (q (q (w 0x5fc4b883d31386 0x17bc31a85b70c42 0xedc2f4832b0bda 0x1c6c237839f0742) (w 0x108427686f30e26 0xf4c4dc425589e2 0xd9e174824b0a2a 0x3c408189c50dad)) (q (w 0x230417b870f06ce 0x19cc449854b05de 0x184c30a882110e2 0x149412a84750c3a) (w 0x1a7438887270b2a 0x1c9421384230852 0x92c0bf851284ab 0x25cc2af82a90c46)))) (q (q (q (w 0xbfc0de82af1206 0x152c29d853f03f6 0x19cc44987f50a8e 0x11cc30986150c2e) (w 0x1c443938525139a 0x1c6c27884ed04aa 0x12aa12ac7250de6 0x113c3934367890a)) (q (w 0x11fc4eb425584aa 0x1c8a2cac66908df 0x18ae27687210c56 0x1c84315846f1319) (w 0x95612a872309da 0x1c42315c4ed0e41 0x11fc4da4669939a 0x230633484728e1f))) (q (q (w 0x146a4b8c47f09a5 0xcdc4dec40507b6 0x27361a084ae938b 0x270629d89c10a7d) (w 0x1442314c59d0c52 0x195c33989d987ae 0x22642fe85250c52 0xf8c237811893b7)) (q (w 0x276c310817e93bb 0x1ff44cf49db8bda 0x1c74220844306e6 0x13841b984d293bf) (w 0x2194334847693c3 0x42422149e38cbe 0x19f41e6850893cb 0x1b5c0f1861103fe)))))))) (q (q (q (q (q (q (q (w 0x111407881050216 0xcdc270837309b2 0x14ec25989e507b2 0x276c1a383b913c6) (w 0x117422d85250d76 0x1124389871b0e3a 0x13b439089dd0e46 0x116438b84f10e3e)) (q (w 0x276e12a87250e4e 0x13b439083e513bd 0x10a434e84490e2e 0x276e39289db04aa) (w 0x274c4e0861b0c69 0x274c19389c08c37 0x224c3fa861a864f 0x230429286150c2e))) (q (q (w 0x276230dc3b9076e 0x18d40bf89d30652 0x155c2cc86010bc6 0x7ec0de8277030e) (w 0x152c2a3853b0a7e 0x185c33988930fea 0x186c23886130c2a 0x1c8c379871b0a4a)) (q (w 0x1c7c276872113ba 0x1c94393871709e2 0x11ca0dec25513b6 0xca62a5827790ae) (w 0x180618b886708e5 0x5fc4e9864713b1 0x226431086370bfa 0x55c33e461b8bda)))) (q (q (q (w 0xd8c23a86d7079e 0x193400d88650186 0x12bc28880c50356 0xd0425d847b083a) (w 0xdfc1db833713ae 0x26e41e983d90c36 0x1c4c38d871d0982 0x1c5c21184270842)) (q (w 0x125c29284290d3a 0x274a00dc7230c56 0x26321b1c5ed0c6e 0xf8c4dc401b8036) (w 0x95438b89db0036 0x6e3938725037a 0x26fa0dec01703a1 0xa4429b425585ea))) (q (q (w 0x25c41c8894e8c37 0x21ac09b462b88fe 0x191e13682ec8c6b 0x1bce38682bb053d) (w 0xaa238dc0a30135 0x263604788c1812a 0x110c28f80f11115 0x6e00d87189373)) (q (w 0x26fe2318461066d 0x169e2cc85a703ad 0x51c36b897f027d 0x11d442b854c93a7) (w 0x274a4edc45d05fa 0x206a4e9c6bb020a 0x1384269481b87fa 0x100c1ca87da93bb))))) (q (q (q (q (w 0x277e17b83168fb7 0x270a4f1c2f70631 0x99c15649e787a6 0xaa24f5c0cb13d3) (w 0xbdc45249ed84b6 0x237e46f854a93df 0x4da4f8c3e90a41 0xe5419b49f38166)) (q (w 0x269e22489a693eb 0xa724fbc26905d1 0xbf44c349f98496 0x5744e986d6930f) (w 0xd0c25549d382a6 0x1844bf814293f7 0x54c0b286d70cfa 0xff440a467d828e))) (q (q (w 0x27fe10281e293fb 0x16c236bc0c90dad 0x27422cbc23f0b2e 0x17c41b645b18686) (w 0x8f42af4a019132 0x102420088149407 0x281614882e88803 0x1b5a503c9bf0889)) (q (w 0x107c36bc0af0276 0x21c4504c43507a6 0x11cc30e86131042 0x1143fe869d0cfa) (w 0x21fc1d8836506e2 0x6c38a871d0686 0x25fc20e4a0b8842 0xc9e292832692ff)))) (q (q (q (w 0x27f2506c33d13a1 0x282c2d849fd8806 0x1072505c01b0e2a 0x26de2108429136e) (w 0x18cc2348421064d 0x144427b83d30c4e 0x11ec33988930fea 0x27ec30986150c2e)) (q (w 0x282c1da850108ea 0x130400d8715092e 0xc9e39385250cd2 0x240c27bc9250a25) (w 0x14fc24c82af12e6 0x185c33987f50a76 0x2772313c4730c26 0x139c19b463386e2))) (q (q (w 0x10a4506869d0c66 0x1c7c24186270842 0x19a43938525064e 0x6c38a871d0e2e) (w 0xc9e39287230e32 0x11a2313c3e51029 0xf1c19b83d913fa 0xdd438e887f0786)) (q (w 0x19a600d8715064e 0x136c102891503c5 0x19a4241837509a6 0xc9e00d8715064e) (w 0x184c32b86670625 0x19a6065896a8627 0xdbc19b81ab07b2 0x1c742d8887f06be)))))) (q (q (q (q (q (w 0x29404d4903838a 0x2496292854a814b 0xccc4d98871138d 0xd7c1bd81ab0626) (w 0x1c842d8887f06d2 0x12c44fd81c5136e 0x1c5c38c87250686 0x27ec25885011206)) (q (w 0x1ffc23943138686 0x25ce43c844286d3 0x121400d83130e29 0x25fa189c723064e) (w 0x1c741d6836f0ffa 0x18f24bfc9d30d3a 0xc4e19387210626 0x20ea193c0f10271))) (q (q (w 0xd941d749b384e2 0x274e19e8118938f 0x24b24d2c9a50e21 0x194429849dd86ea) (w 0xe444994a0b8bda 0xcbc084846a941f 0x46440a8447065a 0x110a508c3e306ea)) (q (w 0x282a509c51f012a 0x260a13fc27f07e6 0x9fc2a3498387ce 0x274c20a427f8a9a) (w 0xfa4089844693a7 0x1fb61b887ec942b 0xdc408c840d0759 0x285e1b883ac8233)))) (q (q (q (w 0x274a482c3c31209 0xf1c49b49d387ce 0x28661f38418926f 0x21fa3f8c7f10c39) (w 0xf9c4b54a1b86f6 0x1c8431e8a1d817e 0xcb419981190862 0x46600d87150626)) (q (w 0x165423789c90e2d 0x1b5c4b545959422 0x1142ca8a1b07c6 0x28222cac3430762) (w 0x20741d6804506ca 0x1c5c30f832f06ae 0x1ff434e867d1422 0x1c8236bc7190e3a))) (q (q (w 0x1c7c36b89c989d6 0x184c41088710b2a 0x1a7433e84730c3a 0x1c6438e81190ffa) (w 0x108400d87150626 0x2bc06586f28233 0x147c240824b12d6 0xf6c20285c50a36)) (q (w 0xcdc30f861d0d3a 0xf0c1e384710ffa 0x1c6438e8119076a 0x1c9400d87150626) (w 0x137428441198842 0x274c4e445958a9a 0x6c38a85b10e3e 0x200208cc3130232))))) (q (q (q (q (w 0x26da189c53b076a 0x1124313461f8686 0x1c6408c844f0e2e 0xc4a33ec01b0e2a) (w 0x12cc39289030a4a 0x18f41a189fb0962 0x1c6408c844f0e2e 0x6c38a87210e4e)) (q (w 0x18f430f87248627 0x6c38a87190626 0xd2c31443138e42 0x184c32b84770a76) (w 0x19f424283128c3f 0x2722189c7270e46 0x1aec082844506ea 0x113c38b844908ba))) (q (q (w 0x6c38a87190232 0x19f61f189e48c7b 0xc4c22e86bb0892 0x464393844f0e2e) (w 0xbbc18c43138e32 0x25c047896a8d3b 0x1bce21085b08daf 0x25fa0dfc1bf0355)) (q (w 0x46422787170686 0x6c38a87190626 0x1c7c31e89a48233 0x46638c83130232) (w 0x1c5408c83cb1351 0x1c6439383130036 0x46629288848037 0x3aa189c26d05d1)))) (q (q (q (w 0x31c09f463d817e 0x1c5e43a82da8e2b 0xca238cc0b306d5 0x584194471d88ba) (w 0x9dc2a3471f88ba 0x21d607b84368e43 0x59c36c80bb0d3d 0xbac394490382b2)) (q (w 0x113c3a0497f85de 0x269617582ef114a 0x26a639d84ed0e5d 0x27ba4dbc4f50e5d) (w 0x9e404f49c9889e 0x6d40fa80d507ea 0xc5c18c811f023a 0xbd430e85e10b12))) (q (q (w 0x21c44f38436813f 0xfd42d040d58842 0x4740da81f50712 0xc5c18c81f5823e) (w 0x3dc06a85d70b06 0xd2439a86f50e5a 0x9e60f682da81ab 0x1af436c890310c5)) (q (w 0xfd60a3816302b2 0x160e18c89e312fd 0x5ac2d0c10110b5 0x240e11c872a90b7) (w 0x112422784450e61 0x217622e885c92ff 0x274e182845d1149 0x74c0f082d70e51))))))) (q (q (q (q (q (q (w 0x137439e883b1156 0x14bc29281b50476 0x1c7c4ac83190a9a 0x279e39a830508ba) (w 0xbdc39e882d0e51 0x14fc18b852505de 0x1af442d869f0586 0x159444987f513ce)) (q (w 0x187430a86170bc2 0xfd439f874108ee 0x1ce4276873b0e56 0x17c33f83bb09e2) (w 0x20b638688610e66 0x1494227885906c5 0xcdc39e873106fe 0xd041ee83e707ca))) (q (q (w 0x109c211841d0832 0xeec064882d0842 0x13b4278867f0e72 0x1cdc386886100be) (w 0x1cfc3a087350e5a 0xd8e395873307ea 0xbbc17b82e90e51 0xf94398844f114a)) (q (w 0x240c4b584210132 0x19fc06485b10dae 0x13cc397873900c2 0x1d041fa836309ea) (w 0x1cfa1b1c7330e56 0x784176482d8586 0x279e228873290b3 0x8b24f7c2fd0a99)))) (q (q (q (w 0x1c34504c2db03a6 0x178441683169423 0xbd40b7869f028e 0x1cac0b686bd0e52) (w 0x19fc1b1808f0286 0x11cc214873e943f 0x279c0868a1f0c3a 0x1ccc0a3810f0e62)) (q (w 0x5b435e816f0d3e 0x19fc1b1808f0286 0x240c2b28a10943f 0x11cc12a861d0466) (w 0x27c23a425585ea 0x279c17a825501aa 0x1af40bb87310e52 0x1bd4080810f021a))) (q (q (w 0x1c407883630e6a 0x13c439c409f943e 0x20aa12ac72f01ab 0x27e3958363013e) (w 0x1cca481c98f13c5 0x57c395409f813e 0x287c04f81010d7a 0x27c0648144813f)) (q (w 0xdd4398409f86c6 0x263e276873a86c7 0x279e21482c30c01 0x1572508c4f30e71) (w 0xbfc18b4a1f81f2 0x9ec2a54a21857a 0x155a13dc2ff062e 0x278a511c235046e))))) (q (q (q (q (w 0x25fa512c2f711fe 0x8821b1c44f06c6 0x153c02b813b001a 0xc0c16080fb0aae) (w 0xc6418d827b0872 0x16bc41088711126 0x187430986150bc2 0x139c497841c8b5f)) (q (w 0x1084214869f017e 0x1c32497c73f0e6e 0x1cb40e985af03c2 0x27c36c87350dea) (w 0x11cc17b8729134a 0xd8c39f892f114a 0xdd4398837106ca 0x9b439e436387ea))) (q (q (w 0xbb4177854b0a4a 0x16be30a889305d6 0x2c434f87fd0831 0x153c02b813b015e) (w 0x16bc0f0870d1446 0x1cb439b836304f6 0x17841b887350dea 0x1854449861d1042)) (q (w 0x10d41e980fb01e2 0xd944b680fd0e52 0xdd4398861310e2 0x1d04395809f0db2) (w 0x24bc23943638e7e 0x269607d855a925f 0x288e11a8237030d 0xbb2513c3710fdd)))) (q (q (q (w 0x28ae1758a298506 0x1442516c7370329 0x113c3994a2f8a4a 0xb042af4a318e82) (w 0x270429f83030c5e 0x224c3fa8a210a96 0x187430a86170bc2 0x1b64395815908e6)) (q (w 0x1cd437a8525013e 0x1fec39e83470842 0x1d041ab84f10e72 0x1ccc1af84ed0e76) (w 0x200431449c18e7e 0x116c22c81690776 0x1cac33f873309e2 0x108439a872d048a))) (q (q (w 0x270427a870d068e 0x1cf43a0873f0a4a 0x1ce4276873b0ff6 0xd1e1af835709e2) (w 0x11744bf81090d79 0x14242558733099a 0x27045188731068e 0x13c439d87390e82)) (q (w 0xd741ab835f09da 0x1ce433e8366868f 0xeb41ba873b09d6 0x113c22e87310d7a) (w 0x1cbc1ae835706be 0xd9e3a08449068e 0xeb20dfc225037d 0x1cbc0df8509099a)))))) (q (q (q (q (q (w 0xec439c84af0956 0xd7c1a3872f06ba 0xb4c394462986ae 0x4e4265854d04da) (w 0x208431888930a3e 0x187430986150a6e 0x1d044718473031e 0x19fc26e815707d2)) (q (w 0x18c1b285090db2 0x19ac02281bf10c2 0x13bc386881d075a 0x11ec314873b090a) (w 0x108439b84ab095e 0xd5c1af832f065a 0xd9c1a3872f06ba 0xd8c23946298e72))) (q (q (w 0x18c36c867f02ae 0x1cdc40e83ad10c2 0xd741ab832f0842 0x1cec1b383470e5e) (w 0x18a4279870d09d6 0xff450943478e66 0xd9e3358403080a 0x6fc2848393066e)) (q (w 0x1cdc25584af090a 0xeb42758739068e 0x1cec276872f0762 0x19ae50e84308c53) (w 0xd9e335833306cd 0x160c2f7823b1405 0x3c422d8459077e 0x288409c8473100a)))) (q (q (q (w 0x197c2f0882110ca 0x12c429d82270cc2 0xd9c39e84850a4a 0x1d04395873307ea) (w 0x108439a86f50e5a 0x218436c8045068e 0x1c341d880630cfe 0x12cc276872f09de)) (q (w 0x13ac39c86290e7e 0x27844e243678e76 0xd8c497458388fe 0x1cac399844f07ea) (w 0x25341d687310e82 0x7842d7462986ce 0x16be09c872901e2 0x1c3404f86d91066))) (q (q (w 0x1874410873f09ea 0xfd43a0844f08e6 0x1ca2335c7330e56 0xe8c11689b103c2) (w 0x184c438866b008a 0x27c36c844f08e6 0x1cac39983f50e82 0x200627a870d048a)) (q (w 0xa4c22e82af11bd 0x1ca435e830d117a 0x6940848095145a 0x8b411781dd03c2) (w 0x218639583f50e82 0x184c30f845b08e5 0x218402281390b16 0x110c39e80f10a4a))))) (q (q (q (q (w 0x91440087310b06 0x108439a872d0e6e 0x27c36c8367068e 0x1014203840307d6) (w 0x1c34278873907fa 0xfd43a0873f09ea 0x18a4397872b0e66 0x19ac398461f8666)) (q (w 0x13c30880f10886 0x1cbc399861f0cfe 0xccc20183fd0c52 0x27c36c83670842) (w 0x1cbc027866a8c3f 0xf4c21a8365075a 0xd9c21880bf083e 0x184c43883470c3e))) (q (q (w 0x1b640ab844f08e6 0x28ba314c421013e 0x160c4f0873d08f6 0x184c33986290e62) (w 0x10840ab83bb08ee 0x13c439c809f0db2 0x2fc20f83d30e7e 0x285c39787410862)) (q (w 0xd1c1b38737066e 0xf9439845838c3e 0x160c33f88010c53 0x108421880bf083e) (w 0x187c19b8a170e5e 0x1ccc1b38737068e 0x19ac314841e86cf 0x1b64218804f017e)))) (q (q (q (w 0xccc1a38421013e 0x160e1b383cd0cfe 0x1b6430fc0fd0c21 0xbdc49246298e62) (w 0xf44400873090c3 0xd9c3ed84210882 0x160c19b83fd073a 0xc9a497c737068e)) (q (w 0x8b44108443008a 0x2004268861d0e62 0x1cac2558159100a 0x140436c873307a2) (w 0xed4210809f0a0e 0x1ce41ce83670fb6 0xff427a870d09e2 0x1cdc1a38583066e))) (q (q (w 0x9141164327925e 0x24be0f082ea8b07 0x8b24bfc0af12d5 0x13fe0f088a909fe) (w 0x1ca24e0c47f1379 0x11dc454861d1046 0x18c33f815709f6 0x27160228733076a)) (q (w 0xecc4e283cb00cd 0xd8c40249c58db2 0x1d043958157089e 0x27141da83cb0cfe) (w 0x1cbc1b384210e66 0x271604f86d9064e 0x1cdc1b387db0c4d 0x1cc2193c3270e5e))))))))) (q (q (q (q (q (q (q (q (w 0x3a2193c327138a 0x149429d49c582e6 0x12ac259873f1407 0x13ac39c873d090a) (w 0x132416e4a1d8e76 0x8b2264c0fd1362 0x9b43944a318482 0x287428f824b0992)) (q (w 0xf0c19b83fd080a 0x113c2b28737068e 0x21c430b87f50e82 0xed423b861d0c26) (w 0x1ccc1e5867f02ae 0x1cec276872f06ce 0x250a264c421064e 0x10cc26486d906f6))) (q (q (w 0x1cbc1e184ef0e1a 0xd9c193873b09da 0x121428084aa8993 0xff426487311426) (w 0x1cbc1e18337080a 0x13ac39c834709da 0xd9c3ed83270e76 0xd0c39c43278e6e)) (q (w 0x246c0d7823086cf 0x1cec27583668993 0x1c3427983669427 0x6d40fb883a86cf) (w 0x278c16c854d062e 0x113c13d80fd05ee 0x28ce2858952943b 0x1ca4269822f143a)))) (q (q (q (w 0xebc27f84fb0a0e 0xd8c04f86d90e6a 0x224c30e85650bc2 0x1cac1fa84730c2a) (w 0x16ba1b1c741089e 0x1b641b18045106a 0x1874410873f013e 0x113c39583f508e6)) (q (w 0xc9c21083670e82 0xd0c24189e086c7 0x1cc44fe8337064e 0xd9e39b834706c6) (w 0x148c3f7871f0cfd 0x1ca428f870d05fa 0x25427987410d7a 0x24b439c81090226))) (q (q (w 0xd9c1ba834307c6 0xd8c39889fd066e 0xc9c1a384210e6e 0x13142a443638e66) (w 0x111404b844086cf 0xc9c1b18a1287eb 0x40c30886d886c7 0x1af40f082eb01e2)) (q (w 0x278c17783050e52 0x11dc30e85e10632 0x1cac33f83bb02d2 0x151a27fc233048a) (w 0x110c4498731089e 0x184423b80f10c2a 0xc3414945af8776 0xb2c0848113012a))))) (q (q (q (q (w 0x12b43fe81a5145a 0x1cc42208443099a 0x14942d7867f1002 0x1b64395873d02b2) (w 0x27c26e84e31382 0x10843a084ff0a12 0x13c439c84ed0e76 0xd8c39784f50e1a)) (q (w 0x101420384030e7e 0x1cdc1a3833707fa 0xb0c3fe869e8527 0x270439e85250a7e) (w 0x1ce4276873b0842 0xd1c19b873f09e2 0x1ffc1b1872f0e6e 0xed43a08421100a))) (q (q (w 0x1b62149c2930e56 0xa4e149830d813e 0x54c2d7c2f70231 0x1b6439588d50e7a) (w 0x104434f809f1082 0x8ac0f087290ffa 0xa4c27f84a70946 0x108439b83370e82)) (q (w 0x13b439d8327068e 0x13d438684f10e72 0xa4e39f83630e5e 0x8bc39880450cd5) (w 0x142425384a313c2 0x13d438684f10e72 0xd1e276873b09c2 0x1c341a384ff0e81)))) (q (q (q (w 0xd1e276873b09ea 0x1ca404f84410c51 0xe3c1e688a90cfe 0x138420683470fb6) (w 0xc9c21087370526 0x13d438684ed0e76 0xa4e39983630e5e 0xdea193c0650761)) (q (w 0x21cc21a4347871e 0xe4c1bb436388e6 0x6ba1bdc4db09aa 0x69411544a3838a) (w 0x4b4105804089ff 0x100c22146298256 0xc1446f466b866e 0xf1e1e383ac8e1b))) (q (q (w 0x12c4259819711f1 0x24dc424471f8956 0xe3c1e843ad875a 0x19ae49d866a8fdf) (w 0xc3a400c0c91279 0xbdc46f48058506 0x2126444831a9083 0x111c22283ff13e9)) (q (w 0x207a444c35510e7 0xd1c1d8481f87ce 0xec440d841c868f 0x22b606488ac9037) (w 0x107c20c83570689 0xaaa49ec3e511f3 0xad442449f58352 0x12c40e281aa9093)))))) (q (q (q (q (q (w 0x12dc47541ab8956 0x284e04a81ac8957 0x287617a815f0631 0x27fe26d89ff09a5) (w 0x12c251ac0c9027d 0x22241d74a378686 0xd0c0d548898766 0x236646c85149473)) (q (w 0xd9451dc4dd09b1 0x28fe129829c947b 0x1244520c9fb0f65 0x206c4b54a43891e) (w 0x2072409c3431026 0x12ba40dc3fd081a 0xd6420e4a458686 0xd04335435986be))) (q (q (w 0x1072335c41f0832 0x10c420c4a478842 0xf7420184189493 0x293613581ac9497) (w 0x28ea527c23913c5 0xed44e34a3b83a6 0x294604882a6938f 0x24c28f4a538556)) (q (w 0x13541c984da94ab 0x14402d867894af 0x1b84026868680a3 0x55c341405180a2) (w 0x146a0abc7610dba 0x3cc3624a5987c6 0x11ca52dc7470dc2 0x138c26a4a5d88ba)))) (q (q (q (w 0x29862ad85a894bf 0x652531c11105d9 0x1d940ca4a658dce 0x1474332884694cf) (w 0x2ec086814494d3 0x270c072814294d7 0xda61b4853e94db 0x29be15680950e29)) (q (w 0x147a538c28905cd 0x7041154a73812e 0x1941bc4a75838e 0xbaa53bc4471276) (w 0x29c253cc1db1232 0x114436a4a718502 0x3045364a7b889e 0x1b4c21486988183))) (q (q (w 0x1e7c21486a894db 0x29fe1ac84be94fb 0x23e2540c1011469 0x43451a4a8387ce) (w 0xab411382ec946b 0x24ec1bc4a8584ce 0x29dc4004379888e 0x29de0f0811107ca)) (q (w 0x25ba543c52506d1 0x2641764a89889e 0x1b1c22e87a09517 0xeec34a4a7b94f6) (w 0x2a3e490878c951b 0x14a438586430f95 0xba2548c4890a4a 0xa141734a938122))))) (q (q (q (q (w 0xdee0f0837a850b 0x24fa54ac1e109b5 0x29ec469493f8a46 0x111c04c82e891a7) (w 0xf9c28f4a978226 0x29ce53983129533 0xf4254dc1dd14bd 0x7a453a4a9d8666)) (q (w 0x640754a9f8312 0x2a8e022822c9543 0x110a1e7c3cf066d 0x113c3714aa58216) (w 0x2aa61e18a16954f 0x2aae1af83570ff5 0x12f425681a513fd 0x136c102826d14ca))) (q (q (w 0x25e2556c47f12e2 0xccc4da4979834a 0x254048866b06ee 0xd0c23f86e70132) (w 0x2abc1f38520955f 0x14d45564aaf88fe 0x11fc33283db0a36 0x2ac653482a8955b)) (q (w 0x1b9c1f38aad1369 0xdda556caaf08fe 0x12ec19b4aaf8666 0x26428e4ab389c2) (w 0xf9c4da4ab58a36 0x11fc3738ab50a6a 0x147433285368a6b 0x11fc29a80990a3b)))) (q (q (q (w 0x6ae13581aa956b 0x7740d58ab50a41 0x12c40e2853514ca 0x6ae55687fb08fe) (w 0x2acc53282650cc9 0x12c40e286e714be 0x6ac26a8aad0ff6 0xdd41d741ab88fe)) (q (w 0x14d6214869a838b 0x8a2332c0c714dd 0x1bb2114c1d3008a 0x5244f947fb8356) (w 0x112422188d28293 0x19e40b486e493e7 0xe5c26c48399072 0xbd40b1887c872f))) (q (q (w 0x13a624984e890fb 0x28c20abc83902ad 0x23244da483983ba 0x282e2468a0a936b) (w 0x274a500c31f1401 0x122432149d382c6 0x29962938a908c87 0x279a537c26d14e5)) (q (w 0x15b402e49e782ce 0x1d3c0ca405d8aaa 0x22261ba88888adb 0x1a5a253c4a70945) (w 0x1b12539c7910776 0xdda548c6770776 0xa0c1544aad871e 0xcd4249894e9567))))))) (q (q (q (q (q (q (w 0x26447c4ab5891e 0x31c13582ac956f 0x5760ae86c09573 0x2492025c04b00f1) (w 0x1efc0ca4abb85fa 0x230606388c0957b 0x27d255fc0c7112a 0x1a41174ac1819a)) (q (w 0x2b160ee822a9587 0x20a563c39311c5 0x3141544ac980c6 0x2b361348a689597) (w 0x1efc3dd85250f85 0x123c0ca4acf832a 0x2b4e12d819495a3 0x2b5636984570f3d))) (q (q (w 0x2b5e36884570f39 0x203a56cc5250e7d 0xd408f4adb83c2 0x96c17240358062) (w 0x32c15442e5860e 0x107c1ab893295bb 0x99c56e49338832 0xa9e0d482a695bf)) (q (w 0xaa415581a715a5 0x10dc49f854a95a7 0x11cc42b8924927f 0x1bb40d586ea95c3) (w 0x2b96129829e95c7 0x2b9e5388a7515a1 0xb724bbca0512ed 0x110407883d311b2)))) (q (q (q (w 0x6ec40848d9888a 0x20463db81948377 0x1f12502c7870329 0x1b1a574c4f309de) (w 0x8aa575c0fd01e6 0x1ae2576c19703a6 0x1afa577c0f701fa 0x3340a14af181ea)) (q (w 0x11c6214847095e7 0x65257ac7a50329 0x24cc2214af78f66 0x1f6257cc3e31276) (w 0x5221aac35506ba 0x101442347d981e6 0xdcc26c4afb8a3e 0x2bfe1e5850895fb))) (q (q (w 0x2c0615a8151062d 0x75a27ec4fd09a9 0x2c0e16b82d9005e 0x2c161358a550551) (w 0x231a52ac09114a9 0x194a583c239009a 0x9d412b85310b76 0x13d4277878a8a63)) (q (w 0x2c26134851e8b77 0x160a4c4c0991311 0x63c4a04b0b80be 0x2c3638b84389283) (w 0x137a587c0a101b5 0x11642f646378c6e 0x2c4e16189ca9623 0x17ba421c2ff1085))))) (q (q (q (q (w 0x25f258ac45b08b2 0x116c588497d884e 0x68600681a09623 0x1442528ca5113e9) (w 0xfa448b4b1787a6 0x50602f814087d3 0x214258cc55d1629 0x29c41674b1b8496)) (q (w 0x13442234a7194ea 0x2c7e07c854e963b 0x13624eac59913a9 0x145a590c4e106e2) (w 0x138457e43d787ae 0x224c457893e95fb 0x2c8e022822e927f 0x1792592c0b70a9d))) (q (q (w 0x8c1fd80090692 0x11cc23a854b0712 0x47c08e8139026e 0x161c2b188650cce) (w 0x117416c85d10b92 0x18d2011c2fd01e6 0x3a21c4c0fd089e 0xa3c47ac0ed11ea)) (q (w 0x168c2ab4b278512 0x2a8e55188328b47 0x2ca62eb85c91239 0xa72595c371075d) (w 0x5fa0ccc2b90332 0x144a2f1c5570bc6 0x18840c3817f0a52 0x15c029855a965b)))) (q (q (q (w 0x2cc65928556965f 0x222c22780fd127d 0x77426c493f81fa 0x7fc10484d89667) (w 0xf3e1e683ce8413 0x2124d9c9b305ad 0x6a452840858076 0x1fa441782d894a3)) (q (w 0xc642eb858b0b92 0x7344d7482f81fa 0x15041f98532935f 0x2a40964b358a7a) (w 0x2ce60d18a52966f 0x2cee36885250da9 0x2cf63e684ed0f19 0x96259fc2b70d79))) (q (q (w 0x113c3cf45b98b72 0x8e44844b418fae 0x15542c080fe9213 0x1556117801a81ff) (w 0x8cc0228197042a 0x5f60be85b8842b 0xacc2c0c23d0635 0x2d0e227854a8b73)) (q (w 0x1b125a2c04d10a9 0x7843934b47860a 0x1c9e27684f50fa2 0x6ae45d81ab1171) (w 0x2d125a4c197104d 0x13cc3c44b458472 0x3d44a84b4b89ea 0x113c1dd878092a3)))))) (q (q (q (q (q (w 0x1a7a5a6c47308ee 0x1a8a416c8fd105a 0x1ac2493c8fd124e 0x68c1174b4f89da) (w 0x2e42a9857696a3 0x154e22889508173 0x6522bbc8c90f75 0x113c34448c98f76)) (q (w 0x113c3af46898d2e 0x2a9e55386f092a3 0xc625a9c4ed0ef1 0x172c2eb82db0426) (w 0x1ba25aac58d0b16 0x3dc3624ae395c6 0x8745124b578f02 0x3f45aa88330432))) (q (q (w 0x122429d4b5585ee 0xe1c4cd4b59891a 0x2124cdc5470a96 0x85c2e04085848e) (w 0x210c58a45c18b1e 0xa1e143819496b7 0x4aa5aec0fd0e51 0x2ac0954b5f807a)) (q (w 0x2a407440ab88c2 0x7560ea87ce96c3 0x2b2a5b1ca1f1629 0x83a5b2c2c704be) (w 0x83e01d81df09c6 0x2d9e0b181690ced 0x2da636283071409 0x1e3a59fcb3f0da5)))) (q (q (q (w 0x2af25b5c72f056e 0x1b12516ca2d056e 0x113c3cd4b6d82c6 0x82c0954b6f8fa2) (w 0x534360420b8616 0x7fe0ff81948617 0x1bc25b8c0f30271 0x1a8a5b9c7591066)) (q (w 0x1a6a5bac15902a6 0x1e3a5bbc15902ce 0x6525bcc6a70852 0x10a43ab4b7b8f2e) (w 0x1a54214867496fb 0x11cc23a8b790776 0x1adc21487d68ceb 0x2df65be86a096ff))) (q (q (w 0x1e425c0c45d0da5 0x29ca5c1c6c508ba 0x2e1623b8473089e 0x2e1e33a844f16fd) (w 0x2e125c0cb810fad 0x10044234b85970e 0x1e8453e8b4c8803 0x19d633a8b850d12)) (q (w 0x107a344cb730f41 0x3f43d04b4d8952 0xe542324b738eb2 0x2e1e1b08430970b) (w 0x1a4a5c4c3330861 0x1f3a5c5c78d0776 0xd0c20e4b8d89de 0x107c1ab8430971f))))) (q (q (q (q (w 0x13d43704b918832 0x2e5627986e89727 0x2b825cbc0f50e91 0x2e6e22e8b9985fa) (w 0x1baa5cec37513fd 0x1fa43634b9f89de 0xdd443f4ba192ce 0x2e9636581949747)) (q (w 0x25da3f5c0910fd5 0x62c593497784b6 0x83e123820e964f 0x2662123c2891565) (w 0x122c4ea49998916 0x2ace0aa8b4493ab 0x8a0aac155160d 0x11fc28d4023829a))) (q (q (w 0x83e184820e960f 0x21720a6c14d0aa5 0xcbc54e455382c6 0x816102819490bb) (w 0x131e4578649098d 0x2a7636680f70f31 0x2d163e684eb0f8d 0x2e9e3e884eb0f95)) (q (w 0x2ea63d384f10f05 0xfd25d5c4f10f21 0x11ca5d6c54d0892 0x13ac3a84baf889e) (w 0x13ac3674bb18ea6 0x13ac3cd4bb38d9a 0x1343484bb58f32 0x2ee62278798976f)))) (q (q (q (w 0xeba5ddca6d0d91 0x21d25dec4d90446 0x172443882d91296 0x252e07982d890eb) (w 0x10844dd4bbf85fa 0x2aee22b8aba9377 0x1f2a5e0c4ed0f11 0x112440a4bab9756)) (q (w 0x2f160ed81949787 0x229a5e3c26b15b9 0x2ddc36e4bc98196 0x25dc28e4bcb96ea) (w 0x2f360b6871492ef 0x2f3e13380cb0359 0x40453d88bd0c01 0x19455f8145055e))) (q (q (w 0x5bc4504601819a 0x25d602f89749143 0x2f4622782771685 0x5da5e9c0990559) (w 0x99c1744bd580be 0x1a8c06288a697af 0x3a25ecc4210852 0x260a5edc0a302e2)) (q (w 0xc2c36e4bdd8842 0x25404781ac8617 0x10dc1f78a0097bf 0x205c44243ef8872) (w 0x78413382ec9403 0x58c0ac86b897c3 0x1b82185c30b17c7 0x1ba25f2c75d02b2)))))))) (q (q (q (q (q (q (q (w 0xc2a5f3c76702b2 0x15945044be9820e 0x2401684aa9413 0x20d43f484390a82) (w 0xbc441088710fea 0x1874309861705e6 0xb0c07e847313ce 0x10ec28784a08957)) (q (w 0x74c1b2833905ba 0xed411683af0762 0xc6c23b8233042a 0x1594438862510ca) (w 0x198432b865f0bc2 0x2c3a287c0450a82 0x200c30e85290afe 0x11c00a83c108ee))) (q (q (w 0x17ec2b485730aba 0x17a42ce832b0bde 0x2428784b7096a 0xb0c07e88350fd2) (w 0x56255844b089a 0x139c3fe8a0d066d 0x143e0658a4c8783 0xb3a2b4c0c71129)) (q (w 0x26c0d1828b01c6 0xf9c5e38983055a 0x1972145c0cb04d6 0x13ac37545e98842) (w 0x1d9c27587688bf7 0x20e00b80828cbb 0x2a1a506cb4b0035 0x2e9c5a28a4d889e)))) (q (q (q (w 0xc5c1778bd6950f 0x1ed43bc899a97d7 0x113c29284c708ea 0x224c4328ba7168a) (w 0x19745f585d90bbe 0x108c213841907a6 0xabc0658a870842 0x131e5e78be115be)) (q (w 0xbb40f0848112ed 0x131e2638bcf04d2 0x131c5e78be11769 0x16061608580898f) (w 0x1f2a4bbc4f30ea1 0x13c43a34beb89e6 0xbdc5e84bed8ea2 0x1f2c5f8c52517df))) (q (q (w 0x13cc3b387510f8e 0x19144d14bf38036 0x143c2638bf30196 0x19165f88ba68a1f) (w 0x1e445478bef0eb9 0x126415784f697df 0x1fd427bc53b0a7e 0x2fc630986170ce6)) (q (w 0x2fce227852508e6 0x2fd63a887550eb2 0x2e2322c6450cb9 0x12ac3f48009005a) (w 0x1c2c3bf86891362 0x2fc429288f30ede 0xa542788bef0ad2 0x21c430e88210196))))) (q (q (q (q (w 0x185c3fa8b590c26 0x21843e540b988e6 0x185444980b90ece 0x2e60658bf508e6) (w 0x139c1e089051655 0x1a2400a80450d6e 0x1dfc38587c30f82 0xbcc5328540802b)) (q (w 0x143435b82d90586 0xd941b8843b0782 0x1502430c77f0f86 0x14a4532855f0582) (w 0xbcc11d831896b3 0x1a5c1df85ef16b2 0x1f0443083af00c6 0x13dc1da877f0e16))) (q (q (w 0x1fd42eb861308ee 0x162c2e588af0c92 0x3f400a858d0b1e 0x13c45f78569154e) (w 0x113422787cb0ede 0x191405c844b08a2 0xf0205cc0cb17ea 0x1e3435984f78c66)) (q (w 0xbdc278844f13ce 0x1f1c3dd8b450faa 0x120c5fa80b90ed6 0x2e6263850f0196) (w 0x15b412084e30a11 0x212c27582c70ea6 0x15b63a7875116fa 0x191622785251081)))) (q (q (q (w 0x299a324cba70cba 0x1d7416383c109ae 0x226a26bc7650d46 0x19145bf82c71536) (w 0x135e157842909ae 0x13c43b386450f95 0xabc241864909ae 0x904449859489af)) (q (w 0xb1c18b88c90bb2 0x1acc425844f05ee 0x135c3b587bb0faa 0x32c210841d0852) (w 0x68c243856d055e 0xf7404c8bd315ba 0x2e421089a3083a 0xa2c28784c70196))) (q (q (w 0x68c11540b98a1e 0x2ce40ca44d78486 0x13cc00d450f84ba 0xaa22cac7990adb) (w 0x1e5c08c82af0a1e 0x1e8417b879d0196 0x29f2287c75f0e92 0x2a6c3c0850f09ee)) (q (w 0x120c2ca8bb509e2 0x131c05c87990f2e 0x131c1458594898f 0x2f845e740b98172) (w 0x2d145708ba6898f 0x143e1f2844289ef 0xbbc27b85958892 0x131e26380b917ae)))))) (q (q (q (q (q (w 0x131c2108bc90171 0x1a4c04186b2898f 0x191627987668107 0xbdc57046498036) (w 0x137422487209083 0xdd4390c4d3088a 0x1d9c32e84f10eba 0x1dac5ec876f0a4a)) (q (w 0x2644d648618906 0x11241578443135b 0x2ec417b84f70232 0x2b8227bcba7168a) (w 0xdd45f682f70b2a 0x2eb22cac5250e42 0x111426e844904ee 0x13c43c6837509a6))) (q (q (w 0x16543aa87c705ee 0x9de43084f70906 0x1e442cac3751225 0x13dc13b87cb09e2) (w 0x9de05c84c710c2 0x9dc263c4211791 0x27743c442778172 0x6c27984f515d2)) (q (w 0x1f1205cc0b904ee 0xa2c05c44f79782 0xabc56e40b984ee 0x2e404a8bb5150e) (w 0x23c04b89a284ef 0x9de05c82770517 0x1c863b7845d0d81 0x2ecc29288bd0e39)))) (q (q (q (w 0x2d145d38bb10cba 0x9dc26381130212 0xeac11642778172 0x25c27e84db083e) (w 0x2f3c0f0837b011e 0x44c05c848304ee 0x7b441d44fd8172 0xc5c16c82db0582)) (q (w 0x14bc30e85e10aca 0x2f442398ae1091a 0x1f164e482f7089e 0x1d9c3b58bf30edd) (w 0xa543e28bf490c3 0x11341798a648f8b 0x12ac589853f0a82 0x162c35b87f50bae))) (q (q (w 0x65400a82c70b1e 0x1bc415781a3022e 0x180415482ad022a 0x1d64279801b1536) (w 0x1f0c385877f0faa 0x21843e287c10f96 0x25413b848301e2 0x25c04788f9073a)) (q (w 0x280200ac0b909fa 0x1e843a4852505ee 0x23c00a875f0f3a 0xa2c27e80b9012a) (w 0x1c845cc40158172 0x1d0c3b5876f0d82 0xa2e182871c822b 0x22f43628bc30651))))) (q (q (q (q (w 0xa2c36686bf09e2 0x159413c883a8517 0x1d5430e82c10046 0x154c3bd87070dda) (w 0x14941828a5d13a6 0xa2c2468b3b0a5e 0x74c406847284f3 0xdd440a84db0892)) (q (w 0x1d6427888bd0f22 0x42408a82790f96 0x120c0788097021e 0x9dc27e8015098e) (w 0x1e2a00ac0b9052a 0x45627b84eb09e2 0x2e213bc5fb0dd1 0x9e62408015103e))) (q (q (w 0xdda145cbdf0171 0x8b428484d9074e 0x12fc12084e303ba 0x68c197833315a2) (w 0xab428f828d108e 0x23c04b881f0552 0x9e405c828b012a 0x100447c428b802a)) (q (w 0x23c04b851f0552 0x5413c828b012a 0x51c38a40158172 0x9e62798be68173) (w 0xa2e00a801b0172 0x521bbc0cd1425 0xa2c1bb801b04f2 0xa2e331846484f3)))) (q (q (q (w 0xdde03187ed0781 0x1d9432e84f10eba 0x2e45f38bcb02ae 0x22e21e0c01504f2) (w 0x564373827706ee 0x9e40ab8bcb0782 0x1a0a05cc0150172 0x5865b386c102c2)) (q (w 0x23c080814300be 0x18c0434377828e 0x23e4273884b01ce 0x91456e841f0832) (w 0x121c2498afe810f 0x107c47c8087055a 0x18c2c14087848a 0x23c04b80868783))) (q (q (w 0xddc5e58157012a 0x9e400a81470172 0x1b9c0ac8764802b 0x2e61e583b0810f) (w 0x543e484f30e49 0xdde27887c884f3 0x9e42b4878f002a 0xdde1bb878e8803)) (q (w 0x24fa200c0150801 0x1f3a243c5cb05ee 0x32c57c44ab89d6 0x13f65f084aa89ef) (w 0x174418b896505b1 0x26ec23945698bbe 0x15a43058865086e 0x3f43eb82f7089e))))))) (q (q (q (q (q (q (w 0x1f2406584fd0eae 0x1db420086ef02b2 0x9e600a879f04f2 0x10061ba88731299) (w 0x24f227ec8ff1439 0xf9448b45698196 0x17ee46d85108b07 0x25d2300c0f11239)) (q (w 0x32450c46638186 0xc1429288de8e2b 0x1c961f283788e3b 0x10da3e1c9270e55) (w 0x13c34b47c581fa 0x212e17b89e6901b 0x1e0a430c85d1709 0x5643b448db97ca))) (q (q (w 0x5643af49138f52 0x244c375493d8dc6 0x3dc17e8b0c8dd7 0x274e15d871e92cb) (w 0x1f824eec5e113bd 0x1192500cb010166 0x6a197c32d065e 0x13b43b44a138b76)) (q (w 0x2a1e278876694cb 0x1e02532ca650eb9 0x277a5acc79b09da 0x2dac2438b858bb2) (w 0x16341ef4b998f06 0x13b43d48691090e 0x24f43c94bc181fa 0x121c15b8b84927b)))) (q (q (q (w 0x13b43d4873b0f9e 0x74c4804b859732 0x29440d482af0456 0x16ec00d8115170a) (w 0xa2a480c0fd05ee 0xa2e315847f0732 0x10242b2888b0a3d 0x1534232867107fe)) (q (w 0x18ae22484dd0732 0xf7e1dd886b07bd 0x1e62435ca870eb9 0x1f12445c78109e2) (w 0x1e0a38bc0fd0e2e 0x278c5e085d9090e 0x6c4808233048a 0x13b448949018b76))) (q (q (w 0x6ac532890111b6 0x74c1c884d89203 0xbdc38b84650c56 0x261443583d307fe) (w 0x6ac07e89010516 0x18ae38a832f0892 0x13c43cd828b0f31 0x18ae315878109da)) (q (w 0x1c5e3c884ed0fa1 0x1c5c14584f10f95 0x18ae31589138f22 0x2a1e15c819b0541) (w 0x163449fc5cb127d 0x119c42d8900970b 0xcbc20184310516 0x24061458b590c56))))) (q (q (q (q (w 0x236c243c4871301 0x1e0c3ae885b0dc2 0x216c21849818892 0x2f9c2434b998806) (w 0x21ac2788ba91172 0x108422489811732 0x119c44584030862 0x244c480862b065e)) (q (w 0x1b240a586e4890f 0x1ea2185c30b0ec2 0x8ba315c78309da 0x223409b4901848a) (w 0x18f6051863c911b 0x1eda489cb6d0eb9 0xc6a4c0c78709da 0x3dc43a4b6d905a))) (q (q (w 0x2d1e5a3879090eb 0x2e663a384ed0ea5 0x2f125e0c4f50035 0xc4c5cc426384c6) (w 0x119c0908125090e 0x2f0e2438b988243 0x98e175826305d1 0x41c131830916d1)) (q (w 0x1422131c117097a 0xc242748a050486 0x98c0838313060e 0x98e4c0846710c2) (w 0xc6c09d823b1661 0x2084449827b0b72 0x3ec30e86150bc2 0xeec02783df08ea)))) (q (q (q (w 0x1f3c348873b056e 0x13b45a987050f6a 0x29940d5862b04c6 0x4845e18a350892) (w 0xf7e06582ac84c7 0x16e613484e98352 0x2f0c2dc82630e2d 0x13fc16f8a9884c7)) (q (w 0x1a4627688108b73 0x45c2ea85b916d2 0x41c1898309060e 0x119c5e18263048a) (w 0x6540438af484c7 0xc1c18485d50b72 0x55c12281070626 0x4845e18a3504c6))) (q (q (w 0x21e5098b5908ce 0x21ea090c10713ed 0x21c08a42638206 0x16e60838312810f) (w 0x121c043828b17d9 0xffc2018984890f 0xc5c177880e9023 0xe641c888a890c3)) (q (w 0x20442328487141a 0x21e19780870516 0x1bba145c9130f05 0x1b62197c7ad02b2) (w 0x512243c73302b2 0x1b82408c13f17aa 0x1e3a43dc75d118e 0x13b43e74913951e)))))) (q (q (q (q (q (w 0x241c31d49818f1e 0x241c492463b9576 0xe7c403490785b2 0xe8423a43a38746) (w 0x21c441086130272 0xe8e1d184390c1a 0xab4157824b11cd 0x2592403c1a913ea)) (q (w 0x3dc58648e788ae 0x261605f8a1892cb 0x283636682fd0ea1 0x2bc2251c4a30455) (w 0x4ea509c1370fd2 0xdbc43f4a19809e 0x2a66227879c951f 0x277a55dc86708ed))) (q (q (w 0x6a578c8330fbe 0x2d4e1578b3194a2 0x3cc50e87df0271 0xedc2268474943b) (w 0x2ce60e38b3896d3 0x17921f6c3ed0bc9 0xb0c3e945e587f2 0x2f1616087d29787)) (q (w 0xf944b54bd58636 0x2f7e22787d497b3 0x69c25e82c90379 0x2aee55d82cc837b) (w 0x1b425f2c2af0aa5 0x564376816310c6 0x1bb435980c3028e 0x1aca431c15902ce)))) (q (q (q (w 0x1f6c0444bef817e 0x13d43c64bf181d6 0x218e431876a97e7 0x20aa5fac0fd0f39) (w 0x17c4154bf780c2 0x218e43187aa9057 0x246a5fcc2c71191 0xd840104bfb83c2)) (q (w 0xd741ab894c8043 0xd76088844486af 0xbb21b0c44f0869 0xd1c1d9494d811e) (w 0x2ff600a876c868f 0x12c25ffc44f0ec1 0x181c21d4c018352 0x20e641c81948c0f))) (q (q (w 0x300e0fd81f105b5 0x20ca3e1c82d0f85 0x1d22416c0fd0c0e 0x1ea2509cba11426) (w 0xe3c4a74ba189d6 0x544424494f89a6 0x5445004c058166 0x301e0f088609403)) (q (w 0x111a604cb6b0eb9 0x1fcc09c4c0b86ea 0x30360d7822a8fe7 0x10e2139c2730ab1) (w 0x6e44ce455988a2 0x6fe0df83b0933b 0x10e2607c0610761 0x1a2608c54d0986))))) (q (q (q (q (w 0x652609c22d021a 0xb6a60ac309060e 0x28ee17e89ef1476 0x305e1ba8937140d) (w 0x225227ec2f509f9 0x3dc2ac4c198192 0x7cc13e88ea8ab3 0xc6c06b81b70006)) (q (w 0x22620dbc13b01b2 0x19020f9c3bd077e 0x6dc18b427d8296 0x19063f08316836f) (w 0x1d0a3f0c2f71619 0x1b4a475c757056e 0x1d82586c76d0296 0xe2c4ea4b7596ea))) (q (q (w 0x6c42c87a89837 0xb5a60ec4f309d6 0xd9e2e5889306ce 0x277a60fc24309fd) (w 0x281a610cae5110e 0xadc3e94c2386e6 0x1eec0578812984b 0x2a860b88aa0984f)) (q (w 0x1f72614c2310035 0x2cc46347dd86ea 0x54438c4c2b856a 0x24140364c2d856a) (w 0x41c094406d879e 0xb241638b7a985f 0x27b616389ec96f7 0x23ee22288fb088d)))) (q (q (q (w 0x8ac618c2410329 0x2dd2619c25b09ae 0x1aac3728b7582a2 0x21b45a14bcb9796) (w 0xe3c1cb486d8632 0x30d655386e4872f 0x65261bc1e109a9 0x50a0e0c1c111ca)) (q (w 0x30e6032885f011e 0xe3e1d9838f0761 0x1f163e2850d1685 0x172c457889305b2) (w 0x113c41980fd0b1a 0x1b1418481209877 0xabc164855315a2 0xf8c5524c3d8eba))) (q (q (w 0x279c224844f0f02 0x154c362812105de 0x2a963ae84290586 0xab461e84a9148d) (w 0x2d9456580c50a3a 0x1e3c00a8aa50d4e 0x291e13487830f22 0xd0c1f380cb083d)) (q (w 0x12040f08b20954b 0x3143fe851d035a 0x5435a898316ca 0x30f613488a3154a) (w 0x138c46b83a70a11 0x2bd444f89190482 0xb240d6848114fe 0x2d9456580c50a3a)))))))))) (w 0x6b661e86ab04d2 0x2244558847f11a1 0x30f435581ad017a 0x1ad84d2))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741068806),(10,126456119107681),(13,1425454),(16,119308287148169),(17,2535548817783202240660741470543901),(26,703177750375228977241928114187),(37,673463562802440916150167601159),(40,927828394320977935),(46,193138595101796550231355113478),(54,8412670175643201421455),(65,4908858160339018662918310913572880),(66,7674624745370176069774),(67,133605495619790),(79,12215115830),(82,7859258829188887683222),(85,66196547657538609962229900),(92,113812742217870),(96,7748465777505060724878),(106,126456051654710),(127,222849156487367541195838406662),(138,15705358542),(140,309521584070535900715876286496),(144,1094478076094898333),(160,788217906391629969),(164,10551785325185745502233),(166,3579078226246335963158),(170,2398328957001978265617),(171,10604380193),(174,702614872478982169),(176,85771571437601),(190,34456821090472030252384262),(191,194620672491619),(195,14905419600110310195234),(204,11437526291494759424041),(208,10847144907794660253719),(213,133604488495134),(214,1094488521455362072),(219,239478555724302879372056982676053456799775627191435274),(221,16617053857906804222971016431100248073),(222,8523220017553987543185),(223,7674777888649905578151),(224,8412557572458243481754),(226,1058466322915647630),(234,1053944579064004651),(235,10994736874783114616842),(236,10994736881380184383498),(249,117269494288329120636485649),(250,212523165492200682788326650029407069528578917757329434),(255,1026919682966642856),(258,1067478468093370536),(260,129206173704365),(261,544750745893543643508466991252),(263,1058448728380383377),(266,3288653839),(276,792729752825061391),(291,103916131229846),(298,126457663111222),(299,1378164161762459699),(300,1378164162030895155),(305,102815008792729),(313,282280554353321082217820389410),(315,128658296782878),(316,1035947773344825441),(317,114859759342597481028821024),(318,11806208973589243486237),(319,517249969341432039186687935647780430217282),(322,846779546430947477),(323,1103507265045233832),(325,113260167282721),(329,14564114486),(339,1040432681274720431),(357,12416630936),(358,11806208971939372072977),(370,6899906541816393212058),(389,10604478497),(390,12214255646),(393,133603280773274),(403,936862535235526815),(404,37783211944482009621430304),(405,14794739153262386675778),(407,86869472190497),(419,1053962173465280654),(426,133605361328329),(427,1058466323519627465),(428,15638012054),(430,990912328102273183),(432,12765709902292852555850),(433,29319845736440270149992480),(435,126035128903319903525101618),(436,36574286124867380446691360),(437,16926990841650492131688462),(438,12175328513094859710474),(443,15436726392),(444,1053962723422486682),(445,8670987648019868377263),(452,309514329630138465305336471574),(455,113813212414094),(459,129206643695786),(465,29319845736435318991872026),(470,1026937277166207174),(480,113811198918801),(482,1026937277300465809),(483,113813011112134),(484,8966158066798841749654),(487,125358554357905),(491,111838108831314865575067698),(495,12282380454),(500,133605428519099),(502,2028471242300489109524074928881670),(503,470970237928200221631537325737655631298570),(506,14765744330),(512,71032804604059206840533146),(523,1026936177453219993),(559,2028478672963555933725056765018140),(563,14832844956),(564,127008090243279),(567,133606435250377),(568,12987052816778924785689),(572,299616551934913576221182001177),(574,1621353595046060072),(576,15705358563),(577,16242229475),(578,16242262243),(579,819741997962543137),(593,8597218666330316988586),(595,128106460790951),(597,15704457319),(604,1621353597059530792),(607,128108541313192),(611,14698340441),(612,1035927981598785678),(619,100617059385513),(623,1639370194860736556),(626,1044948926762188973),(627,1745049),(628,127005875388591),(635,1094500068474937498),(638,19647221500734295620403217),(639,1040428282691272873),(647,14765744282),(654,133605830852786),(664,4427745561524495106099),(665,13724936101522781667380),(666,5829855740962542395422),(667,16443408564),(679,1751936541212622854),(680,13651153631026661179442),(681,4612122915974116999197),(682,96768164479022),(683,14315123789751604543522),(684,12765583798203610259485),(685,1823994135250550790),(686,1842008533760032774),(687,15089887040847405711394),(688,3449143),(689,3514655),(690,3547451),(691,37782916774058281973399612),(692,126458535723191),(694,1425511),(695,3481873),(698,3350805),(699,15369650290),(701,3449113),(702,3514649),(703,3547417),(704,11806461178465904492561),(705,14765744315),(706,3416349),(707,3514653),(708,3547421),(709,3383583),(713,12214599737),(714,129207314800794),(715,247603725700719154157431570448),(716,14647165183078376472610),(717,14794739135668052885538),(718,14499591248083033849922),(719,1765469334891249710),(720,87971601817753),(721,10884029392041627942946),(723,2150183021712667094620374800023562),(725,3350827),(726,3383599),(727,309521584070535900715809177632),(728,15503917263),(730,3186995),(732,133603280773277),(733,15705161775),(734,3383607),(736,10588683330128273858582),(738,3547447),(740,3383611),(741,3416379),(745,13872496542762679066649),(746,16443482301),(752,3547457),(753,262474119626695491017844785186),(754,2028471240184721324206693374050310),(755,1819512530419695662),(756,14093590551),(757,1837526928929177646),(758,14942313105852063088706),(759,15052993570294320398402),(760,3187019),(761,32947139645564276338409478),(762,3383631),(763,3481935),(765,1445719259778662482),(766,3187027),(768,11585253399457786454071),(770,2842945),(771,1292583126337929242),(772,3039579),(773,3514715),(775,1044962122311065775),(776,3579064710499651502097),(780,1697892797673570336),(781,16443408573),(783,29319808829436374502596625),(786,3383655),(787,129207382008015),(788,66498447071048940483936400),(789,15705161824),(792,3383659),(793,129207784562893),(794,29319845686869884500394006),(795,1819514179955556396),(797,37783396492986988307562525),(798,972865490979594376),(799,1418702609883955260),(800,19647258430245742634549270),(801,2454431560583041301546289728946210),(802,15435563055),(803,133603213525146),(804,15436464192),(805,3449203),(810,1053945129088696474),(813,36573843362462369485094944),(814,15705358400),(817,96217938993297),(818,100616455323807),(820,127007687565495),(821,8523422703179470684310),(825,3383667),(826,106393515834328600525152288),(830,133605428519069),(836,86446239720618523787264014),(840,1053941280395296847),(846,1441255788969852960),(875,15503843483),(885,128653464518689),(889,15503843417),(902,37783211921949165929889821),(903,8966176092744169717970),(906,16309223583),(907,15705161852),(908,16926990841650492131713038),(909,7748434238013682426006),(910,309521584070553915114117136413),(911,571996609764109550677930729494),(912,85768417288256),(914,128657558978714),(915,102815813828687),(993,12215058489),(994,517286689366230118061172669833153459150879),(1004,10551803352778528759833),(1005,125359158403281),(1006,1058466322848489614),(1007,2629919),(1008,309512818472836928721450778650),(1009,126454038577241),(1010,1418702609883824188),(1011,1292568831210160160),(1012,10551947470165694996502),(1013,12617998487),(1014,1058459725644046478),(1015,941365585442832528),(1016,1589806406348177440),(1017,19647110820264355939172366),(1018,3449209),(1019,109962371203209),(1020,837722313356206107),(1021,1058472916629209118),(1022,125358889861273),(1023,3088737),(1024,14698143886),(1025,36574286124865180886564896),(1026,103915862720668),(1027,4685689757393953241241532473016346),(1028,3088695),(1029,2892091),(1030,648586521364127759),(1031,12617998506),(1032,6457076583911337951382),(1033,1040456872140914830),(1034,1058466873409683663),(1035,100617260548153),(1036,133605428519114),(1037,1026940026213752974),(1038,8412692695292820635790),(1039,16309305499),(1040,3547423),(1041,15975290227836303171598),(1042,129758144512043),(1043,1058448728514674830),(1044,1094478076094898346),(1045,96218006151313),(1046,27506087995559712257204238),(1047,3732416480631746550397719739105311),(1048,120960977617055),(1049,10551947470165694996494),(1050,86441775180659589822799886),(1051,1040440377856114857),(1052,8670996634326321660046),(1053,34458075451054643992690728),(1054,100615985512590),(1055,11437526296992653131814),(1056,2535600816706162261670369016897568),(1057,123617277192009961460531234),(1058,11806479192865622130736),(1059,16443408569),(1060,19647073926779507122053142),(1061,37783396411922745173434393),(1062,10551974489564368805902),(1063,2629947),(1064,309514328670813196232205615135),(1065,7490080713748104462364),(1066,19647258394216945615552526),(1067,3121505),(1068,1058448728716075162),(1069,10671595673),(1070,117112015798416),(1071,932341340871843994),(1072,11806758473767282212896),(1073,16241279009),(1074,3514721),(1075,2892097),(1076,1445708812874547232),(1077,15436726336),(1078,309520072249192106574746091552),(1079,309521584070549411513952895005),(1080,3383643),(1081,8412701700842472407194),(1082,1022612225890252600466699935773),(1083,2580767),(1084,86322065391674),(1085,510079051633395754579089604622),(1086,29319845686888028321480733),(1087,127007553347786),(1088,716150962276384814),(1089,36574286156372784414244886),(1090,36574286084320138514333728),(1091,2629943),(1092,8670996655768945770638),(1093,126458468614234),(1094,16926990787607296603275286),(1095,2547999),(1096,1040432131183337622),(1097,3416445),(1098,932341340804694166),(1099,932341891634380959),(1100,14315123807345938333762),(1101,98967590600828),(1102,1040450275071565960),(1104,102815008759953),(1105,16309330098),(1106,29319845722916825407553568),(1107,14698610838),(1108,1062978718233223343),(1109,1094504467595583658),(1110,14698152095),(1111,3416411),(1112,1094503917571162290),(1113,114363102470286),(1114,127006881996969),(1115,1040432130981970062),(1116,126457662914590),(1117,128656686170142),(1118,85766269542459),(1119,8929061886975671803965),(1120,101167351980187),(1121,13824950319),(1122,13825851456),(1123,19647110820264355939139598),(1124,1089970077414260850),(1125,102816686727318),(1126,102816686727321),(1127,15704260655),(1129,14631010397),(1130,747680009636225049),(1131,129206173802669),(1132,544759813427198308464242081834),(1133,113260301500449),(1134,716158662750707862),(1135,37783211921949166198521888),(1136,3039543),(1137,130307833036972),(1138,102816753819802),(1139,4612095886679368613917),(1140,127007485771859),(1141,102258474164279),(1142,1693481561117065272),(1143,13872496542212319518776),(1144,87421510336535),(1145,86869271273502),(1146,55616786528941771532173456),(1147,128649974456375),(1148,126457931743382),(1149,986400482137440410),(1150,83567246254135),(1151,1445688469694529562),(1152,96218408689806),(1153,309517654212968340240143351840),(1154,125358554357967),(1155,309521584070553912365539541018),(1156,96718529974000387191210001),(1157,1589837195895308344),(1158,96216797241383),(1159,1058448728581857422),(1160,711635265403674654),(1161,133054732345422),(1162,14698496187),(1163,120960977617083),(1165,96218677321870),(1166,11585073225236054728730),(1167,1693488158186602552),(1168,927808051544481870),(1169,7416487435123968778406),(1170,14020088512500852293692),(1171,10201014327),(1172,945869734825607311),(1173,118761148981398),(1174,133605361270938),(1175,1058449279075868826),(1176,702630265642000443),(1177,1026942225169875094),(1178,936862535503962271),(1179,13893189833),(1180,14094508182),(1181,120410617782426),(1182,119857371365409),(1183,1032515439619671655611281924127),(1184,12416557208),(1185,932356186829086879),(1186,1094477526070509718),(1187,1094477526070542490),(1188,133605361385622),(1189,11584825526706189361181),(1190,102816283967639),(1191,8707921672962785812686),(1192,981853444753825856),(1193,133056142303399),(1194,27808651491856696322809878),(1195,309504657042854804172140847118),(1196,11806479192865420607517),(1197,986391685037965471),(1198,109412682498185),(1199,134702725243050),(1200,29319698112917294823981078),(1201,29319698112917294823981070),(1202,27808651491857247890653213),(1203,10551803340134145040406),(1204,8412665670396320243912),(1205,127007687565462),(1206,12765709902292852490266),(1207,29319845736440270149648410),(1208,1094504467595583690),(1209,8117553796209854595130),(1210,788217356233130129),(1211,126456319918127),(1212,127008761045161),(1213,127008761110697),(1214,12987052816778052313120),(1215,127007687565335),(1216,15705161848),(1217,16309223607),(1218,16309223577),(1219,940939013525403965817992208413),(1220,1769651),(1221,309521584070549411513952870417),(1222,12349530267),(1223,128655074910262),(1224,87421510402081),(1225,13318999627365622546498),(1226,1855551773738893404),(1227,133605831123154),(1228,32947139672586426409041964),(1229,63140865388218089759925032312006836290),(1230,259998239548003133278443110434),(1231,14497235099),(1232,120960977666258),(1233,14094090329),(1234,122407096840658888262115334),(1235,120410079993883),(1236,128656686366774),(1237,2515308503280075497729613917339700),(1238,14161477815),(1239,1040455771153162409),(1240,12765561280205473407007),(1241,52174511276858908223245567086349860904),(1242,133605831114962),(1243,113261911916591),(1244,777500098112323837167787278395),(1245,10067058771),(1246,133605831155925),(1247,1026942225773822109),(1248,1094503917571219669),(1249,118761349963929),(1250,455609692782968003228951773320),(1251,113808983597131),(1252,309514329630174497402702397472),(1253,11806353092076122865689),(1254,127558852616358),(1255,14497136791),(1256,1769670),(1257,571996609764109550677863374870),(1258,32947139636544433371283490),(1259,15503999177),(1260,111838108835827811588194388),(1261,37782916796570231252451357),(1262,15975443353523980795936),(1263,11806479192865622130720),(1264,129207784661197),(1265,11806479192865622065184),(1266,120960977617053),(1267,4464548965583463874585),(1268,102816619479190),(1269,12550856870),(1270,842273747780182166),(1271,14020088505352482938909),(1272,133605831172274),(1273,115459191160925),(1274,1040432681274695830),(1275,1094478076094898330),(1276,1396214294534086694),(1277,127558852821199),(1278,1058466323519676623),(1279,1058470170803519662),(1280,2398346975798534291481),(1281,13872514559911175979096),(1282,927840490828922958),(1283,8412701696994047139994),(1284,130872714015405558066536474),(1285,297140974714950986839901093940),(1286,8486340029207381065789),(1287,1026942225639629000),(1288,126456051449903),(1289,86446239720617418101612566),(1290,133605361270971),(1291,1058460275534569670),(1292,10551893412126692392977),(1293,8634116677870720508108),(1294,160950038533970314825782403086),(1295,123615100291544634567647238),(1296,11806479223652350337056),(1297,122105197422654854925770786),(1298,37781330205425513064038426),(1299,1058459725644292241),(1300,851283146058317978),(1301,102816485294234),(1302,6715425585332478287929),(1303,13651153631026661310546),(1304,96218878656654),(1305,124807925784691),(1306,12550668447),(1307,127008761307302),(1308,1040455772629549230),(1309,7708093146764150929878369727389722),(1310,129204025663563),(1311,11437499272096421175334),(1312,1044961022799634534),(1313,15369625702),(1314,127558852665510),(1315,1094487971699548238),(1316,954878583146479766),(1317,14832803990),(1318,309521584070576447408052830240),(1319,96718677547955175890878481),(1320,127005942538415),(1321,12349530278),(1322,16376553623),(1323,129207784546474),(1324,134156727894235),(1325,7600896314770914394139),(1326,12987070831177165439005),(1327,129207784284330),(1328,1346612574749278214),(1329,986391134678106271),(1330,15705161792),(1331,98967590600768),(1332,133605830893746),(1333,102815008759950),(1334,702645111263797276),(1335,134156727582907),(1336,842274846889296024),(1337,927820696397815889),(1338,101716571013289),(1339,986391134476787871),(1340,842269349196808334),(1341,119857237205085),(1342,981868288160776281),(1344,10738720925),(1345,133606099501206),(1346,6899906538516784529551),(1347,11437526317883373985814),(1348,37782510941183411468107802),(1349,116011027480730),(1350,648584323549241423),(1351,1040451924406165709),(1352,7600761199081552486428),(1353,103366643630231),(1354,1058470170803527855),(1355,120410080772283),(1356,8929205985121317691485),(1357,129207784300717),(1358,8486484144393913065499),(1359,1053944579802652841),(1360,65289410557456870878118033),(1361,708154901664426648692720926751),(1362,133606166618295),(1363,981871586695684126),(1364,129206509478086),(1365,1094503917571219657),(1366,119860794867915),(1367,119861063303371),(1368,1094498966547349654),(1369,2398346971400487747601),(1370,129207985979598),(1371,126457663086742),(1372,133602945056927),(1373,240186966941167111731060932625),(1374,98967590600824),(1375,932346290217803935),(1376,1040432681274695839),(1377,7600851288121161269392),(1378,1058442681200779430),(1379,130307833028780),(1380,62871780364736984255660168),(1381,101167352135833),(1382,1094498966815842487),(1383,1089970077414260853),(1384,124806650757288),(1385,69823878640316744065187990),(1386,981870489063325789),(1387,8929206002164486258781),(1388,819723859510845494),(1389,129205234262191),(1390,12349530290),(1391,12550865079),(1392,309521584070576447957808676896),(1393,711631420401696798),(1394,11437499272096421175318),(1395,8375664084311025746090),(1396,15705358383),(1397,981870484633411611),(1398,96768767647783),(1399,711654509138894875),(1400,309512515282083774287235506190),(1401,100616052662414),(1402,98967590600800),(1403,1035926881885814886),(1404,1094500068474699926),(1405,1094494020557021362),(1406,129207314784426),(1407,1062977069301235857),(1408,11806208974138932191257),(1409,777516413555760094553181634604),(1410,134156727550135),(1411,1099011915513651410),(1412,1099011913835569335),(1413,96218677239953),(1414,85769960300575),(1415,46528578015425499835378633176240037896),(1416,122408351372412926619615298),(1417,11806461196059701379097),(1418,123315045737123898500644930),(1419,1666447868389384290),(1420,2535548817784198423396313034997766),(1421,443220316574990212290379595807),(1422,8670992152169519866010),(1423,117570471193471488694116358),(1424,129206509478058),(1425,96768768655375),(1426,117570471175457090184601610),(1427,6973684499365963677840),(1428,11843327642267988451354),(1429,1058460275534569614),(1430,549957784193497929607120731413282958934050),(1431,14942159963120948469775),(1432,127005942538286),(1433,1062978718233125037),(1434,931043344219167655751412285492),(1435,66497856869815823421882521),(1436,100617193644201),(1437,1089956879851757596),(1438,133056612122738),(1439,819740898450939932),(1440,119854821285981),(1441,14020088509750865256508),(1442,133056612319346),(1443,927827290380312637),(1444,1058448728514478119),(1445,15436726319),(1446,1040456322586566806),(1447,128653061644312),(1448,824255500577480846),(1449,127005874397230),(1450,37782289463144991374442527),(1451,8043708243427744768027),(1452,128657491869786),(1453,20771215915288153484462613428554760226),(1454,6863008500583537827867),(1455,66498483964537087903039633),(1456,55617266144289887205113992),(1457,170157800778040553344717702170278820536326),(1459,702640713217089569),(1460,12986944727088460570656),(1461,927841584031473721),(1462,11806735945873540644896),(1463,1053962166686457949),(1464,10551803340134145040398),(1465,981886981669904411),(1466,83565098557465),(1467,711652310518341665),(1468,927825092632322126),(1469,8043613682685285965914),(1470,837753100084912186),(1471,83571206004825),(1472,85769960824925),(1473,927827291655610446),(1474,710651029405472784137509625887),(1475,119311239938185),(1476,119310770569368),(1477,8929151952371149709393),(1478,15704457263),(1479,127008090218646),(1480,116562326651030),(1481,113260301246494),(1482,126454440779806),(1483,8043618117555973234715),(1484,128656686399546),(1485,309521584070576445756839034909),(1486,8670987648569691291822),(1487,128653464035358),(1488,15704318048),(1489,1058472920723620047),(1490,810742502202245148),(1491,15705358460),(1492,15436726368),(1493,15436726396),(1494,14020511895396717264956),(1495,12987070831177367224352),(1496,128658297012282),(1497,128658296766492),(1498,128658297274458),(1499,8633724803119682150415),(1500,8486484127351483146333),(1501,85772108242972),(1502,71335294263840300300902575),(1503,11585118260681968443421),(1504,1425487),(1505,1089933786348986393),(1506,1089933786348986409),(1507,16308961463),(1508,14698610871),(1509,10604445729),(1510,824246153520562321),(1511,126456388051118),(1512,37783211944481459865616416),(1513,116010759012502),(1514,96722994306748104269176864),(1515,103366643867802),(1516,127008291545238),(1517,6789108968389319205000),(1518,16308953177),(1519,1089933788496765019),(1520,1058448729051619482),(1521,711654509541597217),(1522,6825858310558175469597),(1523,1035914782559707169),(1524,842260002139545633),(1525,15436054575),(1526,126457663143994),(1527,133051041333272),(1528,37887480728195765903539943364824760456),(1529,133054732320815),(1530,8929205979070312210459),(1531,113810192195729),(1532,73146838206245638688153714),(1533,1058448728514699406),(1534,126456118911040),(1535,68725718605888),(1536,1040455772025577647),(1537,1414190210337841178),(1538,2398324453952576544793),(1539,96722736381154319414001696),(1540,113261912113209),(1541,1058466323049865370),(1542,8486322025807343861928),(1543,936862535235395729),(1544,940939006552453628518105317402),(1545,62266579585166722964086928),(1546,1026924631440031901),(1547,8670996655768945795226),(1548,113811198828698),(1549,32947139713105627036581922),(1550,842270997188763744),(1551,127005338452137),(1552,309519768837001462063827255318),(1553,71032804604058107328569498),(1554,1089933786348986423),(1555,8929264576998329434135),(1556,93469629595694),(1557,19647073926776208520060942),(1558,2398324455051618361358),(1559,6936818032816577216652),(1560,1026919682966675624),(1561,68915671624574580175487142),(1562,119857371389982),(1563,1062978719843836079),(1564,113811198836895),(1565,2535585955985303143781221217329166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2566957,get4 s2566957 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2566957 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c55284f30f4d 0x23460478c1c913f 0xaa424081e114e1 0x2a943d388d11562) (w 0x6b40678269113e 0x2c140e082ac913f 0x251c100826914aa 0xfa43cf48d193ee)) (q (w 0xbbc29185d517a2 0x2c2404b88d09233 0x1b4c5f282a891a3 0x9a448c81210fd6) (w 0x9a445188d117ba 0x2ff400a81670fae 0x291c0d6889f154a 0x6b61e4841e8243))) (q (q (w 0x2dd2102c4930409 0x77c52f40cf819e 0x227e0808bcc8793 0x30aa0dec2490379) (w 0x5ec2d3424982a2 0x23460a58a1c8b4f 0xfb248cc4891339 0x12341f743ed8642)) (q (w 0x8e43f3813887df 0x83447147e7809a 0x41608288dc933b 0x1b6246ec52306d1) (w 0x8cc59149119222 0x28760878af893ef 0xb6a523c2bb06d1 0x2bac5cb4a5f81e2)))) (q (q (q (w 0x203640686f094e3 0x117422288790d7d 0x166a43cc4330892 0x2eba53fc23704f6) (w 0x2e1441a490b9216 0x2cc398483585ee 0x174c3a04b058d52 0x2c8e3d787d70d6e)) (q (w 0x1d5a105c20b0259 0x1d1a5b2c6a10586 0x2dd6370878101fa 0x2e161f3826d0a41) (w 0x1bba197c32f0ed9 0x23ac3944b979222 0x2f36202853691d7 0xd125eec2b713bd))) (q (q (w 0x2fc5ed49239246 0x2f963fe863c97b7 0x26a60ec44f0f21 0x6bc1174c2b817e) (w 0x1afc1828758987b 0x30743c04c3f917a 0x30c61218c30983b 0x1d7a481c2f71205)) (q (w 0x3106224844f0c4e 0x2ff2621c1fb13a9 0x15b2622c7c3154a 0x136a623c371152a) (w 0x1d82102c4d3040a 0x1944004c4997fa 0x312e12588909003 0xb7417b82530fa9))))) (q (q (q (q (w 0x90c0e84c4d85b6 0x2b5c3ea41d1834a 0x1d840af868a95af 0x26820afc1610d92) (w 0xee458a416187c6 0x169a4d0c47308ee 0xb6416b802f03da 0x1a6c16186ee989f)) (q (w 0x7d61a481f498a3 0x117a629c1e71051 0x28c617445f8716 0x2a942408520985f) (w 0x18ea62ac26b07ce 0x2bbc35f463b84a6 0x2bae575874901ea 0x2bbe36282f50eb9))) (q (q (w 0x2c063b68b010d69 0x1b025aecb5d0e61 0x7d42394c578586 0x184c18c831708ea) (w 0x16342c585850bae 0x315c34c4c5985ea 0x9ac047889098af 0x317623f881e98b7)) (q (w 0x9f617a88ff04f9 0x23fe1ed842d0831 0x272a4cbc3db132d 0x249e35a876d124e) (w 0x1a6435581630d45 0x56e0ad86c89397 0x2bd6144820d15e9 0xd5e4fe8357066d)))) (q (q (q (w 0x27f60228b490e85 0x171442687e90542 0x2ebc3b74b499042 0x10a45a4861d18bf) (w 0x2cc06787c30eda 0x3fa5a4c6a30e56 0xa84572800b0052 0x20842e2884d026e)) (q (w 0x149452e853f0cc2 0x10a437c875b0ede 0x27f207fc0b3019e 0x171442682a115ca) (w 0x3fa4fec0b31042 0x1db45a489fd0c3a 0x3fe35187c30e56 0x19842e985250edd))) (q (q (w 0x2d261a685e493fb 0x35c150800b00a6 0x15fc2e2884d01b2 0x11cc1c289fd1042) (w 0x1be43ad876308ee 0x14e05980cf0852 0x1714426821f0541 0x6c029861d1042)) (q (w 0x1db435180b301fe 0xeb2029c7c30e56 0xd0c3fe842d06e2 0xa642a040cf971e) (w 0x18943fa813b0942 0x187430986171042 0x142436e84730966 0x289c5de893502ae)))))) (q (q (q (q (q (w 0x18cc23d84f30036 0x1cac19c80451882 0x2ff41d683af0ede 0x13841b883c30eda) (w 0x1d9c21087fd085a 0x3fe3ae8765019e 0x136a14cc7e505b5 0x26420f88f90756)) (q (w 0x514275876905da 0x128628584830ece 0x12844628a8b12d5 0x8ac254837a8943) (w 0x98420f8c3114ca 0x2adc3b282ed0132 0x10cc250889505da 0x22540f08a648943))) (q (q (w 0x13441fe83ac8c4b 0xd0c51c896b090a 0x13cc3b388c50b62 0x1d9425086250036) (w 0x77c0e044a18a16 0x1f9627787688c4b 0x2be2312c62505d9 0x27f608787650192)) (q (w 0x2be2545c26d10b1 0x11fc4f8809118ba 0x302c4354ab78eca 0xca25c7cab707c6) (w 0x11243b0876f05fa 0x148c21088150616 0x1d0c28f894911f2 0x1b040898095011e)))) (q (q (q (w 0xf8c4fe8b8f0212 0x2a2c2b649fd956e 0x1d842e9876c956f 0x163c3fa85230d46) (w 0x1d7c3a180fd027a 0x2adc36e804513fa 0x244065851f0e56 0x1d9c05780c9017e)) (q (w 0x317c3b04b8f87ce 0x10640a78bbd8842 0x1a0c031856c97fb 0x4f42c5861317fa) (w 0xf9c47c8767008a 0x1d0c4fe875f01fa 0x102c218413d8d46 0x1cac135809b0a3e))) (q (q (w 0x1064351813d0166 0x2e3c47c841f067a 0x3fc3b0413d87ce 0x23e41ce8419027a) (w 0x192207fc3e7171e 0x23e407f86dd00ca 0x1d9c55b83e7171e 0x162c3098bbc81ff)) (q (w 0x18c36e81570272 0x3c4541841900ca 0x11407f8097011e 0x1d9c2b689fd0ebe) (w 0x2704555833681ff 0x1fbc1ca8440827b 0xd561aa83e307a2 0xb5a205c9fd0cb9))))) (q (q (q (q (w 0x19a324c61d0aca 0xf741d9841f0192 0x17144fc851e80cf 0x59423c861d0a46) (w 0x1a8c622819708e2 0x6c273844f045e 0x19141ed875f0e56 0xea4241840b1892)) (q (w 0x1d8428383b50686 0x1d94482876f0eda 0x120a1d4c3cb0d06 0x19c11384af01fe) (w 0x241428083a90766 0x134c26c83cb0eca 0x216c351406789f6 0x1d840b2c15f02ca))) (q (q (w 0x26fc4f243b38d06 0x14c3b543e187c2 0x24406586dd1162 0x2244029440b8192) (w 0x4f404a86dd0ed6 0x24cc453866b1062 0x1d843b28a650816 0x12a446a880288e3)) (q (w 0x102c3b5841f0a4a 0x2ab453284d312e2 0xf74351886b08e2 0x1d8427d83b509ce) (w 0x1d941e7876f0eda 0x139c35143cd879a 0x1d941e783cd0852 0x1c821e6c76d0ec2)))) (q (q (q (w 0x102a238c44913ca 0x1b04084866b017e 0xbbc56d874305fa 0x11d430a88930a96) (w 0x149443583e508e2 0x29943b283550ed6 0xed43b0876d0ede 0x94c274872a86ab)) (q (w 0x1dac29285130496 0x184c435867312e2 0x22a423d84750e86 0x1d7c556894f089e) (w 0x1db43b78a6506aa 0xf7a1aac3b50ec2 0xf341aa440b84d6 0x101452a435589f6))) (q (q (w 0x265c1d4841f082a 0xea63b2890507b6 0x1cac1578a511891 0x185c3fa85d31006) (w 0x1d843b6842908ee 0x14941d4876a879b 0xed427386a3079a 0x1d94482876f0eda)) (q (w 0xecc0ab435586aa 0xece2738bca8753 0x51c1d483cf1056 0x23121aac76506aa) (w 0xf361aa83a98796 0xf34341816502ad 0xe9c40941658ec2 0x13cc3b4876700ce))))))) (q (q (q (q (q (q (w 0xd5400d876509de 0x2312238c0c9079b 0xdd44a844fb86aa 0x1da4309806708ea) (w 0x2bc09d84ef0b16 0xed402684fb079a 0xd5400d876f0ec2 0x1b72033c68302ca)) (q (w 0xd54462806708e2 0x1b32033c3550752 0x1fa20b2c7cb060a 0x1a5a1aac9df0fbe) (w 0x2d543cc43a9809a 0xb1c5b043cd8dd2 0x24c0478c0a88e3 0x2164402892e89f7))) (q (q (w 0x11242228a7a8a0f 0x29ec1f189f28e43 0x1fbe277801a8fbf 0x27fa402c4ed0d89) (w 0x13bc36686cf08fe 0x12b2418c01b09e6 0x26b459f48a98a06 0x4fc18548d5855e)) (q (w 0x265c29b494f828e 0xf9c28d852104ca 0x29542028b868a37 0xf9c20a841f017e) (w 0x107c05f80208a43 0x70c00a81ae8043 0x1fb403d85088a6f 0x139c1e5833709c2)))) (q (q (q (w 0x257425f8345003e 0x8420a401f86b6 0x203c418401f803e 0x2bfc26684cf0456) (w 0x138428440218a36 0x742738905066e 0x14841ad89230042 0x72c0e481cf061e)) (q (w 0xf9c00f818b0312 0x14dc28d84810d96 0xd0c402401d8da6 0x7423f86cf0a42) (w 0x29b200ec6c90a36 0x6b200fc421130a 0x54065802187ce 0x3aa03dc6c90da6))) (q (q (w 0x22c04b80e915f6 0x59c4a78699012a 0x1b04364801d028e 0x234c1f48c3e803b) (w 0x148c1b488850892 0x1b4c00f80970a3e 0x1b0403d8b3f0d92 0x6b626586ce81d7)) (q (w 0xb9c1b284d103a6 0x151417786310882 0x221432b844911a6 0x11ec369853f06d2) (w 0x2cfc36a86c90a36 0x147c29186c100f6 0x1b1c469896e8393 0xf4c07883e30d92))))) (q (q (q (q (w 0x3ae00e80ea8397 0x6b20e7c01f0d91 0x150c390836509a2 0x177c318886508e6) (w 0xbbc18b88850bae 0x1b4c17682e903a6 0x1b54364851b08f6 0x6b6360807b167e)) (q (w 0x177c43287df08e5 0x73c0d686bf13be 0x1ec59f86d50d92 0x3ae075801d0d82) (w 0x3ac28c809513e5 0x277c35f41ad8a36 0x11cc30e85e104da 0x3ac28c89a3035a))) (q (q (w 0x1b54364851b003a 0x76360807b167e 0x72c0e440eb8122 0x1b041778c3f05d2) (w 0xf8c46941ad81d6 0x6b444285230a3e 0x1b0403d8b3f0da6 0x177c432847301d6)) (q (w 0x2cfc36481ad062e 0x1a6203dc6c100f6 0x1b2418581670176 0x1ea00ec01d0d82) (w 0x76364801d003e 0x237c17782e9187d 0x2cec46986c111aa 0xf9404b86d30daa)))) (q (q (q (w 0x2fc4d18989003a 0x7e364842114da 0x2fc20c8097129d 0x7e5dd801f0842) (w 0x250408681c113d1 0x76c176407b9196 0xb240868ba504ce 0x3ae06389ed1196)) (q (w 0x23344f486250ca9 0x1b120d6c10d04ce 0x3ac0d641c989ea 0x1b2c03d80c70d96) (w 0x31c408407b818e 0x224400a86c881d7 0x1b4c07581ad812a 0x6b436940eb818e))) (q (q (w 0x2cec40141ad818e 0x5454889f5055e 0x225409f81470d92 0x1b4c0758975035a) (w 0x3ae00e80c7003e 0x1b4c36a8c3f0231 0x6b600e86d1003e 0x8e44f98c3f1149)) (q (w 0x5bc33b86c911aa 0x4fc0a381ad18ae 0x72e063801f0da6 0x1aec0e582af1181) (w 0x72e360807b01d6 0x50c0af80610391 0x1aec0e581ad028e 0x31c360807b01d6)))))) (q (q (q (q (q (w 0x51c5fb815e80f7 0x234c429835c81d7 0x6b41b48baf0892 0x14fc32f886501d6) (w 0x13d436286d51676 0x7c369801d09de 0x1b0403d8b3f0d92 0x51c415815e81d7)) (q (w 0x1542075c0eb0d76 0x19cc221824b07a6 0x1124469895b0222 0xda41778c3f0cae) (w 0x1b5459d81190a7e 0x7436886c901d6 0x1ec59f801f0da6 0x160c469407b8d82))) (q (q (w 0x4641b48c3f0892 0x1b4436486d51676 0x1b0400f86d3003a 0x30fc4f98ae081d7) (w 0x7436886d30daa 0xaa404a86c9003e 0x315c15788d5017a 0x23343608b3f0da6)) (q (w 0x3ac1578c57167e 0x1ec18586c10da6 0x7e0308812803b 0x264203dc86713bd) (w 0x14140df40eb81e2 0x6b61a189fb146e 0xe6a0dfc1d305b9 0x12a01fc37d007e)))) (q (q (q (w 0x10a4485400f801e 0xd0c11383468097 0x225c4c041c9946e 0xc6444382a28397) (w 0x22540cb8147015e 0x73e4c0823110be 0x1f221a2c0651301 0x73c275873f116e)) (q (w 0x1bbc11987cf068a 0x74c377876d0396 0xb4c16a80f103aa 0x12458f41cb8eae) (w 0x309a0e7c13b026e 0x75609b8139008a 0x1f1a169c2bb0fa5 0x13bc27987cd1746))) (q (q (w 0x1c8c5f983cb0e46 0xd7618889b286b7 0x2c3a1bec9e70fa5 0x256448c83530a5a) (w 0xb0c025853f0ae6 0x1f543e9827b14fe 0x1c8c3dc8707046a 0x15fc2f084970f3a)) (q (w 0x1fd430a88930c3a 0x1dac0b384730c2e 0x12c5e1831a8097 0x59c239861d0bc2) (w 0x12e3ce8bdf0ed6 0x1c8c02584f30f8d 0xe6e21487d28097 0x12e1ad86b30096))))) (q (q (q (q (w 0x11f21adcbc30ed5 0x14fc2a083f71326 0x1fd443284730fa6 0xd6c16685db0bbe) (w 0x1dec1de83bf0de6 0x1dac35981670f72 0x13cc3e3804b0d26 0x10a455d435b8e46)) (q (w 0xfde3e981670586 0x1dac359872306b6 0xd6e3c6804b0d26 0x1dac34983bb07ed) (w 0x154c29944418e46 0x17b42ba86510142 0x1f4c1fc853f0bde 0xefc379847301b6))) (q (q (w 0x60c3dc877b077a 0x176c2bd87f50022 0x1f1c16685df10ca 0x59c349878d09e6) (w 0x12c220835b057e 0xfdc3b587230d66 0x1dac391804b0d26 0x33a008c7ab0d66)) (q (w 0x1f343e3878d017e 0x1eec27784f309ea 0x14f2008c0110e46 0x5b4540404b9232) (w 0x36e4808176819f 0x6b20c1ca990fa9 0xc643b542bf916e 0x1f4c4f38bee859b)))) (q (q (q (w 0xfde048894c86b7 0x23c18389f306b5 0x23243b582ef0126 0x25e4549801103b6) (w 0x441fb8485168a 0x23c42c435b811e 0x1eac008835b0122 0xfde278878c86b7)) (q (w 0xbdc4f989e70d65 0xf943d583e109ce 0x275c19b876b0fa6 0x27843ea87bb0f8e) (w 0xf8460583f687c3 0x309439e43f78eaa 0xfde1f283f687f3 0x31c220c13b0dd9))) (q (q (w 0xb5c1258891015e 0xc5c2eb858b0b92 0x8ac157804503a6 0x120c0d48a51045e) (w 0x2ec220447d8022 0x21dc5b84441815e 0x117423a44cb977e 0x1e341d087ab099b)) (q (w 0x21944b38b71184e 0x74c16d85d10ac6 0xbf40a38011045a 0x20c0d7450581e6) (w 0x1c451383cb0086 0x4411681dd045e 0x2d1414a87d902e6 0x14143e384f10f1a)))))))) (q (q (q (q (q (q (q (w 0x74c16d85d10ac6 0xbf40798011045a 0x1bb436887550faa 0xc5c12e88168107) (w 0x1cf40d1876b1192 0x175c4b380af0106 0x17442e481dd0ac6 0x8bc0e982db168a)) (q (w 0xbf40a38011045a 0x1b44376850501e6 0x5ca041c7550faa 0x20e0418011048a) (w 0x75c26f85ab0c71 0x9c01b84c509bf 0x9e08f854d03de 0x1a201bc45d0f55))) (q (q (w 0x44108823f00e2 0x18c0b9423f83da 0x6d42cc85b3047e 0xc6418b81ed04e2) (w 0x172c2eb82db0ed6 0x2dc4265858d0b16 0x1bb40798083008a 0x51c00887b90e0e)) (q (w 0x1f543aa86d105fa 0x1b4401b87d48107 0x9e4498026806f 0x8cc18c85d90b0a) (w 0x8fe10881d3045a 0x47c03a84750f55 0x13f42e8858710ca 0x4417e823f05b6)))) (q (q (q (w 0x1acc1be87aa80eb 0x30c0bb423f82de 0x1a4c03a80f1112a 0xbf40a38037047e) (w 0x1943ea87550da2 0xa8201bc0110106 0x18742e2807585a6 0xdc3b5423f88ea)) (q (w 0x9c611982cc806f 0x3c407b88890f39 0x61450542cd8f76 0xedc1f984291332) (w 0x29742a5854d0772 0x1174309866708ea 0x1f4c4f3876a830b 0x1acc36887ab08ba))) (q (q (w 0xd7615b835c85a7 0x17241ae85df12b1 0x219411681d30fa6 0x8cc11d823d0c26) (w 0x1a4c5c5887d08ea 0x1174169816f0ed6 0x51c00887b90f56 0x313a0b7c6d105fa)) (q (w 0x14bc2c082b71076 0x8ec00882110f72 0x1dac43e83170fa6 0x17842b288930a96) (w 0x2e2c23a861d0c2a 0x5bc22e805f0d26 0xdc59e84c10f56 0x4436882fd0106))))) (q (q (q (q (w 0xde3ea81470eaa 0x300c041ca6103ad 0x4e4376416f85b6 0xb4e008804500ca) (w 0xc5c1578a5107f1 0x172427885d70f8e 0x1dac00882f705b6 0x6a41fc435d8f1a)) (q (w 0x22221bec011168a 0xfe63dd837d0212 0xe040fb84c313a9 0x113c13d84750a9a) (w 0x9ee18b81b512da 0x71436883b50999 0x9ec3ce837d07f2 0x199c1698317045e))) (q (q (w 0x158c30588650bae 0x8cc16d85d10b92 0xd743b58a2505ee 0x1f5400887070f56) (w 0xd761648bf884f7 0x3f43688c150ea9 0x23221bec7bb01ea 0x78442c84ff0506)) (q (w 0x9ec3aa43f98022 0x13f61408890899b 0x4460389df0ea9 0x294400a450590c6) (w 0x141415782b70e7a 0x1f4c28cc0110ed6 0xacc465873c8a37 0x52159c35b055e)))) (q (q (q (w 0x129c1d845218352 0x9145c544a7845e 0x136a296c39d0022 0xc62297c94312a6) (w 0x18342f0876b117e 0xd941ba879d0ab2 0x4403282310a5e 0x45c168823310c6)) (q (w 0x21f422e87d48a67 0x14cc3c6852d0ed6 0x19415f45338466 0xafe2428b3d168a) (w 0x42299c0110a66 0x18144b642bf857e 0x1dac43187d513c6 0x14bc1b283750f3a))) (q (q (w 0x8cc00880650462 0x218c13d81d3057e 0x21941cd8476857f 0x1dac3ea89e30bbe) (w 0x1acc15f878d0a5a 0x74c29986d110b6 0xafe119886304f6 0x40e1838103125d)) (q (w 0x2324081810d0a0d 0x40e00882430482 0x2cf4297c10d1129 0x40e008835b0206) (w 0x11d401280131631 0x2194007807700f2 0x278c2ee85df0ade 0x216c3b586b30faa)))))) (q (q (q (q (q (w 0x14b429986930da2 0x1e34022822300fe 0x32444a8145027e 0x443dc877b0e0e) (w 0xafc078823310c6 0x3062007c1030eaa 0x9ea009c0110202 0x1d5400986d1059a)) (q (w 0x225c0e9886303c2 0x4e007801100ca 0x96008835b0a5d 0x16f42eb89df0fa9) (w 0x23c43b582b50542 0x943aa827b01e2 0x4c5a281a90e7a 0x1940e9822f032e))) (q (q (w 0x3c4318011112e 0xfdc3ce40138d66 0x11d40678b8a804b 0x143c3ce407f90c6) (w 0x187403f8449089e 0x1fe2f087d50026 0xad403f85050fa9 0x4c59e86b30ed6)) (q (w 0x11f44d788c880ff 0x1f5444882f70502 0x1dac11581dd018e 0x218c00881a914a2) (w 0x13c43e38b3d001e 0x32440841038f1a 0x40c39e807f0022 0x162401a407f8026)))) (q (q (q (w 0x2d430e896d02de 0x8fc23a85c910e2 0x2b5c17e818513b6 0x43c3ea86d10f3a) (w 0x65c3498b8b0202 0x9ec0e9822b1616 0x40c39e807f01e2 0x44108877b0e0e)) (q (w 0x13b4359800f10c6 0x204201ac0130f1a 0x17c27f8c13182a 0xd6c56d890f03c2) (w 0x13c43e380350eaa 0x1eec009878d167a 0x154a009c00f0022 0x1f543e989a3056e))) (q (q (w 0x21645f080990e7a 0x1b4444a8b3d0ed6 0x441ad801310b6 0x74c13d4035821a) (w 0xd43aa8863112e 0x3e0788011001e 0x187430a8589004d 0x1f5456b82fd08ea)) (q (w 0x3c5c5827b021e 0x3c405d89750d26 0x1b4443180110422 0xd43aa801310b6) (w 0x2ec01b813e801f 0x3c01a801310b6 0x37c06e889c801f 0x80c0978129137e))))) (q (q (q (q (w 0x1e740f480a30402 0x9ec07980fd0da2 0x218c3dd835b0eaa 0x2cf45a2800f0dda) (w 0x724008401383a6 0x2f645a28b3d090a 0x4e59e8b450026 0x2f6439e80af13a5)) (q (w 0x72460084210fa6 0x4c35983430b62 0x4459e8b45090a 0x163c2b080748027) (w 0x3c37680b3109a 0x2f640c18472804f 0x184c2d880bf0842 0x1d5201ac8630b16))) (q (q (w 0x1e74419837d101e 0xd4169844117b2 0x25e400786ed10c6 0x1cf401386b3090a) (w 0x6a41168045032e 0x2cf45a280110456 0xf843ce40138026 0x27443aa895301fa)) (q (w 0x4dc022822f121e 0x3c37688630276 0x9e0098011092e 0x8b448781d30999) (w 0x440228135006b 0xde00786ed10c6 0x1d607e83e50f39 0x1d43aa809910b1)))) (q (q (q (w 0x2bc20c80370272 0x1bb44318011004e 0x1422013c013001e 0xe5c1068037894a) (w 0x7841fc822b14ae 0x1d6009801115b6 0x3f43688c230f39 0x10bc03a875501e6)) (q (w 0x4e442686b30ffa 0x3c37688630f76 0x1d6013873d0026 0x18743ea85e10a31) (w 0x1fe43183a108ee 0x1eec4448bf503a9 0x1fc3e940bb90c6 0x243c3aa80bb0f1a))) (q (q (w 0x9c2108075008a 0x4c00786ed0022 0x1d628d87d4804f 0x9c2c585d70026) (w 0x162c2eb8074804f 0x1e7423e83f680ff 0x9ec3ea80fd05ee 0x1dac00786ed10c6)) (q (w 0x8ac0f0875503a6 0x4400980270352 0x9c00a87d2804f 0xadc57880248177) (w 0x1f5400786ed10c6 0x1f4c02287550e7a 0x1e7407e827a804b 0x1eec116888903a6))))))) (q (q (q (q (q (q (w 0x3c37688630022 0x1f1c278878d0026 0x943b540dd804e 0x9c241875501ba) (w 0x24a2012c0bb0026 0x243c42c8a950132 0x4c008802506b6 0x1f1c278878d0906)) (q (w 0x1fc1694013804e 0x1e3400980f110c6 0x965a287c709e2 0x9e43180350021) (w 0x4c0788b45004a 0x9436b8012804b 0x11403f8138804b 0x3c40128b3d004e))) (q (q (w 0x3c37688630026 0x7e41a881ba8027 0x1e423a83f1071a 0x16442b7896300ee) (w 0x9609c858b0c26 0x278c5ad82b30ea9 0x1ee43bd87070faa 0x9c4119876b0636)) (q (w 0x91434983bf10c6 0x1daa013c0130022 0x4c119886317aa 0x9fc29c8546806b) (w 0x310c3ea87b90ef6 0xef40138473006a 0x9c418d8025077e 0x162c44985d70c26)))) (q (q (q (w 0x1dec38381390b1a 0x3c37688630f72 0x1a4c3b584c10466 0x90c464826f048a) (w 0x9600980110482 0x125c07785370589 0x2a42e38b25104e 0x166c2ab87550bd6)) (q (w 0xc0c17b88430da2 0x1ee43bd8707060a 0x3c37680110422 0x2bc157826f0982) (w 0xc1c40740278d66 0x47404e80ec806b 0x218c368817308ba 0x4c0088245001e))) (q (q (w 0x440f0803480ff 0xfc429c8530806b 0xb642a68549052e 0x1fc01a875502de) (w 0x8443bd8707004e 0x90c464876b0982 0x108402380490482 0x224c2c285c9055e)) (q (w 0x34c35980af0bb2 0x1d42eb858b026e 0x441228693009e 0x218c01280450026) (w 0x2f143ea800f0dda 0x20c13d40278ed6 0x44108877b0e0e 0x2c9c142407f90c6))))) (q (q (q (q (w 0x78401a817301da 0x132201ac00f0022 0x17ac12b8497052a 0xb64000855d0b6e) (w 0x9ec03f81d305e6 0x1dec38380350eaa 0x232413784c10422 0x12402282410486)) (q (w 0x1a4c012804f008e 0x2bc2e48421048a 0xc6c2eb858b026e 0x8cc008876b004e) (w 0x3c37688630026 0x41cd86b28003 0x157458a84748003 0x2c94213842303e6))) (q (q (w 0x1acc1ae873d0fa6 0x4dc00087d50736 0x175c2ef858b10ca 0x1dec38380270636) (w 0x1dac11988630f72 0x9402380490482 0x4c00882450d26 0x1e72000c00f0dda)) (q (w 0x11dc5d783b5038a 0x178403a402790c6 0x1f543c680270c3a 0x94022804f0002) (w 0x1bb400882450d26 0x822000c013001e 0x1d5407e879d06ea 0x1bb40088207125e)))) (q (q (q (w 0x40788013001e 0x1b4460b879c804b 0x8cc3dd88d101fa 0x3c376813501e2) (w 0x914349876b0002 0x24ba013c0130022 0xd63aa81e11452 0x4412188c9004e)) (q (w 0x9400080f10026 0x1dac0228854804f 0xbbc14188c917f6 0x440f0892f05da) (w 0x8cc00786ed10c6 0x9400080f10026 0xcfc1e34025804e 0x88c26d8483004f))) (q (q (w 0x1e741ba8889140e 0x1d5407980fd0da2 0x1bb400887bb004a 0x40788013001e) (w 0xd440028b62804b 0x219403c847708ea 0x17742ef88550ade 0x1c1c3ea89e305ee)) (q (w 0x8cc43187b90ef6 0x13c3b5852d0002 0x4c00882450d26 0x943c6800f0dda) (w 0x90c12088c9006a 0x4c008800101e2 0xd0c60081ac8003 0x42428b3d168a)))))) (q (q (q (q (q (w 0x137a000c0110026 0x10e40f880330706 0x278c2eb88711206 0x600087aa800b) (w 0x13a43b2825d0329 0x1422007cb390482 0x26bc0e684cf00ce 0x8ac14081dd032a)) (q (w 0x1d94274800f14a2 0x28da007c7110352 0x121453280118352 0x2502007c711001e) (w 0x3a009c1e9017a 0x9638881a90816 0x429183e31371 0x10241ff851e806b))) (q (q (w 0x1d612582a6808f 0x1fe03585b1179d 0x20e51f8aed05ad 0x226204ec44f0fc1) (w 0x272a05dc44b089a 0x51c3558b771502 0x34e4f88000817b 0x206ec13d02c1)) (q (w 0x13c39740df927e 0x13c3c741038cfe 0x13d43c1411d8d2a 0x60e24a828682df) (w 0x28e20c2c0b30d41 0x147400041ad8422 0x72625587c88377 0x175c3b6869d101d)))) (q (q (q (w 0x11411981390b16 0x10e20e6c2310456 0x2a543eb836515aa 0x27143e141d58f3e) (w 0x70c3b68861055e 0x7542418121035e 0x16342c588af0bae 0xe7402280630272)) (q (w 0x18140ea41dd8dde 0x8cc3b684830632 0x774264822d0242 0x125c40782ef073a) (w 0x3c425586ef039a 0x44c0458107011e 0x4343778b0d021a 0x1b5c3e441cd820e))) (q (q (w 0x4ec37741cd839a 0x8aa0eac04500ca 0x311c25541dd8486 0x2cc35a80ef0ffa) (w 0x1ad2077c08d0f7e 0x7540a3814f01d2 0x3bc15185c30ac6 0xbb41258091011a)) (q (w 0x1a5403286ef14ea 0x1f240e1819700c6 0x73432381a50906 0x7740d1873f1236) (w 0x81c4b58c0c81d3 0x99c0488099157a 0x73440782ed1456 0x101430d40e981d2))))) (q (q (q (q (w 0x53e074837681df 0x235c61b8aad006d 0x81c106822b1302 0x2af401bc0e905d6) (w 0x26433541a3829e 0x1efc55e80370122 0x7841768a2b029e 0xde0f0814f183e)) (q (w 0x2b5458683a30f59 0x44c083879f0fae 0x784074878f01e2 0xde01b810d0dde) (w 0x53e1bc809914c5 0x20e6c0370689 0x2a0c00041d58c8e 0x7a601b898083bb))) (q (q (w 0x107c28f80ef0fd5 0x7e613683e7082a 0xdc1a184811709 0x1f220fcc1f903d2) (w 0x89c3e78a3709d6 0x7e424281e901d2 0x268c2394037806e 0x22bc4498c1083f3)) (q (w 0x83642c801a840f 0x1e443c08b550e8d 0x2f4351422389ea 0x8fe0fb89d4845b) (w 0x95e07e82f705b1 0x6d412982b1189d 0x9ee1208ac484e3 0xda213fc8ab0001)))) (q (q (q (w 0xda2142c913183a 0x1bba143c5230892 0xf8c00042978a6a 0x97e12f80008567) (w 0x2132c2650001 0x11fc00042bf8a3e 0x9b61368000858b 0x2166c50b0909)) (q (w 0xf9c00042d387b6 0x9a61348000868b 0x2135c26b0001 0x142c2414351925a) (w 0xd764da800086b7 0x21bec9450001 0x11bc00043978e1e 0xf1e4c180008737))) (q (q (w 0x21edca150001 0x270400043e1937a 0xf9e33e800087c7 0x2189c3130001) (w 0x29a400043f794de 0x102e566800087f3 0x2b3a20aca590001 0x20a400044418a16)) (q (w 0x11f6584800088df 0x223fc9490001 0x2954000448395f2 0x12565588000890b) (w 0x21f4c3e90001 0x2c1c00041ab8356 0x12ae5e38000894b 0x2266c4f70001))))))))) (q (q (q (q (q (q (q (q (w 0x21c00044df903e 0x13de2dc8000810f 0x227fc8190001 0x1c54000450590ea) (w 0x146628589128a1f 0x228dc9470001 0x484000451d9162 0x147e45180008243)) (q (w 0x2296caa50001 0x314c000416182c2 0x14c62858c4c8a5f 0x2299cc550001) (w 0x20d40004535970a 0x150e50e80008a6f 0x22a2cc5d0001 0x4f400040218042))) (q (q (w 0x15664fe8000827b 0x22baca8b0001 0x23fc0004581932e 0x164662d80008b13) (w 0x22cccab90001 0x142c00740ff81fe 0x11e0238000801f 0xa12000c0dd0001)) (q (w 0x19440940dd8a16 0x142e5bf87ae850b 0x11aa2cdc2b306f1 0x160c092893b1496) (w 0x28cc618822a88d7 0x11ac1bd8ab5083e 0x2644078a35112a 0x3240868a2b05da)))) (q (q (q (w 0x1ea457081a288d7 0x10644f984210fa2 0x225408a8c1f182a 0x4345158a35028e) (w 0x1edc064880f05de 0xbb404c846b029e 0x53e08680c9112a 0x9840ca89790229)) (q (w 0x76c08680c9112a 0x53c0f082cd0f6e 0x106407081768347 0xba4235c09b0246) (w 0x51402f8a350346 0xfa0d1c10d0192 0x13e42808c1508ce 0x275c2568979066e))) (q (q (w 0xf7404c82e9022a 0x89c3db82cd0346 0x53c0ed81e114ee 0x3240a2805f112a) (w 0xd14235403f821a 0x28d401f826d0626 0x434064814500be 0x48c14780ac807f)) (q (w 0x106404d80e1080e 0x2b615b871c8137 0x1d745b585190a79 0x48e250875e81c3) (w 0xbb411384ad0229 0x13041a28099059a 0x68e04d82e8829f 0xadc2de85d710c1))))) (q (q (q (q (w 0x89c0e68123107e 0x9b416684ad032e 0x23e41bc81a30496 0x51c44a8295029e) (w 0x51401f84c1146a 0x3820a7c10d0192 0xc5c27685db0fea 0xbbc0f48295056e)) (q (w 0xd1404c812305d2 0x51c44a829507ca 0x12cc08680c9146a 0x13b406e862a81c3) (w 0x106421081cd056e 0x48c2608895028a 0x68a091c10d052a 0x3841bc812304da))) (q (q (w 0x51c01f84c1029e 0x4340648a35112a 0xc4c1a2809a807f 0x26e0648a3504da) (w 0x3240a28a85013d 0x299201fc10d007e 0x3863b280c9050a 0x48e08783e50cd5)) (q (w 0x2e4423c852507c5 0x1db43b084190d46 0x1b044c38396829f 0x224c0a7816b09ce) (w 0x184c30a856510e2 0x1d8423983bb0c3a 0xa143ae803f0e86 0x1dbc09f8bff0eca)))) (q (q (q (w 0x10840a2805f0d06 0x15443b6414f8832 0xeec23a86130ce6 0xf4c1a282530ec2) (w 0x17c5ff8683029e 0xfc3a1876f028a 0x53e3b282850eba 0x1514360863b0ed9)) (q (w 0x48c3af814f0202 0xfc3a1876f0eca 0x2a02070c0e10192 0x17c0af814f828e) (w 0x68e0a380c90286 0x11cc1198a090c39 0x18fc16b41cd914a 0x29e053812e83d3))) (q (q (w 0x2f2097cbd30831 0xcb45c4428f82ce 0x249422f854888cf 0x52c186445f8a4a) (w 0x121a0a5c6bd0e56 0x52c0a3872b1502 0x25c04a82be8297 0x11ae12582be861b)) (q (w 0x6de39587c3036d 0x52c39587c313bd 0x121e14985b088f3 0x12862ec88930a91) (w 0xebc2538ac70a11 0x3032253c0630796 0x14f227cc18903b6 0x1e3c3ae85018c32)))))) (q (q (q (q (q (w 0xadc28045ab9812 0xa7c0d0829c8a03 0x16ce2178aa08343 0x1d820adc16702b5) (w 0x56e116815b02ba 0x34c26f80910905 0x1cec275873882bb 0x16de39b815c845b)) (q (w 0x110c047829308fd 0x148c23545b98566 0x1ca417e832905b2 0x118c35e87410296) (w 0x1b6409b80af1266 0x208415980f1013e 0x1ccc239861d0aca 0x1124210814b0e6e))) (q (q (w 0x11e43a042fd8b72 0x1ca417e893b0ffa 0x11cc30e85e10566 0x10840a587370e66) (w 0x6da17ec5b90892 0x1a7c09b813b0052 0xe4424187fd015e 0x1cb437a8735087e)) (q (w 0x18742bf88210bc2 0x52c39b873308e6 0x1b642dc84490842 0x6de17e83db013e) (w 0xacc23484fb0901 0x6de0db847f0b6e 0x1cbc2db82c501a9 0x6dc397898f036e)))) (q (q (q (w 0xa8412988ea836f 0x94c04142a38546 0xbf65a087ac8107 0x10fe12186911409) (w 0x23b2234c2b7062d 0xeec23b44798a4a 0x30fc498876e8b6f 0x171e52187868b73)) (q (w 0x1edc2f5cc370035 0x124c24784eb09e6 0x18662de8a3e8c0b 0x12443028a41087d) (w 0x123c61b81910326 0x1814521443f8926 0xcc619a833107a2 0xcc41e584ed0f0d))) (q (q (w 0x1edc248843f0a12 0xcc6249848f186e 0x13cc00d84f50b8d 0xcc619883358036) (w 0x1ab4373816b10bd 0x279c07880fd0d96 0x1e5c227809d12ca 0x8140e9836506ea)) (q (w 0x13c43db878709aa 0x1e94249848f09d6 0x64c0c68a6705ee 0x226c198874f0322) (w 0x1efc0c98191031a 0x2642bb409d8ada 0x209416b42058a3e 0x16fc1b385cb0f6e))))) (q (q (q (q (w 0x8142208253147e 0xcd43078737145a 0x2743d984ad032e 0xbdc2498491091e) (w 0x226c53383310e9e 0x2760c98191031a 0x6363f480fd0c0d 0x2eda0c8cba10f4d)) (q (w 0x1d0a0c9c01b0fde 0x1b72102c5b9187e 0x10b440e405380a6 0xcda198c09d0822) (w 0x2743fe4335813a 0xf4604e8416866f 0x2072208c09d12d1 0x2741cb4417813a))) (q (q (w 0x65604e8194872f 0x26fa21fc09d0fb5 0x274409448f813a 0x124e04e88728923) (w 0x206a28fc09d0cd5 0x274482456d813a 0x16e604e8a0e8aef 0x2b4a2e3c09d1265)) (q (w 0x2742414605813a 0x181e04e8a068907 0x13321d6c09d0759 0x27420044cd813a) (w 0x189604e88388803 0x2fc21e7c09d079d 0x2740ff4631813a 0xf1604e83c483ff)))) (q (q (q (w 0x70231cc09d1865 0x27403641c1813a 0x18fe04e8c3080db 0x150a323c09d1111) (w 0x27409e4543813a 0x7e04e801e827b 0x21abc09d06ad 0x2741424001813a)) (q (w 0x48e04e8122850b 0x572328c09d17c9 0xb3451b409d813a 0x35c5a480d882bb) (w 0x13cc5714385870a 0x2f6232ac01b0fde 0xc8c517466b89f6 0x32414246778642))) (q (q (w 0x19f62768770850b 0x25c0868be903f1 0x217c36f4683811e 0xbbc234814702b2) (w 0x184c3ad86830626 0x10d430688710bc2 0xc8418f8773089e 0xc4c2ea82be8d07)) (q (w 0x1a0c08983e90566 0x1fbc3bf877d0eea 0x14fa1f4c67d04da 0x19dc33986570de6) (w 0x1df43bf82b70a4a 0xfa61f4867d0eb6 0x2a3c022882d0ee5 0x1dd41e1838f02b2))))))) (q (q (q (q (q (q (w 0xd0c190831f066e 0x15043be45d58b62 0x8ec2c789190fea 0x9244268685049a) (w 0x1bec0228063185a 0x10843f78497064a 0x175435282b50b62 0x1d6c33e83e90e8a)) (q (w 0x3cc31486c28493 0xf2c4b0817501e2 0xec42018407076a 0x1dd41248417071e) (w 0x4cc2d884210686 0x175435281510166 0x1d6c33e83e90e8a 0x54414286de82a3))) (q (q (w 0x60a0a8c67d0fde 0x129428e8a9b12f2 0x1d120bac2b3058a 0x1dca0c1cc0713be) (w 0x19cc33b817506c2 0xadc0c185d710e2 0xc7c3ad877d0efe 0x1dd40a887790642)) (q (w 0x5d40ac875a82eb 0x18cc09e41758eea 0x9262d8813d858a 0x105419a84090001) (w 0x6162839b13c2 0x1de427a866b0ee1 0x9360ba871302a2 0x2f2c192c44f06c5)))) (q (q (q (w 0xc7c19b877f0eea 0x16c455484210642 0x4cc0a887790686 0x1dc2126c24d0ee6) (w 0x1c4c126838f89ea 0x9243b8417582ea 0x1b7c01f871309ea 0x9260a8877902ea)) (q (w 0x74c5ee80eb05b5 0x9fc06185e10aca 0x10d426e86a50c1a 0xbdc227856713ce) (w 0x1d6c3be87750efe 0x5d436f8321063e 0x1de4162809d0ee6 0x3ae124874502a2))) (q (q (w 0x13d438981a30305 0x14fc21085b10ee2 0x193c33985e10cae 0x1dfc15b86770a4a) (w 0x1b7c075875b0efa 0x3ae0a8877902ea 0x1d1436f82630d85 0x60c51f815902c6)) (q (w 0x1de4389849d0d4a 0x13ac279853d0ba6 0x19cc2f085c50cae 0xadc33b85250c9e) (w 0x5d6210850e82a3 0x68e190831f06c1 0x68c3b984fb08fd 0x1dc40c185d710e2))))) (q (q (q (q (w 0x1d6c27984f10e26 0x1b7c0ac877f0eea 0x1dd43ad842102ea 0x205449b848e8493) (w 0x98e159824d86ea 0xa3c36f86630d09 0x113c1b1815902d2 0x1c4c3b882630ee6)) (q (w 0x154c36184f309e2 0x1d6c190831f0492 0x1de2124c77f0eea 0x5443bb824909d6) (w 0x1df43ba877f056e 0x3ae07587770eb6 0x124c26d80f1037d 0xb1451c415186ea))) (q (q (w 0x9fe3f78778837f 0x1df435282c30491 0x5841b98777066e 0x58627f875b0002) (w 0x14cc06580210ad1 0x3ac39681610493 0x3ac124872c82c3 0x74c14c877e8493)) (q (w 0x1b0c2918afd05ea 0xafc2e380f10e8a 0x133408981090492 0x584224826b0196) (w 0xacc075872d0eb6 0x9262718b3282c3 0x92426d84d715a1 0xa3e121822e8493)))) (q (q (q (w 0x25ec1fc825f0329 0x1c4c1628a511536 0x1cb427684f50ef2 0xd862d8877101d6) (w 0x6ea1cdc25f0929 0xe5c207839b04d6 0x3ac39682c507c6 0x30040f5439b86c2)) (q (w 0xe6c0dd8269081a 0x1cb41b083e106ba 0x18140f241bb81d6 0x63c12f83f91122) (w 0xf841ae840f0376 0xe6c1b080eb0e5a 0x14bc14486048377 0x97c0c7889103ca))) (q (q (w 0x294429781e483d7 0xafc20288470c36 0x63c12f81eb081e 0x38c2c88128831f) (w 0x1b0c101820101ca 0x2a7c4738ad1059e 0x5843b9831f0e8a 0x38e075872d03a6)) (q (w 0x38c1be840f08f9 0x2f343f781a914a2 0x3ac39681bb031e 0xe6c3bc877f06c2) (w 0x63e573840a81c7 0x175c43881a30ee9 0x9040c78745108a 0x294411582af0466)))))) (q (q (q (q (q (w 0x3ac396875b0352 0x1fbc3bf81610ee6 0x38e1cd877901c6 0x1df407580150e59) (w 0x1242071c77501c6 0x108419241618196 0x16c43b9818f8efe 0x13cc3bc87770cd6)) (q (w 0xc7c03287130fde 0x27743a241a38642 0xfc2fc877f055e 0x1ddc38983a51582) (w 0x1dc427884f50776 0x51c0b686850346 0x40441e813f008a 0x1d6c18f831d019a))) (q (q (w 0x6ee3ba80eb0e5a 0x1dc40d1c1a30921 0x334448871309ea 0x36a0f2c0eb0e5a) (w 0x1df206dc2a5058e 0x6ec3ba80db0a42 0x1c4c06680650286 0x1dc4075872d09e6)) (q (w 0x90c5a840db89e2 0x1c4c03280db0c4a 0x13c427987790ee2 0x36e075872d09d6) (w 0x58c06d81e50eed 0x1dd43ad81bb0d86 0x1cb406681a281b7 0xabc0c141a381d6)))) (q (q (q (w 0x1c4c4fa81838efe 0x1dc427684f50ef2 0x1cb43ad80cd0346 0x5443a241a381d6) (w 0x1dcc08887dd038a 0x19444a80f10876 0x1de43b88713019a 0xd6c27584f109e6)) (q (w 0x159430581a30eee 0x145c327864d0bc2 0x1b0c0b180db0496 0xc84191831f0376) (w 0x38c075872d0eb6 0xbd44a540db8eea 0x1dd400a877c8223 0x12420a8c0eb0e5a))) (q (q (w 0x20b40b1c0af008a 0x564190831f031a 0x1dd43ad80db0dbe 0x19ac3b9418d82a2) (w 0x6363a28151031a 0x68e1b984110885 0xe3a0ddc607091e 0x10fc43f418d831a)) (q (w 0xdd422281e58b62 0x54427a87710226 0x63c2d8418d831a 0x1b7c0ac8321063e) (w 0x5443ba875b01b6 0x63427a87710ee6 0x634108827e831b 0x13b451b8770831b))))) (q (q (q (q (w 0x6a407184c1059a 0x1cb40a8818d0e26 0x2944396418f81d6 0x5640c1815101d6) (w 0x1dd43ad80db0dbe 0x63c3bc818d0e26 0x92c28b864f0bc2 0x36e07183210646)) (q (w 0x208418d89f70275 0x36c27440e38bc2 0x63438980eb0e5a 0x2bc62540db82a2) (w 0x5461a0833481d7 0xcfc0c1c3710669 0x15407d8138831b 0x6960d2828e831f))) (q (q (w 0x150429f85291231 0x80e21e85c683d7 0x6be4138bfb035d 0x2fec53c8a2b0329) (w 0xdd41a8425f83c2 0x2961ee80a484d3 0x9fe23283ff0b8d 0x113c5d788570a8d)) (q (w 0x113422589aa851f 0xd7c4fd42a581b6 0x32c5ec431d8b62 0xd142c08396863f) (w 0x2a243af42c5858a 0x2bc24843218ec2 0x4ec2e088c68647 0x276240809c864b)))) (q (q (q (w 0x62412188e30a11 0xa7c4478136867f 0xd661ac89cc86a3 0xb40fe855b0c6d) (w 0x47c2a680090706 0x161444981370872 0x175c2ec858b10e2 0x712004c0db08ae)) (q (w 0x12041ab8815072a 0x23c069847f03ba 0x7ca08fc097012a 0x152a0f9c0db039e) (w 0x18bc25c41fd8a46 0xd7e0d4859886bb 0x5021b0c097057d 0x91c053414182da))) (q (q (w 0x113c43489de814f 0x9d41a582a482db 0x14fc2a08473175e 0x163c2c587f50c26) (w 0x91e09b896106a2 0x1572152c0db0ab5 0x36c195437d81b6 0xe3e06d85ec8657)) (q (w 0x17ba1cbc0db1131 0x36c2ce439b81b6 0xf8e06d854e87c3 0x287a1f4c0db1349) (w 0x36c32143f981b6 0x100e06d899887ff 0x2c52203c0db1621 0x36c011440981b6)))))))) (q (q (q (q (q (q (w 0x102e06d8b2e8047 0x266a206c0db1649 0x36c0be440f81b6 0x104606d85e482fb) (w 0x7d202ec0db00b9 0x36c4d041f581b6 0x105e06d8c58882b 0x2d6a0e7c0db039d)) (q (w 0x36c05d443b81b6 0x10f606d845e8177 0xc5a06dc0db0709 0x46c23943858bae) (w 0x162c2bd861301ae 0x2cc50081490b1e 0x29c208dc159056a 0x4cc5754149822e))) (q (q (w 0x860658020887f 0x237a22bc4bf09c9 0x2f743e7445f88ba 0x1f4439d87690ea6) (w 0x11fe02a837c88cb 0xe5a249c2b30885 0x1dba24ac8ef07c6 0x129637887af02b2)) (q (w 0x115a25fc4e70669 0x21fc0f181890412 0xdc419683c31642 0x1b540838bd68313) (w 0x1dbc17983010eb2 0x1fc423b41e385de 0x5a60388a7302d2 0x82616b802f05b1)))) (q (q (q (w 0x169a16ccb290631 0x113420843018056 0x11cc23b834d0006 0x15f443280d901ae) (w 0xa7c1a880290b86 0xa605981530e32 0x11dc00180fb01b5 0x36409b884d08e6)) (q (w 0x54c2be856310ca 0x14344b740038166 0xcac12c80fb089a 0x15c42b985b507c6) (w 0xd4c00383fb0142 0x9d40a980d901ae 0xd2c24a817c800f 0x11dc07d800b089a))) (q (q (w 0x187409b884d08e6 0x1c2bc857f0b16 0x174c2a082a104ea 0xa4001865f0b86) (w 0xe21481530166 0x1e3c782bb0d4d 0x1b6a005c6630035 0x1c5a014c74302b2)) (q (w 0x14fc259852513f6 0xb342de86570a82 0x16c423383568143 0x366064812281af) (w 0x6a06dc9f50035 0x126c289412383a2 0x566059835082a7 0x30745d584f11771))))) (q (q (q (q (w 0x56615d815883a3 0xb7212cc4fd13e9 0x56213ac83f121a 0x213c234415984a6) (w 0x103405d42bb923a 0x158c432818f12fa 0x2ee227870b0f82 0x174441f8aed05b9)) (q (w 0x291c350418f8b86 0x4ea1a5c75716fa 0x11d41cb83a1081a 0xd362b1886516d2) (w 0x177c32f804b0635 0x3f43a1404b869a 0x113c492434d8ebe 0x9361f2824c86a7))) (q (q (w 0xa061468281057d 0x144a146c345057d 0x16c20ccc1990bc6 0x1542198c4910662) (w 0x1e9a1f1c4370c12 0xa43a543fb97ce 0x8c40e381fe8053 0x6432841ff845e)) (q (w 0x8c6231848f045f 0x8c409682830415 0x51c05183e51856 0x4240ab830b1796) (w 0x51c456412d8616 0x13d4145412d825a 0x57c4ba801b00c2 0x51c0a1815b0186)))) (q (q (q (w 0x50e0a7815b0186 0x55a0a7c4ed0dd5 0xeca0adc143079e 0x1720adc15b0286) (w 0xf0400d405d833e 0x67e51384be82bf 0x82e1578acb0b25 0x13ac00d819f0dd5)) (q (w 0x50c1fd815709e6 0x67c196822e833f 0x50c0ab81470616 0xfea0cfc1431796) (w 0x67c0a188db09e2 0x8be05f81dc833f 0x106419a809716bd 0x8c605f80a309ce))) (q (q (w 0x80427684d90dd5 0x25c0948289032a 0x18f420c80ed002e 0x236c05180bf028e) (w 0x91403742838286 0x51c07380890102 0x11ec26986ea8103 0x195c339851309da)) (q (w 0x108428484b30a76 0x27d40a58253048a 0x129429281e511b6 0xa0c0408bc1065e) (w 0xe440f288db010e 0xcd4014803d0732 0x2fc0ad8143025a 0x53a040c19f09ce)))))) (q (q (q (q (q (w 0x1baa043c8db0a8a 0x39e46d84ed09c2 0x142425284b31405 0x24742e687f5048a) (w 0x13d400d88910296 0xcbc46d808701ce 0x25436b82ef0052 0x4ac098842101e2)) (q (w 0xcd4040803d0462 0x56c0a181470b66 0x28c0cf84e7017e 0x50c185814302ae) (w 0x206122801a8053 0xa60a180291795 0x21e05483070251 0x30ba073c33d0669))) (q (q (w 0xa40a3803b0612 0x4b60ab830b1796 0x5c5ed81c70c61 0x28c043812b032a) (w 0xa40a38107017e 0x4b40ab830b1796 0x65413080a4810f 0x28c5508017066a)) (q (w 0xcdc3288107017e 0x55c0968087007a 0xa40a38bcb0616 0x5e0a38029146a) (w 0xa620e856d083d 0x121201ec0bf12d5 0x6a043c493050e 0x76c00d40a38482)))) (q (q (q (w 0x14e02987608257 0x2eaa096c44f06d1 0x2eba098c1d11096 0x4c45f6407b80f6) (w 0x50e12f801a8263 0x6a0a5cc070db5 0x88c462414f980e 0x2a5400d415b8036)) (q (w 0x71e3fc8792833f 0x258a0edc31104e1 0x202451f41e581e2 0x13e2111c4b30a82) (w 0x2f740a542318482 0x7fe0ff89f48297 0x22420b9c17311e9 0x1a52009c01304d6))) (q (q (w 0x9063ab86ef12ae 0x7fa12fc5a30341 0x4ba0ffc1a904b2 0x2472097c421018a) (w 0x1db439f87d705ee 0xa0e057880684e3 0x7fa143c43f1426 0x10841b4428b80d2)) (q (w 0x294415783df1312 0x1d5c3ac8525089e 0xe8a1c8c1a90e96 0x187a1ccc7ad05fa) (w 0x1ebc34b8675025e 0xabc03a43b3873a 0x16342e5835504ae 0x92c1ef40758fd2))))) (q (q (w 0x91411581d305ba 0x172c30980750766 0x3c3f4858d0b16 0x6c1c880fd0352) (w 0x1c42cb43b389ea 0x1c2c3e081b10fe6 0x65402282af00d2 0x27d417b82f305e2)) (q (w 0x2bc403825903fe 0xe74099827b0766 0xe4407e81a9001e 0xe8a1d9c4f50036) (w 0xecc1e0c62b16de 0x13b41ce839101fa 0x1c8c4f50036 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,129208120205426),(1,164713282907300581937537245383196120678425),(2,170158797597620390137328398109107162447898),(3,927825091356991543),(4,436943330464079867606855939024829863378959),(5,87421443252270),(7,1040432126954569774),(8,1040455772629557423),(9,579425760714662775455705555058),(10,126456119107681),(11,33),(13,1425454),(14,1277980),(15,1040445324047597713),(16,15503646834),(17,309515236545769524621889232925),(18,127005874454574),(19,127007486197961),(20,113812742258830),(26,94908794393493469892411451),(27,102816082419832),(30,127007687565465),(31,12550791327),(35,121510330515570),(37,3340836193038695045151628670940637943520772325308301359480674635485536266),(40,927828394320977935),(41,8670789456647290773568),(46,2089281324446677868804461815783434),(51,1712192),(54,954878031645884559),(58,38385170492563710125131252417641570326),(61,309514329630174497402702463008),(63,7969835713589836644495),(64,11879456814),(65,6369444191570174390306302847287351),(66,7674624745370176069774),(67,4442229034373230035950895758770208),(77,102815008768114),(78,128658297282674),(79,12215115830),(80,94002616591661956497866808),(81,11879686190),(82,959364587500806294),(83,66497672402373436857565324),(85,66196547657538609962229900),(86,309521584070553915114050027549),(92,113812742217870),(93,71282305685716634040921000708099268631),(94,83567246057496),(96,7748465777505060724878),(103,10671595665),(105,124259512238194),(106,126456051654710),(107,1058472920723611800),(108,15503941791),(109,1040432681274490926),(110,4422075361466498960470792552775712),(111,1032479775902164654429017956383),(112,8523183979404072509472),(113,1072108970650359255324858507286),(115,116562125750471),(116,932347938948333688),(117,1040432130980995095),(119,16443449533),(127,1058472365866762304),(129,7600878292668978028559),(130,986375740105891990),(136,11584848044704326213661),(138,15705358542),(140,309521584070535900715876286496),(141,240186966387719739778397323289),(142,927820696128839695),(143,1035948321221492850),(144,102816619053134),(145,8560329682881566801966),(149,102815948431406),(150,309521584107469935555471933472),(151,100616455266393),(152,569518312129340218169608380441),(158,1058472920589394034),(160,788217356501598353),(161,1058448727105191982),(164,981886975428763675),(165,435600479280990322611738818990461361061918),(166,3579078226246335963158),(167,96722736381093845670412320),(168,127007821758663),(169,111829918476949987696984103),(170,2398328957001978265617),(171,10604380193),(172,299616248301339463385859964953),(173,8043708259926861414431),(174,1053969320290599027),(175,113810863169582),(176,127007486042254),(177,127007484731407),(178,1035913683047817277),(180,510068776465049429567603081233),(182,309514329630138468605683499040),(183,13825212463),(185,455612715171317528545010548880),(186,10671243353),(190,4206118886174890213382),(191,194620672491619),(193,1058462474557808840),(194,6862873374452841963543),(195,14905419600110310195234),(196,1058459725644382382),(198,8671010162719537586375),(199,8681307118151712408278467210526746),(200,15705358432),(201,1053937979980242959),(202,12081004712),(204,276895188119542529707702894009510433681369394770706466),(207,1058470170803527726),(208,767611684168065468537604784168),(209,71032509456153477933236378),(210,127005338443918),(213,113260301795358),(214,1040455772629549103),(215,8671005645374336917646),(219,120408737988662),(221,8670956116225004118170),(222,1040432130579177617),(223,8671010159969080557682),(224,842274846687944858),(226,1058466322915647630),(227,981886979790856219),(228,15705358456),(229,8633913962000344662043),(230,29079742750146929419105613692732178458),(231,963203790936997240536834424849),(232,1035947774887862365),(234,102815746965618),(235,10994736874783114616842),(236,10994736881380184383498),(237,52174531574135881825906638357912756270),(238,126457662849138),(241,100613635940397),(242,46849454574777929994330126),(244,37783211994004011390222378),(245,62476170258210127769589112657001414690),(249,389299645075102643614248539636182877913105),(250,3166841946426044148029137236295895989476368410),(252,12987453666283154538528),(254,1711502556964552764),(255,1040432130981806222),(257,995415927863992470),(258,12483526717),(259,126035128862779262621941786),(260,1414163272303001611),(261,97866803314745),(262,1058448728715903022),(263,1058448728380383377),(266,3288653839),(273,576916632556178036795283791910),(276,792729752825061391),(278,128658296979510),(279,126457662873714),(280,1035930730847658157),(287,32947139636544433706827810),(288,3772919418857566611633827307798542),(291,1349350269887736214376938461898709597021224982),(292,8670879542385613070506),(294,129207314800797),(298,126457663111222),(299,94905288935630121780789279),(300,1040432131384664214),(303,421967084667289578646179748031015021772834),(305,1058466322848129138),(306,12148170866),(308,1058466322848104562),(309,12282388594),(310,12550824050),(312,11585374999400195514394),(313,282280554353321082217820389410),(314,52178486814857015110190098567072727066),(315,128658296782878),(316,1035947773344825441),(317,129204361732262),(318,19647221536763092773609498),(319,121510666272918),(320,115461137539186),(321,4685689757390817272230452144586775),(322,127007485976735),(323,3189321020522149922844035257187817832501739551),(325,69823066965558152855208080),(326,16376021106),(327,37783211994024354503131168),(329,14564114486),(331,711652310518538270),(332,37783211921946417352228890),(337,93698614028647538784256022),(338,222653386407942),(339,1040432681274720431),(345,14698569842),(349,299616248522722925113529073690),(351,134154512908402),(354,15772475506),(357,12416630936),(358,15705333875),(361,14295916658),(364,284745856294081232413839851546),(370,6899906541816393212058),(382,14630715485),(384,262473513392659557448776220687),(389,10604478497),(390,16375832690),(393,103366643630194),(398,127008761307337),(399,127008291545271),(400,65891069251377568889962522),(401,127007485706263),(402,160949132097927575430135726094),(403,936862535235526815),(404,37783211944482009621430304),(405,1805998431794724936),(407,10604183585),(408,127007485796494),(410,14228750536),(411,14564294809),(415,8634121175972521042089),(418,1728626),(419,1053962173465280654),(421,460559638075388343017011601440),(422,981886977643372571),(424,16926990841650492131721238),(425,114852565094406982325723196),(426,309512515282083774287235506198),(427,1058466323519627468),(428,127007083249814),(429,15436898419),(430,1837526379173314600),(431,1040432130981879922),(432,134152365236338),(433,29319845736440270149992480),(435,126035128903319903525101618),(436,36574286124867380446691360),(437,16926990841650492131688462),(438,12175328513094859710474),(443,15436726392),(444,1053962723422486682),(445,8670987648019868377263),(446,224852409663494),(450,1855518784631537696),(452,309514329630138465305336471574),(455,1824012830304206920),(456,4685776416522466932106895613493279),(459,1747451636638908488),(460,65890884797445979261624346),(461,1837523629186318408),(465,29319845736435318991872026),(468,648586519216644111),(470,116562125734086),(480,4746623651375210134771540689149978),(482,116562259992721),(483,14497013874),(484,129207784399021),(486,4665493998454194643506903682244640),(487,14228791441),(488,115462412746905),(491,111838108831314865575067698),(493,120410080764018),(495,12282380454),(496,1769969634775760968),(497,309521584070553929409513275418),(499,120960977182834),(500,14942272545964605792262),(502,247616118444883924500302872582),(503,57491484122092335728539755907505143818),(506,14765744330),(507,134153036587122),(508,15089702383366206349318),(511,299613227610234533879222730786),(512,8670956116774760267930),(513,4021867635813772754988),(515,14942425704640249831496),(516,15053106169082507141192),(517,1823983689890258959),(518,14351814606019314769930),(519,7707625169460216035147098670899272),(522,1010265462141132823407404638240),(523,47688082829932397421023843468236267546),(541,2535548817784198423395765091368994),(542,517249969361716922252418954640481151582236),(543,981886983817388059),(544,810742502201925747),(559,309520072249075010235386822685),(562,11806970151753713795104),(563,14564303000),(564,11806461178467179749408),(565,134154512384051),(567,846779546565165170),(568,55315034689386229911437448),(572,13873000950870357991480),(574,1098993770350174322),(575,15089792455358753660934),(576,15705358563),(577,120406859235442),(579,127007486033974),(583,121510733349021),(585,120960977158258),(592,1445724207648178236),(593,8597218666330316988586),(595,70729798219254223424815249),(597,12349530226),(604,1621353597059530792),(611,14698340441),(612,1035927981598785678),(613,37781108803955435071840270),(619,100617059385513),(623,15167873138),(627,1745049),(635,103366643654770),(639,120960977551474),(640,36574286156377732552253472),(642,1022612221130992629449635618845),(643,8670811983992618975386),(645,10201563225),(647,14496817266),(652,113257550340174),(653,842273747041992818),(655,1040451924539949206),(656,824254950284402785),(662,127007486042226),(664,94904919883651758474739738),(665,128656753483890),(666,15168135282),(667,309519467786282299260091490318),(673,120407194779762),(680,13651153631026661179442),(681,4612122915974116999197),(682,96768164479022),(683,14315123789751604543522),(684,129207314038848),(687,15089887040847405711394),(688,3449143),(689,3514655),(690,3547451),(692,126458535723191),(695,3481873),(698,1058448728514576498),(699,14228791503),(705,14765744315),(707,3514653),(708,117108257243250),(709,3383583),(713,12214599737),(714,129207314800794),(715,247603725700719154157431570448),(717,1053962723153625202),(719,1765469334891249710),(720,87971601817753),(723,262473513392659557448776220682),(725,62266394847470969388761120),(726,3383599),(727,309521584070535900715809177632),(728,15503917263),(731,12986944725439192760337),(732,121510599155912),(733,15705161775),(734,3383607),(738,3547447),(740,3383611),(741,3416379),(752,3547457),(755,1819512530419695662),(756,14093590551),(757,1062978719843835950),(760,3187019),(761,32947139645564276338409478),(762,3383631),(763,3481935),(765,1445719259778662482),(766,3187027),(768,11585253399457786454071),(770,8523238036351483216022),(771,986399382491603098),(773,3514715),(775,1044962122311065775),(776,3579064710499651502097),(780,15237528551280588808230),(781,16443408573),(787,129207382008015),(789,15705161824),(793,129207784562893),(794,29319845686869884500394006),(796,6899906540717217235110),(797,37783396492986988307603485),(799,12081045679),(800,19647258430245742634549270),(802,15435563055),(803,1058466322848104590),(804,1589803657770450986),(805,3449203),(810,95668115750942),(813,36573843362462369485094944),(814,15705358400),(818,100616455323807),(820,127007687565495),(821,129208120205519),(825,3383667),(826,106393515834328600525152288),(836,86446239720618523787264014),(875,15503843483),(889,15503843417),(902,37783211921949165929889821),(907,15705161852),(909,7748434238013682426006),(911,571996609764109550677930729494),(914,128657558978714),(915,102815813828687),(993,12215058489),(994,517286689366230118061172669833153459150879),(1009,126454038577241),(1010,15703998511),(1011,19647258389713345988214801),(1012,10551947470165694996502),(1015,1425515),(1017,19647110820264355939172366),(1018,3449209),(1019,109962371203209),(1021,1058472916629209118),(1023,3088737),(1024,120410416210079),(1025,36574286124865180886564896),(1029,2892091),(1030,711647914283884559),(1040,3547423),(1041,15975290227836303171598),(1046,27506087995559712257204238),(1047,3732416480631746550397719739105311),(1049,10551947470165694996494),(1051,1040440377856114857),(1054,100615985512590),(1055,11437526296992653131814),(1056,2535600816706162261670369016897568),(1057,123617277192009961460531234),(1059,16443408569),(1060,19647073926779507122053142),(1063,2629947),(1064,309514328670813196232205615135),(1066,19647258394216945615552526),(1069,10671595673),(1070,117112015798416),(1074,3514721),(1077,15436726336),(1078,309520072249192106574746091552),(1079,309521584070549411513952895005),(1080,3383643),(1084,66196141946244982651985978),(1085,510079051633395754579089604622),(1086,29319845686888028321480733),(1087,127007553347786),(1088,716150962276384814),(1089,36574286156372784414244886),(1090,36574286084320138514333728),(1091,2629943),(1093,126458468614234),(1094,16926990787607296603275286),(1097,3416445),(1098,932341340804694166),(1101,98967590600828),(1103,100615985537169),(1104,102815008759953),(1106,29319845722916825407553568),(1107,14698610838),(1108,127008761061542),(1111,3416411),(1113,114363102470286),(1114,127006881996969),(1115,1040432130981970062),(1116,126457662914590),(1117,128656686170142),(1118,85766269542459),(1121,13824950319),(1123,19647110820264355939139598),(1127,15704260655),(1128,19647221500728248306376718),(1129,14631010397),(1132,544759813427198308464242081834),(1134,74051171000361621958098976),(1135,37783211921949166198521888),(1136,3039543),(1138,102816753819802),(1140,127007485771859),(1141,102266795671609),(1145,86869271273502),(1147,128649974456375),(1148,126457931743382),(1149,986400482137440410),(1150,83567246254135),(1152,96218408689806),(1153,37782916774043986778521632),(1155,309521584070553912365539541018),(1156,96718529974000387191210001),(1160,819742001720664094),(1162,14698496187),(1163,120960977617083),(1164,31738066224962816346259490),(1165,96218677321870),(1166,11585073225236054728730),(1167,1693488158186602552),(1168,927808051544481870),(1170,14020088512500852293692),(1171,11806600820294681067575),(1173,118761148981398),(1175,1058449279075868826),(1178,936862535503962271),(1179,13893189833),(1180,14094508182),(1181,120410617782426),(1182,119857371365409),(1184,12416557208),(1194,27808651491856696322809878),(1199,134702725243050),(1200,29319698112917294823981078),(1201,29319698112917294823981070),(1205,127007687565462),(1206,12765709902292852490266),(1209,8117553796209854595130),(1211,126456319918127),(1212,127008761045161),(1213,127008761110697),(1214,12987052816778052313120),(1215,127007687565335),(1216,15705161848),(1220,1769651),(1221,309521584070549411513952870417),(1222,12349530267),(1226,1855551773738893404),(1230,130307833036989),(1231,14497235099),(1233,14094090329),(1235,120410079993883),(1236,128656686366774),(1238,14161477815),(1240,12765561280205473407007),(1243,113261911916591),(1245,10067058771),(1249,118761349963929),(1251,113808983597131),(1252,309514329630174497402702397472),(1255,14497136791),(1258,32947139636544433371283490),(1259,15503999177),(1260,111838108835827811588194388),(1263,11806479192865622130720),(1264,129207784661197),(1265,11806479192865622065184),(1267,4464548965583463874585),(1268,102816619479190),(1269,12550856870),(1271,14020088505352482938909),(1274,1040432681274695830),(1277,127558852821199),(1279,1058470170803519662),(1280,2398346975798534291481),(1282,927840490828922958),(1286,8486340029207381065789),(1288,126456051449903),(1291,1058460275534569670),(1292,10551893412126692392977),(1293,8634116677870720508108),(1296,11806479223652350337056),(1297,122105197422654854925770786),(1301,102816485294234),(1304,96218878656654),(1305,124807925784691),(1306,12550668447),(1307,127008761307302),(1309,7708093146764150929878369727389722),(1310,129204025663563),(1311,11437499272096421175334),(1314,127558852665510),(1316,954878583146479766),(1318,309521584070576447408052830240),(1319,96718677547955175890878481),(1320,127005942538415),(1321,12349530278),(1325,7600896314770914394139),(1327,1414215499172503594),(1330,15705161792),(1333,102815008759950),(1337,927820696397815889),(1342,981868288160776281),(1347,11437526317883373985814),(1350,648584323549241423),(1351,1040451924406165709),(1355,120410080772283),(1357,129207784300717),(1358,8486484144393913065499),(1361,708154901664426648692720926751),(1363,981871586695684126),(1364,129206509478086),(1367,119861063303371),(1369,2398346971400487747601),(1375,932346290217803935),(1376,1040432681274695839),(1377,7600851288121161269392),(1380,62871780364736984255660168),(1388,819723859510845494),(1390,12349530290),(1391,12550865079),(1394,11437499272096421175318),(1395,8375664084311025746090),(1396,15705358383),(1399,927827290380279867),(1400,309512515282083774287235506190),(1401,100616052662414),(1402,1067457027952148576),(1403,1035926881885814886),(1408,11806600820292197998623),(1409,777516413555760094553181634604),(1410,8043600154838469697559),(1417,11806461196059701379097),(1419,1666447868389384290),(1421,443220316574990212290379595807),(1422,8670992152169519866010),(1424,129206509478058),(1425,1693453525650997364),(1429,1058460275534569614),(1430,549957784193497929607120731413282958934050),(1432,127005942538286),(1434,931043344219167655751412285492),(1435,66497856869815823421882521),(1440,119854821285981),(1441,14020088509750865256508),(1443,927827290380312637),(1445,15436726319),(1446,1040456322586566806),(1447,128653061644312),(1449,127005874397230),(1450,37782289463144991374442527),(1451,8043708243427744768027),(1452,128657491869786),(1454,8043618185727237677083),(1458,837753097937174585),(1459,702640713217089569),(1461,927841584031473721),(1462,11806735945873540644896),(1463,1053962166686457949),(1465,981886981669904411),(1466,8043708259925788049435),(1468,927825092632322126),(1469,8043613682685285965914),(1470,837753100084912186),(1471,83571206004825),(1472,85769960824925),(1473,927827291655610446),(1478,15704457263),(1480,116562326651030),(1481,113260301246494),(1482,126454440779806),(1483,100066161795102),(1484,128656686399546),(1485,309521584070576445756839034909),(1486,8670987648569691291822),(1487,128653464035358),(1491,15705358460),(1492,15436726368),(1493,15436726396),(1494,14020511895396717264956),(1495,12987070831177367224352),(1496,128658297012282),(1497,128658296766492),(1498,128658297274458),(1508,14698610871),(1510,16443449524),(1512,37783211944481459865616416),(1513,116010759012502),(1515,103366643867802),(1516,127008291545238),(1518,96718677800160054364004384),(1521,711654509541597217),(1525,15436054575),(1526,126457663143994),(1537,1414190210337841178),(1538,2398324453952576544793),(1540,113261912113209),(1541,1058466323049865370),(1543,936862535235395729),(1549,32947139713105627036581922),(1550,981897974974750798),(1551,127005338452137),(1552,309519768837001462063827255318),(1556,93469629595694),(1562,119857371389982),(1564,113811198836895),(1565,2535585955985303143781221217329166),(1566,8486322025807343845518),(1576,711652308370792478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2566957 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ec21384230095 0xe8c1b482ff0606 0x1d64292844f11be 0x1d0c3ab872911d6) (w 0x125c3a5874d0dee 0x28fc0d9825e8097 0x2ec2ef85c30636 0xaec1a882f305e2)) (q (w 0x1f043a08253056e 0x13d41d1844f0e16 0xbdc15d40bb81fa 0x2ec3d787330767) (w 0x113c1d140bb81fa 0xe6405d87610ede 0x125c1c8804b01fa 0xa0c03a404b802e))) (q (q (w 0x1d4a03ac0fd05ee 0x2ee02584ed058a 0x2dfc35b80b3048d 0xe741e042478f82) (w 0x2ec07e82c509da 0xb14009404b8096 0x9140d48a510456 0x12e00b804a8027)) (q (w 0x1aa453e82c30231 0x2dec52940bb8f3e 0x45c14342838352 0x10942c58893087a) (w 0x22142eb85d90856 0x1aa405d82c313be 0x1e8429282f70506 0x1d243ca81a904f6)))) (q (q (q (w 0x102421e41178f3e 0xfc4449814907f2 0x176405b82bb069e 0xbdc280888511be) (w 0x1e842928bdd1842 0x1bfc08b8731056e 0xa0e3cf87490f2a 0xb12143c1331279)) (q (w 0x1d7c5ac82870506 0xe7427a801b0096 0x58e0b187e88097 0x1e3c3978bdd0f21) (w 0x2de2141c75d0e8e 0x443f7412f825e 0xa1e16687530023 0x2e602280b90325))) (q (q (w 0xbdc03a82bb0e5d 0x2dd43c7879102b6 0x56e099875d0e8e 0xb0419b837f13a9) (w 0x7ec1b482ff16ca 0x1d2c147844f17a2 0x1d5c37b85b10842 0xa1c3ab85250982)) (q (w 0x12c0ad87430eb2 0x2d5403a801a8327 0xf2c1d4896283f7 0x96444d4287876a) (w 0x22d403a827b0196 0x19a203ac3430352 0x11441680cb87a6 0xa1c43f83b106ca))))) (q (q (q (q (w 0x3f403a801b16aa 0x1d62d884210686 0x1d603a81fb0f5d 0x1d43b780cb0641) (w 0x1d62d8842101fa 0x443b481fb0fa1 0x56c0c98075059a 0x4b43a540118096)) (q (w 0x14943ab85b10842 0x56c3ab88eb0eb2 0x20ca03ac0110096 0x9c42e8856302c6) (w 0x15dc50b40cb81fa 0x1adc096c42d066e 0xecc09686a282c7 0xd0c149815902c6))) (q (q (w 0x28441f412d8b62 0x208c33040a1856e 0x1494198853b008a 0x12cc050876f0d46) (w 0x56451b89fb032e 0x108414982cd04a6 0x3f406585b1025a 0x12c0ad801100ea)) (q (w 0x1d740fd87908023 0x81c60e878280eb 0xa0c2ec82c50f16 0x2dd43c882f700ea) (w 0x12c099875d0e8e 0x4429680758022 0xeb41c985088143 0xcdc11984b30aee)))) (q (q (q (w 0x1a8418d8541085a 0x185c00185e10fea 0x10845d785530c3a 0x23ac3a586f70e9a) (w 0x1d0c3ab87590e52 0x20b41e9803c8197 0xec42338365008a 0xd0c2d88a1b10fe)) (q (w 0x25841aa87ae807b 0xb4c3e1896b015e 0xed41e18577066e 0x16c409e8421007a) (w 0x25fc31a412d81fa 0xf422783d3076a 0x16c421087610642 0x32c096876f01fa))) (q (q (w 0x442d88343027a 0x572008c0a100ea 0x285a01ec1a9022e 0xcc419b842d00da) (w 0x16c41a187930176 0x1b63a482f70266 0xf403687ef0f35 0x12c3c0852d0f42)) (q (w 0x88a01ec0110ebe 0x28dc4fd8421032e 0x1bcc08c406d8b62 0x1e043d0807585ee) (w 0x1cc415b87490096 0x443af879f007a 0xe4c11285088143 0xed450d887f0762)))))) (q (q (q (q (q (w 0x12cc3f78477148a 0x4f42a0879b0f26 0x21942d883430842 0x2f742ed85df0fea) (w 0x1cc415b80a10f42 0x1d243af879f007a 0x5c02580110f02 0xf602289628023)) (q (w 0xf2025c3eb0319 0xf62d883310842 0xf7a050c1ff0035 0x1f5c15781d31636) (w 0x9140d48a510456 0xedc22d84748177 0x21405583ce8197 0xcda042c1710076))) (q (q (w 0x64076860706e6 0x6c444d40198152 0xbc4057859704b2 0x38c0f1870b0f82) (w 0xabc4ef831b062e 0x8440d48a5104f6 0x14fa054c5e100e2 0x176c5e987f51346)) (q (w 0x2ae463831b015e 0x38c0578bd312e5 0xda410286610892 0xabc26381190a7e) (w 0x6a43ac852514a2 0x1d5c3a584f50036 0x38e00884330e8e 0x184c062850b08ed)))) (q (q (q (w 0x1a5c5398a190b16 0x3b605787910f5e 0x4dc4be83f90811 0x219423a867b0d1a) (w 0xe8402c804f0b16 0x278c42a85d70bbe 0x24c58e411785ee 0x183c02288b7011e)) (q (w 0x2b0c119850310aa 0xa2c05780ed05ee 0xa92049c1330352 0x5fc1108621001a) (w 0xf4c28a851105aa 0x249422480ed8886 0x3e42d686731126 0x2acc2eb85d901e2))) (q (q (w 0x1e4417b8a4f0fce 0x1e3c34382390a32 0x6c27a80510dfa 0x130424b81330126) (w 0x1eb2028c0e30022 0x13444bd40938176 0x9645e98441088e 0x1fcc05580af01e2)) (q (w 0x7aa055c1a9118e 0xb5a05dc2f3098e 0x162c2e4813b01d6 0x2aa075c3170bae) (w 0x1ebc385897d0176 0x24c07582f70f22 0x8ac02282af03a6 0x240430e866114a2))))) (q (q (q (q (w 0x6a4054824504f6 0x1440718011092e 0x3c407c80ec8127 0x162c260813910aa) (w 0xc642eb86730b5a 0x2ae0bf89d88153 0xb6c1fc86230c06 0x11640548057043a)) (q (w 0x19cc449854b0892 0xc642eb85d90b92 0x15e17b84c10866 0x15242a58a211835) (w 0x16342c588930bae 0x281400c84708153 0x6f40b8806f010a 0x277c58982af0d4e))) (q (q (w 0x6605782f70266 0x15242a582511835 0x17642e4889305ae 0x3c452d80190bae) (w 0x84c05481390276 0x15c11b82350432 0x1e0c28c879105ee 0x6c27a86fd0f1e)) (q (w 0x4cc07180510126 0x6600884c1092e 0x11d41d2836510f1 0x10742fa88650672) (w 0xc6c05785d70bbe 0x1ffc29e4051918e 0xbfc21d891908ea 0x18b2037c803084e)))) (q (q (q (w 0x237c049c4b9080e 0x8ec11e806f0a02 0x200c210842700a2 0x4424b87590a4a) (w 0x1ca43ab86f70e9a 0x1d1c1dd804f11d6 0x14600c86810e96 0xe205dc0b70549)) (q (w 0x1dc065856b03de 0x15bc432840d05ae 0x17742ef80f90b92 0x278c12088550bae) (w 0x94c1dd88d105ee 0x1cfc34a811d0fae 0x11d201cc1330e12 0x21941cd8077071a))) (q (q (w 0x109c21183f90ade 0x5a405b85dd0bbe 0xadc3f988c70636 0x1c2c3e0869714e6) (w 0x188405540778e82 0x38e195838f0bfe 0x32c4be84590916 0x224c43289250a92)) (q (w 0x175c2ec85df0ce6 0x1dc17b852513c6 0xecc09a811680ef 0xe403b8103101a) (w 0x82405d40398266 0x308417b85e70b92 0x30243c885d704a6 0xe437e82830e5e))))))) (q (q (q (q (q (q (w 0xe60088433092e 0x155c2b1840d039d 0x8ec0ed82b10ba2 0xa942d44077847a) (w 0x2dc076c1d701d7 0x1dc6108851022f 0x94c11d824101f2 0x1cfc34a811d0fae)) (q (w 0x1de09987bd0e12 0x169459688e10341 0x184421088a6823b 0x2dc08e82a501f2) (w 0x8ec11e836b015e 0x1f0434b8253056e 0x4b624b87410e16 0x286409ec0af114d))) (q (q (w 0x19fc11d823d0152 0x130400886f50526 0x149402882f70032 0x7b4203811c82b3) (w 0x12240dc834f02f6 0x1404428811911be 0x14940ac8253056e 0x4424b812d05ee)) (q (w 0x64028803900ee 0x4d4610412d8982 0x40c40682b70766 0xe403b8133025a) (w 0x40e260801900a2 0x30842f380f90175 0x1cbc60487910766 0xe403b81030dfa)))) (q (q (q (w 0x14400c84c1092e 0xd3c449843c8073 0x140403bc5d907e2 0x2f74265811911be) (w 0x13c17b852504a6 0x1a2c3d787330b26 0x13e3d187ad0f06 0x14643c8823900ad)) (q (w 0xe427a86fd0d0e 0x10cc24b8051009e 0x2aa01cc0190022 0x13e1cb86210bfa) (w 0x32c4be842301c5 0x19cc3fa88650a7e 0xc6c2eb85db0bbe 0x1d340088433092e))) (q (q (w 0x1d5c292874b0e8e 0x3c41f2851e80a3 0x109c0dc809280af 0x149408c88df0a02) (w 0x2ae20484748127 0x4e402a83a106fa 0x2bc05b897d00ae 0x1fd4441858f0c2e)) (q (w 0x165c0dc81b30a7a 0xbfc37b874d00e2 0x24c27a87590606 0x1d2c3ac852500a2) (w 0x1d1c3ab872911d6 0x4426084970e9a 0xe92028c0390032 0x101c02c83b90676))))) (q (q (q (q (w 0x145c0bf8621054a 0x110c22283d306ca 0x100a02bc4c10892 0x11d41f981f10772) (w 0x15c452854b1206 0x224c43282d70196 0x3e42e485f50ce6 0x175c2ec85df01e2)) (q (w 0x94c26089e305b2 0x15c2a640bb85ee 0x17dc325866703ee 0x173c2e685c90b2e) (w 0x13040da81db0562 0x3e407882f704a6 0x30840f6811680af 0x130407c805710a2))) (q (q (w 0xf5a02bc0bb04a6 0x188c301845902fe 0x1641d0837d08ea 0x2194325813900aa) (w 0x9c42e885cd0ac6 0x1ef4260843300ae 0x1cfc12987d70e12 0x13a02bc78f09ea)) (q (w 0x32c4be8459080e 0x19cc4498865124a 0x1cd42eb85d90bbe 0xfe4055404f8a4a) (w 0x4ea02cc0590742 0xb6c4be8059027a 0x19bc410856510ca 0x7dc0f685490ce2)))) (q (q (q (w 0x278c4ef81b50b2e 0xbdc292804f1442 0x1cd437a82930e82 0x13e2608433092e) (w 0x14c2055c1a30c0d 0x2ac07887f30452 0x2bc36a8359091e 0x20fc5728111032e)) (q (w 0xc6c2eb85bd0b92 0x2cda055c2b704a6 0x21423a889b0892 0x2160b880450742) (w 0x2bc20e83410375 0x10845bf808506d6 0x219432b897d03d6 0x6cc51f85c30b7a))) (q (q (w 0xbcc17885970362 0x94c038849705de 0x3c43e0870b056e 0x472042c0f30daa) (w 0x340d981ed054a 0x172441f8ae505ae 0x21423485d70b7a 0x94c260849701f2)) (q (w 0x2163e0870b056e 0x4e4298805501d9 0x170c2df85630b96 0x2dc2cb81b3147e) (w 0xaec1a882f305e2 0x1c2c3e080ab010a 0x6c12280710982 0x102202ac2b704a6)))))) (q (q (q (q (q (w 0x109c244808586fa 0x237c07c817b016e 0x214461081190a02 0x2ae17b85250766) (w 0x13c12982b700aa 0x1c4028805709ea 0x125c00880190072 0x109c22d83ec809f)) (q (w 0x237c07c80b70aa2 0xecc61086730232 0x1e442eb825305ee 0xa0c3978c090a32) (w 0x15c02787850dfa 0xe40288071092e 0x1da01cc0110032 0x46428088df01e6))) (q (q (w 0xbdc29283b317ba 0x1eb43d787330b26 0x6402880390f46 0x4200cc0110866) (w 0x79200cc0190002 0x10bc2008045076a 0xd0c0b0887f0842 0xe61ba80d70b62)) (q (w 0x66008866b0031 0x65c32785c50545 0x10742578513015e 0x10bc4eb834108f6) (w 0x8c360848f0976 0x1d8c37c876f0a4a 0xfd43a1872b04a6 0x3c029876d0022)))) (q (q (q (w 0x643b081331186 0x13e05f88a68047 0x230c0078053066e 0x44099802306e6) (w 0x3e00880010032 0x4400780390ec1 0x3c401e40238032 0x21fc2178401076a)) (q (w 0x14c1ba85b10686 0x643b081330046 0x642ac8011001e 0x2f4a007c0170022) (w 0x7dc20140198826 0x1524065897d08b2 0x224c43289e3124a 0x198432c865f0bc2))) (q (q (w 0x1ac2011c52505ee 0xabc16189f5018a 0x12cc27680230a7a 0x8e29282cd0c1e) (w 0x1964153824b06cd 0x4bc2d7853b055e 0xbdc29280230f16 0x183c0d484b30e2e)) (q (w 0x6c5cc8981059a 0x1c1404240238b76 0x2ac38b40398f6a 0x8c4d48253056e) (w 0x3c4c0862b1732 0x108c20a4023802e 0xf6065897d0736 0x8e007802314c9))))) (q (q (q (q (w 0x16c414982b700d9 0x1f0c61087d680a3 0x1cfc5ec80af017e 0x44011831f0eae) (w 0xcdc0c2871e80ab 0xed454785b10686 0x23ac3ac85251006 0xb343a586f30e52)) (q (w 0x440078023063e 0xb3402a805100aa 0x440078023063e 0xed45474055802e) (w 0x2fc3e14057866e 0x1cac3b6806d17b2 0x4401182cd063e 0x8e02a800f0e86))) (q (q (w 0xc7c02ac00f1301 0x15c35a406d8022 0x1084079811b12c2 0x178458040578b62) (w 0x123c239842f0c3a 0xbdc1f384210892 0x2bc02b86d30fae 0x1d5c2d882b312d6)) (q (w 0x1b402a873f0022 0x8c099832f0f5a 0x15e0078b9880ab 0x6a010c0230041) (w 0x2dc09d40138026 0x11fa02cc05907f2 0x1643208139016e 0x25f43da8705007a)))) (q (q (q (w 0x162c17b82b709da 0x2f742ef88650bae 0x27bc262827c807b 0x4cc3628a5b1706) (w 0x164084859a80b3 0x1764449803d0f16 0x6dc15b871717ba 0x8c007801100ae)) (q (w 0x3c315802100aa 0x4418f803d802e 0x25ac36b808680af 0x1662d882b30842) (w 0x15c01e81b7056e 0x1b6008802300aa 0x2bc291846b053d 0xacc210896b0a7e))) (q (q (w 0x16f43fa80718b62 0x1ebc5ee85d70bb6 0x1b43a587330b26 0x8c02a8057007a) (w 0x299201ec0170022 0x16202ac03d001e 0xacc20f80bf0f86 0x1d8401080550686)) (q (w 0xf400880230eda 0x112401a4011802e 0x158c119818e8043 0xc02011c8330fe6) (w 0x172441f82dd0336 0xadc01140358b7a 0x172413a402381fa 0x8fc2a4403d8b7a)))))))) (q (q (q (q (q (q (q (w 0x5406a828280ab 0x237c33882b70bc2 0xbdc1bb8525124a 0x2ea202bcbed1756) (w 0xadc0494059802a 0x1ec438187390176 0x20fa036c2f709e2 0x175c129849d0b7a)) (q (w 0xa0c3c4872f0b56 0x15c0e8805900da 0xddc5d4852505ee 0x1b60088bed1756) (w 0x277c157898d04f1 0x224c3e2825680ef 0x175c2ec85c910e2 0xe041f7408585ee))) (q (q (w 0x11d45a1802d0692 0x219433389b1175e 0x9c42e885c90c16 0x3f461d808500ee) (w 0xe74008879f1682 0xb63ab87d705ee 0x224c16d89a70a99 0x1de2eb85d90b92)) (q (w 0x76c2e486671759 0x277c4f18bc90e7e 0x136c26e81d300ee 0x27841ba835709a6) (w 0x1f5c27982f7005a 0xd6c3de87c90eae 0xa82016c4c10022 0x14f41e9849d0bd2)))) (q (q (q (w 0x171443887f5086a 0xe0c30e86130c2e 0x151c207840308ea 0x113c1b484270846) (w 0xffc1de8596810f 0x1fd423a853d096e 0x21c337866d10ca 0x113c1b4842309e6)) (q (w 0x21942078474810f 0xc6c2ec85df1126 0xc0c2118427010e 0x23ac46f836905fe) (w 0x1d3422780150e52 0x21e3a885250dee 0x93443c80ad0d7d 0x1d241ba80150e52))) (q (q (w 0x13040088759010e 0x20fa049c06d005a 0x17342b08023042a 0x94c26d81d30a62) (w 0x14c40d983008047 0x17142b28833107e 0xbcc17882531042 0xd9401140ab8576)) (q (w 0x1304055860d1362 0xd42eb40238036 0xd615b87f30636 0x8f434b80631879) (w 0x109c1c781870362 0x113422583ff0a82 0x8cc05580230cc2 0xaec17882f3006a))))) (q (q (q (q (w 0x543a08253056e 0x1f0438584f30036 0xd6c3d087cb16e6 0x1b401684c10022) (w 0xb042d340238126 0x1cd401581ed1442 0xecc14c808511be 0x3f42278c3b10da)) (q (w 0x186201ac2f70a4a 0x2f7428085d7093a 0x14943cc8731056e 0x2d5401a408585ee) (w 0x440118015010a 0x24c036802d0982 0x81407882ba8047 0xd61f2824d1816))) (q (q (w 0x23ec042c9370c0d 0x19c42b282db01e2 0x1d0456c82f70a92 0x137400a81d3006a) (w 0x27841ba84d309b6 0xd6c01680930046 0x2a8a011c06d0022 0x74c00288210466)) (q (w 0x149449282990ce2 0x152002c01b05ee 0x20bc12b85c90cce 0xbdc380820b0496) (w 0x1aac16082bd055e 0x115429287ad0586 0x71c1d98733000a 0x443d384f30f26)))) (q (q (q (w 0x8c3a587ad0f5e 0x12d4201402d8982 0x1fd42a4853d1806 0x17642ed85c91126) (w 0x114c01689df0bae 0x1e4c0e3800508aa 0xbdc3d685250982 0x1e9c279874b0f5e)) (q (w 0x164a002c0110046 0x74c03b89df1792 0x134c26d835709ba 0xbdc00289e106ea) (w 0x1b4011874b0f5e 0x2e9c002c01106b6 0x140e440238022 0xd9c01c402d8022))) (q (q (w 0x176407c834f016e 0x14042d78c2111be 0x94c15b8bdd0766 0xb42928015045a) (w 0x145d8802305ee 0x4400281910022 0x8e2508316800b 0xffa016c0050edd)) (q (w 0x214360403588b2 0x3c41a680f306ea 0x4432e886b0e86 0xac2f94039800a) (w 0xb744b68547016e 0x182c33381370272 0x193433988210aca 0x169a015c44f0c9e)))))) (q (q (q (q (q (w 0x14f4019c0330572 0x22bc3fa82dd12da 0x1562c6858f0b96 0x159416e81d30991) (w 0x1b622785470ce2 0x11d42398349081d 0xb74019896c80ef 0x17142b28871147e)) (q (w 0xbec17c861d0c26 0xce2278253120e 0x11cc1c383490805 0x114036803308ea) (w 0x127c24c80550272 0xbec1ea802b0a26 0x94c48383e305f2 0x1be422780150e56))) (q (q (w 0x13ac29287430ec6 0x1d9c279801b09e2 0x11242e489948057 0x1cac12988d905ba) (w 0x134c0e984dd002a 0xac3af837509b6 0x14943a1835b0072 0x1974435876d005a)) (q (w 0x143b08011000a 0xae0cd883e800b 0x1a845be811b0005 0xb63ab86f70e9a) (w 0xce1e288b30669 0xe62af86531669 0x1fa42c680df0f59 0x10841e3405585ee)))) (q (q (q (w 0x1eb406f8615175e 0x1b63ab82f70f3e 0xd1405f89890e35 0x2a1c139829e810b) (w 0x5f401585568127 0x3ec04980b7081a 0x2ae51183188057 0x2ee246848b0a91)) (q (w 0x212065c0150e95 0x35e4328baf0842 0xc5c51083030055 0x1a82015c5df0b86) (w 0x1bdc3a6800301ae 0x1d5c3a580cb0e52 0x1d2421f81490056 0x32c39486f70e9a))) (q (q (w 0x9a407887570ea2 0xae5d88bed01e2 0x163c18185610125 0x2eba049c1370c82) (w 0x22bc30984371376 0x35e227858d0b16 0xebc071c33d0305 0x35c09c80450052)) (q (w 0x24c05785890aee 0x1d5c37b874d005a 0x23ac01587290e96 0x2fb45d887510196) (w 0x4400287590eae 0x237c291830c8057 0x9a41028879005b 0x1d2c1ba875904c6))))) (q (q (q (q (w 0x32c475802b0e92 0x443ab8bed1762 0x354604402b800a 0x543d74093856e) (w 0xa42c480e68197 0x1a2409b8045015e 0xe206acb730266 0x1fd44468a87093a)) (q (w 0x268c48f40398ac2 0xe40578345057e 0xc6c119818f0496 0x162c2b187f50bae) (w 0xadc38587c10b1e 0xbc43e584f30036 0xf0c1d7403985e6 0x1a2406a804506e2))) (q (q (w 0xe41c240d58266 0xadc5b980d50b16 0x2eac5d380cb0e82 0x1e845b987af048e) (w 0x1f5c0658741056e 0xe600880050056 0x1ebc02284170271 0x1b540788449023e)) (q (w 0x1f04131826909fe 0x2eac5d383750e16 0xac00280110072 0x37c2ec82828073) (w 0xddc00282f7002a 0xac44580fd0746 0x2ea401c801103a2 0x2cac19a40cb8022)))) (q (q (q (w 0xcf42c483b501ab 0x114014892708ea 0x1cfc05785d90c2a 0x1b402a80df0a6e) (w 0x32c015803905ee 0x1eb417e879f000a 0x1b627983cc80ab 0x135c51882810329)) (q (w 0x172416d81d3068a 0x277c57885d7008a 0x1e4c0e384ab055e 0x165a076c2f7002a) (w 0x14e4039829903da 0x18544f18baf08ea 0x113c29b80df0bb2 0x2d7439887350dea))) (q (q (w 0xbdc16082b7057a 0x10240f9847480e7 0xfe432d84270846 0x4ec1508049093a) (w 0x21942eb85bd0b16 0x176444980bb0bbe 0xcd2024c2f713be 0x172079c3371256)) (q (w 0x162c09d82a10092 0x3e44ef85d70b7a 0x102425a865a8093 0xfe41a281f91346) (w 0xe7402480af016e 0x224c05d85df10ca 0x37c39886ff0f32 0x1b403989df0bb2))))))) (q (q (q (q (q (q (w 0x39a024c2f70266 0x74c2c480291642 0xb6c0578b05008a 0x37c02486410272) (w 0x175c2ec858b0b92 0x1b417b807313be 0x15dc06a40498266 0xa402ec589067a)) (q (w 0x280402280af0d56 0x1ccc2c98af106aa 0x3b40248793038e 0x1b400d82f700aa) (w 0x4cc008802b0072 0x1762024c0050196 0x541168bdd01be 0x1240e48bb50322))) (q (q (w 0xe417b80050022 0x211c56e40498056 0x13fc04a830d008e 0x4e2023c37504d2) (w 0x2e0420b811f008a 0x1c243de82630da6 0xddc3d6826901e2 0x11240fe40558392)) (q (w 0x3c41258493057e 0x1b61598641053e 0x6dc03680af11f1 0x175c2de82f70566) (w 0x24c4ef85d91126 0xe4024805500b2 0x1b600880050056 0x13fc15b84490059)))) (q (q (q (w 0xb61ba8269036e 0x15417b806d008e 0x1401580390092 0x124008809d0022) (w 0xe63b7802b800a 0x113c1c489c712a9 0xa402e86a2808f 0x3fc02380af0166)) (q (w 0x1d0c43580150e56 0x1db401c87610ebe 0x1974002802b0022 0x156201cc0110056) (w 0x197401c802b000a 0x1532002c0110056 0x12008c439147a 0x11b42074005802e))) (q (q (w 0x10741ec81508057 0x3ca01cc3370832 0xcd419e8337139e 0xacc1ad89fe808f) (w 0xdd4605864700c6 0xdbc1ca84fe8093 0x74c0084055951e 0x1d445068a9d05b6)) (q (w 0x108c03b40118f32 0x2de400380dc80bb 0x16c43f140078f1e 0x24d400d40638842) (w 0x28fc0a9853c80db 0x6a039c2530a4a 0x844035407783c2 0x24e115801a80d7))))) (q (q (q (q (w 0x79a065c2430035 0x6a400d40d58422 0x17e02f801a81bf 0x6a073c2270035) (w 0x246c00d406580ca 0x3ce264801a81db 0x6a07cc37b0035 0x225400d40fd9536)) (q (w 0x40e55f801a81ff 0x6a088c3270035 0x2b0400d41179592 0x46e573801a8233) (w 0x2e7208ec9790035 0x135c00d411f8422 0x4be251801a825b 0x6a099c92f0035))) (q (q (w 0xa9c00d4135983e 0x52631c801a827b 0x6a0a8c8010035 0x18fc00d41539872) (w 0x56e480801a82b3 0x6a0b0c5750035 0xdc00d417b8a0e 0x3a6074801a806f)) (q (w 0x1fa0bec27b0035 0x148400d407f8422 0x20e041801a8307 0x6a0c2c1cd0035) (w 0x129c00d41878462 0x386070801a831b 0x195201fc03f0035 0xa1400d418f8422)))) (q (q (q (w 0x66e10881be8327 0x6a0d1c2490035 0x6bc00d41a5834a 0x6be19f801a8353) (w 0x6a0d9c35f0035 0x8440c441418282 0x52e0a5801a8313 0x6a0dac2590035)) (q (w 0x84405c41b78516 0x6e01e801a8173 0x134c0e984dd03d1 0x237a01ec37509b6) (w 0x1bc417b8c35002e 0x6ec01e88b88377 0xbdc129835b11e6 0x2e5c36e86db0de2))) (q (q (w 0x1bba0dfc005052a 0x1b7436d82f7005a 0x424024402d800a 0x1b940168be302ae) (w 0x212016c0050dba 0x100c35c8c0301e2 0x224c2a68505070e 0x108c21385230b92)) (q (w 0x237c2eb85d90842 0x13044ef816d00f6 0x279c34d86e3172e 0x1b7437282f70dde) (w 0x1bc40168c35002e 0x6fc45c80050db6 0x54a016c005052a 0x16845b3404982d6)))))) (q (q (q (q (q (w 0x51c0b380bd0016 0x11e2c48046810b 0x1a8c3e1842906d1 0x149431d86c102d6) (w 0x137a05ec44f052a 0x19c079806d09a2 0x2f403280c901fe 0x13cc0a981510ebe)) (q (w 0x1d843b3802d052a 0x19e43587430ede 0x11dc2a083bd07fd 0x2c8c5bf86970a4e) (w 0x184c32b8049019e 0x6c10282f305e2 0x32407f80f10576 0x1c2c03282b7052a))) (q (q (w 0x6e3e5875904a6 0x22f446984210309 0x3c4080810f0a1e 0x2f603280c901fe) (w 0xb403387590036 0x1d2408786468037 0x21e03284c1010e 0x3fc2a981010039)) (q (w 0x42628780c90842 0xb403382b7010e 0x2d0c3cc40878036 0x94c2928073007a) (w 0x1fd4084803d86b6 0x176c2de86731126 0x2f7417b85d70bb2 0xadc016801b010e)))) (q (q (q (w 0x112451d401b80ce 0x9a427f86cd01e2 0x11a043c37504c6 0x1e645d787e30186) (w 0x13cc01e8189010e 0x19cc44987f510ca 0x176c2ef85bd0b92 0x2f7417b85d70bb2)) (q (w 0xb400d8beb12ee 0x2eac00dc067056e 0x1c0c00683ec807b 0x8242a8845b084e) (w 0x16bc6108073147e 0x16f415b825300ae 0x1fd42eb86730b92 0x176444980bb0bb6))) (q (q (w 0x120a039c2f717ba 0x1a9a043c10f0192 0x4c60438131045e 0x441dd80cf0d1d) (w 0x13c404381d108ea 0x224c43280730262 0x17642ef85c910e2 0x2fb401e8bdd0bae)) (q (w 0x4601680670036 0x3cc07f81d314bd 0x13cc27888810192 0xbdc2eb85c91752) (w 0x1d2c3d387af17ba 0xb414a80670022 0x3c41384011802e 0xddc2e480ff0212))))) (q (q (q (q (w 0x1f5c17b83170bae 0x11d200dc0c90eda 0x17442c3886503ea 0x1b4c5c0827105b2) (w 0xddc07f804901e2 0x1ef438484210a1e 0x23f406487d705ee 0x1d5c3d680850036)) (q (w 0x443b68295005a 0x3c45c08184807b 0xddc03280ff0092 0x32400d88fd007a) (w 0x2143eb875705ee 0xb4008876d0f5a 0x443e484f3052a 0x172430080fe8023))) (q (q (w 0x277c61085d7015e 0x11c35b401b85ee 0xb5c4278314805b 0x30a42aa81d30466) (w 0x12647981ba807b 0x1bcc033c5af0de1 0x1b6c14a86ef1222 0x1ce008800f0dba)) (q (w 0x16bc210804f052d 0x1bbc48886f10092 0x5c37286dd052a 0x6840c08b028093) (w 0x13e15285a50b52 0x4400780490db5 0x1d2431387468093 0x200c224844f0776)))) (q (q (q (w 0x1a0442d8b7d0696 0x23ac3ab874b019e 0x117c35f4085852a 0x1d642928085040a) (w 0x1d2c3ab874311d6 0x3840084085852a 0x171412f40878092 0x5a430e823b047a)) (q (w 0x1a5c3e0870b0cea 0x14a440140f396fe 0x2dfc0c98a7301e6 0x19d2079c2b7092e) (w 0x2f7400d85df10ca 0xadc12980d901e6 0xfb42a840f390b6 0x1724339838b0412))) (q (q (w 0x8c46f842b016a 0xbdc2d78c210bae 0x1e8c3d78bdd0a4a 0x216c07986ab0e02) (w 0x2d615b8253019e 0x8240bc800d009d 0x16f42e48a3f15ca 0x2d410284690bae)) (q (w 0x4424b84c1056e 0x21c024808504a6 0x1e406886b4809f 0x1141dd816b082a) (w 0xf434a813f06fa 0x34119808101e2 0x20c1048271032e 0x17242b78865147e))))))))) (q (q (q (q (q (q (q (q (w 0x17742ef80af0b7a 0x277c610878f0bae 0x1c2412982950036 0x363eb82f70f7a) (w 0x36006885b11f9 0x20c23a80811519 0x177c2de85c910ca 0x6c4ef878f0bae)) (q (w 0x11d440581da807b 0x12c1f0407990fa 0x1e3c2cf806d0222 0xed41de83bb077e) (w 0x23f4005869500f2 0xbd43eb8b81007a 0x1ef43d6800d0da6 0x13040428087009e))) (q (q (w 0x5c0248011092e 0x17143398198801b 0xbe417d861d0c26 0x1d7c2928bd1175e) (w 0x125c260866b0ede 0x1bcc12987630df2 0x1d0c00687611186 0x1d2201ec0110eda)) (q (w 0xda4224844f0c4e 0x1d1c37987590a4a 0x1263ab88eb0e96 0x4400780730dc1) (w 0xb5c10d883e801f 0x175c17b85bd0b92 0x13d414a82830f22 0x145c06488e88097)))) (q (q (q (w 0x13e48485d70ce6 0x13c34b83cb181d 0x144210847b0b5e 0x94c14a85b10686) (w 0x94c008804b056e 0x3e00684f5001e 0x27245d782130c91 0x16c433584210f3e)) (q (w 0x1f5c17b84f50f1e 0x124129800f0f5a 0x13d401e8011052a 0x112446f400d801a) (w 0xb1400b800c801f 0x14479400d8022 0xf607086dc8023 0x6a024c1931301))) (q (q (w 0x140e48277056e 0x2ec4574865d174e 0x6e00b800d022a 0x2eba025c00d013a) (w 0x6c0258bb502ea 0x2f742ef88650322 0x1413b8153028e 0x19745d3811515d2)) (q (w 0x6e00681c91762 0xd7201ec005007a 0x13bc070404b9086 0x6c00687690dba) (w 0x13bc0c9404f800a 0x6c3a98b990db6 0x1bc2028c00d000a 0x12b2036c7170326))))) (q (q (q (q (w 0xb5c0cb81cb08f2 0x17243fa8a3f123a 0x277c2eb85db0b7a 0x3416680050036) (w 0x122039c2f704a6 0xa540398b97056e 0x1b400680050036 0x13c002801b001a)) (q (w 0x23dc03a404980a2 0x13bc2dd87d10f9e 0x3402780510092 0x6a024c0170036) (w 0x1b6c0068b990326 0x2f43d7404f800a 0x1400687170de2 0x146027803d0092))) (q (q (w 0x16f43fa80710dc5 0x1bcc2eb85db00f6 0x1bbc37288bb13be 0x6c0068295172e) (w 0x13c0288049000a 0xe7c1b6406d807a 0x10dc21a80310986 0x270c1cb83d30be2)) (q (w 0x10842118427070e 0x113c5d7816d0a9a 0x2ec061854316b2 0x2d3c5bc403185ee) (w 0x2d62038c9810852 0x1ec44284730042 0x224c432803100e2 0x17642ef85c910e2)))) (q (q (q (w 0x260415b8bdd0bae 0x1b417b81930c56 0x3401e804f00a2 0xf9a010c01b0092) (w 0x11cc3cd86cf0892 0x1bcc432807b0aa6 0x1f4423288f70bbe 0x16ec46787690ea6)) (q (w 0x3414a802109de 0x3600b801b0092 0x34243401b813e 0xc606680a08043) (w 0x2bca01ec25d0329 0x194018404980ca 0x3400286d88063 0x54027c00d013e))) (q (q (w 0x1437280050dde 0x2041e5811680a3 0x1fdc4a081770086 0x2542738101055a) (w 0xcd407f80490206 0x1940668029067a 0xccc0608a488087 0x10c081833d012e)) (q (w 0x33407f80650052 0x19ac014c04f00a2 0xbdc61a88de8087 0x440218b530de2) (w 0xa400280250db6 0xa40278031009e 0x13c01480df02ba 0x5c02780290a5a)))))) (q (q (q (q (q (w 0x6c0028b950053 0x1f2400a87a68063 0xc4014804389e6 0x1bc455388408063) (w 0x1b9437987fb0cd6 0xc437786db0dba 0x140148b9f000a 0x840184049802e)) (q (w 0x302c2548bd28043 0x31c013810f0802 0xc4014811f06ea 0x10405340278092) (w 0x9fc0bb8941059e 0x69c09f8a1701ca 0x2f4c4d680970aee 0x3344b583fd003e))) (q (q (w 0x12401883430b62 0xa200fc021004e 0x10600f80278fca 0xb0c36781050d61) (w 0x1f4406385af1736 0x1bcc02084ef0ea6 0x124018801f0052 0x7c0148b8d0042)) (q (w 0x2dbc42087d08083 0x10401386f30ea6 0xa42778031003e 0x233c00f8029171a) (w 0x84299801f0052 0x15a400fc017003e 0x25404681288043 0x65410083df0076)))) (q (q (q (w 0x2045988093058e 0x1b640de86ef0306 0x1b8427a800d000a 0x1402886e5003e) (w 0x1b9414b8066804f 0x314436d86ef0026 0x3400286d90dba 0x14400f86e109ea)) (q (w 0x9e01380050027 0x4a014c01f1725 0x4e002802702e2 0x6da013c9df0de1) (w 0x3436c801f018a 0xc602880050026 0x9e36e80270db5 0x219437282970b6d))) (q (q (w 0xc462880270bbe 0x19e400f86e10dba 0x1401480050026 0xabc06280da8027) (w 0x1bc4008845d0e1a 0x14436e801f0356 0x1436c80130d72 0x4600286e5001a)) (q (w 0x1b9437882970aa5 0x1ae436e801118a2 0x1b8427a80050026 0x1600b801f000a) (w 0x4600680250e55 0x6a009c1010281 0x74402b40218042 0x7c010886b1752))))) (q (q (q (q (w 0x3640024021800a 0x9e07282ce804b 0x612012c0250041 0x10a417a845101ee) (w 0x1cfc398869f0d7a 0x56c06f87290e66 0x3402f800b0026 0x2e42005c011000a)) (q (w 0x25ec267850910ba 0x56409684bd0592 0x31c0da8bd3032a 0x1400f817d1662) (w 0x9c332401181be 0x46400c8419036a 0xb344bd84b1019a 0x2c00d80df0022))) (q (q (w 0x2e0108005004a 0x2c00f800d136d 0x4600f88c2801b 0x2bbc14c821310d9) (w 0x1e443c08b57183a 0x4427a87470a32 0x227c012800b003e 0x7c0b78005001a)) (q (w 0x8e4436400d8016 0x1e443c0868705ee 0x230c27a87470a32 0x34012800b003e) (w 0x5c00f800b02de 0x13c02c83768017 0x2c0d9400d803e 0x16002804f001a)))) (q (q (q (w 0x7c00282c50b75 0xb44002c00d0016 0x141ba83da8017 0x141ba819f06b6) (w 0xbb404c8378801b 0x96c0024011800a 0x6613080048027 0x1200dc3070009)) (q (w 0x1dc002401f83be 0x9613680048043 0x12013c1130009 0xb8c00240298216) (w 0xee08680048063 0x12020c1070009 0xbac002404985ce 0x1461748004809f))) (q (q (w 0x76202bc2ed0009 0x4ac00240598016 0x196133800480bf 0x12033c2df0009) (w 0xb84002406d8612 0x1ce4af800480e3 0x1203ac9170009 0x29ac002407783aa)) (q (w 0x1ee07c800480f3 0x12041c3f70009 0x28d4002408593d2 0x2364728004810f) (w 0x1204ac2e50009 0x2a5c002409f88de 0x29e23e80048143 0x1205ac6050009))))))) (q (q (q (q (q (q (w 0x1c9c00240bb8236 0x3061078004817b 0x12061cadf0009 0x2f5c00240c79142) (w 0x34627b8004819f 0x1206dc9eb0009 0x4cc00240e18a36 0x3de106800481e7)) (q (w 0x1207cc5eb0009 0x160c00240ff829e 0x40e09080048203 0x12082c1490009) (w 0xf2400241078382 0x42e29a80048213 0x12086c1610009 0x28ac002410f82f6))) (q (q (w 0xde01b80048223 0x12074c0e90009 0x61c002407f80fe 0x45e18980048227) (w 0x1204dc09b0009 0x2454002403f807e 0x46e0d480048233 0xa002c1430009)) (q (w 0x3b40ca40038016 0x3b601380568017 0x1124080411f80ca 0x2e9c15b852511be) (w 0x84116865d0392 0x1c32090c05105de 0x1974292845d056e 0x8b40e48ba71766)))) (q (q (q (w 0x484014c0290322 0x8424080d30042 0x1d449d820281a7 0xc404880990142) (w 0x222018c0d300ce 0x19e1878127024a 0x19c1e78461021d 0x65403a80930386)) (q (w 0x444034809902b2 0x3b4013800501e6 0x3600680310226 0x24ec09783a7035d) (w 0x5640ca800b088e 0x4408880570132 0x3401880290226 0x632005c00d013a))) (q (q (w 0x5c005400d8102 0x36c08380c28017 0x72400a81908053 0x47c02f80288063) (w 0x42a005c0270016 0x11408d40298902 0x262402840678272 0x3c4022800480eb)) (q (w 0xd2044c1370276 0x1fd42a3853d08b6 0x176c18182ff1126 0xadc07f80230bb2) (w 0x1e643d0875f0a4a 0x1201ac7310dfe 0xf4c078841b0756 0x2761b284350872))))) (q (q (q (q (w 0x3dc1d5809907a1 0x2744698041000a 0x2bc05986b7066e 0x175c2c588710112) (w 0x2c843b782b701fe 0x2bc04e40058042 0x199c41088710112 0xa3c2a384210ce2)) (q (w 0x1d0204ec525089e 0x137401a809d000a 0x3a41ad84d509b6 0x11c58240058042) (w 0x175c2c58089015e 0x1cc43af82b701fe 0xb201ac0211642 0x162c04480af0166))) (q (q (w 0x1dbc15b80ff0bae 0x23c06b8066805b 0x3c4074802d00cf 0xd4590802100ee) (w 0x2c01080e9000a 0x1dc0788066805b 0xd401687410042 0x84074800b000a)) (q (w 0x1b742f0814a800b 0x13742a38671172e 0x3a41ad84d511e6 0xb637886d90042) (w 0x2ebc1e98421133d 0x177c4388865086e 0x2e5c36e814b0bae 0x1bc4016807701e2)))) (q (q (q (w 0x1436c86e3154e 0x16005802101d2 0x14f422a845307fd 0xbfc44987f50a8e) (w 0x8c2ec85db0606 0x13742c9876101fe 0x1e9c1ad84d50a4a 0x3a43c987af0e02)) (q (w 0x11c35540238042 0x162c04480af0166 0x164c3b080ff0bae 0x1ccc0108b210046) (w 0x1600580050dca 0x84002815f02ad 0x8e1ad807a800b 0x162c04480af03b9))) (q (q (w 0x21ac15b80ff0bae 0x22e412a802306ee 0x432016c00b000a 0x8c016830b0082) (w 0x1d2002c00b000a 0x2ecc17784210082 0xadc05688df06d2 0x2e9c292844f0cba)) (q (w 0x2c00281c9176a 0xa2011c005045a 0x140c88023000a 0x14089800d02ae) (w 0x3a2002c005022a 0x36010807b002a 0x1240968af515b9 0x3e4010800500ca)))))) (q (q (q (q (q (w 0x2c1ad800d06b6 0x2abc0d1400d800a 0xaa40538289108e 0x27c1ce808f012e) (w 0x34081826b01c2 0xc4002800b0042 0x402002c03f000a 0x16c418e81190b72)) (q (w 0x1401082cd0017 0x28dc0738346801b 0xb3400ac0210686 0x36002800d0042) (w 0x1c5a011c0210e4a 0x26044d48a65015a 0x6c014c01d11a6 0x4740ca80510046))) (q (q (w 0x1401082cd001a 0xd4c38b400d80be 0x1764449862b16b2 0x26044d48a6508d2) (w 0x47400c81948037 0xb3402f8005001a 0x3f2006c0170042 0x2440ca817d169a)) (q (w 0x4d407b81110132 0x15a00cc00d000a 0x2c0084023801a 0x25ac014400b859a) (w 0x2640ca809100da 0x2c09a804f0222 0x1400680190046 0x3bc15f400b802e)))) (q (q (q (w 0x45c01283450b62 0xa32006c0050016 0x1f409140118522 0x139c4ce82cb0a12) (w 0xd1415f861b0666 0x69425e80cb00d2 0x17c0028011032a 0x34010800b00a2)) (q (w 0x2c03b800b004a 0x12006c0270017 0x3401082cd002a 0x2d1c18280bc8023) (w 0x6c0208a65003a 0x4400680210016 0x44020830a8023 0x1b5c00540118016))) (q (q (w 0x1c40684015800a 0xda200cc0110016 0x29944d4862b056e 0x5cc0ad803711a6) (w 0x12a442384310316 0x148c2028421179a 0x20c49c8419083e 0x23c26f80970116)) (q (w 0x8400580710032 0x340028011002a 0x25c20f4011802e 0x2040344019811e) (w 0x645198c290126 0x2c00a800d00f6 0x104014401b8022 0x2c00d8015001a))))) (q (q (q (q (w 0x12a400c400d802e 0x34008809309be 0xd8200ac00b000a 0x28c0ca826500e6) (w 0x340028135002a 0xf7a005c00b0022 0xf7a006c0df04d6 0x17c166897b007a)) (q (w 0x1400580df0042 0x4f405d88a88023 0x4404981050146 0x34002800b01be) (w 0x1601f80050016 0x2e12782b10539 0x1e62006c34f0095 0x5fc605862107d2))) (q (q (w 0x19cc2a8851307a6 0x231c3f985d70536 0x13040ce82170636 0x149427987031696) (w 0x3429f4011856e 0x175c32b84690a7a 0xc0c46f400d856e 0x1e9c206844f0aae)) (q (w 0x4e409d800b01f6 0x2d2c00885950f32 0x342de858b056e 0x1c0c3d887cb0a4a) (w 0xca005c00509e6 0x441104015814a 0xadc18d85d70b5a 0x92c05780148023)))) (q (q (q (w 0x20fc150868f0d5e 0x11410f804d180a 0x16f40028b4b0dd2 0x5615b831b0bae) (w 0x2dc01780eb00b1 0x4ec3f980110302 0x18cc2c580150016 0x1418d8b4b0bae)) (q (w 0x1ba438184c106b6 0x1f2c3b387c9056e 0x8dc10c800a8023 0x1d9c37480050022) (w 0x284400284f30f92 0x5c0028ae9000a 0x113c02e8bae8017 0x162c309858d1126))) (q (q (w 0x560dc831a8023 0x149415b853d001a 0x162c3fa85d70f92 0x1ec438181390b1e) (w 0x2c07887670f96 0x102c00480aa8033 0x1e6402086cd02ca 0x13434783cb038a)) (q (w 0x13041378019008a 0x1d9c3e587b10e06 0x3c400284f50f12 0x149400640098016) (w 0x4e42c587c9001b 0x1d9c3e587b10e06 0x1e9a00cc1b101e2 0x21c43cc836512da)))))))) (q (q (q (q (w 0xf2c00681c5075e 0x114026868f0f92 0x2457b81b10032 0x1ec43e587670f12) (w 0x13d41ad81090e06 0x13cc00580f1000a 0x28440028b95000a 0x260028ae9000a)) (q (w 0x864150888716d9 0x12005c8fd043e 0x8dc00640199186 0x1e1409d887b0b16) (w 0x5429e401b8dfa 0x162c3fa85d7001a 0x2d1c007400d8b1e 0xcb41b98607088a))) (q (q (w 0xc6a007c7910072 0x106451183d30bf6 0x37446f842105fe 0x18840bf8783089e) (w 0x14007878107d2 0x1bf43c284c1092e 0x3c43c785190f22 0x2dc353800d0272)) (q (w 0x1e3c00d80af0166 0x1bf43c88b6b0a32 0x1400c84f50f0a 0x145c98009092e) (w 0x10640bf8b16801b 0x102c05784210c42 0x19cc3fa82a10a7e 0xc6c2eb85db0b7a)))) (q (q (q (w 0x130424b875d1812 0x86402d878f0dfa 0x2402d8519043e 0x145c98005001a) (w 0x14a006c0050b76 0x3400283310016 0xa005c0450012 0x1f5c15a80b3029a)) (q (w 0x58c3b787a10f5e 0xe210870b0f82 0x2c143558a4d0d69 0x14c47e83250166) (w 0x10840018aa9066e 0x1433583430b62 0x2a001c009001a 0x11400680090646))) (w 0xb340d640038006 0x3400280030017 0x19ac00640038012 0x158012)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,129208120205426),(1,6715326474797011173407),(2,46),(3,539804122416464118954915717152),(4,1035927980457484320),(5,8634116671821660971055),(6,7600878300369653260320),(7,2620652018126178108592890367065567629538689056),(8,5821361077832136922145761643946016),(9,12282405043),(10,71032472396005750115590176),(11,33),(14,1277980),(15,15772000427),(18,1466482),(19,1794203),(21,63140865388218089759947553059124158536),(29,1302683),(32,1286299),(33,15436537903),(42,1040451924339040370),(43,11946770586),(49,113809654857817),(50,1499315),(53,113259362508847),(55,766338323979404698059998567592840815534500389121257914400),(60,10671562894),(63,972878134490816559),(66,12282282134),(67,1310879),(70,12416622746),(74,824258249020907674),(77,10671571058),(84,390664928867130291536367067595805743661088),(90,1040432681274671254),(92,8634008580473741369359),(96,129204227383441),(97,1507511),(99,10671562897),(103,12617965722),(106,128654404575279),(108,15503941791),(113,1058462474557808839),(129,12281856078),(132,15772434605),(140,1794250),(170,2398328957001978265617),(199,86869069389854),(202,12081004712),(205,8671010159969080066095),(214,1040455772629549103),(329,14564114486),(351,134154512908402),(354,15772475506),(358,15705333875),(399,127008291545271),(402,160949132097927575430135726094),(404,37783211944482009621430304),(411,14564294809),(418,1728626),(433,29319845736440270149992480),(436,36574286124867380446691360),(470,116562125734086),(500,14942272545964605792262),(627,1745049),(655,1040451924539949206),(680,13651153631026661179442),(714,129207314800794),(728,15503917263),(733,15705161775),(802,15435563055),(825,3383667),(875,15503843483),(993,12215058489),(1010,15703998511),(1018,3449209),(1051,1040440377856114857),(1054,100615985512590),(1060,19647073926779507122053142),(1074,3514721),(1078,309520072249192106574746091552),(1079,309521584070549411513952895005),(1097,3416445),(1127,15704260655),(1134,74051171000361621958098976),(1135,37783211921949166198521888),(1145,86869271273502),(1168,927808051544481870),(1170,14020088512500852293692),(1184,12416557208),(1205,127007687565462),(1221,309521584070549411513952870417),(1233,14094090329),(1243,113261911916591),(1277,127558852821199),(1288,126456051449903),(1297,122105197422654854925770786),(1364,129206509478086),(1396,15705358383),(1445,15436726319),(1463,1053962166686457949),(1468,927825092632322126),(1473,927827291655610446),(1481,113260301246494),(1483,100066161795102),(1495,12987070831177367224352),(1550,981897974974750798),(1562,119857371389982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2566957 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x23cc3778b9706d1 0x16c43728c350842 0x54001800d0012 0x24002800d0016) (w 0xc4db80048007 0x2400182930b62 0x2602080ce8007 0x2340d3801f0329)) (q (w 0x2e15482ad00ae 0x92c2a883d30a3d 0x13d4002400d8016 0xaac2548108802b) (w 0x1084157841d016a 0x14ac17f832911be 0x109c211802a8033 0x1fd4188853f00de))) (q (q (w 0x16342c780a91126 0x6c10c813a8037 0x2de200fc235046e 0x1fd4006853f018a) (w 0xc6c2eb85db0ce6 0x30a010c78f0eba 0x1e3c4908021055e 0xbbc06740218f22)) (q (w 0x3c4010878110da 0x24843c884c1003e 0x1e1437e875d0f1e 0x82011c005092e) (w 0x443c08021804e 0x1400f8023026e 0x1d7437e8785092e 0x543c8878f1242)))) (q (q (q (w 0x2de2008c0030982 0x3e3c7853f001e 0x2d449280c11705 0x199c00782af0622) (w 0x248400686730cae 0x8e434387910f1e 0x1a9a006c75d000a 0x2c405a81950592)) (q (w 0x288c00e83e90182 0x30743c0801901ea 0x3c4005800d0026 0x2bc3c886fd0f0a) (w 0x1d7400282390d0e 0x3410c8138801b 0x1411a82370036 0x1d7437e8785092e))) (q (q (w 0x13043c8878f1242 0x741778008801b 0x843c0886f10da 0x24843ae8011001a) (w 0xc00a87910f1e 0x543c180050b76 0x145c980051696 0x3602180048013)) (q (w 0x30c36b808d059d 0x2aa419b8065106e 0x2400183430b62 0x233a006c003001a) (w 0x14ec32f8865175e 0x14943cd84b30842 0x1f4418f89fb0b62 0x341668ae90f9e))))) (q (q (q (q (w 0x1427780090006 0x1ac03c4003802e 0x3640034009818e 0x2a003c72f0012) (w 0x1400380cd00ca 0x1e0c001803b0006 0x1427a8b4b0b76 0xeb42688056800f)) (q (w 0xd0c4b583dd0132 0x18a004c005035a 0x262c1b486cd02d6 0xadc292844f0472) (w 0x1e9c3e487cb0d1e 0x243cc87390ece 0x324043814500c2 0x1427980030b2a))) (q (q (w 0x6b45744009800e 0x1c0028009059a 0x5dc06a80948013 0x3940058941059e) (w 0x2140618043034e 0x4fc030806500fe 0x2400280cd107a 0xa003c0070006)) (q (w 0xe00b80070076 0x12003c5bb0009 0xdd408c40099696 0x3600182c48017) (w 0x40a007c0051696 0x3c2dd401189ea 0x38c1d84013800a 0x1f940024015875e)))) (q (q (q (w 0x86410f88488033 0x66c00c401b864a 0xc1ce8103000a 0x6600286450026) (w 0x1cec05c80b30649 0x40c0cd83430d62 0x142778003073a 0x4c1ce81030f86)) (q (w 0x140c780030032 0x2cc00d401d8006 0x1427987390d5e 0x40c00e80190f86) (w 0x4e0018013073a 0x66001818f0009 0x26a009c0170026 0x4c00dc0030076))) (q (q (w 0x2400180008027 0x191400240018016 0xf2c27380148013 0x554192868f008a) (w 0x13cc3e482b70026 0x268c46e400b800a 0x2bc0128345057e 0x1f2c15b844f0016)) (q (w 0x13cc3e487a70f32 0x245088003000a 0x3c0068001000a 0xc00280110032) (w 0x1e0038001802e 0x1c2d88055066d 0xd8a001c0130006 0x233c277879b16de)))))) (q (w 0xd9405f896b07a6 0xd0c210842d075a 0x4c00280070b62 0x1457480010006) (w 0xd80170002 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h55 h67 h69 h73 h95 h107 h120 h123 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2566957 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u82 Z1107 82),(R u98 Z2151 98),Z3704⟩,⟨Z401,(R u82 Z1316 82),(R (R Z2537 u81 81) u97 97),Z3902⟩,⟨(R u73 Z645 73),Z1514,(R u128 (R u120 Z2902 120) 128),(R Z3999 u112 112)⟩,⟨(R u18 Z890 18),(R u34 Z1906 34),Z3445,Z4104⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),(R Z1150 u31 31),Z2223,Z3773⟩,⟨(R (R Z484 u2 2) u9 9),(R (R Z1366 u31 31) u59 59),(R Z2618 u59 59),Z3924⟩,⟨Z701,(R u34 (R u1 Z1668 1) 34),(R (R Z2964 u123 123) u125 125),Z4029⟩,⟨Z940,(R u55 Z1968 55),Z3496,(R Z4132 u126 126)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u120 Z1212 120),(R (R Z2323 u111 111) u125 125),Z3824⟩,⟨Z544,Z1412,Z2700,(R Z3946 u96 96)⟩,⟨(R (R Z774 u95 95) u111 111),(R u107 Z1780 107),(R (R Z3096 u59 59) u64 64),(R Z4049 u126 126)⟩,⟨(R u82 Z998 82),(R Z2034 u56 56),Z3575,(R Z4151 u126 126)⟩⟩,⟨⟨Z335,(R u73 Z1267 73),Z2362,Z3864⟩,⟨Z604,Z1481,(R u120 Z2782 120),Z3969⟩,⟨Z792,(R u98 Z1840 98),Z3333,(R (R Z4070 u96 96) u112 112)⟩,⟨Z1064,(R u73 Z2097 73),Z3619,Z1064⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1115 82),(R u98 Z2160 98),Z3737⟩,⟨Z405,(R u82 Z1325 82),(R u34 (R u18 Z2557 18) 34),Z3908⟩,⟨(R u73 Z651 73),Z1534,(R u120 (R Z2908 u119 119) 120),(R Z4013 u124 124)⟩,⟨(R u82 Z906 82),(R u34 Z1918 34),Z3458,Z4108⟩⟩,⟨⟨(R u1 Z205 1),(R Z1176 u95 95),Z2242,Z3794⟩,⟨Z497,(R (R Z1390 u95 95) u123 123),Z2636,Z3930⟩,⟨Z718,(R u34 Z1723 34),Z2969,Z4034⟩,⟨Z961,Z1991,Z3524,(R Z4136 u112 112)⟩⟩,⟨⟨Z305,(R u120 Z1227 120),Z2329,Z3835⟩,⟨(R u107 (R u73 Z551 73) 107),Z1428,(R u55 Z2716 55),(R Z3952 u112 112)⟩,⟨Z778,(R u34 Z1810 34),(R (R Z3199 u61 61) u64 64),Z4055⟩,⟨(R u82 Z1008 82),Z2044,Z3589,(R Z4156 u124 124)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1274,(R (R Z2379 u112 112) u126 126),Z3874⟩,⟨Z612,(R (R Z1496 u95 95) u125 125),(R Z2804 u126 126),Z3975⟩,⟨Z797,Z1866,Z3352,(R Z4074 u96 96)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u73 Z2109 73),Z3635,(R (R Z1074 u69 69) u81 81)⟩⟩⟩,⟨⟨⟨Z158,Z1129,(R u107 Z2205 107),Z3756⟩,⟨(R u73 (R u65 Z446 65) 73),(R u82 Z1332 82),(R u98 (R u82 Z2583 82) 98),Z3913⟩,⟨Z660,Z1617,(R (R Z2933 u59 59) u61 61),(R Z4019 u96 96)⟩,⟨(R u82 Z912 82),(R u98 Z1936 98),Z3464,(R Z4113 u126 126)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1181 u95 95) u119 119),(R (R Z2275 u112 112) u124 124),Z3801⟩,⟨Z517,Z1395,(R (R Z2646 u119 119) u123 123),Z3935⟩,⟨Z723,(R u98 Z1737 98),Z2989,Z4040⟩,⟨Z970,(R (R Z2009 u111 111) u119 119),Z3546,Z4141⟩⟩,⟨⟨Z310,Z1242,Z2333,Z3848⟩,⟨Z574,Z1447,Z2745,Z3958⟩,⟨Z783,(R u34 Z1814 34),Z3318,Z4059⟩,⟨Z1021,(R Z2059 u112 112),Z3595,(R Z4161 u126 126)⟩⟩,⟨⟨Z353,(R u18 Z1290 18),(R (R Z2456 u47 47) u64 64),Z3879⟩,⟨Z618,Z1501,(R u63 (R u55 Z2823 55) 63),(R Z3980 u126 126)⟩,⟨Z814,Z1881,Z3412,Z4079⟩,⟨(R u18 Z1083 18),(R u34 Z2128 34),Z3661,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨Z185,(R u55 Z1139 55),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3762⟩,⟨(R u73 (R u65 Z452 65) 73),Z1349,(R u55 Z2595 55),Z3918⟩,⟨Z674,(R (R Z1630 u31 31) u64 64),Z2958,(R Z4025 u112 112)⟩,⟨Z922,(R u98 Z1948 98),Z3489,Z4127⟩⟩,⟨⟨(R Z272 u2 2),Z1190,(R (R Z2300 u47 47) u61 61),Z3817⟩,⟨(R (R Z536 u9 9) u43 43),Z1403,(R Z2670 u56 56),Z3940⟩,⟨(R (R Z748 u31 31) u47 47),Z1746,Z3087,Z4044⟩,⟨(R u18 Z983 18),Z2016,Z3560,Z4147⟩⟩,⟨⟨Z318,(R Z1260 u9 9),Z2341,Z3859⟩,⟨Z590,(R (R Z1470 u31 31) u61 61),(R (R Z2750 u119 119) u125 125),Z3964⟩,⟨Z787,(R u98 Z1828 98),Z3324,(R Z4064 u126 126)⟩,⟨Z1048,(R u107 Z2091 107),Z3615,Z1048⟩⟩,⟨⟨Z378,(R u18 Z1302 18),(R Z2461 u64 64),Z3897⟩,⟨Z632,Z1507,(R u128 (R u120 Z2896 120) 128),(R Z3987 u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1901 u69 69) u97 97),Z3432,Z4093⟩,⟨(R u18 Z1093 18),(R u34 Z2135 34),Z3688,(R u18 Z1093 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u82 Z1108 82),(R u98 Z2154 98),Z3706⟩,⟨Z402,(R u82 Z1319 82),(R (R Z2538 u81 81) u97 97),(R Z3903 u96 96)⟩,⟨Z647,Z1515,(R u128 (R u120 Z2903 120) 128),Z4005⟩,⟨(R u18 Z891 18),(R u34 Z1911 34),Z3451,(R Z4105 u112 112)⟩⟩,⟨⟨(R u1 Z195 1),Z1158,Z2235,Z3774⟩,⟨(R u73 Z486 73),(R (R Z1367 u31 31) u59 59),Z2623,(R Z3925 u96 96)⟩,⟨Z709,(R u34 (R u1 Z1669 1) 34),Z2965,Z4031⟩,⟨Z948,(R u55 Z1974 55),Z3498,(R Z4133 u112 112)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u120 Z1215 120),(R (R Z2325 u111 111) u125 125),Z3825⟩,⟨(R u107 Z545 107),Z1413,(R u55 Z2703 55),Z3947⟩,⟨(R (R Z775 u95 95) u111 111),(R u107 Z1789 107),Z3194,(R Z4050 u96 96)⟩,⟨(R u82 Z999 82),(R u120 Z2040 120),Z3578,(R Z4152 u126 126)⟩⟩,⟨⟨Z336,Z1268,Z2364,Z3866⟩,⟨Z607,Z1490,(R u120 Z2783 120),Z3971⟩,⟨Z793,Z1850,Z3337,(R Z4071 u96 96)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u107 Z2102 107),Z3620,(R (R Z1070 u69 69) u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1119 82),(R u98 Z2163 98),Z3739⟩,⟨(R u73 (R u65 Z437 65) 73),(R u82 Z1328 82),(R u34 (R u18 Z2560 18) 34),(R Z3909 u112 112)⟩,⟨Z654,(R (R Z1548 u96 96) u126 126),Z2912,(R Z4015 u126 126)⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),Z3460,Z4109⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1177 u95 95) u119 119),Z2243,Z3795⟩,⟨Z498,(R (R Z1392 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),(R Z3931 u112 112)⟩,⟨Z719,(R u34 (R Z1729 u2 2) 34),Z2972,(R Z4035 u96 96)⟩,⟨(R (R Z964 u67 67) u81 81),Z1997,Z3525,(R Z4138 u112 112)⟩⟩,⟨⟨Z307,Z1235,Z2330,Z3837⟩,⟨(R u107 (R u73 Z554 73) 107),(R (R Z1443 u96 96) u124 124),(R Z2725 u61 61),Z3954⟩,⟨Z780,(R u34 Z1811 34),(R (R Z3200 u61 61) u64 64),(R Z4056 u112 112)⟩,⟨(R u82 Z1010 82),(R u120 Z2047 120),Z3591,(R Z4157 u126 126)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u73 Z1277 73),(R (R Z2381 u112 112) u126 126),Z3875⟩,⟨Z613,(R (R Z1497 u95 95) u125 125),(R u63 (R u55 Z2817 55) 63),Z3976⟩,⟨Z804,Z1867,Z3372,(R Z4076 u96 96)⟩,⟨(R (R Z1075 u69 69) u81 81),Z2117,Z3637,(R (R Z1075 u69 69) u81 81)⟩⟩⟩,⟨⟨⟨Z159,(R u55 Z1133 55),(R u107 Z2211 107),Z3758⟩,⟨(R u73 (R u65 Z447 65) 73),Z1337,(R u98 (R u82 Z2586 82) 98),Z3915⟩,⟨(R u73 Z663 73),Z1618,(R (R Z2934 u59 59) u61 61),Z4020⟩,⟨(R u82 Z914 82),(R u98 Z1937 98),Z3465,(R Z4124 u112 112)⟩⟩,⟨⟨(R u1 Z213 1),Z1182,Z2276,Z3810⟩,⟨Z518,Z1399,Z2647,Z3937⟩,⟨Z724,(R u98 Z1739 98),Z2990,(R Z4041 u112 112)⟩,⟨(R u18 Z971 18),(R (R Z2010 u111 111) u119 119),Z3547,Z4142⟩⟩,⟨⟨Z314,Z1248,Z2335,Z3849⟩,⟨Z575,Z1455,(R (R Z2747 u119 119) u125 125),(R Z3959 u124 124)⟩,⟨Z784,(R u34 Z1815 34),Z3319,Z4060⟩,⟨Z1023,Z2064,Z3596,(R Z4165 u124 124)⟩⟩,⟨⟨Z363,(R u18 Z1293 18),(R (R Z2458 u47 47) u64 64),Z3881⟩,⟨Z621,Z1502,(R u63 (R u55 Z2824 55) 63),Z3981⟩,⟨(R (R Z827 u96 96) u112 112),Z1886,Z3417,Z4083⟩,⟨(R u18 Z1087 18),(R u34 Z2131 34),Z3670,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨Z187,(R u55 Z1142 55),(R (R u107 Z2220 107) u123 123),Z3763⟩,⟨(R u73 Z455 73),Z1355,Z2598,Z3919⟩,⟨Z690,(R (R Z1631 u31 31) u64 64),(R (R Z2959 u123 123) u125 125),Z4026⟩,⟨Z926,Z1955,Z3491,Z4128⟩⟩,⟨⟨Z287,Z1196,(R (R Z2302 u47 47) u61 61),Z3818⟩,⟨(R u73 Z539 73),Z1404,(R u120 Z2679 120),Z3943⟩,⟨(R (R Z749 u31 31) u47 47),Z1753,(R (R Z3092 u59 59) u64 64),Z4045⟩,⟨(R u18 Z984 18),Z2020,Z3561,Z4148⟩⟩,⟨⟨Z320,Z1262,Z2343,Z3860⟩,⟨Z591,(R (R Z1471 u31 31) u61 61),(R (R Z2752 u119 119) u125 125),Z3965⟩,⟨Z789,(R u98 Z1829 98),Z3325,(R Z4065 u96 96)⟩,⟨Z1051,(R u107 Z2093 107),Z3616,Z1051⟩⟩,⟨⟨Z385,(R u18 Z1303 18),Z2488,Z3898⟩,⟨Z633,Z1509,(R u128 (R u120 Z2899 120) 128),Z3989⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1903 u69 69) u97 97),Z3434,Z4097⟩,⟨(R u18 Z1094 18),(R u34 Z2137 34),Z3691,(R u18 Z1094 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R u82 Z1109 82),(R u98 Z2157 98),Z3733⟩,⟨Z403,(R u82 Z1322 82),(R (R Z2539 u81 81) u97 97),Z3904⟩,⟨Z648,Z1516,(R u120 Z2904 120),Z4007⟩,⟨(R u18 Z894 18),(R u34 Z1916 34),Z3452,Z4106⟩⟩,⟨⟨(R u1 Z199 1),Z1161,Z2239,Z3784⟩,⟨(R u73 Z489 73),(R Z1388 u95 95),Z2624,Z3926⟩,⟨Z713,(R u34 Z1714 34),Z2966,(R Z4032 u124 124)⟩,⟨Z950,(R Z1980 u47 47),Z3505,(R Z4134 u112 112)⟩⟩,⟨⟨Z300,(R u120 Z1218 120),(R (R Z2326 u111 111) u125 125),Z3830⟩,⟨(R u107 Z548 107),Z1418,(R u55 Z2704 55),Z3949⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1795 u67 67) u97 97),Z3197,Z4051⟩,⟨(R u82 Z1000 82),Z2041,Z3579,Z4153⟩⟩,⟨⟨Z346,(R u73 Z1271 73),(R (R Z2376 u112 112) u126 126),Z3868⟩,⟨Z610,(R Z1494 u95 95),Z2789,(R Z3972 u112 112)⟩,⟨Z795,Z1852,Z3339,(R Z4072 u96 96)⟩,⟨(R Z1071 u81 81),(R u107 (R u73 Z2103 73) 107),Z3632,(R Z1071 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1120 82),(R u107 Z2198 107),Z3741⟩,⟨(R u73 (R u65 Z440 65) 73),(R u82 Z1329 82),(R u34 (R u18 Z2561 18) 34),Z3910⟩,⟨(R u73 Z656 73),(R (R Z1550 u96 96) u126 126),Z2922,Z4017⟩,⟨(R u82 Z909 82),(R u34 Z1923 34),Z3462,Z4111⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1179 u95 95) u119 119),(R u107 Z2253 107),Z3799⟩,⟨(R Z511 u66 66),(R (R Z1393 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z3933⟩,⟨Z720,(R u98 Z1735 98),Z2977,Z4036⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2005 u111 111) u119 119),Z3536,(R (R Z4139 u112 112) u124 124)⟩⟩,⟨⟨Z308,Z1236,Z2331,Z3840⟩,⟨(R u107 Z557 107),(R (R Z1445 u96 96) u124 124),Z2732,Z3955⟩,⟨Z781,(R u34 Z1812 34),(R (R Z3201 u61 61) u64 64),Z4057⟩,⟨(R u82 Z1011 82),(R u120 Z2053 120),Z3593,Z4159⟩⟩,⟨⟨(R Z350 u69 69),(R u73 Z1280 73),Z2446,Z3876⟩,⟨Z614,(R (R Z1499 u95 95) u125 125),(R u63 (R u55 Z2820 55) 63),Z3978⟩,⟨Z805,Z1875,Z3385,(R (R Z4077 u96 96) u124 124)⟩,⟨(R u18 Z1077 18),(R u34 Z2122 34),Z3639,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z1135,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3759⟩,⟨(R u73 (R u65 Z449 65) 73),Z1341,(R u98 (R u82 Z2587 82) 98),(R Z3916 u124 124)⟩,⟨(R Z668 u69 69),(R (R Z1628 u31 31) u64 64),(R (R Z2935 u59 59) u61 61),Z4022⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1942 98),Z3467,Z4125⟩⟩,⟨⟨Z249,Z1184,(R (R Z2297 u47 47) u61 61),Z3813⟩,⟨Z520,Z1400,Z2655,(R Z3938 u124 124)⟩,⟨Z735,(R u98 Z1740 98),Z3001,Z4042⟩,⟨(R u18 Z981 18),Z2011,Z3553,Z4143⟩⟩,⟨⟨Z315,(R Z1256 u9 9),Z2337,Z3854⟩,⟨Z581,Z1464,(R (R Z2748 u119 119) u125 125),(R Z3960 u126 126)⟩,⟨Z785,(R u98 Z1826 98),Z3321,Z4062⟩,⟨Z1038,Z2070,Z3613,(R Z4166 u126 126)⟩⟩,⟨⟨Z369,(R u18 Z1297 18),(R (R Z2459 u47 47) u64 64),Z3895⟩,⟨Z622,Z1503,(R u63 (R u55 Z2826 55) 63),Z3983⟩,⟨(R (R Z828 u96 96) u112 112),Z1892,Z3420,(R Z4085 u112 112)⟩,⟨(R u18 Z1088 18),(R u34 Z2132 34),Z3680,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u55 Z1145 55),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3764⟩,⟨Z459,(R (R Z1363 u31 31) u59 59),(R u55 Z2601 55),Z3922⟩,⟨Z694,(R u34 (R u1 Z1663 1) 34),(R (R Z2960 u123 123) u125 125),Z4027⟩,⟨Z934,Z1958,Z3493,Z4130⟩⟩,⟨⟨Z288,Z1199,Z2307,Z3820⟩,⟨(R u73 Z541 73),Z1407,(R u120 Z2680 120),Z3944⟩,⟨(R (R Z750 u31 31) u47 47),(R u107 Z1777 107),(R (R Z3093 u59 59) u64 64),Z4047⟩,⟨(R u18 Z985 18),Z2026,Z3572,(R Z4149 u124 124)⟩⟩,⟨⟨Z323,(R u73 Z1264 73),Z2345,Z3861⟩,⟨Z596,(R (R Z1473 u31 31) u61 61),Z2753,(R Z3966 u96 96)⟩,⟨Z790,(R u98 Z1836 98),Z3327,(R Z4067 u96 96)⟩,⟨Z1053,(R u107 (R u73 Z2094 73) 107),Z3617,Z1053⟩⟩,⟨⟨Z386,(R u18 Z1305 18),Z2511,Z3900⟩,⟨Z634,Z1510,(R u128 (R u120 Z2900 120) 128),Z3993⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1904 u69 69) u97 97),Z3437,(R Z4099 u124 124)⟩,⟨(R u18 Z1095 18),(R u98 Z2145 98),Z3697,(R u18 Z1095 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u82 Z1113 82),(R u98 Z2158 98),Z3735⟩,⟨Z404,(R u82 Z1323 82),(R u34 (R u18 Z2551 18) 34),Z3906⟩,⟨(R u73 Z650 73),Z1532,(R u128 (R u120 Z2905 120) 128),Z4011⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1917 34),Z3456,Z4107⟩⟩,⟨⟨(R u1 Z200 1),Z1167,Z2240,Z3793⟩,⟨(R u73 Z491 73),(R (R Z1389 u95 95) u123 123),Z2630,Z3928⟩,⟨Z717,(R u34 Z1719 34),Z2968,(R Z4033 u126 126)⟩,⟨Z952,Z1988,Z3521,(R Z4135 u112 112)⟩⟩,⟨⟨Z302,(R u120 Z1224 120),(R (R Z2328 u111 111) u125 125),Z3833⟩,⟨(R u73 Z550 73),Z1423,Z2706,Z3951⟩,⟨Z777,Z1799,(R (R Z3198 u61 61) u64 64),Z4053⟩,⟨(R u82 Z1007 82),(R u120 Z2043 120),Z3585,Z4155⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u73 Z1273 73),(R (R Z2378 u112 112) u126 126),Z3873⟩,⟨Z611,(R (R Z1495 u95 95) u125 125),(R u120 Z2795 120),Z3974⟩,⟨Z796,Z1854,Z3341,(R Z4073 u96 96)⟩,⟨(R (R Z1072 u69 69) u81 81),(R u107 (R u73 Z2106 73) 107),Z3633,(R (R Z1072 u69 69) u81 81)⟩⟩⟩,⟨⟨⟨Z146,Z1126,(R u107 Z2200 107),Z3745⟩,⟨(R u73 (R u65 Z443 65) 73),(R u82 Z1331 82),(R u98 (R u82 Z2577 82) 98),Z3912⟩,⟨(R u73 Z657 73),(R (R Z1552 u96 96) u126 126),Z2932,Z4018⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),Z3463,(R Z4112 u124 124)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1180 u95 95) u119 119),(R u107 Z2258 107),Z3800⟩,⟨Z512,Z1394,(R (R Z2645 u119 119) u123 123),Z3934⟩,⟨Z722,(R u98 Z1736 98),Z2978,Z4038⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2008 u111 111) u119 119),Z3543,(R (R Z4140 u112 112) u126 126)⟩⟩,⟨⟨Z309,Z1239,Z2332,Z3841⟩,⟨Z565,(R (R Z1446 u96 96) u124 124),Z2733,Z3956⟩,⟨Z782,(R u34 Z1813 34),Z3317,Z4058⟩,⟨(R u82 Z1012 82),(R u120 Z2056 120),Z3594,(R Z4160 u124 124)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1288,Z2453,Z3878⟩,⟨Z615,Z1500,(R u63 (R u55 Z2821 55) 63),(R Z3979 u124 124)⟩,⟨Z808,Z1880,Z3395,(R (R Z4078 u96 96) u126 126)⟩,⟨(R u18 Z1082 18),(R u34 Z2125 34),Z3641,(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨Z184,(R u55 Z1136 55),(R (R u107 Z2218 107) u111 111),Z3760⟩,⟨(R u73 (R u65 Z450 65) 73),Z1344,Z2594,(R Z3917 u126 126)⟩,⟨Z671,(R (R Z1629 u31 31) u64 64),(R (R Z2938 u59 59) u61 61),Z4024⟩,⟨Z917,(R u98 Z1943 98),Z3488,Z4126⟩⟩,⟨⟨Z262,Z1187,(R (R Z2299 u47 47) u61 61),Z3816⟩,⟨Z529,Z1401,Z2656,(R Z3939 u126 126)⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3017 u124 124) u126 126),Z4043⟩,⟨(R u18 Z982 18),Z2013,Z3559,Z4144⟩⟩,⟨⟨Z317,(R Z1259 u9 9),Z2339,Z3858⟩,⟨Z588,(R (R Z1469 u31 31) u61 61),(R Z2749 u119 119),Z3963⟩,⟨Z786,(R u98 Z1827 98),Z3323,(R Z4063 u124 124)⟩,⟨Z1046,(R (R Z2086 u9 9) u43 43),Z3614,(R (R Z4167 u124 124) u126 126)⟩⟩,⟨⟨Z377,(R u18 Z1299 18),(R (R Z2460 u47 47) u64 64),Z3896⟩,⟨Z628,Z1504,(R (R u55 Z2829 55) u56 56),Z3985⟩,⟨(R (R Z829 u96 96) u112 112),(R (R Z1900 u69 69) u97 97),Z3424,Z4091⟩,⟨(R u18 Z1089 18),(R u34 Z2134 34),Z3684,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u55 Z1148 55),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3765⟩,⟨(R (R Z483 u2 2) u9 9),(R (R Z1364 u31 31) u59 59),(R u55 Z2607 55),Z3923⟩,⟨Z695,(R u34 (R u1 Z1666 1) 34),(R (R Z2961 u123 123) u125 125),Z4028⟩,⟨Z937,(R u55 Z1961 55),Z3495,(R Z4131 u124 124)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R Z1205 u56 56),Z2311,Z3823⟩,⟨(R u107 (R u73 Z542 73) 107),Z1411,(R Z2697 u124 124),Z3945⟩,⟨(R (R Z773 u95 95) u111 111),Z1778,(R (R Z3094 u59 59) u64 64),(R Z4048 u124 124)⟩,⟨(R u82 Z997 82),Z2029,Z3574,(R Z4150 u124 124)⟩⟩,⟨⟨Z334,Z1265,Z2351,Z3863⟩,⟨Z598,Z1478,(R Z2776 u56 56),Z3967⟩,⟨Z791,(R u98 Z1839 98),Z3328,(R Z4069 u96 96)⟩,⟨Z1058,Z2096,Z3618,Z1058⟩⟩,⟨⟨Z387,(R u18 Z1306 18),Z2525,Z3901⟩,⟨(R Z643 u9 9),Z1513,(R u120 Z2901 120),Z3997⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,Z3439,(R Z4101 u126 126)⟩,⟨(R u82 Z1103 82),(R u98 Z2148 98),Z3703,(R u82 Z1103 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
