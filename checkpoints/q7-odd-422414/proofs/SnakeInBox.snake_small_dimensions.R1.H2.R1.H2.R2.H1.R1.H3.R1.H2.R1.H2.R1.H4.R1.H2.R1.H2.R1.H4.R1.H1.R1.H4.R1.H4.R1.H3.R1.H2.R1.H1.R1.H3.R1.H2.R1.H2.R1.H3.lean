import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 155655) (lf 132503030833297) (lf 123709622509781) (lf 15369207836)) (node (lf 118209782210711) (lf 32989308665882) (lf 133056343867619) (lf 117660227125306)) (node (lf 18144022470681) (lf 15638143177) (lf 16175145137) (lf 16242221170)) (node (lf 11879653513) (lf 123709085573265) (lf 3244369) (lf 11879653513))) (node (node (lf 1663147) (lf 3825639475) (lf 120960977617098) (lf 10604027934)) (node (lf 6789122479188201341064) (lf 68723570860061) (lf 127558852821190) (lf 15704342595)) (node (lf 6509830169) (lf 1053962173398221003) (lf 112434528969722038816768052) (lf 16107143280)) (node (lf 129205167038635) (lf 133605361377491) (lf 3309943) (lf 129205167038635))) (node (node (lf 96217938927759) (lf 16443154581) (lf 68725987057693) (lf 16241279011)) (node (lf 120409073885339) (lf 32989107322912) (lf 59380809351242) (lf 119861129461846)) (node (lf 352291) (lf 8707854109071898132620) (lf 8121032761) (lf 352291)) (node (lf 12684992683) (lf 14295916693) (lf 9664503824) (lf 12684992683))) (node (node (lf 6493974569610265067656) (lf 3825655849) (lf 53332488683600) (lf 102266795671606)) (node (lf 6936696433977169445004) (lf 127008023109831) (lf 132507057873101) (lf 14630715482)) (node (lf 127005338443943) (lf 62127843434569) (lf 3260709) (lf 127005338443943)) (node (lf 96218677297294) (lf 118761685926086) (lf 15369175064) (lf 96218677297294)))) (node (node (node (lf 110512261243017) (lf 1466419) (lf 119311441666201) (lf 133051376877596)) (node (lf 117659959279767) (lf 103916399583387) (lf 893029) (lf 15369453626)) (node (lf 18144022437905) (lf 1663051) (lf 1990771) (lf 1876092)) (node (lf 15637749897) (lf 123709085524113) (lf 3318163) (lf 15637749897))) (node (node (lf 13758505101) (lf 7852204085) (lf 120410617757850) (lf 131951999451166)) (node (lf 7969822190145161560200) (lf 95509714816837451367415836) (lf 1908841) (lf 1015875)) (node (lf 123705863954589) (lf 5436448781) (lf 991335) (lf 123705863954589)) (node (lf 15772016811) (lf 133055538446547) (lf 83572547584016) (lf 15772016811))) (node (node (lf 13892837519) (lf 3825655847) (lf 121510733455517) (lf 11677491246)) (node (lf 14698373275) (lf 811075) (lf 130307900137643) (lf 126458199326806)) (node (lf 1417385) (lf 43985767284750) (lf 66527500640313) (lf 1417385)) (node (lf 15906349229) (lf 16443482325) (lf 133050571571216) (lf 15906349229))) (node (node (lf 7674638256168252850312) (lf 8120639541) (lf 15101305049) (lf 119858981978166)) (node (lf 8117414155484147122316) (lf 1646665) (lf 1080994218402152620) (lf 128657893703776)) (node (lf 126455515512999) (lf 62128917192781) (lf 3211559) (lf 126455515512999)) (node (lf 62125695688745) (lf 1777753) (lf 133051108442136) (lf 62125695688745)))) (node (node (node (lf 1269901) (lf 102816619602099) (lf 1794139) (lf 95668115193886)) (node (lf 84122774184073) (lf 103366643761306) (lf 1941733) (lf 133053390143546)) (node (lf 6509830175) (lf 129206509478091) (lf 134156727894226) (lf 15436021862)) (node (lf 58827026571307) (lf 8855378520966094717072) (lf 3309929) (lf 58827026571307))) (node (node (lf 1171471) (lf 12685058227) (lf 68725987057755) (lf 12214255651)) (node (lf 50031738724379) (lf 103916332548252) (lf 108807456308923179341512744) (lf 13825253454)) (node (lf 88521223381137) (lf 14832738507) (lf 942167) (lf 88521223381137)) (node (lf 4094009387) (lf 7852466261) (lf 95667175669776) (lf 4094009387))) (node (node (lf 2951695242168969052172) (lf 101717107859607) (lf 1008927827197329612) (lf 123156980039726)) (node (lf 3394471143134332141580) (lf 1745101) (lf 1062978719843958954) (lf 14362280022)) (node (lf 1876141) (lf 114363102478534) (lf 68727262117948) (lf 1876141)) (node (lf 26391433527334) (lf 1761367) (lf 86871619387416) (lf 26391433527334))) (node (node (lf 99516339658901) (lf 94300641405253634983526424) (lf 15101272225) (lf 126456051843126)) (node (lf 88521357582479) (lf 7047159881) (lf 62129655578704) (lf 15033401440)) (node (lf 3825541159) (lf 101553310987325458780586000) (lf 3211577) (lf 3825541159)) (node (lf 7583703085) (lf 53332287348761) (lf 95667980976156) (lf 7583703085)))) (node (node (node (lf 1400975) (lf 102266796671155) (lf 50033282596890) (lf 113260301500446)) (node (lf 119307280507017) (lf 4094124077) (lf 6912794663) (lf 14362001475)) (node (lf 2214830097) (lf 129207314800843) (lf 2007157) (lf 15704457322)) (node (lf 10994736881380184383522) (lf 102158438002440724053245970) (lf 3342709) (lf 10994736881380184383522))) (node (node (lf 43433863667727) (lf 12416622741) (lf 68725987057749) (lf 14630469667)) (node (lf 102815008792731) (lf 4026990640) (lf 8855486620552901755048) (lf 131955220676686)) (node (lf 1008894837821505688) (lf 14027432077) (lf 712759) (lf 1008894837821505688)) (node (lf 7315267629) (lf 7852433429) (lf 113259361976336) (lf 7315267629))) (node (node (lf 114910844559503) (lf 101167352037526) (lf 995415378645057692) (lf 131953073193006)) (node (lf 103914654638221) (lf 1630279) (lf 62129722712141) (lf 126458467762266)) (node (lf 56628003282983) (lf 113813011087502) (lf 3350935) (lf 56628003282983)) (node (lf 97318524477583) (lf 119311441748167) (lf 113259898847256) (lf 97318524477583))) (node (node (lf 1237015) (lf 101716906541208) (lf 106993846205060452603936802) (lf 12214796342)) (node (lf 87971601793166) (lf 13490512009) (lf 16175177961) (lf 15705350250)) (node (lf 12416524455) (lf 123709085573321) (lf 3260741) (lf 12416524455)) (node (lf 132503030849709) (lf 66526963769417) (lf 113260167282716) (lf 132503030849709))))) (node (node (node (node (lf 2617368583) (lf 132503030800529) (lf 119311441764505) (lf 126454307012636)) (node (lf 100066162573463) (lf 32989308600346) (lf 133056612303075) (lf 119859250413626)) (node (lf 18144022470673) (lf 14564270217) (lf 132506789224625) (lf 983141)) (node (lf 15637815465) (lf 132505178595473) (lf 3162451) (lf 15637815465))) (node (node (lf 909820593553129612) (lf 4094074931) (lf 990912328639266970) (lf 15369224222)) (node (lf 7969714099905612644488) (lf 8389107765) (lf 127558852821158) (lf 16107044931)) (node (lf 6509830161) (lf 5436448843) (lf 134706483601589) (lf 16241328242)) (node (lf 15772000427) (lf 119861130461395) (lf 3342711) (lf 15772000427))) (node (node (lf 113810124972175) (lf 9002857885867424759956) (lf 123709890978005) (lf 983075)) (node (lf 12550660251) (lf 581699) (lf 59380809351210) (lf 123159664394326)) (node (lf 417827) (lf 1695823) (lf 8120901689) (lf 417827)) (node (lf 15906218155) (lf 14832836821) (lf 126453501706256) (lf 15906218155))) (node (node (lf 7674566190327676371080) (lf 3825655833) (lf 53332488683552) (lf 12214362166)) (node (lf 8117288054694580748428) (lf 117661570236615) (lf 132507057873069) (lf 14630748250)) (node (lf 127005875314855) (lf 62128917192783) (lf 3309861) (lf 127005875314855)) (node (lf 1450033) (lf 118761685926038) (lf 126454038577176) (lf 1450033)))) (node (node (node (lf 109962438246537) (lf 63225878454323) (lf 123709622493337) (lf 10469965852)) (node (lf 1253401) (lf 846779546229620890) (lf 958565) (lf 126456320278586)) (node (lf 2214846489) (lf 58829979639883) (lf 7852679219) (lf 128658296356966)) (node (lf 8560118009301034123400) (lf 132505178546321) (lf 3162467) (lf 8560118009301034123400))) (node (node (lf 13758603405) (lf 4094074901) (lf 1810525) (lf 133051511095326)) (node (lf 1269787) (lf 103916399665309) (lf 66528037642343) (lf 117661569302606)) (node (lf 88521357598865) (lf 7315628109) (lf 991319) (lf 88521357598865)) (node (lf 15772115115) (lf 1744981) (lf 85771570872336) (lf 15772115115))) (node (node (lf 13892968591) (lf 3691405351) (lf 121510733389981) (lf 113261375242286)) (node (lf 981886983952629915) (lf 11953940565911115726914) (lf 129758144512202) (lf 128657222615126)) (node (lf 1482921) (lf 43435675926542) (lf 544999333566283832) (lf 1482921)) (node (lf 15906218125) (lf 14832803989) (lf 9664659472) (lf 15906218125))) (node (node (lf 7674638256168252833928) (lf 3825541145) (lf 15101305041) (lf 123157516910646)) (node (lf 8117414157133615890572) (lf 7047028807) (lf 1067481769849749676) (lf 131956428636256)) (node (lf 126456052383911) (lf 62128917192777) (lf 3162411) (lf 126456052383911)) (node (lf 3288719377) (lf 53332287348821) (lf 10201530392) (lf 3288719377)))) (node (node (node (lf 1400973) (lf 133602945179827) (lf 50583642456138) (lf 100066161770526)) (node (lf 101715094462613) (lf 102816283967642) (lf 2007269) (lf 12483231802)) (node (lf 18143888220177) (lf 13893214411) (lf 134156727894194) (lf 15436054630)) (node (lf 58827831894059) (lf 8855446076609772716176) (lf 3342697) (lf 58827831894059))) (node (node (lf 25840603766799) (lf 12148170901) (lf 53332555816989) (lf 12482723875)) (node (lf 50029859659795) (lf 103916332482716) (lf 108807751456828358694338600) (lf 15369617486)) (node (lf 123705863938201) (lf 15906480331) (lf 942135) (lf 123705863938201)) (node (lf 7315234859) (lf 5973385237) (lf 100065222246416) (lf 7315234859))) (node (node (lf 79724190736521) (lf 100617327796375) (lf 8265136760400524181660) (lf 15369355310)) (node (lf 121506840682651) (lf 1876173) (lf 129207784521898) (lf 14362312790)) (node (lf 1876149) (lf 936862535504150670) (lf 68726725247036) (lf 1876149)) (node (lf 26391433527310) (lf 5973401683) (lf 95667712540696) (lf 26391433527310))) (node (node (lf 117108525703317) (lf 101717107974297) (lf 15101206689) (lf 128655075131446)) (node (lf 720663361889681550) (lf 14027399367) (lf 62129655578672) (lf 15435874405)) (node (lf 3825606697) (lf 123709085573325) (lf 3277117) (lf 3825606697)) (node (lf 7583703081) (lf 66526426882073) (lf 100066027552796) (lf 7583703081)))) (node (node (node (lf 1663119) (lf 133053122248883) (lf 121510733439179) (lf 117658348077086)) (node (lf 119309428007063) (lf 4094124061) (lf 128108608643271) (lf 14630469699)) (node (lf 6509830173) (lf 14698537163) (lf 68727597867123) (lf 15704490090)) (node (lf 102816082665643) (lf 120410953392339) (lf 3162487) (lf 102816082665643))) (node (node (lf 10671497359) (lf 16443187381) (lf 53332555767837) (lf 15435874339)) (node (lf 120407194837147) (lf 4026990624) (lf 1049465172316979368) (lf 133054732320846)) (node (lf 1008894837821472912) (lf 15906611405) (lf 13798705061769037660214) (lf 1008894837821472912)) (node (lf 4094009357) (lf 14564368595) (lf 117657408552976) (lf 4094009357))) (node (node (lf 114908697043081) (lf 100617260679318) (lf 1008927826794610844) (lf 133052584837166)) (node (lf 121508719763613) (lf 118211393167559) (lf 68726792478765) (lf 128657491050586)) (node (lf 56628540203047) (lf 1712209) (lf 3178789) (lf 56628540203047)) (node (lf 96768768688294) (lf 119311441748119) (lf 117657945423896) (lf 96768768688294))) (node (node (lf 100615985504407) (lf 1531963) (lf 106994141352965631956762658) (lf 12214829110)) (node (lf 87971601760398) (lf 14564335817) (lf 16175177937) (lf 16107044965)) (node (lf 11342766217) (lf 132505178595529) (lf 3293509) (lf 11342766217)) (node (lf 97318524493969) (lf 53332287234073) (lf 117658213859356) (lf 97318524493969))))) (node (node (node (node (lf 92919001391241) (lf 1080961229026328744) (lf 123709622509769) (lf 128653330300956)) (node (lf 117658348617879) (lf 32438948806682) (lf 827491) (lf 123157785346106)) (node (lf 2214846493) (lf 15638012041) (lf 16174948529) (lf 1876088)) (node (lf 12416524425) (lf 123709085556881) (lf 3277139) (lf 12416524425))) (node (node (lf 10537279629) (lf 4094107701) (lf 120960977617050) (lf 126454441230366)) (node (lf 7969822190145161576596) (lf 8389107757) (lf 127558852591782) (lf 16241279043)) (node (lf 88521357631641) (lf 6241755211) (lf 134705476960436) (lf 16241361010)) (node (lf 12550791339) (lf 133055269994707) (lf 3187075) (lf 12550791339))) (node (node (lf 113811198713999) (lf 1499191) (lf 123709890977997) (lf 100067235512366)) (node (lf 14698143899) (lf 614467) (lf 59380809154602) (lf 14362124374)) (node (lf 811043) (lf 43985767317574) (lf 66528306077753) (lf 811043)) (node (lf 12685025453) (lf 16443449557) (lf 128652524994576) (lf 12685025453))) (node (node (lf 7674638247921714299016) (lf 8120639543) (lf 53332488618016) (lf 113261912113206)) (node (lf 8117414157133615939732) (lf 126457663258823) (lf 132507057627309) (lf 15369764960)) (node (lf 127005875364007) (lf 53331750412305) (lf 3326245) (lf 127005875364007)) (node (lf 3288719405) (lf 118761685827734) (lf 128653061865496) (lf 3288719405)))) (node (node (node (lf 109962438312073) (lf 63225878470707) (lf 123709622395033) (lf 10469998620)) (node (lf 3246879176145877778452) (lf 103366643826858) (lf 1876195) (lf 128655343566906)) (node (lf 2214846481) (lf 12175328513094859710530) (lf 64329148424243) (lf 131956831289446)) (node (lf 1400875) (lf 132506252353681) (lf 3309923) (lf 1400875))) (node (node (lf 95118293082253) (lf 7852236853) (lf 53332555817045) (lf 10604183582)) (node (lf 32437673631771) (lf 103916399599773) (lf 66528037642313) (lf 119860592590926)) (node (lf 123705863954585) (lf 7315496973) (lf 991287) (lf 123705863954585)) (node (lf 1053944579064430763) (lf 5973385299) (lf 86871082516496) (lf 1053944579064430763))) (node (node (lf 113811198828687) (lf 101717107957927) (lf 123709890928797) (lf 117659421818926)) (node (lf 1286173) (lf 1679561) (lf 129758144512170) (lf 131955757547606)) (node (lf 1876137) (lf 114912858300559) (lf 68727262249052) (lf 1876137)) (node (lf 8707709976289488486540) (lf 16443416725) (lf 9664692240) (lf 8707709976289488486540))) (node (node (lf 3422773267) (lf 8120639529) (lf 15101304993) (lf 12214640694)) (node (lf 1302559) (lf 5973352521) (lf 1080994217999302828) (lf 133055940280416)) (node (lf 126456052433063) (lf 53331750363153) (lf 3244331) (lf 126456052433063)) (node (lf 7583703087) (lf 53332287348809) (lf 10201563160) (lf 7583703087)))) (node (node (node (lf 1663117) (lf 133603213615283) (lf 50583642456090) (lf 102265185058846)) (node (lf 119307280507029) (lf 1548349) (lf 1892455) (lf 12483264570)) (node (lf 2214830105) (lf 129207314784459) (lf 134156727763122) (lf 131957099724906)) (node (lf 10994520702001000833058) (lf 1728595) (lf 3285391) (lf 10994520702001000833058))) (node (node (lf 43432789811215) (lf 16443154611) (lf 68725718605909) (lf 13825064995)) (node (lf 50031738740763) (lf 103915929829532) (lf 132506789404873) (lf 126457662455886)) (node (lf 123705863938193) (lf 14832771277) (lf 843863) (lf 123705863938193)) (node (lf 4094042157) (lf 7852499029) (lf 102264245534736) (lf 4094042157))) (node (node (lf 97316511015049) (lf 101167352135846) (lf 1008927827197329564) (lf 126455514972206)) (node (lf 103914386186389) (lf 1876181) (lf 1941613) (lf 123159932829786)) (node (lf 125356406571176) (lf 114363102478478) (lf 1974497) (lf 125356406571176)) (node (lf 26391433494542) (lf 5973401671) (lf 100065759117336) (lf 26391433494542))) (node (node (lf 116560313385109) (lf 101717107875993) (lf 1013430876934635680) (lf 131953610063926)) (node (lf 720663361889681550) (lf 14564270279) (lf 62129655382064) (lf 15436914790)) (node (lf 7046897705) (lf 132505178595533) (lf 3178821) (lf 7046897705)) (node (lf 7583703057) (lf 66526963769429) (lf 102265050841116) (lf 7583703057)))) (node (node (node (lf 1400987) (lf 133053390684339) (lf 121510733439131) (lf 119857371365406)) (node (lf 119307280490633) (lf 8389107771) (lf 128108608413863) (lf 15033172035)) (node (lf 2214797329) (lf 15772278987) (lf 68727597867093) (lf 133057014022256)) (node (lf 11745468587) (lf 133605092925651) (lf 3252619) (lf 11745468587))) (node (node (lf 11745239183) (lf 12685058197) (lf 68725987057741) (lf 15704342563)) (node (lf 12550643867) (lf 4026925088) (lf 1080992018976014504) (lf 13825409102)) (node (lf 1008894837687255184) (lf 14832738445) (lf 8121131097) (lf 1008894837687255184)) (node (lf 7315234829) (lf 14832804051) (lf 119856431841296) (lf 7315234829))) (node (node (lf 114910844559497) (lf 1515577) (lf 1843297) (lf 11677925422)) (node (lf 121508719730837) (lf 127007486189767) (lf 68727060930637) (lf 131956025983066)) (node (lf 88859811120682653817520134) (lf 53331750412365) (lf 3195173) (lf 88859811120682653817520134)) (node (lf 96768768688270) (lf 119311441649815) (lf 119856968712216) (lf 96768768688270))) (node (node (lf 118208171548823) (lf 33539064422427) (lf 133606435250403) (lf 12482797626)) (node (lf 87421510402190) (lf 15638077641) (lf 16175177905) (lf 16108003440)) (node (lf 15637749927) (lf 114912858284177) (lf 3342661) (lf 15637749927)) (node (lf 132503030849705) (lf 66526963769369) (lf 119857237147676) (lf 132503030849705))))) (node (node (node (node (lf 110511187435657) (lf 1080961228892078224) (lf 123709622509721) (lf 131951865233436)) (node (lf 117659959230615) (lf 103916399648923) (lf 860261) (lf 12483076154)) (node (lf 53328528793629) (lf 8560262142083443769480) (lf 1085497268139327664) (lf 1015909)) (node (lf 15637881001) (lf 132505178579089) (lf 3211609) (lf 15637881001))) (node (node (lf 11611021453) (lf 3825639445) (lf 120960977551514) (lf 128653464518686)) (node (lf 7969822190145161576584) (lf 8389107741) (lf 127008761233574) (lf 983107)) (node (lf 88521357631633) (lf 6241787981) (lf 991347) (lf 1015928)) (node (lf 129205167055019) (lf 133055538430163) (lf 3219847) (lf 129205167055019))) (node (node (lf 11745353871) (lf 3825655859) (lf 123709890977949) (lf 102266258800686)) (node (lf 120409073901723) (lf 680003) (lf 58830449360938) (lf 15369683030)) (node (lf 10773348927599370633250) (lf 43985767317518) (lf 66528305946681) (lf 10773348927599370633250)) (node (lf 15906250925) (lf 14564368533) (lf 131951059927056) (lf 15906250925))) (node (node (lf 7674638256168252850316) (lf 3825639449) (lf 53332220182560) (lf 117659958689846)) (node (lf 8117414157133615939724) (lf 126458200129735) (lf 1080994218402152652) (lf 126458870415456)) (node (lf 100067236446375) (lf 62127843434513) (lf 3162407) (lf 100067236446375)) (node (lf 3288719401) (lf 118211594469526) (lf 131951596797976) (lf 3288719401)))) (node (node (node (lf 1171597) (lf 92487031301390908245950482) (lf 1008925627771322520) (lf 10603487262)) (node (lf 88520954929301) (lf 103366643826842) (lf 1908965) (lf 131953878499386)) (node (lf 53328528793617) (lf 120410416455883) (lf 133605898215603) (lf 133056342933606)) (node (lf 32438747504683) (lf 8265082710607389065360) (lf 3342691) (lf 32438747504683))) (node (node (lf 112710479126669) (lf 12416622771) (lf 53332555817037) (lf 10604216350)) (node (lf 50029859676187) (lf 103916332548268) (lf 66528037642281) (lf 123159127523406)) (node (lf 123705863954577) (lf 14027432139) (lf 942183) (lf 123705863954577)) (node (lf 3288703019) (lf 7852433491) (lf 9663963152) (lf 3288703019))) (node (node (lf 1187857) (lf 101717107957911) (lf 123709890863261) (lf 119858445107246)) (node (lf 3394471143134332141588) (lf 1745097) (lf 129758144315562) (lf 133055269191766)) (node (lf 1482925) (lf 114912858267791) (lf 68727262249020) (lf 1482925)) (node (lf 1433647) (lf 9003002018649834406036) (lf 85772107743256) (lf 1433647))) (node (node (lf 5570453523) (lf 8120639513) (lf 15101272273) (lf 15369420854)) (node (lf 88521357615255) (lf 7047094345) (lf 1974385) (lf 15033368672)) (node (lf 3288670247) (lf 62128917192721) (lf 3162419) (lf 3288670247)) (node (lf 62125695688721) (lf 66526963769431) (lf 86871887822876) (lf 62125695688721)))) (node (node (node (lf 1269903) (lf 133603213631667) (lf 50583642390554) (lf 10603749406)) (node (lf 101715094462601) (lf 4094124085) (lf 7047274535) (lf 13825065027)) (node (lf 53328528777241) (lf 14698520779) (lf 133605831098546) (lf 133056611369066)) (node (lf 10994736874783114616866) (lf 63228026216531) (lf 3309941) (lf 10994736874783114616866))) (node (node (lf 43433863553039) (lf 12685090997) (lf 68725718605853) (lf 14362001443)) (node (lf 10671595675) (lf 4094107697) (lf 132506789404841) (lf 128656685744206)) (node (lf 123705863905425) (lf 15906513101) (lf 843831) (lf 123705863905425)) (node (lf 3288702989) (lf 6241820693) (lf 9664225296) (lf 3288702989))) (node (node (lf 114908697059465) (lf 101167352135830) (lf 1008927827197264028) (lf 128654538260526)) (node (lf 121508719730843) (lf 125358554317000) (lf 68727060930667) (lf 14630559834)) (node (lf 1368103) (lf 114363102445710) (lf 1966304) (lf 1368103)) (node (lf 25841342136334) (lf 396364601467912214) (lf 102264782405656) (lf 25841342136334))) (node (node (lf 116560313417877) (lf 101717040857256) (lf 1859683) (lf 133053121708086)) (node (lf 87971601793174) (lf 15638012103) (lf 62129386946608) (lf 15704342629)) (node (lf 11879653543) (lf 114912858316945) (lf 3195205) (lf 11879653543)) (node (lf 97318524526737) (lf 53332287332377) (lf 10469531676) (lf 97318524526737)))) (node (node (node (lf 1663131) (lf 1482805) (lf 121510733373595) (lf 123155906297886)) (node (lf 119309428007049) (lf 68723570860085) (lf 127008828350631) (lf 15435874371)) (node (lf 53328528744465) (lf 15772377291) (lf 68727597867061) (lf 16107110512)) (node (lf 12550774955) (lf 133605361361107) (lf 3277175) (lf 12550774955))) (node (node (lf 13892722831) (lf 16443220149) (lf 53332555702301) (lf 16107044899)) (node (lf 14698127515) (lf 3758489632) (lf 1925227) (lf 13825441870)) (node (lf 319523) (lf 15906480269) (lf 8121131065) (lf 319523)) (node (lf 11879686315) (lf 16443416787) (lf 123154966773776) (lf 11879686315))) (node (node (lf 114910844690577) (lf 3825655861) (lf 53332555800657) (lf 11677958190)) (node (lf 121508719730829) (lf 127008023060679) (lf 68727060930605) (lf 133055537627226)) (node (lf 100617059377319) (lf 53331750412361) (lf 3227941) (lf 100617059377319)) (node (lf 96768768655502) (lf 118211661586583) (lf 123155503644696) (lf 96768768655502))) (node (node (lf 118209782161559) (lf 32989308665898) (lf 128658297356515) (lf 113262180548666)) (node (lf 1318945) (lf 14027399305) (lf 132507057660081) (lf 16241279077)) (node (lf 12416589993) (lf 132506252353743) (lf 3162443) (lf 12416589993)) (node (lf 132503030849681) (lf 103972048106303450790821912) (lf 123155772080156) (lf 132503030849681))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1942394c3a107c1 0x16c2395c5bf03de 0xd12396c1f503da 0xbec16b472f86c6) (w 0xd6417983548e63 0x1cd639684f68e67 0xafa39bc03303a5 0xff42f1473983d6)) (q (w 0x1bac1fe85e68e77 0xddc1aa473d8e3e 0x1cec373473f808a 0x7d415f473b8e22) (w 0x1d0e055828e8e83 0x12823a2c0b50d09 0x102416b474788fa 0x1d2e13782be8e93))) (q (q (w 0x1d36314836f0b59 0x95a3a7c3190841 0x5f425e475184ba 0x1d5619787308ea7) (w 0xdf416b475786ae 0xd0416b437d86ee 0x1d6e18982d68eb3 0x1d761ac873305cd)) (q (w 0x95a3afc1a703c1 0x7b415f4761842e 0x1b7421986068ec7 0x1d9e14d86068ecb) (w 0x1da615d829b0bf9 0x1dae294852b0d91 0x1dac38885350da1 0x1974295864c8ed7)))) (q (q (q (w 0x14ac29c86788edb 0x1b4429686668edf 0x1d5c1ac47718ede 0x14a429686708eaf) (w 0x19e429b87108ee7 0x58c33a47738ee6 0x5c21347758e1a 0x1de618d83590eef)) (q (w 0x74a39ac4ab0e69 0x4342df477b8326 0x152427b477d8222 0xd5a2a4c2bf08ce) (w 0x4bc07d477f8702 0x156c2d2856e8f03 0x3f2107c147041e 0xa7415c456f8102))) (q (q (w 0x1e1611d85248f07 0x153a3c3c1ed03a1 0x13ca14fc51f053e 0xf920f4c1e9095e) (w 0x133a3c4c2f305f6 0x1d0a3c5c1dd0036 0x8bc10c4743852a 0x1e3e14e82ba8f1b)) (q (w 0x3ea3c8c1650945 0x1f407b479380fa 0x1e5e308864d0f2b 0x3dc03d807d0ccd) (w 0x1e6e02680f88f33 0x1a0a3cec0470c89 0x15f23cfc0bd017e 0x1e862b282cb0ab2))))) (q (q (q (q (w 0xd423d1c37905ad 0x11143d147a585c2 0x1d2620187488f47 0xb5a3d3c0490d5d) (w 0x82414047a986e6 0x1b4c29587268f57 0x1af429686648f5b 0x1ec60ce81dc8f5f)) (q (w 0x1ece33382650da1 0x96a3dac5390cf5 0xfbc33c47b782ca 0x1bba3dcc66b0cce) (w 0x15723ddc66b04ca 0x15c60a385710b4e 0x1ef6361852b0ddd 0x30c3dfc04901f1))) (q (q (w 0x1f0e02681dc8f83 0xb2a363c6c702a9 0x1c240aa47c58aea 0x1a0429586928f8f) (w 0x186c295862c8f93 0x1f3620387708f97 0x1f3e309852d0c59 0x15660a385590ac9)) (q (w 0x89e16582270afa 0x7822b2c04b03c1 0xa3412687d1802e 0x109a126c19b0522) (w 0x11c07c47d38636 0x1f5e24985128fab 0x7414647d9891a 0xa4a3eec28f0fb7)))) (q (q (q (w 0x30c07c87df8032 0x1f8e0d381da8fc3 0x30c3f2c04701f9 0x1fa60d384ce8fcf) (w 0x1bba3f5c04d01f9 0x13323f6c66b0a5a 0x11f428b47ef88fa 0x1fce17083568fe3)) (q (w 0x1fd61ab801b06a1 0x12923fbc31b0841 0x5940f047f982ca 0xb9c3fec0210ff7) (w 0x1ffe025835706aa 0x200614e829b0c19 0x200e345829b0c05 0x2016304829b0d21))) (q (q (w 0x201e2f882a70cbd 0x9c6381857104e1 0x1442119c23300ed 0x7722b8c48d0926) (w 0x202e0258809834a 0x20361ba84e50a0d 0x203e29a852f0d9d 0x1a2c31280ad0c05)) (q (w 0x7c26784829023 0x19341f7865c9027 0x1bc421b86d4902b 0x72426748178bfe) (w 0xcdc27648198382 0xb441c9481b8922 0xa9c15d481d859e 0xa840c98282903f)))))) (q (q (q (q (q (w 0x83610682809043 0x208e009801900c1 0x209603e812501ed 0x209e0a4814f04ed) (w 0x74a414c4d70a99 0x1244275482b83c6 0x8bc11b828e905b 0x20c61508552905f)) (q (w 0x18b2419c19303ad 0x154241ac62f0a36 0x135c2a948378542 0x20ee1de845a9073) (w 0xafa41ec1e30579 0x9942f5483f83c6 0x64c32e484184c6 0x31c21248438d26))) (q (q (w 0x211e1bd82d6908b 0x1202424c4d50aa5 0x7c2694481891a 0xc641ac484b803a) (w 0x213e42484ce909b 0x214600c801b09a5 0xaea429c265057d 0x69c0ee48558536)) (q (w 0x216626a84f490af 0x77242dc15b03a9 0x77242ec1c1038a 0x740f0485f82ee) (w 0x15d42d2858290c3 0x15fe2d2857e8b07 0x10a23d1c4430f45 0x7ac2e348638632)))) (q (q (q (w 0x73c0f688658cb2 0x2196396886490cf 0x13d2434c0c5084d 0x100416b486b8e5a) (w 0x21b61f383e305b6 0x1014437c2db07c9 0x21ce1d0842890e3 0x95a43ac4d709e9)) (q (w 0xd6243bc16902f2 0x1114213487985c2 0x21f600b835490f7 0xb5a43fc44505ad) (w 0xb6c1a848818786 0x221601081dc9107 0xb5a443c14f040d 0x9e2444c401080a))) (q (q (w 0xcc4212488b8292 0x223e1de82d6911b 0x1092448c44310fd 0xe84449c421003e) (w 0x225e00f8420912b 0x78244cc4ab09e5 0x11dc260489b8352 0x13c626b84f0913b)) (q (w 0xd423d4c3790f51 0x5e40b4489f86fe 0x228e43b825a9143 0x3e2452c23f0a49) (w 0x85c12d48a78076 0x22ae0f781d49153 0x51a456c2170525 0xd9c27a47a18f42))))) (q (q (q (q (w 0x22c621b8552915f 0x22ce01d812f01f1 0xb8a23fc48d08fd 0xb4422b48b585ea) (w 0xdbc233445588aa 0x22de00f835888af 0x144245cc3a107c5 0xe7c21288bb8792)) (q (w 0x22fe14d82bc917b 0x2192460c31906a1 0x1e82461c1e303ba 0x9b41dc832d037a) (w 0x3442a8855304d2 0x118a196c2bb019e 0x223421448c58856 0x231e10b8516911b))) (q (q (w 0xcb2464c29d0501 0x232e08282a7015e 0x233617e82f30949 0x13aa467c0ad0505) (w 0xf741e744eb8676 0xd8c1a343cf87be 0x130626b84c091a3 0x105a469c2f90019)) (q (w 0x102c16b48d5816a 0x2bc20b440b881a 0xc2c26348d78616 0x8d411f828c91b3) (w 0x16a408185ce91b7 0x237617083e68207 0x78246fc431082d 0x7c43e485f90be)))) (q (q (q (w 0x23860c2800a90fb 0x144a471c12b01f5 0x4ac07948e5842e 0xd941a340f38076) (w 0x10cc23148e7806a 0x184405b85f091d3 0x23b6012802291d7 0x128a477c1ab1159)) (q (w 0x119a478c163096e 0xff423148f386be 0x23de218846291eb 0x17c247cc17702d1) (w 0x153c21b829501d2 0x110423148fb8a9a 0x23fe218865e91fb 0x19522bec57d0595))) (q (q (w 0x240e32e89018a52 0xaea482c04901f9 0xd6c23249078242 0x242e09680869213) (w 0x23ee00a801f11f5 0x3e2486c0ff01f1 0x2c4140490f8036 0x48423149118542)) (q (w 0x232605a88c89227 0xaea48ac35b08c1 0x23c410c49178222 0x6ac27681551233) (w 0x134a48dc47d0386 0xb4426a891b11f6 0xf3429185190ca6 0x144432f85170792))))))) (q (q (q (q (q (q (w 0xb8a47dc90308fa 0x246e26984a1063a 0x22f247dc8fb0c9d 0x14441e488fb112e) (w 0xf8244bc90308fa 0xfa423148fb85ca 0x247e0b48254923b 0x248612a814b02d1)) (q (w 0x144428b82350a49 0x240c492c47d1247 0x105244bc653112e 0x10c448a4927816a) (w 0x24a62188412922b 0xf92495c1370ba5 0x24be040892d85ca 0xb2c2c585a50ae9))) (q (q (w 0x24c618484128aeb 0x109a499c1630945 0xcec49ac4d3003a 0x24de1cf82d70666) (w 0x5240e184bd1235 0x24e617184a09237 0x1d4e2508753094d 0x24ee20883a3112d)) (q (w 0x24f614e80b50505 0x7432380fd0c22 0x197c0c680190356 0xf7c16b833309a6) (w 0x11f444b8653073a 0x11f43a9893b127f 0x13b249dc9030ca6 0x24fc49d82d11236)))) (q (q (q (w 0x240c329847d0ea6 0x246c49b864e9237 0x240c23e88970ca6 0x134c00c83549237) (w 0x24ee23e8937863a 0x84c1718167094d 0x11f449c84b702aa 0x194440a8914927f)) (q (w 0x24fc32f85551276 0xe741df864f0a26 0x138c27082d7073e 0x11f444b86531236) (w 0x2ac20a48979206 0x246e2188464922b 0x12e249dc0b50509 0x15ec16544b982fa))) (q (q (w 0x9bc08a82ba8af7 0x46c4758796927f 0x1e5e1e880ff0222 0xd22475c035068d) (w 0x160c1654941806a 0x250e09184648b07 0x105a4a2c0c90851 0x100447d49478162)) (q (w 0x252e01084ca9293 0x30c07b494d899a 0x25462158464929f 0x252a4a9c2e107c1) (w 0x3ea4a5c7ef08fa 0xaea4aac0f7002e 0xb641a4495784de 0x256e13182be92b3))))) (q (q (q (q (w 0x1e124aec17b0019 0x124c29247858926 0x12f624784bc8a4b 0x139a276c49109d9) (w 0x124427444e78922 0x12ee24784ba89d3 0x65a452c3c91149 0x121c25841978282)) (q (w 0xc36162830c8963 0x12ca0ccc1410331 0x122c29044b3890e 0xe6616383988a43) (w 0x5720cac1410329 0x51423d415d827e 0x11e60a2847888f7 0x83a44dc0471135))) (q (q (w 0x190c138420f8286 0x156e2ad814684e3 0x51a2aec55d028d 0x15840a3455f8abe) (w 0x51e2b181468ac3 0xb2a2b1c5770595 0x167c29d42cb8af2 0x15e62d0853a8aef)) (q (w 0x14ea2cfc5a30a75 0x16942c5453b8b36 0x159e2d285668b17 0x14ea2b5c5a50ad5) (w 0x169c2ae453b8b4a 0x158e2d385628abb 0x15822afc59d0abd 0x165416545618b2a)))) (q (q (q (w 0x15ee2c4857a8597 0x11e223dc2c908f5 0x121423d44798592 0x11e6242847888f7) (w 0x2292241c48d0905 0x7440945898926 0x166e02483548b2b 0x167648188971295)) (q (w 0x207a127c24f0f19 0xc2c20945a184de 0x16963a184148b47 0x22ea2d3c29d0579) (w 0xefc28b478d877a 0xc2c26048138a26 0x22ee2608658914b 0x11344afc8070aa5))) (q (q (w 0x258632f84d70856 0x195c32f85551175 0x191c46486109177 0x14b432288c70102) (w 0x22ec23b88130412 0x193c185876d07c6 0x258432f865d1126 0xb5c2aa86590c96)) (q (w 0x22ee2ce86570ca6 0x195c32c84770981 0x2584171875292c3 0xe7c1ce864f0616) (w 0x1554325865f0ca6 0x25862ce86571206 0x22ec4b1c4010ed9 0x22ee32982d712c2)))))) (q (q (q (q (q (w 0x1db24b0c2a50ab1 0xaf24b1c96312a6 0x1db24b2c72d100e 0x240c45d8963073a) (w 0x22c245dc65305ae 0x3c07149638542 0x235a4b3c0b701f2 0xe144354969886e)) (q (w 0x1cb4457486b86b6 0x113c4af48af8b62 0x4d4457495f8856 0x17c440388b0915f) (w 0x257c23a88af1163 0x155432c84d710d6 0x21ae2ce86571176 0xdcc19887a50ed9))) (q (q (w 0x174c396874a915f 0x22c4099813512bf 0x22bc23a80ff0cba 0xdcc2aa865909ae) (w 0x22ec481886b0c96 0x23aa435c59d0cae 0x8f403a48af86ce 0x240e07188b181ce)) (q (w 0x22924b5c23f0fb9 0xa9c2a9496d88ee 0x85c3ee496f886e 0x25ce15d829512e3) (w 0x19144b9878f0c8d 0x1974137810b0a5a 0xb44015890292e7 0x2dc203846908e2)))) (q (q (q (w 0x25d44b9861092eb 0x17c43b684070ba6 0x135c43588bb12de 0x21ae2ce86570cb2) (w 0x21aa4b7c3950a29 0x1d42435c65f0aaa 0xc2444e47518412 0x1db41d084211246)) (q (w 0x155432f865909ae 0xb442ce86570ca6 0x22ec435864f088a 0xe8418b84208b3b) (w 0x22ee058841490d7 0x19724b9c2a70aa1 0x25de32d89758a4e 0x4cc4af49798b3a))) (q (q (w 0x25ee293865a92bf 0x134c4bec1c309d9 0x109a4c0c4cb12ff 0x87412a490f921e) (w 0x1e4e09687929307 0xd524c2c0c501f1 0xc2c1a249878636 0x20de21b8836868b)) (q (w 0x137626f84dd0f41 0x26024c4c25d103d 0xe541f149818632 0x2bc21b84149317) (w 0x4d407f895e931b 0x160e2c1839892bf 0x263e32b83950b45 0x104a4c8c07d07c5))))) (q (q (q (q (w 0x146c2a64993872a 0x1e5e3cb85d2932b 0x265e16c839507c1 0x12824ccc3a707c1) (w 0x1e5a4cdc2df096a 0x266a3cbc4630242 0x1f41f2499d88fa 0x13542a6865e933f)) (q (w 0xf8c4a5898e9343 0x1954322807f1342 0x174c294852d0a7a 0x19741f4881507fa) (w 0x1db24c7c9750cb6 0x132a4c7c98f0f2e 0x1fc1f249a188fa 0x23fe47f898e9347))) (q (q (w 0x132a4c7c01b084d 0x109a4d2c4e1062a 0x26a618f89a7817e 0x10ac3b6889512f5) (w 0x25ee47f864f0cba 0xf822c9c5590b25 0x25ec3cb49ab85be 0x146c41447978eda)) (q (w 0x26b605f887292f7 0x191432d807f1171 0xff42e9852d0a4e 0x193c3cb83e9102a) (w 0x62a3cbc65d11fe 0x6ac269418b800a 0x70c16684ec91ff 0x11f44d084d3112e)))) (q (q (q (w 0x24d618f8934912f 0x26be25382f70945 0xaea4d8c36308cd 0x1e1449049b384ba) (w 0x8fc29249218a4a 0xa44118821a936b 0xa424dbc2930437 0x26ee0d589b9817a)) (q (w 0x109428a80ab0f55 0x7cc1368782937b 0x151e2a38550937f 0x24fa465c4371195) (w 0x2592403c5f1100e 0x16c62d885f10232 0x16c62d888071255 0x13d43a384d70cad))) (q (q (w 0xbcc39a872d0caa 0x16741ad838905fa 0x9b40f982b88e5b 0x154428f851d09ba) (w 0x257c2d844dd8aa6 0xb3c16f89988a3b 0x1cb428e84748b63 0x197c32e85550cb2)) (q (w 0x1db44bb859d080a 0x240228ec7970ca2 0x101432e872905be 0x23bc32346598b3a) (w 0x225c184801f11aa 0x191c2d186568c8f 0xf941ca80810c22 0x195432282df07c2)))))))) (q (q (q (q (q (q (q (w 0x196432785290a5a 0x1674202865d0aaa 0x1e5c328876d12ee 0x224a28ec51d0856) (w 0x85c12a4647874a 0x196618583468caf 0x11922ccc5590b31 0x112416b472d8882)) (q (w 0xcec4be47358896 0x65a3cbc4cb09a6 0x11920cbc55f0ada 0x59c251456d86c6) (w 0x964117821c900f 0xc44ac489784b6 0x1d52495c0fd07ca 0x138426547558776))) (q (q (w 0xf0c19a8730927f 0x156c2b581948e63 0x257e00280a6832b 0x13c24b2c2cf12f1) (w 0x15d423d497786c6 0x25e619a82d68aeb 0x247a4bec217051d 0xb84250491f842e)) (q (w 0x270e01f83589383 0xc363e2857f0619 0xefe1e483bf0e9d 0xd5a2bfc03f06a9) (w 0x1f163d2874f8036 0x271e48489c585c2 0xa3a4e4c0b701f1 0x1cd421349cb847e)))) (q (q (q (w 0x273e18e8878939b 0x109a49fc311127d 0xc6c3d249d190fa 0x275628d855093a7) (w 0x275e0f881f30ab1 0x14824ecc221041d 0x22022cbc57b0b2e 0xd6c3fa49db8662)) (q (w 0x192c170846113bb 0x24043b686510a3a 0x166429044618cba 0x8b41d885968a43) (w 0x165e06488ee845b 0xfc2ccc31d06a9 0x154c116854c8edb 0x191417089a2845b))) (q (q (w 0x174c294852d0caa 0x192c1f4881507fa 0x197432884610a3a 0x1956188835088c3) (w 0x220a40ac375108d 0x7c07c484786f6 0x20524f0c35913bf 0x278e4a989c5073a)) (q (w 0xdec4f2c2db0fe9 0x223e198888e86f7 0x1f4a4f3c2090a25 0x11042f8842b017e) (w 0x118432f84310c9e 0x118628e864b0ca2 0x1d4a2f8c3bb074d 0xd62328c4a10602))))) (q (q (q (q (w 0x5dc0b3465f802e 0x27ae1ad846693d3 0x267a4f6c31b0e65 0x1ea43fa499f8e92) (w 0x1474325865312ca 0xb74480465388c2 0x25d432d859d0ca6 0x118432e851d0c96)) (q (w 0x147616d872888c3 0x104a325c2db07c1 0x1ec07d4653872e 0x25d60c684c29203) (w 0x27be18081830979 0x1d4a4f8c4a909ed 0x53c27649f388fa 0x23a433449f58a4a))) (q (q (w 0x23a605b80c50be6 0x49c2f984410cf5 0x199423383650b66 0x109c00d831b01f2) (w 0x23a623188e90856 0x23a433488f70cf5 0x133c27e81dc91d3 0x2316462842693ef)) (q (w 0x1dca4fcc29d0cc1 0xa424fdc77105c2 0xcb433c49fd834a 0x23a423282ed0cf6) (w 0x1984334829b0866 0x2dc06180c50be6 0x19b431886630156 0xca41d98226865b)))) (q (q (q (w 0x3440678173036e 0x89e01d89c8836f 0x4442d985f30c26 0xca607f81230236) (w 0x135426b84cf0ce5 0x27fe1b384f50767 0x19a2500c40707c9 0x280e2158431084e)) (q (w 0xf561a483d508cd 0x1522502c26f0cf1 0x27fc3324a0783da 0x16cc00c80490036) (w 0x19d40f680171166 0x11924ffc5550cf6 0x1752504c3291406 0x282433d4a0b80fa))) (q (q (w 0x19941b280170036 0x16cc4ff866b0092 0x10cc23249ff8076 0x1e764ff879c941b) (w 0x154a4ffc3fd11ed 0xff450543b38766 0x282e22e86790f72 0x134a196c3290659)) (q (w 0x10dc1d94a0f88fa 0x155433d88010cea 0x17cc334832d0cd6 0x7400f80c50cc2) (w 0x1e0a196c0c3016e 0xa9c33d43b384de 0x284e0fa82bc9423 0xa9c13781f50581)))))) (q (q (q (q (q (w 0x28560d582928583 0x16cc2f982c10ba9 0x4b433d86790cea 0x3fc2aa812f0252) (w 0xb063ce832d01f2 0x3fc07e8a0b11d1 0x19ac3ce832d01f2 0x8450442c18582)) (q (w 0x17cc05e82950522 0xcb614e8661054e 0xd54332803903a5 0xb04309832d06b6) (w 0x6943228019031a 0x2f414a82910042 0xa7433082a70be6 0x12c6258854a865b))) (q (q (w 0x19c09888f50ba9 0x16cc232867906b6 0x280c19681e303d6 0x8400981a50c8a) (w 0x198405e82910032 0xa54153829d0be6 0xca4232432d8652 0xfc1c183548a97)) (q (w 0x7ac0f685b30cea 0x23a602583548f3b 0xb34182882d0a0d 0x233c2f9813112ba) (w 0x6a403380650cc2 0x63400981a5033a 0xf40ff81dd03be 0xd941b185b30cea)))) (q (q (q (w 0xb0430988e90cca 0x20b62a5835b065a 0x51c467c51f0aa1 0x79c23183f50af6) (w 0xaf24aec1d303ca 0x6bc15e4a0983ce 0x15ec4678a09028e 0xe433c895d07ea)) (q (w 0x19142a5835f06ba 0xca41968a03105a 0x18c433682c10c26 0x280c19484630cc6) (w 0x19943ce82bc919f 0x280c4168645119e 0x1e823cec32d0652 0xaec231826907ea))) (q (q (w 0x19b4318866307eb 0x79c0f2832d0652 0x9a415d48cf8cf2 0x233c21c857b028e) (w 0x198c0f281e70cf2 0xcb4194866d0c62 0x233e1968329057a 0x25761c189fb0fe9)) (q (w 0x2574332835d0a95 0x7ac0f685b30cea 0xcb4194843d057a 0x280e1af854a92bb) (w 0xca42a582ed08c5 0x199c1f684669413 0x199416b839b06be 0x19a418d83171126))))) (q (q (q (q (w 0xba4504842b0862 0xca4337895d119e 0xab41558154919f 0x191441e81dc92bb) (w 0x1e7400d8021119e 0x19a23cec32d0652 0x110421885f3017e 0x7940f383f4919f)) (q (w 0xd745018679057a 0xd6c32283550cca 0x7c467854b105a 0x198c196879d002e) (w 0xcb6194866d0c62 0xaea1fac1ed0579 0x15422a5c2690546 0x8a615182bb0452))) (q (q (w 0x1e760f281e70ab5 0x20b6227844d05ad 0x233e14b82670575 0x280e0f281e7028d) (w 0xa4a504c1050579 0x28661488a178462 0x17ca50dc66f02a9 0x27a2508c44f1422)) (q (w 0xeec28849e983b2 0x7fc0ee4a1d878a 0x28860f585a6943f 0x11f450e4a238246) (w 0x28960258358943b 0x782513c3bb0745 0x21fa514c85f02d6 0xb04309487f8786)))) (q (q (q (w 0x28b609480f89457 0xd942334a2f8172 0x19c0c088d29463 0x11f44bf4a3380c6) (w 0x5840ed497f9342 0x28de0588820946b 0xb5a51cc30b082d 0x64c2614a3b85ba)) (q (w 0x28fe0ab81d4947b 0xd6439880170845 0x24da520c31b06a2 0x7d427b4a43866e) (w 0x291e42c84ce948b 0x131a524c33510f9 0x27c42524a4b8326 0x293e11882b4949b))) (q (q (w 0xef44bc4a51838a 0xbcc529c429084e 0x144411a821894ab 0x745144a578a2e) (w 0xd5c3aa83e494b3 0x136e26d854e8eab 0xf9c1f182f505c9 0x29761d0851694b7)) (q (w 0xe8428882350a2d 0x297c10c851694bf 0x6944db4a618742 0x29960fa85a694c7) (w 0x962533c0470add 0xa3c3404a6982ca 0x28a2535c295053a 0xd5c1aa82e10042))))))) (q (q (q (q (q (q (w 0x278602489e094db 0x1284253817d02cd 0x256e090895a94df 0x16fa538c119117d) (w 0x7b40f586eb0706 0x29d618484c694e7 0x129a53bc33b09d9 0x1ecc15f4a7985c2)) (q (w 0xd6452a835494f7 0x29f616f82d694ab 0x95a53fc2e114dd 0x5a40a58179043a) (w 0x7bc2da421d912e 0x2a0e2b5855a9503 0x1bd2542c3350725 0x2a1e246848f1382))) (q (q (w 0xb8443c875511b9 0x237617084a48eab 0x2a2618082f707c9 0xfd2545c1e30b4d) (w 0x135c2624a8d8536 0x2a460e484ec951f 0x74a549c2df07c9 0xfa41f24a9583da)) (q (w 0x2a6618d8a54952f 0x25141d283bd084d 0x2a760ab81d09537 0x1b9a54fc3bd0749) (w 0x82413f4aa182b6 0x2a960f582bc9547 0xb9a553c1cd02a9 0xccc2694aa985ea)))) (q (q (q (w 0xd9c5224aab899a 0xdc01c85ac948b 0x186401985b8955b 0xd9c27b4aad955a) (w 0x2a86550866a955f 0x133218ac31510f5 0x2a44148487b89c6 0x552548caab099a)) (q (w 0x1a240aa4ab18e02 0x2ad628d88369567 0xa4255bc01703b9 0x2adc1484ab98186) (w 0x188c0aa819b1577 0x2afe1de83a6957b 0x21d2560c62302a9 0x10dc41c4ac386ce))) (q (q (w 0x1e12563c2a7158b 0x27523c2c5131026 0xd942324ac98882 0x2b364d782e29597) (w 0x129a46fc30b11bd 0x11f42514acf88fa 0x2b4e11b828c95a3 0x2b560bf817903b5)) (q (w 0xa4256bc3bd0745 0x2b4a56cc19b10ba 0xdbc35c4ad3845e 0x10cc3064adb86ca) (w 0xff42ee4add8862 0x2a2425d4adf8dc2 0x1a1421985f49513 0x15642c7847a95c3))))) (q (q (q (q (w 0x2b96061856e95c7 0xa42573c0e90279 0x6407e40c7818e 0x11043714ae98102) (w 0xa4256ecadd0bfa 0x2bae06180f90032 0x21ca576c0370691 0x2e43ea4aef8036)) (q (w 0x2bce43a862695e3 0x11624b7c51912dd 0x205a57ac2cd059e 0x20e436e481795ba) (w 0x2be626b862695ef 0x77257dc08307c5 0xb5a57ec1a5007a 0x2af257fc3850712))) (q (q (w 0x7240e38149029e 0xa4c0e28ab6957b 0xb441c74b01851a 0x2b5400c81de871f) (w 0x2262581c17f02f2 0x80c5604b0583da 0xe2c16b4b078402 0x2c2606084248717)) (q (w 0x1d1a585c4310c39 0x862586c30105ea 0xa540744b0f82c6 0x24645604b118bde) (w 0x134c4bf81c30356 0x141a48cc47d1342 0x12f44034b13896e 0x2c5e17087ca962b)))) (q (q (q (w 0xe8a58cc18704b1 0xb3c16f8923063e 0x2c4258dc47d0c46 0xf342a6854f086e) (w 0xe74288862f0a32 0x187400a801f05c6 0x2c6c16b878d063e 0x842668aab09aa)) (q (w 0x2c4658b847d0c46 0xe7428885231231 0x246623e82d11026 0x84c58dc78504ad) (w 0x2c760a584bd100e 0x8640b18b190945 0x2c742928ac10a26 0xb5c270892307be))) (q (q (w 0x6a40d582e31232 0x26840e18b170c46 0x246623e8b1109a6 0x74455681e300c9) (w 0x155430f4b1983ae 0x4c58c8610963b 0x134c0c688510352 0x2c5c17c82f31622)) (q (w 0x11f448c89af02ae 0x2c4612c82189233 0x2c5e27084b505ad 0x2c5c25e82cd12fd) (w 0x29bc56082131026 0x840d481a31342 0x11f4253817d0c46 0x29ba58cc9190e8e)))))) (q (q (q (q (q (w 0x2af410c4b1f839e 0x22aa55ec14f02ca 0xc7403285ad155a 0x2464253815710a2) (w 0x184423e8b1909a6 0xc142928513157a 0x5f425e82cf05fa 0x18a448c8747094e)) (q (w 0x13b40e581c7029e 0x11f458c84cd1556 0x133448c874709f2 0xd52182c47d1632) (w 0x1141aa44f98632 0x53c15946118702 0xbf425e42b18562 0xfbc1f985de8567))) (q (q (w 0x17ac1f886ee87e7 0xff42ed43f387e6 0xb441c848ab8d86 0x22ac3684919859e) (w 0x10cc45d48ab87e6 0x2c66185871a957b 0x2c861f082f711f5 0x2552591c01903b5)) (q (w 0x12c5364b2580f6 0x1e2e0d4878a94db 0x18aa591cb2303bd 0x2ca63128b27860a) (w 0x77a595c5290a4e 0x2022596c18302fa 0x109440b4809808e 0x48c30f4b2f8856)))) (q (q (q (w 0x19923bec77d0b5a 0xa02598c67506c6 0x2cd61508b33815a 0x199259bc0710151) (w 0x101443f4b398072 0x2cee1ed8a2690ff 0x12e2275c49109d5 0x12342ca44b9891e)) (q (w 0x2c5e2488b168b2b 0x160a491c5711245 0xb141864583858e 0x2cf608d88fc861b) (w 0x2bb259fc12112ad 0x14942894aed86ca 0xb8c3a345259026 0x2d0e18c8a549683))) (q (q (w 0x2d1635f83650b99 0x772121c2b10485 0x12444a642b18352 0x8c412b4b47891a) (w 0x2d2e010875c9693 0x12f25a6c01d156d 0xd525a7c4a3135e 0x11c4e44b518042)) (q (w 0x2d56287848096a7 0x3da5abc07b01ed 0x164c2594b59802e 0x2d6e040821c8b27) (w 0x2d762df83670d5d 0x13b25afc0410f01 0x5525b0c4cd1556 0x2b342534b638e0a))))) (q (q (q (q (w 0x2d9618e875c959b 0x2d9e367851b0da5 0x95a5b4c9690cd1 0x85c3c24b6b80fe) (w 0x14940b1847e96db 0x22225b7c2170cae 0x12340aa4b71889e 0x2dd6108815496e7)) (q (w 0x2dde30584370dc1 0xa422b9c5610ae5 0x3fc2b64b79803e 0x2df61d0851096f7) (w 0x25125bfc2a71071 0x29dc2674b81863e 0xaac108828a94ef 0x2e1610b828c9707))) (q (q (w 0xa425c3c2951071 0x21d43174b89802e 0xf9c17a88809717 0xa54146488187c6) (w 0x2e0e05e8b82971b 0x17425c7c4d509e5 0x71c2664b9180fe 0x7bc2d64b9396c2)) (q (w 0x2e5e0c18b4e972b 0x2d425ccc16504a9 0x58c5ba4b518032 0x15425cdc25704b2) (w 0x189a4b7c41512de 0x2e7e3158b9d860a 0x2e8626b851b0a9d 0x2dca5d1c08114d1)))) (q (q (q (w 0x23925d2cad315aa 0x8443949cb9396 0x1acc0aa4ba7803a 0x2ea605685fc8d67) (w 0x18125d5c03303a9 0x9fc1408193015a 0x2ebe0c984c4975b 0x23525d4c0b51751)) (q (w 0x5ac5914bb18616 0x1a1447a85d682d7 0x2c405a85ee91eb 0x1b9637281549767) (w 0x10925dac1930e6d 0x2ede1d0888d1102 0xc0617b83010e51 0x2ee617982fb0e51))) (q (q (w 0x1ca424d831b1641 0xc0416b89db0f1a 0xe84212888d10e6 0x134c5aa82928603) (w 0x126e4a280c90356 0x13f626684fd1725 0x1aba19fc33f09d9 0xe40ea4b218072)) (q (w 0xc36192830c96ab 0x2a9e00c800f154d 0x1dec339815b0e15 0x5fc1024b9383aa) (w 0x18c0c082049777 0x42c312420580ce 0x85c28a4bbd8bc6 0x222e0a7888a977f))))))))) (q (q (q (q (q (q (q (q (w 0x2f0614b82690571 0x19a5e1c54109e5 0x39a5e2c1cb038e 0x2c143664bc78856) (w 0xec07d4b058aaa 0x186c5e5c07b1793 0x155436180ff0222 0x2f3e21c857a979b)) (q (w 0x16ea4b0c2a312c1 0x1ecc09185db179a 0x1b4415c82bd167e 0x1daa5e6c5550d86) (w 0x13f455d4bd1892a 0xa5414e8681034e 0x17ec02089c897a7 0x48c08d861b0b76))) (q (q (w 0x17ea5eac0ff0222 0x72455d4bd79376 0x69c2668b6109fa 0x14644728b6697b3) (w 0x2f6e01f835696cf 0x3fc0888aeb0c35 0x1a0415c82bf052a 0x2e44534bdd8f06)) (q (w 0x14dc3334bdf8bf6 0x10f421c857c8ccf 0x279e28c89e697c3 0x14fc2ac84df0a9d) (w 0xa743c189bf04d2 0x163c31b86c50d02 0x15543668bd108f2 0x6ac46d44df8da2)))) (q (q (q (w 0x26fe47282170a4a 0x1dc429386cf09be 0x137e36584770da2 0x2f3a479c3f911e5) (w 0x2dc3cc4bcf887a 0x15640c781d08f33 0x1e6412f82610492 0x176c326861b0bf6)) (q (w 0x4845ea81110236 0x1a045ee85a701fe 0x11e42c786370d8a 0x63e26f86c317a2) (w 0x46c30d8bdf0b75 0x97e07f81110246 0xaf414a82a717ad 0x26fc367425f84be))) (q (q (w 0x98636887710a4e 0x137c361825f031d 0x594591418f8d96 0x137e5e886c904bf) (w 0x176c30d87990bf5 0x2cfc088811b0f33 0x152c2aa80ff0d86 0x19340f6879d0d9a)) (q (w 0x1b443b8852d09be 0x78c1308681053a 0x1b2c23c858b031e 0x2f4423b86370d8a) (w 0xed428d8574831f 0x153c27982ef064e 0x11e626b88751072 0x137e28d851f15c5))))) (q (q (q (q (w 0x135c0f881f30a9e 0x1b1434c84788aeb 0x63c368829d17a2 0x11e42ba86d088f3) (w 0x2f4431b86c50d9a 0x11e6340829d031e 0x97c3c88165172d 0x1e44280825e8aeb)) (q (w 0x2b8e5e886c908ee 0x7440e9800302b9 0x2e5e29f854e8007 0x239410b896b0a49) (w 0x1dc429386cf17ab 0x11e623b84790da2 0x14fc13684db0ab1 0x136e14e8bc10572))) (q (q (w 0x1e7410f8aa30a49 0x1b1414e819309b6 0x163c0c784770c6e 0x19345e8847b0b16) (w 0x1b4429386cf15c6 0x1a020c7c4790ee2 0x149c367818f17aa 0x63e23b86d10ee2)) (q (w 0x44408d81210f31 0x63c369447981fe 0x136e0d28b00831f 0x162e27785750ed5) (w 0x130a2c7cbd30571 0x12bc0cac4d7032a 0xae415182a509e6 0x163c36584d70f06)))) (q (q (q (w 0x73c0c786370d8a 0x162c3d986d30da2 0xec61d884628b17 0x2baa2a2c5450a9d) (w 0x2f0c15c458f8252 0xa74368894d09aa 0x98636582610d02 0x151626b85450571)) (q (w 0x29ac58482170749 0xeac21a86c10f3e 0x153421583270af6 0x51c34085fb16ce) (w 0xa8c14e82a7054a 0x13cc0f484ad0a8a 0x1b1434c86d110ea 0x135c2c5864d0c6e))) (q (q (w 0x3c03441e984c2 0x128c002817700d6 0x1b242dd85db100e 0x42c07f835b0952) (w 0x21d42798b05021a 0x17ec2c7861b0ec6 0xae43408295054e 0x1b443d985570f06)) (q (w 0x135c2c5864d09de 0xa0f4c1e904c2 0x1b4a001c55b0ace 0x6a42b241e983d2) (w 0x149c23e86ce84c3 0x982193c6d10ed6 0xc9c365426182ca 0x25d45c2443583d2)))))) (q (q (q (q (q (w 0xa743408295031e 0x30418586c08a9b 0x634191829106e2 0x135c0c784c30982) (w 0xa743408295021a 0x29ec30d82a70bf6 0x157c2c785810a9a 0xa9c15286810bf6)) (q (w 0x12b414a82a3053a 0x117427984af0a8a 0x1b4c2ab84d710ea 0x120c27786370d8a) (w 0x10d436881e9097e 0xc8e42882b083d3 0x1dc43b583270ae9 0x7b432684ef0d96))) (q (q (w 0x147c2a7432783d2 0x1b1426b81950546 0x7cc0f8818f0c6e 0x13c20cac1e903da) (w 0x15f435584ad06c2 0xc944eb83b50c22 0xa7c2a9854f0612 0x18dc36286990982)) (q (w 0x16ec0f6864d031e 0x135c36881e903ea 0x13bc2ab829d064e 0x654368418f8da6) (w 0x63e369818f064e 0x7720cac03d0f61 0xa7e0d481e98096 0x126a193c30911a1)))) (q (q (q (w 0x151c2314361863e 0xaec479855917c2 0x14fc15d43718a96 0x63c5e686cc876b) (w 0xed61da8550886b 0x78c3b5825f0ee1 0xfc4c3449b886a 0x23cc1ad86ab095b)) (q (w 0x51c2a18bcf08ce 0x7942dd854b0576 0x126c32681eb03ce 0x10d431b86c50d32) (w 0x11e41da84310d82 0x155436186d10a5a 0x63e0c786cd0da6 0xa5414e89710d01))) (q (q (w 0x1dc429386cf031e 0x2e920c7c6d30da2 0x133a21ac88b034a 0x2992188c4e10622) (w 0x91c1404479821a 0x145c40983a2848f 0x12be132878e8937 0xaea29fc2a11589)) (q (w 0x2a141aa4247848e 0x7b42d345458e66 0x1e0c12481d08a9b 0x159e01c81d68abf) (w 0x25ba2c0c2950419 0x29522c5c431016a 0x176e2698851003a 0x162a31bc29d13a9))))) (q (q (q (q (w 0x15da2c5c0b50f56 0x161c1ff464d8596 0x71c26743ff8ac6 0xe1c1c54563837e) (w 0x9fc03689d8870f 0xb4033406d8506 0xe2e29386ce84ff 0x39a2c3c1871265)) (q (w 0x12ac27b46c38262 0x1e66215856c8d8b 0x956118823704a9 0xaea3d8c03703a5) (w 0x14c439147b384ca 0x10c437048d18a56 0x23dc37049338e4e 0xab450d49758e4e))) (q (q (w 0x7ac42949878556 0x26e60d289b893b3 0x74a535c2d90949 0xf4c20a4a7b83d6) (w 0x15cc15443d388c6 0x15ce025885e8553 0x1542542c01301d1 0xa9c2fc4ae38862)) (q (w 0x16e41b185c69603 0x14d43384adb95b6 0x2ce43094b058a72 0x210450285d49673) (w 0x29ae0ab8a6a940b 0x1c025b3c2650ec5 0x7ac3d84bc18ae2 0x173421885bc8f63)))) (q (q (q (w 0x2c2e585862e9787 0x2f3630382a70e41 0x18b25e9c43311ad 0xafa5eac6130f66) (w 0x2d41e94bd78a86 0x2f7645f85f887a7 0x182a4c1c1631305 0x9fa5efc5f30a5a)) (q (w 0x6340e9427f8402 0x2f964b08be097c7 0x5525f3c4410c11 0xa9c3934235846a) (w 0x2d43304be98c16 0x2fb601780e297d7 0x38a5f7c01f0681 0x2fce2248bf180e6))) (q (q (w 0x1c625fac17b04b1 0x9245aa4bf79086 0x1aea5fdc2bf17f3 0x9d44af4bfd8a4e) (w 0x9cc1098b6a92bf 0x3006012806297ff 0xb40d084e30399 0x2fbe5f780e68343)) (q (w 0x300e08d81230b55 0xe2e468838b0da1 0x2ca629b85331651 0x2b02602c4310e25) (w 0x1ae2560c2ad0556 0x1aca603c6b709ae 0x2a2604c5f90556 0x1ed43694c0b80e6))))))) (q (q (q (q (q (q (w 0x2c1433386c8981b 0x2c16219856c8ccf 0x203c36485310e1d 0x18b429486248d93) (w 0x3ce05b80f2901f 0x1e82607c11b0bf1 0x18e636b86390d36 0x5a23d0c0071801)) (q (w 0x10c436d416982f6 0x2a7412c4c118e36 0x2fd65fa80a6953b 0x64c49d4c1384ea) (w 0x30560df81549277 0x305e299852f0ce1 0x306634981930e31 0x306e370852d0cd1))) (q (q (w 0x18a260ec167169d 0x28dc3704b95972a 0x1a4c38c87270c16 0x1a3c0c98714946f) (w 0x19ec2968726983f 0x19fc01c86149843 0x2a06540868e9847 0x184a612c52f0e15)) (q (w 0x14b42e54b299652 0x19842968692984f 0x30ae29586bc9853 0x179a616c5290c59) (w 0x4842e84c2f8242 0x14b438f4c318222 0x178a61ac6751867 0x55261bc5d50a6e)))) (q (q (q (w 0xff435e4c398dfa 0xff43494c3b8bb2 0x172c1fe85a8987b 0x118c2328c3b06ca) (w 0x283c0e189a0987f 0x17b41fe87269883 0x30f661e85d69887 0x2d12622c4410c15)) (q (w 0x311e23384630862 0x312661f84311885 0x311a622cc450e4d 0x14ac3634c479892) (w 0x30ec1b1873c8d8f 0x312622e846308ca 0x1b02615cc2b0d55 0x17ea360c6e10a56))) (q (q (w 0x1c7a625c60b0a56 0x154a626c6cd0a56 0x11fa627c6bf180e 0x11f44df4c5191de) (w 0x314e40d84ce937f 0xf9a62ac3310045 0x2d43714c57893e 0xcd42284c598d2a)) (q (w 0x1a2c294869298b7 0x149c294870e98bb 0x317e29787228e1f 0x172a211c0bf0845) (w 0x318e2e48c618a4e 0x1a4c3938b350c15 0x1a540c9871a98cb 0x31a618e89c298cf))))) (q (q (q (q (w 0x1d4c15989d30b61 0xb8454389c10ca2 0x52c4c149d3892a 0x1c3c62f87109307) (w 0x317e24784a08e1f 0x1af2635c5270e3d 0x14bc3864bfd97fa 0xf92637c71d18db)) (q (w 0xb843ab4c7185c2 0x2b86570868298e7 0x8ca63ac2091669 0x2dac1f180a50782) (w 0x58c0aa4c7780fe 0x31e603f8bff04b2 0x31ee0b181830945 0x166a63ec5310c35))) (q (q (w 0xfc4366459b8636 0x2dc3df4c7f8bce 0x1c3429a86cc8f7f 0x180c29a85fa8d9b) (w 0x175c1f886808bf7 0x320e05b80f69903 0x2612642c0490b31 0xcdc5e249858076)) (q (w 0x277a273c4e909ce 0x20407d49df8076 0x2fd40054bc58076 0x1243aa4bf5814e) (w 0x23d647a8692990f 0xe840628571176d 0x322e29487189913 0x32646c08112a9)))) (q (q (q (w 0xbfe030806705fe 0x1af245dc3951175 0xcfa647c5cb006e 0x123c18041cb8396) (w 0x6560fb81948603 0x272a113c127044d 0x8040d0433f8422 0x272e11b8b488343)) (q (w 0x137a243c4870b25 0x4345524145828a 0x164e086873889bf 0x5aa5a4c14b16dd) (w 0x11f4288416b8292 0x68615681a096df 0xe3a0a2c48b0289 0x10cc2d5438f859e))) (q (q (w 0x70c0aa4c918b7a 0x16ec29585ca8387 0x1b1e3638b628b77 0x1712649c4d70dd1) (w 0x32560c98c1f03de 0x177264bc0b10c19 0x326630e85bd0212 0x2752084c1090b55)) (q (w 0x1bbc37686f1102e 0x40e08185d09937 0x40608181010211 0x1f8a084c1c916c1) (w 0x25d437747e382be 0x2d860b28b4e92eb 0x1a0634083ef0d09 0x18b255acab50bfd)))))) (q (q (q (q (q (w 0x12c5b24c6598ca 0x327e47b86dc993b 0x270453c817d13a5 0x32861d0842093a7) (w 0xb5a651c0390ef5 0x101c63b49ab9356 0x262e1f4898a994b 0x224c653c78d1245)) (q (w 0x40ae4ca98742 0x50c2ae820f0ad2 0x12142448a3c8003 0x6d4111816f0002) (w 0x1dec49d828303ae 0x16b2000c0b50326 0x40408185ef0226 0x40e34086928203))) (q (q (w 0x44e37385290ddd 0x50e5d98ba90c39 0x1dea0aec0b11471 0xe4000416f806e) (w 0x83e0cd8154836b 0x1662111c15f1645 0x2bba242c31d18a6 0x12265d381dd156e)) (q (w 0x1d8a158c03d0561 0x15342f6455d84de 0x166609085d68ad3 0x1a0623f833f0a49) (w 0x22a2577c21711de 0x2cfa43bc21710ee 0x943614c53853a 0x32ae05e8aee8d87)))) (q (q (q (w 0x1a42471c04111c5 0x2fc4e64cad853a 0x32c622e8556995f 0xa4a659c03b01f9) (w 0x2f42f74be397c6 0xf8c0c74cb58186 0x19fa65bc3e907de 0x1ec2e74bdd97ba)) (q (w 0x9bc39c4cb9816e 0x32f60f18b229977 0x32fe15f854109ed 0x382660c1e3156d) (w 0x4442f74cc38262 0x44430c4cc58236 0x33260888624998f 0x1c0314ccb8a52))) (q (q (w 0x333e2a68726999b 0x1a4a668cbf70505 0x22b43874ccf999e 0x33560928b5699a7) (w 0xe9c16783bb1259 0x12443b892d94b6 0x21de2b78a670102 0x1c3a66bc1f902a9)) (q (w 0x14a436c4cd995de 0xa4c0d3868099b7 0xa741da4681842e 0x1c4c66fc43119bb) (w 0x336666c8c5d0a52 0xa7c47484ff099d 0x88a14fc1a9063a 0x13f419144ff83fa))))) (q (q (q (q (w 0x23dc34a43238352 0x7f40af81da89fb 0x336666c8cda91d3 0x338606380211535) (w 0x1daa671c29b0505 0x336438784250742 0x14a466e871299b3 0x1c3c5778ce598ba)) (q (w 0xd4266cccd90856 0x5c3ae4ce7902a 0x236c2924ce9803e 0x85c46dc8e5003a) (w 0x33ae23f870f19b2 0x14a46728c050db1 0x1daa672cceb180b 0x1c3c23f8ce51952))) (q (q (w 0x52c569891e9953 0x2f43ee8819056a 0x301410b801f003a 0x2b4e66c870f1952) (w 0x7c00b801d13ed 0x32a46588cd915a6 0x23ec27d84f893ef 0x108422d82cf0786)) (q (w 0x133c270876b0742 0x7c00b801d017e 0x32a46588cd908ba 0x16a24fbc9f70e1e) (w 0x229c569c1230242 0x3fc07b80ff00f6 0x46c0908cb89953 0x32e607f801701f6)))) (q (q (q (w 0x1db266cc0bd1989 0x32a46654ce58706 0x332c4fb4ceb93ee 0x27de4fb8ceb1972) (w 0x188a65cc78d08a1 0x14c43684ceb8222 0x1b4443b8b5a8da3 0x1c9a368c9f70e46)) (q (w 0x1b4457786930b4e 0x197465485cb03d6 0x10cc48946d193ee 0x15bc30585eb1156) (w 0x229c01d82270256 0x27dc370845d0da2 0x22ac47b87268da3 0x1b4453387e500f6))) (q (q (w 0x27dc3708ca908ba 0x338457480c68da3 0x1dac0408bb690ef 0x27dc36887050e1e) (w 0x12b61c184ac8da3 0x1c9c453c29d0b15 0x18b43708aef0d26 0x2ba638789f70da2)) (q (w 0xe40eb84990695 0xc7c18d8bf70d7a 0x19743b588730612 0x1c3c5748aef0e22) (w 0x12664fb86d10c5a 0x1c9c31688a70dc1 0x2d8a32ec9f70d26 0xc7c0fc847f14be)))))))) (q (q (q (q (q (q (q (w 0x19743b588730912 0x126427f870f0d02 0x126636889f71962 0x197615d87510501) (w 0x77c0f0817f041d 0x1b4660f81d2841f 0x1a4a39cc7390b79 0x1d462e587271442)) (q (w 0xa4a52fc0c51209 0x1e0c30a4ae9834a 0x1ea41ce886c8f07 0x32454d486d86e6) (w 0x2d6e06287d29537 0x2742654c2950579 0x317c32849d18636 0xf6424187528ca3))) (q (q (w 0x3386532868298bf 0x2b9410b80c30fbd 0x33be1cd87a899db 0x260a678c39d12a5) (w 0xc6c54d49838b0e 0x6345c6854e9537 0x101438282d6971b 0x33d615382bc99e7)) (q (w 0x1e34491888f0f2d 0x16cc532866099ef 0x16a267cc6750cf6 0x1f44714cfb8232) (w 0x33fe1cf889299fb 0x340608a811d0b55 0x173a681ca05103d 0x4742f34cfb99f6)))) (q (q (q (w 0x281415f4d058b8e 0x342653e87289a0f 0x1a343478b7f0d29 0x2d643c94d0b8bea) (w 0x6945144b5980fa 0x343e17983e09a1b 0x3282688c12f1309 0x30c4594d13863e)) (q (w 0x345e0d584ce9a2b 0x28c053823900ed 0x33ee6808cfa9a33 0x346e2eb81150be9) (w 0x1a3268ec52d0ce5 0x20843054d1f9472 0x17ca690c7190e4e 0x348e33d86731042))) (q (q (w 0x1c6c35f8a390dc5 0x325e64b86e29a4b 0x105457bcaf70db5 0x216c3454d279a4a) (w 0x5cc2b04d298cc2 0x8a40d7848b0b0a 0x15441d783990b4e 0x325c69241af8576)) (q (w 0x17bc29f86288733 0x6ba1d7c61d0c4e 0x349c140814100de 0x17d2037c8010506) (w 0x1a0c33f868d11ae 0x122e50282ba835f 0x1c6c35f8bb10dc5 0x2ecc51c45858c5e))))) (q (q (q (q (w 0x43408285aa992f 0x1af429486b49a4f 0x34b61ca89269a57 0x1af42ec81f50765) (w 0x316a1d9c6b90b72 0x47c231438f871e 0x1abc2dc85d91876 0x250e4a186f0823f)) (q (w 0x187c3168c530ba1 0x331e66386ae98a7 0x313a697c1110dd1 0x48c2de4d31853a) (w 0x34d6088861c9a67 0x28e269bcd2f0c4d 0x7b43bd4d398156 0x177408a85fc9a77))) (q (q (w 0x187408285fc9a7b 0x350608585ce9a7f 0x2bda6a1c07d1905 0x347438c4d45853a) (w 0x1f407985b49a3b 0x23ea6a3c5990246 0x1e3422c4d499176 0x352e4a5847d0676)) (q (w 0x25ba6a6c1930f61 0x325c3138bad0412 0x1e3a5d6c29d1766 0xb3c2284c97940a) (w 0x4946a14d4f859a 0x1af459f85d91aa3 0x155422a86af053a 0x4945338c969aa7)))) (q (q (q (w 0x350c22a4d5581a6 0x355c6468c969aaf 0x35562aa84551aaa 0x17042db83710b95) (w 0x89c14e85bf0b5e 0x169c0f581e703ca 0x155422a8d5508c2 0x4742df43719aa6)) (q (w 0x350c2d7cad30bbe 0xdc42e0c22701fe 0x2d5a1b8c55508aa 0x1c4a569c125016e) (w 0x250c2e64d438a6e 0x89c4a1c6f1168a 0xdc42aa84550856 0x2d161da86bc86e3))) (q (q (w 0x354e31285370c25 0x151e2318547122d 0x1b5248bcbb11a5d 0xcec65c4d2f9a6a) (w 0x145265cc94b08fa 0x337c31647ab8f56 0x2ec43744d558c3e 0x35545a288a71aaf)) (q (w 0x264c1f14b45853a 0xc2c3e7807f1327 0x2d14663862718a6 0x2d1466389170856) (w 0x249c40749178856 0x32e447d8395168b 0xdc46a7842b122e 0xa742a349178aaa)))))) (q (q (q (q (q (w 0x187469a86e118a7 0x155421589170daa 0x11dc653491786e2 0x355629b8668994f) (w 0x1c9a2c2c42b0b09 0x32e46acc7130a52 0x245c1b885550b0a 0x4b409783b286e3)) (q (w 0x1af42968665191a 0x29942e543b38c32 0x9ec61a8cf90a5a 0x16142368c8c8b0b) (w 0x46451c85c48b0b 0x15c44d549178162 0xe542d18d1c9357 0x113422789ab19f3))) (q (q (w 0x3fc646891717be 0x10ac1b883b30b0a 0x11342278a7c8b0b 0xe545ef857107c2) (w 0x347426b85a312c6 0x32322b8c42b186a 0x15c42c2812f825e 0x26aa2c2c3710766)) (q (w 0x113422785a3072a 0xecc2c283af0c4e 0x34c21d7c3710856 0x349c03743b38856) (w 0x26aa037c0b50a12 0x1616226844f1a5a 0xdc421583d100de 0x1fe45ff8a3280df)))) (q (q (q (w 0x1fec25e8b730026 0x2c8c0ca803d03f6 0x15d40b2846b08da 0x10ac57a8bad08c2) (w 0xdc4215806f0b0a 0xebc1d9857101da 0x2bd4497406f86e2 0xece0948c82875f)) (q (w 0x15421d7c081075e 0x2d122b8c28113ce 0x248c1ca8773075e 0x10ac037847f0f1a) (w 0x1be1b8842b1a8a 0x161661a88391a39 0x1be1b8806f0aad 0x180a3fcc3951261))) (q (q (w 0x2bd46a588fb1176 0x22ee03785290856 0x24943fcc7f912fd 0x245e21586fd0e1a) (w 0x1fe621587f91355 0x18ec34f86f309b9 0x1fe437a882d05d2 0x113422789170856)) (q (w 0xdc403785291176 0x53c12985249177 0xb7c27689af07ca 0x22ea48bc94b08fa) (w 0x352430548bb853a 0x1bc2158af51a96 0x2d43d549319176 0x10ac14e85191a5a))))) (q (q (q (q (w 0x18b414e842b0aa2 0x113c3fc8773075e 0xdc445d8931089a 0x2f142e147f980de) (w 0x301409180ff1992 0x9ec3b985290dce 0x24c6453862c9177 0x22ec3778773125e)) (q (w 0x1bc3fc8d4f1972 0x22ee56585ca8ff3 0x14a436c88491295 0x1fe4370842b053a) (w 0xd7c2c1406f80de 0x19ca2c1c3ad06ba 0x18a23fcc70b0a6e 0x14dc33a484995f2))) (q (q (w 0x14dc2d9492f8e1a 0x10ac6a583989297 0x249c317439980de 0xe541f28c210102) (w 0x113c41689ab05be 0x1c242158399089a 0x1afa1ccc06f0dc6 0x17b24b1c6f116f6)) (q (w 0xec09080f500fa 0x2dc4b189430ada 0x1c6c18588d50c5e 0xe6422a86f11972) (w 0x1c8437186bf0856 0x1bc6ac837100de 0xdc62d186f880df 0x1ba1ccc1051a81)))) (q (q (q (w 0x331c2a3494388d2 0xa743578d510c32 0x355c30f49638d7a 0xca619487ec95f3) (w 0x29a40ab883308c1 0x1ac018809f04b2 0x4443138b0700ce 0xca403f8bff15f2)) (q (w 0x155c66e80ff0efa 0x24c4377409f8a5a 0x258c6a8809f0653 0xcf419a84550856) (w 0xf0c2078cb908a2 0x27e03789431a9e 0x354430e8d350a8d 0x27c37086d5053a))) (q (q (w 0x353c22a842b081e 0x27e4a1806f0786 0x3da19ecc930dd5 0x1c32419c125122a) (w 0x20cc5a249158a52 0x3d601d80f49067 0x34d469985710156 0x1b5414e846301fe)) (q (w 0x248c1ca8b3b1066 0x15c620783e908fe 0x494267801901f5 0x14a4373483380fa) (w 0xf0c419840e9263 0x24c466588f692c7 0xcec1f489630652 0x34d423143298662))))))) (q (q (q (q (q (q (w 0x15c419486d51066 0x11541f4842b081e 0x1144198833b1a9e 0x27c4a1806f0786) (w 0xca648985d8813f 0x15c635683630db9 0x3492489cd550db1 0x49403e80f70156)) (q (w 0x1c6c18588d50c5e 0x18ba46ac6e30d7e 0x235423181111066 0x11541f4842b081e) (w 0x1c246a789db0de2 0x1bc1e184510676 0x182a037c943013e 0x27e401829b0a52))) (q (q (w 0x16e2384cc8b0e15 0x118a419c619021a 0x201a46ac6d515be 0x250e246814d091e) (w 0x187a0aec15d0bfd 0x258e66285ff020a 0x27a48ac9150e3d 0x574357409f84f6)) (q (w 0x29ba0aec6e90daa 0x2c1e23e8af985be 0x248647282171241 0x2fa259dc55508a9) (w 0x2d165e68a1116ce 0x1c7c30385a10bcd 0x235c31745a187ea 0x1afc30688d78e36)))) (q (q (q (w 0x16a22d0c5a116cf 0x2dee08a81191a2a 0x173c65a88b31a01 0x17ba5bdc0ed16f6) (w 0xe661cc85d1022a 0x3234245829515d5 0x2c0658086be975b 0x2a3a46bc2a711ad)) (q (w 0x235c30686050616 0x118455d818d1602 0x2d145e6829503c6 0x2a3e215848b1a0e) (w 0x59426d82550569 0x16842ce4abb8fba 0x85c3ee82951576 0x116457a8bad151e))) (q (q (w 0x10ac0378b3b1a16 0x2bba2d0c45508da 0x2eb4547821711b6 0x342c22c85a108fe) (w 0x11b4215806f1676 0x2dec1cc45a188aa 0x2cec68584550b42 0x253a2d0c42b00de)) (q (w 0x253e09688db80fa 0x3082547c46d08a9 0x51426045858b0a 0x214c185882903e6) (w 0x18343058605054a 0x28445e68b0111ae 0x51622a842b0b0a 0x20a61f2849f1635))))) (q (q (q (q (w 0x51410b807f04b6 0x11544a78407092a 0x1dcc5b68c76828b 0x1164547814508fe) (w 0x1bc68585a1080e 0x51621584551676 0x18bc3138b7f0c51 0xb92508cbdf020a)) (q (w 0x96c1f28b1b093e 0x514508821700fe 0x342c2d08407129e 0x115457a806f0856) (w 0x229434741459676 0x168633f868d0d2a 0x2f7a55dcbad15f5 0x253c2c28b0111ae))) (q (q (w 0x26445bd45859576 0x2efc54785851422 0x1e3420084770b42 0x2cec0a283bd0792) (w 0x51622a806f0856 0x31722c2c3bd1291 0x16860a28d4b00de 0x2ab446bc86703a5)) (q (w 0xcc468b85a09293 0x352c2c284590676 0x5160a28af508aa 0x17722d0c1050c19) (w 0x41408a861d11b6 0x10ac59d8af691b7 0x51437185fd054e 0x284607f83f4929f)))) (q (q (q (w 0x167450888db07e9 0x116419d83310fd2 0x352c2aa85850dba 0x1a0c2fe82a7129e) (w 0x2bd403781450dc6 0x350c33d414588aa 0x16d4565868488ab 0x14b445d45858cfe)) (q (w 0x33b4160811f0fda 0xf0c207459d8b0a 0x49c2ce440f9a9e 0x3fc037842b024a) (w 0x335a2cec1450aaa 0x30a412f84ff17fe 0x236e09d89b90d12 0x236c09889b911e9))) (q (q (w 0x36c07f806f0856 0x236e2ce81450aaa 0xca63578c3b0651 0x552415c82b08c1) (w 0x20ac0cf84eb1626 0x63410a82171286 0x2ab42c28291051e 0x3fc037842b071e)) (q (w 0x5142aa80d301b6 0xca21c7c59d08c2 0xa3c10b8afb19f2 0x10ac1c7813111ea) (w 0x34c06d80ff00de 0x236c2ce81450aaa 0x9940988738851f 0x1b844be866911aa)))))) (q (q (q (q (q (w 0x236c230828f0d06 0x36c07f806f0856 0xa3e0a2855501a6 0x16fa194c4630da9) (w 0x6340e981eb11ee 0xfa421585850522 0x1184556832908c2 0xfa4207813111b6)) (q (w 0x3fc037842b051e 0x5142aa80d301b6 0x25f4610428f8b3a 0x36c069828f0d2a) (w 0x16d2069c14500de 0x97a147cacb044e 0x16d4614832983fe 0x10ac147861511ce))) (q (q (w 0x1a3418585550d0a 0x185467e85b4851f 0xa3c2cc81110246 0x5142aa867f0d0a) (w 0x2b2c2d6428f80de 0x239c1858d1c871f 0x172c29685b2881f 0x1ebc1c7840f09d7)) (q (w 0x2bc4215838f8fda 0x5142aa80d3051e 0x1fc21a8b6c881f 0x85c0b2825b0cae) (w 0x103e147840f086b 0x1b922ccc1611645 0x1f1c5b18ac10a8e 0xaac14a842b0b32)))) (q (q (q (w 0x103c0ff89b9055a 0x34c1478af10aaa 0x33ac372440f828a 0xaac156859902aa) (w 0x103c3be81ff1372 0x1554069828f15e2 0x10d460d428f828a 0xa3e147806f0d06)) (q (w 0x103e21585550b09 0x30843f683b51175 0x33b403e8295023e 0x47e05c80f715d6) (w 0x7ac10b8d3917c5 0x1abc37485bf071e 0x20a44544585955a 0x118c1f48c4700fe))) (q (q (w 0x11842c2838f042e 0x10ac2078555023e 0xa3c069814500de 0xe3e5e28c28823f) (w 0x80610082031565 0x1a24559827518f1 0x2a9c13f440f97fe 0xf2c22883350676)) (q (w 0x103c0a4802d01c2 0x2ac3448bff0402 0x14b414a86611472 0xe3c30a88f50a8e) (w 0x47c069842b0d26 0x1a1434a867f0d1a 0x80603781450aaa 0x118a196c52d0659))))) (q (q (q (q (w 0x1c0c20983470b06 0xc2c51c80b3065a 0x1ebc3e780391a3a 0x11843f6850907a2) (w 0xa3c2aa811f044e 0x2ce610842b028a 0x2d24101818500c1 0xab414981550032)) (q (w 0x25c406b82ab01be 0x51405982170fb2 0x2ce100811f01a6 0xa5467685470c39) (w 0x1a0c3708c1b12e2 0x2cc37185550daa 0x1852059c06f0856 0x37e34281111a8e))) (q (q (w 0x89c07b807d0b5d 0x8062aa87ec823f 0x2cc2aa80b9023d 0x1f3a08fc14501a6) (w 0x37c100811f0222 0x514059806f0aaa 0x1df40c28822823f 0x5546768b4902fe)) (q (w 0x35c15582ad0526 0x47c10b87d912e2 0x155405980d301be 0x1dcc059c06f028a) (w 0x34c05e868081a7 0x2cc037814518ba 0x37e490877281a7 0x1bc0698c5d08fe)))) (q (q (q (w 0x2ce059847f0f1a 0x34e36c85290dc1 0x26aa08fc0b91049 0xa3e226844f16e2) (w 0x168c1ca8ca71149 0x19fc34686950d1e 0x1694627432d8856 0x10543a184dc871f)) (q (w 0x18f437b87190e2a 0xe3c61085a30d42 0x1234287882d05d2 0x26e21c7c3950856) (w 0x20b44d7816112ba 0xe541c787af06e2 0x10ac21a84691356 0x2522207c44f089a))) (q (q (w 0x2d245dd81851046 0x11841498155031a 0x2f415582ad01b6 0xf941c7808112e2) (w 0x20b414782df0a1e 0x36e207848d16e2 0x36c2078af91059 0xe5421587af06e2)) (q (w 0xa3e22680db1246 0xa3c472858912e1 0x2cc196855701b6 0x2ba206dc06f028a) (w 0x301c261428f81ae 0x1bc2196c6bf0d6e 0x25c460d433d867a 0x1b6c371842b170e)))))))))) (q (q (q (q (q (w 0x2bda1b8c6830dba 0x36c1b8438f852a 0x1a3206dc0b300de 0xdc6215867f0b46) (w 0x1e3449183951372 0x1bc0a280db08fe 0x16244728772881f 0x103c06f443588fe)) (q (w 0x248c1ca8371086a 0x1bc06d847f0f1a 0xdc6215838e81bf 0xe40f6885b0cd1) (w 0x26e430e864f1242 0x11fc3c683710b1e 0xdc636c86dd0dc6 0x12ac1b889770da9))) (q (q (w 0x1b6c36e86e10db2 0x37c35686e30d06 0x36c059814500de 0x85c14789708167) (w 0x2cc65c8c5c81b7 0x11f462e40df80de 0xa3e03780b30646 0x2a0a1b8c9170165)) (q (w 0xa94151819902b2 0x308c26e81d303aa 0x7b41b8868b075e 0xba461485550d1e) (w 0x10ac2278b71105a 0x1a2405984bf028a 0x1a4c33e86870c66 0xa3c03784610d2a)))) (q (q (q (w 0x24054406f81be 0x2e9406d850f15f6 0xab4548829316e6 0x26e406b82ab01ba) (w 0x222416b846d15e2 0x11342278555168e 0x2605981a7028a 0x36e19d83310fd1)) (q (w 0x37e1de83c311f5 0x353c65c80db08a2 0x2603780b30012 0x11f44a18b0719ed) (w 0x170c086862481b7 0x155406d877282b3 0x32aa004c0b30012 0x51400480db937e))) (q (q (w 0x345a004c06f0166 0x37c228833b0662 0x2465c8d4f00de 0x56c33a40098166) (w 0x43c565406f8e1a 0x17bc08c85ac8167 0x181c08d86ea81bf 0x1bbc088862c821f)) (q (w 0x19ac0888612828b 0xa3e185899282b7 0x1c8a06fcd2701bd 0x19e219dc52d0a66) (w 0xcec33b83718a4e 0x20b45b885b0871f 0xf0e0558418875f 0x1182207c17f1561))))) (q (q (q (q (w 0x10dc4a3443583ba 0x77c23044ab8616 0x137618787a48987 0x160e0f68bf90ec5) (w 0x5522c2c02501c5 0xd122c7c1f703f6 0x111c1d7459985b2 0x15f22cec701075f)) (q (w 0x2b2a2d1c3f707f6 0x9743a045a58862 0x193e12f84608c7b 0xaf41fa868183c6) (w 0xcec64686768e1b 0x155438e47398716 0x1d0a3f4c1f50e87 0x2d7c3a1c65b03da))) (q (q (w 0x19dc04087e90b92 0x17a23f4c38b0676 0x3fc09688298e96 0x1ce639187e90e72) (w 0x1fa630482a70e49 0x5fc2c387e30905 0x29a412d888b16ea 0x20fc591458782ca)) (q (w 0x164c23081650fc7 0x1c3c39185e904de 0x18ac19d8677021a 0x7145c4482b8e72) (w 0x9d4558820f034a 0x5945348b2304e6 0xcec33b807f0e02 0x196a107c38b0e1e)))) (q (q (w 0x4cc3f4820f154a 0x18ac631810d1056 0x2b432e47e98e72 0x4cc03f8609100a) (w 0xcec33b838b021a 0x201634887390c56 0x434445c78f0e49 0x9bc34887390c56)) (q (w 0x1fa440287230bd2 0x20ac63147e998c6 0x2fd431e871c900b 0x101c50082df0aaa) (w 0x4343f4880500fe 0x19dc1c5870f18c6 0x18f639c862b0676 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312459644815663473045342135771150),(1,16949685320931284596141119062757670946),(4,1094496220117393614),(54,2312442300960211771139970346336296),(55,8855473083357954695207),(79,126454306676795),(89,436899746691670033),(99,986391685037899935),(105,15436824666),(109,1094503914618151069),(111,86871888756769),(121,716158662683574417),(122,720663361889681553),(128,711654513233231905),(129,1008923976758140986),(132,8855504637700055998634),(135,1080987066341130273),(137,15436873824),(143,968376734893449369),(151,1013428125940572305),(161,981871590654828571),(162,123155906494497),(163,14905419600110310195234),(172,1035914785378320417),(173,1008906382692761633),(174,579423646275164631315526680635),(180,126455515504777),(181,1035927981665935533),(183,3947959048583220944913),(197,70124486732194071539032209),(199,1753174),(202,11745468561),(203,262473513392659557448776220706),(204,1342130966965354539),(208,8892389092256384262289),(215,579421832443623279609919258655),(218,2312459644815663563120083932143647),(219,9135411188751258165245873797788206449078548275226),(225,1067478468093370536),(229,16108069005),(244,113811266068650),(256,16174727264),(258,594274089419844137426158207116),(262,517946946456313882),(263,1089973925906161778),(269,8929066404873313271962),(270,8929260061856581927062),(273,100617126535337),(275,10671595665),(276,68725651185696),(278,20771621605574722358532351492748804162),(281,116560246309013),(282,1103507265045233832),(289,73751338014049648795418772),(291,270248416926498842),(294,6936818046562217615533),(295,102266997989527),(298,103916131229862),(303,127005875372207),(304,1058472919918108847),(312,36269877760486248263516184),(319,72845455256526777952116878),(327,65289927034740444693749839),(335,132506923425967),(340,2515266397298923014271456770277404),(344,129204428857489),(345,131957033410728),(352,12215115830),(357,14794739153262386675778),(383,53198934889711963091353740),(384,1094502817254269082),(386,1094503917570736158),(390,32040223987483365108965448),(392,1085496716705767594),(394,1058469622188712090),(401,15772434607),(403,914292853273387022),(404,1085494516071653521),(406,8855491110949664440362),(413,1982519),(414,1080992568462647392),(415,8966135536155247419546),(418,481935193277063238),(432,129208053096635),(440,12214755382),(445,132505581248713),(446,1026937277300465809),(451,1085492868750647441),(453,1982678),(455,1982646),(460,86871888822305),(471,73148535509391543813988509),(472,526974488891007008),(473,123705729720470),(474,563016480049299488),(479,1103511116020621519),(481,85218258731082),(487,73752592532275843088703636),(489,29319845736439718850330655),(490,3579060207453001220110),(505,123155503587415),(506,62126433886240),(511,2434136767347830231678982132613144),(517,1026944424662892697),(519,8929057396574412701810),(529,990912328639266973),(538,96768432914478),(554,15436529788),(555,508960090112655377),(560,1425454),(572,563012079787958289),(573,194621209362531),(575,15705358563),(576,16242229475),(577,16242262243),(578,8855495615104014434446),(579,297137347494716228791800496162),(580,1094495120404119727),(581,100065759166496),(588,126456119378017),(589,1094498968896454834),(597,4612167953620597694493),(598,132505849684113),(599,563016477834666016),(600,7301967073867089713559838392778792),(601,13282196222757367775272),(604,1080992019110232231),(605,128108541313192),(606,131957033337000),(608,563012083009732682),(609,96768164479022),(621,102816284008621),(622,8523382168583667310797),(623,32988503203857),(627,8855504637145870639246),(628,131957302050988),(629,12214992912),(630,131957301805228),(632,563012083009781840),(636,1058466322915647630),(638,6862625694617493258272),(639,132503433502889),(654,8966104026902922125513),(656,2434178864865468816020628893401122),(658,133605830852786),(669,14352107383980324208694),(671,4612194984015260246045),(674,72543814313632103021019278),(675,37783396411922744837668895),(676,4464621025927287406624),(677,68727597342752),(678,563012079788089376),(684,15089887040847405711394),(685,14315123789751604543522),(686,544997680473178137),(687,4611951761045194137642),(688,14794739135668052885538),(689,129206173704365),(690,113811198918822),(691,355810211904405535),(692,5608319137604343955480),(693,3186987),(694,508960090381475872),(695,968374535870169230),(696,8855419053355559501905),(697,113811198918825),(698,1080990919330029743),(699,14757935753601934344246),(700,14905509706191610757174),(701,14942313105852063088706),(702,15052993570294320398402),(703,114363102478481),(704,851243555451494426),(705,4169319975268645077023),(706,8117288054694580748433),(707,599232802892764369244948463766),(708,16443482301),(709,73446855664506345412321311),(711,1026919682966675601),(713,30789479948305),(714,133056746512539),(715,1094503916765667511),(716,896275155826376783),(717,120410483581087),(718,73148535495878545505493106),(719,15053083658781287170102),(720,85770228736031),(721,123314123386405014953541657),(722,4612122917624323768337),(723,68723436552224),(727,123155504037921),(728,8929264583050610270409),(733,14362476560),(736,1008924524702572577),(749,8670996659618042208458),(760,133055538471123),(765,126458199769116),(776,1013423729169260689),(795,563016481593065531),(796,539769061058762446553242501160),(798,133056007635058),(803,1089992070801309908),(805,972895731106570441),(806,19940732384038548716911702532657004598),(807,127005875372078),(808,1080990919330308294),(809,517964540790104138),(810,1058460275534569670),(811,1094477526137757862),(812,481935193277063182),(814,6752183903911109984282),(815,113813011087515),(819,15436791990),(832,127005874331694),(857,927840490828922958),(864,14631485530),(865,8117414155484147163281),(866,544997684231667760),(867,117659825176744),(868,16242229462),(870,131956832125040),(872,72544183090835353116205070),(882,1008905284121591904),(900,15705358442),(902,1040432126820319264),(903,1982694),(916,1094495120471548102),(917,8264925050529462878257),(918,563003285104230429),(919,508960089509019718),(920,125359158403281),(921,113813011112078),(922,1026942225773822109),(923,216198623455862801),(924,133056007757938),(925,1035951069798907993),(926,1080987066072694873),(927,932357836364963985),(928,62126165327889),(929,1089994816559661105),(930,8264979067335235330075),(931,1094503917638443206),(932,1026940026482163865),(933,66523674968089),(934,8855148803293056737310),(935,114363102486726),(936,837748703581560864),(937,8855477612254001168582),(938,8523422700980246069390),(939,8412692695292820635790),(940,584376615431939793531317059724),(941,1026937277166215368),(942,1035945575932575886),(943,1058448728514674830),(944,1094477526137757846),(945,62126165450784),(946,8855419025868775497821),(947,1080949679992578107),(948,8043483027161217433632),(949,1884374),(950,129206576603281),(951,1491031),(952,1753270),(953,1884342),(954,8855198355534348337206),(955,120960977551503),(956,120960977592518),(957,481917598943272974),(958,123155906691105),(959,1013423728900579470),(960,1013397337400287374),(961,6862900432884312965150),(962,133605830893746),(963,62125561430054),(964,118211527385238),(965,129758144102575),(966,133605831188693),(967,68723436617760),(968,1044962122311065775),(969,1013428124329910414),(970,968361891486449817),(971,1080993118353596618),(972,995357646566055968),(973,932341340871843994),(974,14315123789751940145186),(975,86322065391674),(976,62871558931740610635374734),(977,8412728729038447321295),(978,1040449725382910154),(979,1008893737302753358),(980,1026944424327389391),(981,9003105598132460150810),(982,1753212),(983,13825917006),(984,43433863757841),(985,66524480462880),(986,12214829143),(987,1040432131183337622),(988,1008923976489705526),(989,123157516910649),(990,15034138720),(991,113810192195741),(992,113812004143263),(993,932341891634380959),(994,1040449725382910150),(995,98967590600828),(996,14362820666),(997,14362591262),(998,123709622239385),(999,12215107614),(1000,96218677297307),(1001,120960977592474),(1002,96218006151322),(1003,133606032556210),(1004,16309330098),(1005,103366643826843),(1006,12617998514),(1007,102816283836559),(1008,102816283885727),(1009,96218407960608),(1010,96217939001494),(1011,102816082550934),(1013,932341340804694166),(1014,15033876576),(1015,1094504467595583658),(1016,1094503917571162290),(1017,1040449725382910094),(1018,13960339654),(1019,120960977617103),(1020,128658296979562),(1021,1040432130981970062),(1022,1040443126635159694),(1023,7896143326083057901743),(1024,10469482555),(1025,1035930179346415677),(1027,8560329705972183711912),(1028,102816149790879),(1029,113812004274351),(1030,8892375592454766067885),(1031,15436333086),(1032,8486340030308973068315),(1033,133605831123122),(1034,1085492868750647503),(1035,123159933321309),(1036,129206173802669),(1037,131957301846188),(1038,1080987070167130256),(1039,68723235094557),(1040,4612167936026263920666),(1041,792727553399988360),(1042,968361341596418201),(1043,12416630957),(1044,8928908745346887581728),(1046,1026944424931295389),(1047,102816753819802),(1048,563009333223710749),(1049,927828394321231905),(1050,86869271273502),(1051,563013731203112989),(1052,563012083009683516),(1053,1008927826727501980),(1054,11878760480),(1055,11878727712),(1056,10201014327),(1057,837765196256469035),(1058,990912328639144095),(1059,1085485721589465289),(1060,8855491084563197567006),(1061,15772434587),(1062,1058466322848465038),(1063,8670879535235095822396),(1064,15772434575),(1065,66524144861216),(1066,32439351377949),(1067,1058448728581857422),(1068,130299711848496),(1069,463901001410535438),(1070,103915594293390),(1071,96218677321870),(1072,96218408771726),(1073,1058466323049865370),(1074,131953073455153),(1075,131951059410991),(1076,120960977551519),(1077,1094495670428688589),(1078,73450656270314461604733078),(1079,972895730905194646),(1080,1013428127551529110),(1081,1094495120404332698),(1082,563012083009585200),(1083,73148092607368896418406554),(1084,1040449725315760270),(1085,1085496717980573866),(1086,13960339611),(1087,8412728729038447386839),(1088,8412710711340798935190),(1089,968388282987135177),(1090,111612242813070),(1091,1080963428250878096),(1092,1026944424662982860),(1093,1089933785946325024),(1094,120410617782426),(1095,1026942225236975816),(1096,1026944424931451080),(1097,14765744338),(1098,133605428519127),(1099,1089973376687325334),(1100,544997684567400496),(1101,129204361674911),(1102,124801818386506),(1103,1085491219147604166),(1104,126456253759655),(1105,1035928531555958934),(1106,4612194984015730270287),(1107,8965680623108684734495),(1108,1094477526070509718),(1109,123159664853081),(1110,1094477526070542490),(1111,508950193568473105),(1112,544757696257672149703024877708),(1113,123705729695889),(1114,119311374598343),(1115,113812742299790),(1116,1094495120471548054),(1118,1094498968963555482),(1119,32438814507037),(1120,1058466322915647686),(1121,1080957378722119729),(1122,8080583716078418067488),(1123,1094498968359362743),(1124,562999985160208415),(1125,2535600812172468987102535841210397),(1126,127007620407462),(1127,32439150051353),(1128,1982551),(1129,109412682498185),(1131,1080943078560579598),(1132,481939042305957930),(1134,1044962121573064870),(1135,4612167956919938048026),(1136,109963579097225),(1137,788217356233130129),(1138,1099011914909311159),(1139,436892599530545169),(1140,1085468127255675049),(1141,360331405865246737),(1142,7453250304037310570638),(1143,1094503914618151066),(1144,1085494518957400233),(1145,544988886527975456),(1147,563003285842886688),(1148,126455716888743),(1149,8486475169637500305608),(1150,563003285641101341),(1151,129207784521915),(1152,824246703410585742),(1153,66498742218954119836795020),(1154,113810125045910),(1155,53330340937753),(1156,114905475416096),(1157,8301998703555919470743),(1158,87421510336545),(1159,990912325283471514),(1160,562999985160208413),(1161,126458468417626),(1162,16108011632),(1164,1080981022584717456),(1165,563003285842821152),(1166,119303521927200),(1167,73450729886136926427529384),(1169,133605831114962),(1170,8966176092744169717970),(1171,414381199000559647),(1172,563003285842837578),(1173,65289927075298683755561039),(1174,8929260079450915717270),(1175,131956831862896),(1176,126458870571104),(1177,119854821285981),(1178,129207784669403),(1179,129207784571087),(1180,8560329705974331457736),(1181,3948013091778883608607),(1182,562999985160142879),(1183,1085496717980852429),(1184,360331405596811281),(1186,120410617757883),(1187,414381198463688733),(1188,8855364983774905753642),(1189,100065222647824),(1190,15839617250),(1192,121502545084448),(1193,1040450275608510671),(1194,10738720918),(1195,66524480274457),(1196,109406776320014),(1197,53330005327897),(1198,1026924631440031901),(1199,65288746528717261354746001),(1200,15089999657227509891106),(1201,123155906789409),(1202,123709353738286),(1203,990879889623326868),(1204,4612167953620597465117),(1205,134702725243058),(1206,8375384821547146109007),(1207,73448811145479500027363354),(1208,133603280773303),(1209,68727262117917),(1210,1008926171352203296),(1212,1026942225304133832),(1213,4612231017211802509404),(1214,1094478076094898330),(1215,8966198612941531087050),(1216,8855495625552529318092),(1217,8929264587446643253417),(1218,120407261962385),(1219,6973711533059362496566),(1220,101713214439453),(1221,118207567044691),(1222,562999986703556637),(1223,120960977158287),(1224,972895731106177177),(1225,7969961796231957798986),(1226,563016481593196636),(1227,118761684885575),(1228,8929206035155875692742),(1229,1085494518957662409),(1230,8966203116541158547657),(1231,8412683683694915084441),(1232,1094504467595583690),(1233,972895730301067417),(1234,1085496717980950733),(1235,120960977551517),(1236,129207382007965),(1238,1094495120404332701),(1239,127008761258150),(1240,508960090113040416),(1241,12415631392),(1242,16443408573),(1243,1089973926376063130),(1244,103366643802269),(1245,129205234262173),(1246,73753441105024531137265723),(1248,1044962122311327951),(1249,113813011087505),(1250,127008023118031),(1251,8523364149779661291552),(1252,87971601817742),(1253,103916131229846),(1254,8412701696994047139994),(1255,1058472920455176334),(1256,120960977600719),(1257,8929305122594753274063),(1258,563016481593065532),(1259,15089945614031377539106),(1260,544965794635972625),(1261,1026942225639629000),(1262,13893156945),(1263,111611168940177),(1264,113812742340767),(1265,73451135912689123112706255),(1266,118211460325577),(1267,133605830336563),(1268,100067437764751),(1269,114905475383328),(1270,120410416423054),(1271,131957033476273),(1272,128100688592944),(1273,73451099037217024275710150),(1274,1103513866007642316),(1275,126456119107681),(1276,837769594638147638),(1277,13893165238),(1278,103366643802266),(1279,4612231007314720849945),(1280,1013428126947156118),(1281,14905419600110645796898),(1282,12215058489),(1283,4464621025927287398432),(1284,32988570312733),(1285,6715330998190666883126),(1286,436899197002973213),(1287,1094503917571096746),(1289,62126433763345),(1290,129205167079578),(1291,851283146058317978),(1292,102816485294234),(1293,819754099772031030),(1294,1094503917571219669),(1295,1085463728873414798),(1296,562982392168710161),(1297,563003283695067153),(1298,113813011087535),(1299,119861331804371),(1300,1035927981598785678),(1301,12214255646),(1302,1013397337870123150),(1303,1013412731167154318),(1304,436897547668422673),(1305,62871485144761566481203340),(1306,1040428282691272873),(1307,8634058113479888273455),(1308,481935743771074586),(1309,8523422699330979070151),(1310,486447590205251631),(1311,91812442529806),(1312,8412701705241055846598),(1313,1067482319471370445),(1314,62129386938385),(1315,8670879535234290417712),(1316,121509928083611),(1317,481939041164943407),(1318,8523287566047081267248),(1319,103915862720668),(1320,103915862761628),(1321,8412701700842472407194),(1322,8412701699742960402574),(1323,1094498968359354550),(1324,1035927981598662798),(1325,1035946125889749142),(1326,1094498968963571890),(1327,120410416078998),(1328,8966135553749580988598),(1329,1089973926376104090),(1330,563012079787966481),(1331,968374536943952026),(1332,1040432681274695830),(1333,127558851551271),(1334,968388282986971311),(1335,1040455772025569454),(1336,32438814482449),(1337,8265082711149895884847),(1338,111607611670570),(1339,8855495622802609111210),(1340,1040455773166624934),(1341,25841341964302),(1342,8523422700980582056135),(1343,8523413693780991590574),(1344,8855274904080005603375),(1345,11031603344631304355874),(1346,8117414163180929892500),(1347,125908511481958),(1348,1049465171444301974),(1349,97315168149536),(1350,508939196640264221),(1352,8855495625550381531290),(1353,1040450275608436886),(1354,62125561430030),(1355,118210788769881),(1356,1026941125456511118),(1357,1089991520709894331),(1358,6789226060323517489194),(1359,133055739773139),(1360,8486511180284925698087),(1361,98410317701162),(1362,32988503212049),(1364,126458401571015),(1365,129207784546474),(1366,927828394320977935),(1367,508963937799503889),(1368,1089970077414260850),(1370,554644290319046350903282720827),(1371,96768768688283),(1372,103366643761311),(1374,436899197137412125),(1375,133055739805907),(1376,6973711525362110013470),(1377,4612194984014454849553),(1378,4612194984015260254237),(1379,563012083009675293),(1380,4612231017210728382493),(1381,436899746691678225),(1382,1040455773099507878),(1383,1094503917571063974),(1384,1094503917638443174),(1385,100615985537177),(1386,101716571013289),(1387,121510666354899),(1388,842269349196808334),(1389,1080977169931051089),(1390,119857237205085),(1391,981868288160776281),(1392,8265123232005697019962),(1393,563013731606028348),(1394,968376736504078478),(1395,4543804501660713809402361021595788),(1396,102816284008602),(1398,436892599262240785),(1401,70727990181595180136005662),(1402,121510666248348),(1405,7969961829223346978968),(1406,102816149790865),(1407,1026944424327389329),(1409,12416573609),(1410,4169401059855294529565),(1412,990912328639144093),(1413,981871586695684126),(1414,1094503917571219657),(1415,8523233530552564129959),(1416,6863017556719449718934),(1418,72544072590563283458965672),(1419,8892398125847945208020),(1420,1053910488633172043),(1421,1094498966547349654),(1422,132501755133982),(1423,1040455772025569327),(1424,8265069139324829949967),(1425,11812593830),(1426,100616052662425),(1427,1058472916629209118),(1428,129204831371294),(1429,129203220455454),(1430,128104850071694),(1431,1008921775722152029),(1432,8855364996965891448886),(1433,270248416590946333),(1434,562982392370028573),(1435,65288783476248604570755208),(1436,7600878300365559554063),(1438,68725987016733),(1439,66526963531801),(1440,73450914556265487358607560),(1441,8670996655768945770638),(1444,8966171564952333508777),(1445,1035945575932321934),(1446,11812593819),(1447,1080990919329906854),(1448,13960339627),(1449,96218006151325),(1450,355810761995763743),(1451,824246703410593945),(1452,1013428124397068441),(1453,120960977592479),(1454,8265069165717538734161),(1455,1013406134097330321),(1456,8855477611151603654824),(1457,98967590600824),(1458,1058472370632253582),(1459,70729761217668686409334875),(1460,539796867865386212505317269533),(1461,968375087236792473),(1462,1094498966815842487),(1463,1099011915513651410),(1464,8412728729038313152669),(1465,124806650757288),(1466,8412557571359201657000),(1467,981870489063325789),(1468,111613048217770),(1470,1099011914909573335),(1472,129207314825403),(1473,842273747780321437),(1474,1094478076094898346),(1477,5829680092879352365086),(1478,6899883993028306501675),(1479,130299712045104),(1480,7932924197298468274200),(1481,70730646769417284110114830),(1482,8855148803289835233310),(1483,563016481123041337),(1484,1040432681274720431),(1485,69823878640316744065187990),(1486,1094501713648107550),(1487,1040418382992457758),(1488,4612231017211802509372),(1489,8523364137141049614495),(1490,8375664084311025746090),(1491,133605361377451),(1492,981870484633411611),(1493,216198623187427345),(1495,486447588594638895),(1496,3948017612972643278879),(1497,711654509138894875),(1498,3947868970543292342289),(1499,8966144560948835467414),(1500,1094495120404390089),(1501,1080965627274182828),(1502,1035914785915191329),(1503,1099011913835569335),(1504,15369650290),(1505,981863890114289680),(1506,968374535937319057),(1507,6936696433977169379421),(1508,87971601760401),(1509,824246703410585745),(1510,131951865233469),(1511,122408351372412926619615298),(1512,1753191),(1513,3948040130970779901981),(1514,819741997626818590),(1515,66526426562592),(1516,1080993118353318063),(1517,114363102445713),(1518,7600896313666168029216),(1519,12215091228),(1520,123315045737123898500644930),(1522,2535548817784198423396314847182882),(1523,8928926761944420720733),(1525,6863008500583537827867),(1526,66498483964537087903039633),(1527,584374197137547170308611612812),(1528,66498779112442267255906444),(1529,66196547657538609962229900),(1531,1053944579064004651),(1533,2914833288017047978015),(1534,16242032718),(1535,1094492919233421465),(1536,7674566196924947480712),(1537,85771571437601),(1539,8855491110951476633678),(1540,62266653421680964301078556),(1541,65289853400915678606860424),(1542,14362787964),(1543,927827291655487521),(1544,1053962166686457949),(1545,7969817691493806317718),(1546,1026919682966642856),(1547,15436529779),(1548,1053944575439527979),(1549,14631223386),(1550,8855477611151536537768),(1551,8855491099955487432747),(1552,1491068),(1553,7600896314764337471503),(1554,128658296430698),(1555,9664126992),(1556,12483739706),(1557,14362984526),(1558,10604044318),(1559,1080947480969617441),(1560,86871619936289),(1561,16107044919),(1562,16107618416),(1563,126456052252696),(1564,1080962878159519856),(1566,837753100084912186),(1567,7600743184683043094560),(1568,1094503917571096749),(1569,83571206004825),(1570,85769960824925),(1571,7600743184683043086368),(1572,8855364980473217122336),(1573,14362574876),(1574,16107880560),(1576,8966153572544257908890),(1577,37783396411922744770560031),(1578,8154384211972057055372),(1579,8523418197380820164758),(1580,981886981669904411),(1581,1008927827197329617),(1582,15436562490),(1583,4908937406033245095285073406222536),(1584,9664618512),(1586,837756402579472434),(1587,1053944575707963435),(1588,129206509420689),(1589,16107069552),(1590,131956831314032),(1591,133057014972528),(1592,1040450275608486038),(1593,69823878775441777262977166),(1594,806213056735731741),(1595,65289927187904618030137497),(1597,1040455771018895529),(1598,117658348314654),(1599,8855401009271242760281),(1600,7896044216647773003834),(1602,129206576603295),(1603,8523422700980246143126),(1604,1094495120403980438),(1606,118209782218911),(1607,927820696128970767),(1608,8043483056850581823504),(1610,594281947880267333963476230187),(1611,819738703454232608),(1612,8043492068451037167649),(1613,8929233057849191170108),(1614,1058472370632253615),(1615,72543592520305420429623328),(1616,1094495670428688586),(1617,3947959048583220944927),(1618,68010010282037533673226393),(1620,12683968544),(1622,1089973372794585149),(1623,1026941125121343645),(1624,1966177),(1625,87421510402193),(1627,945838393240854617),(1629,544961395582771217),(1630,11745411121),(1631,544997682687901728),(1632,96218677207089),(1633,56825306493165181198278796),(1635,1008919576832491553),(1636,1035914782559707169),(1638,62871558931738411075223692),(1639,837735508972265504),(1640,70729023419943536560660506),(1641,1035930730914726042),(1642,824246153520562329),(1643,8892357563210970554536),(1644,842260002139545633),(1645,126458467917914),(1646,563016480049291296),(1647,4612231007314721071136),(1648,65893319920804791843029009),(1649,32438411829274),(1650,132506923425937),(1651,8892357580805170086086),(1652,126458200187035),(1654,1094492919501873311),(1655,68917073739273562312286415),(1656,8966158070098450620623),(1657,8302012232500166361208),(1658,68722698223645),(1661,85772108693537),(1662,968370137823649937),(1663,133605428519125),(1665,819738703454011421),(1666,1080947483117223969),(1667,100065759068192),(1668,601708682971479263127449272524),(1670,1035930730847658126),(1671,972895731106586825),(1672,123709756268689),(1673,1094503916833038551),(1676,65289816399338940839149704),(1677,837755302798901281),(1678,15704965226),(1679,70729023050632425472737306),(1680,8633778854012597428250),(1681,70728875764892618084179994),(1683,85771570913311),(1684,69520097636323618739052558),(1685,15436726350),(1687,1008926173902356513),(1691,1053965468711075873),(1692,698116772289273935),(1693,508965585724760078),(1694,981870490875019297),(1695,981871590655082529),(1702,481928594797748241),(1705,126456052301854),(1708,1884284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c740f181ed0c9d 0xcec33b870f0aaa 0x201605e80e68fd3 0x2e6c63b80270b3a) (w 0x169c12e82950d22 0x1fc20382bf057a 0xe2c31e81370e4a 0x1c0419d86770e1e)) (q (w 0x83c44b482b8fd2 0x19dc03f870f02ca 0x26ea107c38b0676 0x2d3c5ba8483055a) (w 0x182451f825b112e 0x196c01c882b020a 0x155435d87e9041e 0x101c500895f05c2))) (q (q (w 0x1c3c380813700fe 0x18ac19d86770716 0x1d0a107c63d0e72 0xcec33b870f02ca) (w 0x1ce4315810b057e 0x1c8c10785e904de 0xa5440286908e87 0xbc39282bb0f1e)) (q (w 0x4d42ce84751112 0x42c31e870f0e02 0x17a413787390c56 0x1676391838b041e) (w 0x18ac085881f0e49 0x1824391826f0e72 0x167610785e90b3a 0x1d8c3f4cb2308c1)))) (q (q (q (w 0x155438e859d00b2 0x1ce4315810b0c7a 0x1c8c10785e904de 0x78c26140598e86) (w 0x1c742cec2bf0ec6 0x1ce4315810b0aaa 0x1c8c10785e904de 0x1aea02cc0590e86)) (q (w 0x83e01880390fe6 0x13d231ec4310e49 0xcae1b484650656 0x15f413589610e49) (w 0x1bfc195876307ea 0x16437686410d4a 0x4445eb87228657 0x1ce602c86ed0c56))) (q (q (w 0x11923a1c0390691 0x20a23f9c35d085e 0x29a45d1807f1862 0x1c8c1c580590dda) (w 0x1c3c0b281db03c6 0xafa402c33b0cee 0x19dc040807f1862 0x20ae02c86ed0676)) (q (w 0x7dc2e48123057d 0x96c0bf822f1562 0x78c402825d1056 0xe2c02c86ed03b6) (w 0xcec33b870f02ca 0x103e0df840e900b 0x161c445c88b0d21 0x96412e870104ea))))) (q (q (q (q (w 0xcec33b870f02ca 0x2ac40cd888a8b0f 0x8bc12e88050b0e 0x1c3c0b2825904b6) (w 0x17222c3c33b0cee 0x444091862b0082 0x8bc20781df0b0e 0x164376825904b6)) (q (w 0xcec33b870f02ca 0x78c3a54041900a 0x2c8c2f48c31081f 0x594020808100fe) (w 0x19dc387838b0e46 0x10602c86ed0676 0x1c740f6873908cd 0x18ac03d85e88b0f))) (q (q (w 0xcec33b81110242 0xe2a402c0590dda 0xcec33b862b0102 0x7460b881d09117) (w 0x161a45dc8d10d9d 0x1bb42c3c35b0706 0x1aec076880500b2 0x222c020865b0072)) (q (w 0x2354107870e91ab 0x22ec44580410cb6 0xb842c38356841f 0x196c02c86ed007e) (w 0x201445d80ed0082 0xfdc32645879116 0xc941fe83fb0c9b 0xc961a3846708ca)))) (q (q (q (w 0x280a326c3fd0c99 0x2cfc415808d0456 0x196c320857904de 0xd7c1ae864d0082) (w 0x20141078079064a 0x17a424a85870d76 0x22ec1e8867700fe 0x1a9419d80590dda)) (q (w 0x9bc391422b8dfe 0x8ac2bd83b7011a 0xd7c1ae864d08c6 0x12542c386bb064a) (w 0x16437686a50dfe 0x22ec03f85e907a2 0x1e4107833b0cee 0x1c92107c70f100a))) (q (q (w 0x119c231836d179e 0x16437686a50e72 0x5c4112814701da 0x6c4320859303aa) (w 0x1bfc26f81eb0e6e 0x196c10785c90066 0x83e44588050082 0xcec33b81b11539)) (q (w 0x8ae10780410cb6 0x1c0438787550715 0x119c3764325841e 0x2f841da436d80b2) (w 0x9a428f84b08b0f 0x2f845e785590b22 0x1c3c39184950e4a 0x1bb432086a50dfe)))))) (q (q (q (q (q (w 0x7940f384ef00b2 0xd7c23180410cb6 0x164376836d0d76 0x2584136872284d3) (w 0xafc15e86410dfe 0x1a9437f872517c2 0x1aec1af80590dda 0x9a402c86ed06da)) (q (w 0x9a602c86ed08c6 0x12c602c84630dd9 0x1d24187863d0dbd 0xb8413783e50bd2) (w 0x1c041c587230f4a 0xd6c10780590dda 0xafc258826906da 0xfc2e444b18e1e))) (q (q (w 0x9a425881eb064a 0x1c3a134c0410cb6 0xfa410783e505c2 0xc9613488d10d9e) (w 0xe6c36f8431051d 0x139427182d70e2e 0xf8c02c86ed0e02 0x32b42c3428f841e)) (q (w 0x87c13985591736 0x1a9437f87011562 0x1bb419d86770c82 0x1542258c20f00b2) (w 0x73414a82ad17ce 0x127444b819f004e 0xcec33b828f0a0e 0x7ac2e483250d76)))) (q (q (q (w 0xf9416f853d0cb6 0x1bb439c81e30e46 0xfa4107804100b2 0x9a446886cf0e1e) (w 0x12dc13a818a839b 0x12c4392418b82c6 0x62c1fc81e503ce 0x1bb439183fd0bd2)) (q (w 0x196c0f585c900b2 0x9a439c81e30082 0xa3e19d86770e1e 0x73614781cd0e49) (w 0x83c1f282d90e85 0x196c46886cf07d2 0xd6c147c62b0082 0x73413483250d76))) (q (q (w 0x9bc0f582b8839b 0x209409385e90b92 0x1104062860901ee 0xa7466f83b50dbe) (w 0x10432d80590dda 0x1a4439181cd041e 0x49c07b42698e4a 0xed439140b98172)) (q (w 0x16437682a70882 0x17a43a58722864b 0x2e42e481eb023e 0x9a439283250c12) (w 0x10432d820f039a 0x281c39140b98716 0x16437685c906de 0x10432d80b90e3a))))) (q (q (q (q (w 0x1c5c26b8724839b 0x9a605c871d0eda 0x13cc192c175090d 0x974112822b04d2) (w 0x10432d81ed0c82 0x1aec1b5835b039a 0x1bb424a836d06c6 0x1d8c05c871d00b2)) (q (w 0x2e438e80410cb6 0xe0e880028457 0x2e438e822b07e9 0x20a20e8c0410cb6) (w 0x31c424186550e92 0xd8c35d89d305c2 0x744233838b06b6 0x83c02c86ed0e02))) (q (q (w 0x196c05c871d03da 0xfdc19541d18082 0x255409585e907f6 0x7b414781cd041e) (w 0xd8c0e880410cb6 0x2e438e80590dda 0x1aec63888ba8083 0x83c0e883e90082)) (q (w 0x3cc2e440418e1e 0x48c31585e90c12 0x10408881210236 0x10602c86ed041e) (w 0x16607187310151 0x3002054c0c31429 0x6c03340b9807e 0x72407540f38682)))) (q (q (q (w 0x1aa095c4ed0396 0xbc0e5c0e3013a 0x7460a584bc839b 0xc24107c0390695) (w 0x9a615383f48457 0xa3e16e890906a1 0xd22195c0310695 0xd9c32c433b86ce)) (q (w 0xdb621b896e8693 0x69442f8ad902a9 0xfee0b284a687ef 0x7721fec05f0725) (w 0xc2c20c448794a2 0x12c61ad8344894f 0x16fc3748bb50c3d 0x6b40258b4a896f))) (q (q (w 0x147e00c8b4a89cb 0x21f45a8804b0045 0x2ac3f5453d8636 0x172601b83468b0f) (w 0x34a22f4c0b50831 0x16bc15d463d9726 0x24e417984a08c83 0x301c5c6832c8c9b)) (q (w 0x113c5f6432d8d7e 0x19de48c89028cb7 0x6ba348c30b11cd 0x14e433941af95c2) (w 0xdbc23246a58d96 0x1b2e4ac84a48d77 0xd541ab830f1475 0x27a41ab46cf86fa))))))) (q (q (q (q (q (q (w 0x1bb602183568dbf 0x7540eb8c951501 0xfac1f6857c8dff 0x1c5e01083588e03) (w 0x251a38ec1f514e1 0x275433c47258866 0x1d2e14e85528e73 0xd541ab82f513b5)) (q (w 0x2b6c18588ea85eb 0x1fae2e387150d72 0x2dd461c823704ad 0x95a402c15f0dfa) (w 0x30c31481051312 0xab43038721050e 0x22b46374287900a 0x59440281c1050e))) (q (q (w 0x31ba402c9fd050f 0x66c1438b8502ca 0x66c5ba87da8337 0x2014143815f0dfa) (w 0xafa12cc2590337 0xf40f185c7021a 0x18a412e81e103b6 0x66c0d282590fce)) (q (w 0x9660618ae88337 0x2822143c17f1645 0x18a414a8ab703c6 0x96414980bd0c0e) (w 0x1bf608682bc84b3 0x78c02385c70c52 0x94c0f081db007a 0x9660cd829504b2)))) (q (q (q (w 0xa3414882530fa1 0x66e0d2819b04b2 0x11d441680070171 0x1c432d840b04b3) (w 0x2bd23e8c38102aa 0xa4c12147db8636 0x94c53680888487 0x34fa121c0a50486)) (q (w 0x14540c780410ca6 0x90c139822f14da 0xf2c0aa802103c2 0x224444782d70792) (w 0x10ac19882f50fb6 0xe0402286110612 0x102a17ac7d10f36 0xbd423a86538626))) (q (q (w 0x11d217ac3810c22 0x21f417a47d18816 0xe0443e42f58702 0x194e32986108fb7) (w 0xf2c121825d057d 0x1c41682d70792 0x2d4400a81e100c6 0x11d419887db05ea)) (q (w 0x194c0aa86110702 0x7ec02281f703c6 0x1da20fbc61113be 0x3482121c6831a7e) (w 0x1b043e4852b1766 0x25c1f182f5831e 0x27ec63b82f48663 0x8140e28b790662))))) (q (q (q (q (w 0x223c16b877f12ca 0x1c2aa8475105a 0xc4c18e80630816 0x277c00d8021002a) (w 0x7de18d81f70702 0x7de0fb83810afd 0x1ef2102c1050c15 0x221217ac7ed0102)) (q (w 0x29b44e088790a06 0x86a198c0470102 0x28d210dc0a90356 0xbec1c943cb83fa) (w 0xe4e297804085f7 0x1062329c29713ad 0xfbc2314769872a 0x1f6e42c84ca8eff))) (q (q (w 0x1d7a2edc3190bb5 0x1d7e0d381dd02ee 0x95a3f3c1ab1571 0x130a402c2730422) (w 0x10a2414c1e303da 0x284a415c4271076 0xe4c373483b821a 0x23a466b81da90b3)) (q (w 0x42c30f42118422 0x16a2445cc310bbe 0x69410848bb87e2 0x236e63f86ea91ab) (w 0xaf2474c1e108c1 0x7b439048f5979a 0x24860098290922f 0x1ae249ccb0b0c3d)))) (q (q (q (w 0x2f42c2494387ea 0x251e07f89630efa 0x253e56d8b5d0dd5 0x255606480bd102d) (w 0x29e443c831d0905 0x189426f85c292cb 0x25de4258a9092df 0x1a12013c02705fd)) (q (w 0x13da0aec81702ba 0xee4290498983da 0x25cc11481e50773 0x2bc12f8461019e) (w 0x18b433c87030c86 0x10dc29585310a72 0xa9c15e817303c6 0x6f41dc4521903e))) (q (q (w 0x33c4b982290aa6 0x189437980af01a2 0xaf40b985210c76 0x14d429882a7103e) (w 0xf4a067c4370a56 0xab44b840d18862 0x33c295860b037b 0xbbc19243b991a2)) (q (w 0xee433c42ef89e6 0x126a1dcc52b0a72 0x36c2fd4521842e 0x36e46883d108fa) (w 0x58c0aa82ab0c15 0x21413a81548c77 0x18ec32b88a904aa 0x85c3ee852b07a2)))))) (q (q (q (q (q (w 0x123406d847f11a2 0x5e4417815481b7 0x1dbc06d85208c77 0x104446883d10772) (w 0x23dc34240cf819e 0xee60b28acc81b7 0x33e29580cf0d25 0x1fea19ec33d0989)) (q (w 0x1340408c9d0352 0x743fd8ce8898b 0x2d3402f887c8a43 0x88e1118154905f) (w 0x23461ac832f06ad 0x1cae375872b096d 0x319c2e687370c5d 0x249c2868ae29357))) (q (q (w 0x143621880b50502 0xcfa24ec49d0971 0x12e610b85250192 0xaac60780211189) (w 0x155435786ab07de 0x3244be88ad0d7a 0x2dcc13a8b48918b 0x22b44be81c1118a)) (q (w 0x1abc4fb80c908fa 0x12e625c86bd0aaa 0x2cf45b981bd0bf1 0x331c23141bd84ea) (w 0x6f412b88c580f6 0xfbc35f82170a4a 0x26fe35786bd0d56 0x10c44df88c51009)))) (q (q (q (w 0xfbc35f84b90d5a 0x1af42aa86af0d56 0x1aae14a8b3e8973 0x12e42ec88c592e2) (w 0x12e635e85550d5e 0x96c0de849f152d 0x2ffc5b5807f0a4a 0x12e44fb88c50bb2)) (q (w 0x85c35786bf0d7a 0x136c45141bd8aaa 0x2dac03f827502aa 0x278c4fb85eb17fe) (w 0x126225cc2170fb2 0x336448448c599d2 0x26fe43e80c312aa 0x55413a852b0bd5))) (q (q (w 0x127c0c7865704aa 0x20541ac88791026 0x2d440e080190042 0x277e4b882170fb2) (w 0x85c4ef89bf0525 0x11fc0d3831093bf 0x1fc3a485251146 0x17ac46284b917fe)) (q (w 0x85c3ec89df13ee 0x20641a685068623 0x93442e81f909c6 0x228c23f8a890dca) (w 0x2dac03f852504ea 0x22b2126c21717fe 0x177c1268ce90a3e 0x21f4149424d8622))))) (q (q (q (q (w 0x137c230434d96a2 0x14142df880b0973 0x25c414a834d0706 0x141610b807b0c3e) (w 0xd3414a8a730571 0x118412e821712e2 0x93428287b704ae 0x93610b83110bbe)) (q (w 0xd3414a83830c81 0x85c377826f12e2 0x2efa188c24d0116 0x278c40a83c50776) (w 0xf1610b87d9069a 0x85c09089eb0699 0x93404583c51156 0x3144409424d8622))) (q (q (w 0x9341a68815137e 0x6f410b87d90622 0x11dc19641bd8aaa 0x67c0e485250fde) (w 0x85c0de814f12e2 0x25ac359414f8a32 0x53e0b18217029e 0x1ab2126c7870d71)) (q (w 0xa4c188c0c9158a 0x302435f824d031a 0x93614a86b70d72 0xa4c35f83110bf1) (w 0xa54126819f055a 0x239423e86b712e2 0x58c0ab86b9042e 0x6f40a7816508c2)))) (q (q (q (w 0xaf46608460829f 0x17e430c810507ea 0x85c14980bd0186 0x208c07c8832849b) (w 0xaf4188c0ff0032 0x11840b488f903da 0xa541268289034a 0x1f740de814f0d72)) (q (w 0xfd4230414f842e 0x614143831102d3 0xa240e086b302fe 0x1f7414a8237049a) (w 0x85c35c814f0cae 0x28bc15a414f837a 0x11fc43c80850aae 0x195c4b8825516da))) (q (q (w 0x12f425182e6830b 0x61413a807f16e6 0x6401083590e66 0x95432b81c10356) (w 0x349c314418592e2 0xa1e5c58b9c849b 0x219c173824d1a4e 0x258c1cc838100fe)) (q (w 0x78423082bb06b6 0x7c00b83590e66 0x61414980bd0186 0x25c414a865704ba) (w 0x11920c2c217069a 0x118453983f50eca 0x78c4618b4d0702 0x5c00e835b057a)))))))) (q (q (q (q (q (q (q (w 0x230c14382e68513 0xe045b5824d1a4e 0xa241ad89630732 0x744b88295042e) (w 0x1ccc06480c3017a 0x5c1ac8017003e 0x94410b834d003e 0xf7c463424d830a)) (q (w 0x9461ac875d08fe 0x144c19f849302a9 0xd641288163093e 0x23bc0e080190042) (w 0x85c0c2824d115a 0x2dcc3eb418592e2 0x85c45681c10c76 0x2282126c23702f2))) (q (q (w 0x2db424f8b7309b6 0x93400f801706b2 0x96c12b8179046e 0x53c10b8971030a) (w 0x9344be414f837a 0x5e610b825704b6 0x11fa0c2c4910385 0x6f652e83a118ae)) (q (w 0x62a0e1c40119e5 0x4d432d418b8406 0x94613d8c94849b 0x9a0fbc13703ed) (w 0x5040cb40278292 0xa1e00b8520832f 0xfda144c0c310ed 0x4c40e643118186)))) (q (q (q (w 0xc460238310839b 0x2ba2196c1eb0e6d 0x994309433f8192 0x1c644b486e0869b) (w 0x2f1a1e2c7270c16 0xfde20c84130156 0x74c184818d148d 0x136e0f78367115e)) (q (w 0x1272282ca3f08c1 0xdc2e342f785ee 0x147e0f1877a893b 0x148631285350c35) (w 0x9a2fcc32f0641 0x6c529463b802e 0x2d9c3714641802e 0x32c00880ea8cb7))) (q (q (w 0x1b8c0da86948d67 0x1b9635f862f0e36 0x1cde2eb826f0d25 0x1d9630a85a70c5d) (w 0x26c2253c0b5094d 0x252c2e147d7987a 0xc1e18387589033 0x328a3accb190dc5)) (q (w 0x39c4b1487783da 0xd3431648a181fe 0x16fc5ae88ea869b 0xc2c30f86af0dd6) (w 0x228e36a86af0dd2 0x231633085370d15 0x231e2ea852d0bd5 0x23da475c5a70de1))))) (q (q (q (q (w 0x16b247cc683187a 0x1d944a5c62903ea 0x25ae39e84668ecb 0x1afa4becb210c3d) (w 0xe435c49bf8862 0xfa447b49df8c52 0x284640f8bde9413 0x20042fa82a70d29)) (q (w 0x3c00b80e89003 0x39635980e49427 0x335a359c9bf0d59 0xbc07341fd83fa) (w 0x2a7c21449bf8262 0x6142694a15884e 0xc6c65741858996 0x19409888d28997))) (q (q (w 0x4642df44d380ce 0x26b2469cc030bfe 0x11f442549ad863e 0x119c1af8be0945f) (w 0x9bc3164a3b88c6 0x2dac0408a3f8ba2 0x2e42523c25d04ae 0xbb40db4a818102)) (q (w 0x20543a78846836f 0x2a2c31742ed85b6 0x16b40c98a7a8e9f 0xc4025803f08c2) (w 0xef43d487c494f7 0x203a544c2e112a6 0x29ec30a4305860a 0x1f3c3138343029e)))) (q (q (q (w 0x223c4a94305860a 0x21e41ab83790e62 0xc14311880f05c2 0x1014684880e860b) (w 0x2444884450886 0xc163e58623060a 0x10ac41ac83512e5 0x188c41685ef0c5e)) (q (w 0x18ae182862b12e7 0x8e605382390145 0x1a0c0578bb30be9 0x4342d940af9752) (w 0x2a3e08685bc94f7 0x181a54bcbeb0cd1 0x118a54ec629020a 0xaf415d8465036e))) (q (q (w 0x21cc0044a9f8536 0x1bbc09185ca954f 0x182c09385ca9563 0x2ae613785ce9567) (w 0x16d255dc29d0b99 0x2aee14a8abb12e2 0x1daa562c4970649 0xf8a566c38b145e)) (q (w 0x241a56dc39d0806 0x17ac33c82951082 0xb4416a87710e92 0x157e0c9855e85ab) (w 0x46e2e7811b0bbd 0x2412420c1150bfd 0x11f4428490790fa 0xe041bf886695c3)))))) (q (q (q (q (q (w 0x171c086862895c7 0x29ee53d861295d3 0xb84575c31d1449 0x287458682d695df) (w 0x2bc6469872c943b 0x39a57ac3ef13d5 0x944584af7847a 0x2be61398c149163)) (q (w 0x1872580c3bb0145 0x42c3164a8f951e 0x23ac3424b078bd6 0x1a2c2a68712961b) (w 0x63c36685351627 0x1bac2a686f08d9b 0xf045804b198d0a 0x2c860258d0c9603))) (q (q (w 0x17bc21b88350bdd 0x41430048358c5e 0x149c10246018c46 0x2b6c69f8041106a) (w 0xe241c282d70736 0x101c03f83e301be 0x816300839912c6 0x1fc4488abf07c5)) (q (w 0x101c102860108ea 0x188e4b180ff0732 0x223c311857f0011 0x11d430080df1122) (w 0x101c102807f07c6 0x15fe4b180ff0732 0xef42bf82f91a31 0x2804203847507c6)))) (q (q (q (w 0x258c07f820500fe 0x2d44011457f8732 0xfc43e83130052 0x19c00a83548053) (w 0x3fc1c0803f03ee 0x180406f839912c6 0x15fe2bf8c4a8c03 0x2cba311ca8b1645)) (q (w 0x10d241acadd0742 0x15fa545c1e303da 0x7b415e80ff01f2 0x8400f87fb08c2) (w 0x14a45ef86030036 0x15fc3864abf8c16 0x14a4625860314ce 0x2ae22bfcbdf0c16))) (q (q (w 0xae407f825d194a 0x155c3058c4b07ea 0x11840f68bdf09de 0x2e5c15c457f8afe) (w 0x180c507860509ae 0x2a2c29385290c12 0x182c2bf801d002e 0x221a15ccabf0c1a)) (q (w 0x2864188457f8296 0x173a443c1a50186 0x258c09088d31796 0x182255cc5ff01fe) (w 0x200430589710a4e 0xae65ef82b9052a 0x2afe14a89711001 0x2b7441a801f1941))))) (q (q (q (q (w 0x2ae455f83b50856 0x149c5ef8c4b0c12 0x18342aa85ff0c16 0x128a15cc2b90c0e) (w 0x61c5a745018a02 0x42426641878946 0x18bc27886288213 0x133653286288947)) (q (w 0x295c5be85890521 0x122a278c3a1084a 0x3e407f829500fa 0x2e9c14884290036) (w 0x63c1d08c89018a 0x14cc02082450a72 0x182664b8c208b13 0x3fc2c4869300fa))) (q (q (w 0x314214801b01f2 0x14cc0208c890742 0x14b41228539031e 0x20d651c87188b13) (w 0x2ae653783df14ad 0x1dcc2998ae10081 0x212c07e4add848a 0xc8c55c4ae188fa)) (q (w 0x1dcc23e8add15c2 0x14e40c785330082 0x2b2c5594ae1848a 0xad43f680cd1266) (w 0x72407f86bd0aaa 0x3e4118831d1522 0x23fc0d5894d0fce 0x162429680c30152)))) (q (q (q (w 0x1dcc299804108fa 0x2a65708add048a 0x2a438c830b0e49 0x9142c48c1b0a5a) (w 0x1e4c50288548fcf 0x2dc5ef87e70fda 0x3ec07f80c30d26 0x63c3aa86bd01fa)) (q (w 0x14b438287730a72 0x311c3f64855848a 0x306c3058129024e 0x14b407f807d0b12) (w 0x91429c818f0686 0x2b746818c2095bb 0x91429c818f00fa 0xaca56ec85501fe))) (q (q (w 0x29fc5368b2d0662 0x69450b42b39382 0x1af2188c9fd0622 0x1dcc42a82b315ba) (w 0x14b41228539031e 0x1c7c29f8c208663 0x9145ef8c1b0e32 0x1fb229fc52d0d26)) (q (w 0x1a4c29f85550e4a 0x272407c8bdf0186 0xacc35e830b0662 0x1dcc29c818f10aa) (w 0x1c6412285891836 0x1af2159c52d0152 0x7c5bb8879106a 0x306c07c80ab016e))))))) (q (q (q (q (q (q (w 0x308429680a90b12 0x91429c818f0ee6 0x4940938c3e8663 0x14b435e87e70c16) (w 0x24241ab412781fe 0xcc407f812705c2 0x14e40c787731266 0x49e2968589048a)) (q (w 0x20544f182d50521 0x21e41ab80ef0042 0x1dcc38282e10eaa 0xcc41228539031e) (w 0x10429681270d26 0x207c55940ef8a66 0x63c03e8a051596 0x14b435e80ff0a72))) (q (q (w 0x34e407e4127848a 0x24cc07786bd024e 0x2a438c85891836 0xcc41228c210a5a) (w 0x4a45028a1081df 0x3fc07787ed0f26 0x14e40c78c210662 0x2b1c61040ef848a)) (q (w 0x162460d812917be 0x1c7c0548719048a 0x1bb207ec52d01de 0x4f462482e11212) (w 0x14e40c780cd0866 0x3bc2c48c1b0ee6 0x91407e87ed01fe 0x49c3a08ab2824f)))) (q (q (q (w 0x3fc077871f140a 0x1af2093c52d048a 0x4943aa8bdf160a 0x1dcc29c818f00fa) (w 0x1c7c2c48c1b0e0a 0x1fb407f852d01de 0x3f6093824501fa 0xc2c12284c11841)) (q (w 0x3e400f88790d7a 0x11dc077871f01fa 0x1dcc29c818f0566 0x1c6412285891836) (w 0x172a077c52d0152 0x24cc56540fd8692 0x3bc02486bd0402 0x49e12285890a5a))) (q (q (w 0x49c2aa81230fd9 0xec2e54127848a 0x49e29680ef024e 0x1c7c07e803b01dd) (w 0xc402486bd024e 0x306c054871901de 0x914296862d0b12 0x29e428186de8153)) (q (w 0x308207ec2e11382 0x91a100c247053a 0x15540a24247853a 0x2d40a282468567) (w 0x30842aa852d0c5a 0x234416b42479836 0x14e444a818e85ab 0x49c12385330082))))) (q (q (q (q (w 0x27140044247848a 0x20543988cf08663 0x1fb21a4c0090662 0x10ac1f4855508c6) (w 0x2a7a29fc245048e 0x22445ef87ed015a 0x14fc39482df0e6a 0x1a9c38181270c5a)) (q (w 0x91c1a4842b0c86 0x14e40c7852d0e0a 0xacc2998041048a 0x9143b9852d024e) (w 0x91e68788fa824f 0x31ca159c2450ee5 0x2a229fc48d0092 0x2a1c16a458981da))) (q (q (w 0x254c1ce82d585c2 0x16f425585aa8dbf 0x1bb60968b568957 0x1b2a24dc2130935) (w 0x1c7a0ecc03103b2 0xc2c37788af0aaa 0x172c43986e10932 0x6c01e80170d7a)) (q (w 0x1c8c31687190096 0x210c0f181dd008e 0x1c6414182bd031a 0x257c5b146cb84f6) (w 0x1fc5ff8407032a 0x4340a28b070b96 0x1b2391c62d01fe 0x48465d406d856e)))) (q (q (q (w 0x72e09881ca856f 0xd1c18489510841 0x1f9e137878e8e83 0x1eda036c26500d9) (w 0x5dc2524265845e 0xdcc32a48438306 0x2c2418a8c5e90ab 0x2e9218ac4050182)) (q (w 0x76c5cc828d038a 0x12a40ec495f82ca 0x7f20ecc367155e 0x97e5cc825f0426) (w 0x178a32cc35b0cb1 0x1e924f1c5eb0a52 0x1ea444489e30626 0x284620085e10bb2))) (q (q (w 0x17ac50bc5270081 0x27cc1ec892494db 0x100420285e114da 0x17221ecc55513c6) (w 0xe844de45c986ce 0xd9c2cc8752937b 0x14b42ea44ef89de 0x13be4b684ee8b33)) (q (w 0x194416c832b1465 0xbc18588a508ee 0x16a23a9c5ed0bce 0x2b1c2e7875309de) (w 0x28442f08889080a 0x15542f3847108de 0x11c61ec85e50bda 0xc5658483a10629)))))) (q (q (q (q (q (w 0xa744358ba10081 0x178444483150bae 0x15542f384690bd6 0x17741ec85e50bda) (w 0x2274491431588e2 0x10465083a10612 0xc5415c82a71742 0x179c26b84710bba)) (q (w 0x10042aa84690bda 0x278c1ec85e50bd6 0xbb616782ec862b 0x2e621ecc37f1389) (w 0x178444344718412 0x1d4e05485d489df 0x30c07680f70102 0x17641b3892a90d7))) (q (q (w 0x3c606180f10092 0x7b42ea88530bd5 0x3c457285550bce 0x22cc2d4886b01fe) (w 0xc5427785d30186 0x173a078c5550bce 0x3422277c5a90e3a 0x1c7654480090886)) (q (w 0x13ba3a9c0ed0ea5 0x1d4c2b7812f016e 0x15542f380f10bae 0x13be040892a81e3) (w 0x12a40ea8a6b0675 0x175442d85e309ee 0x174c432836709de 0x11c00b85a90bb2)))) (q (q (q (w 0x3c4018803b0092 0x3c62aa85e7062a 0x2bfc05a839d0f55 0x10ac4de84750bba) (w 0x135c41c854f0a32 0x3fc53685550bce 0x16a42f6829d0bc2 0x3c418a85d1021a)) (q (w 0x279c140433b8bae 0x177426a80b50a9e 0x179423e89ad129a 0x175c2f6829d0676) (w 0x17442f585290bc6 0xcee53680f10732 0x17b414e870d118d 0x15542f3833b0bae))) (q (q (w 0x2e042f2433b93c6 0x15542f383a11072 0x231a277c42b0676 0x13bc0048343029e) (w 0x17aa277c5ed0676 0x175e020842b13aa 0x17b22f1c3930bc5 0x30da277c4ef0bae)) (q (w 0x111c0048343029e 0xde419845d78676 0x111c41685d70012 0x17b427782a70b9e) (w 0xebc2f143318bc2 0x13bc15385cf0662 0x1182198c5e10bda 0xde60f181ed15fa))))) (q (q (q (q (w 0x15542f3833b10ea 0xde415e44ef8bda 0x3fc09a85cf054e 0xac4230437988ea) (w 0xa9c15e81e303da 0x179c07f81350b9e 0x13bc2f285ed0aaa 0xe743f88246826b)) (q (w 0x16642938041042e 0x11d41c08aff0bd6 0x178427785e5026a 0x4d6198833b062a) (w 0xcec09a835b06f1 0xcc42f685550bce 0x136c2e94135862a 0x53c5c28035034e))) (q (q (w 0x214c2ea8a170bce 0x4342f585e703ea 0x29b4561814e848f 0x214c2ea82470bca) (w 0x7d408682bd052a 0x4d42d485e70bd6 0x3c42e8833b0bda 0x2b3c02040f18aaa)) (q (w 0x46c1138c30826b 0x10208dc5af0bbe 0x162c020424794ba 0x172c01a86bc8563) (w 0xc5622b85b2806b 0x17d42d58bb50c09 0x8d624982348663 0x75a19dc5170081)))) (q (q (q (w 0x2bc20a437982ae 0x13be06287d489b7 0x145e170801f1449 0x1dc22c5c98d0e4d) (w 0xe4a28bc517050e 0xd0c5908393829e 0x7a228bc5170e22 0x28641488b63038a)) (q (w 0x1c3a28bc5170ae6 0xf122ccc8ad0ff6 0x1af43fd838f141e 0x2f406480170a2e) (w 0x173e061862d003e 0x1c8c14a883d1699 0x1dcc387876b170a 0x1c7a2e7c0c30b9e))) (q (q (w 0x59438288d503b2 0xa4c01e85cb03c6 0x1af42cc816503b6 0x172a0ecc5cf0a2e) (w 0x76c01e81e30dfa 0xf122ccc29503c2 0xab40e484890f16 0x16621e2cb63038a)) (q (w 0x286414883c502c2 0x19e41c787710152 0x173c28b86bd03b2 0x764669877283b3) (w 0x18b20ecc1a50b9e 0x11d21e2c5cb021a 0x1f3c1828407040a 0xae2182c0ff0f96))))))))) (q (q (q (q (q (q (q (q (w 0xe641828517820a 0x7c5f8430592c6 0x18ba2ccc01515fe 0x47426645cf8f06) (w 0x174431785ad0c2a 0x16f467086dc899b 0x16a22e9c6e31932 0x17422d4c5ad0216)) (q (w 0x16a62d4811d021a 0x148e492852316dd 0x23b2286c29d0a19 0x41c39645d7807a) (w 0xc6c39a8422820f 0x46c67e86248847 0x180c3968117020e 0xdf41cd87130846))) (q (q (w 0x1d741aa873306b6 0xfc37a86110dce 0x31d431241078636 0xefc06284810a2a) (w 0x20843858b431302 0x1c4c4a2868b05a2 0xfc18d86f50736 0xc6c01f875d095a)) (q (w 0xd52083c10708c2 0x1bd4301810706fa 0x45e35a803f0636 0xc6c4e88cef0841) (w 0x22443d189e4877f 0x127435c43bf877e 0x17863f78040893b 0x1021d0c3a10081)))) (q (q (q (w 0x85402042138426 0x144e2898040842b 0x102288c5110081 0x11f402045158a2a) (w 0x120e284848288fb 0xe9a287c50f0081 0xe7402043a78a12 0xe7e1cf8040873b)) (q (w 0xea21d2c5090749 0x85c02043a98a12 0x16562848594842f 0x12022f1c8730081) (w 0x22f402044818a12 0x1ad649180408bcb 0x10237ec8ef0081 0x2494020470b9152))) (q (q (w 0x1c8e28489988e23 0x102396c99d0081 0x1e3402047478e8e 0x1d7640980408ea7) (w 0x16c23c1c9a10081 0x1ca402045b18a12 0x191e28486468e53 0x1023c5c91f0081)) (q (w 0x1474020478d93e6 0x1eae53080408a3b 0x225a10ec5090439 0x25fc02047ef8a12) (w 0x204e2848a628fe3 0x1023c2c7850081 0x1494020486b96da 0x21ce5a080408a4b))))) (q (q (q (q (w 0x10244bcb7d0081 0x2e14020489d91ca 0x195e32b8040914b 0x102454cb490081) (w 0x295c02048bd977e 0x23565d38040918f 0x1023b0c7610081 0xc0402048b99172)) (q (w 0x23965dc80408603 0x102476cbb70081 0x2c6c02048ef941e 0x248e5ff8040923f) (w 0x1b221c5c5090715 0x310402046c98a12 0x1c3e284870e924b 0x2ff2495c50913a5))) (q (q (w 0x142464d496d8a12 0x2606644804092ff 0x24b2436c86d0081 0x1224020492d8a12) (w 0xa2628482888913 0x1024c1c5091305 0x142454d498d99da 0xe3e284838e9333)) (q (w 0x102004c0090081 0x3284020499d99fe 0x25c64b880409343 0x1024decd090081) (w 0x2b4402048ad915a 0x86e284821a93a7 0x10242cc50910b1 0xdb4020414f829e)))) (q (q (q (w 0x5e60bc804086db 0x17c24dbc509136d 0x6f402045f18a12 0x25962848964837b) (w 0x28523ecc7d90081 0x344c02049e38a12 0x279e553804093cb 0x1024f9cabb0081)) (q (w 0x229c02049ad935a 0xd261a48040914f 0x10244ac8950081 0x126c0204a0f957e) (w 0x284650e80408937 0x10250aca2f0081 0x1b7c0204a1d9572 0x165e2cb80408dbf))) (q (q (w 0x102517cadb0081 0x14241d744f189e2 0x97e12f8040875f 0x102284c509142d) (w 0xc14020471d8e3a 0x1062918040860b 0x1c82291c7670d1d 0x1da419d4767993e)) (q (w 0xe845e083108ed3 0x285e0618a671026 0x1d7c56c8b730645 0x28ce0d28a19008e) (w 0xb4c10380fd0641 0x2024514885f091a 0x299c5198a17110e 0x36401182ad044e)))))) (q (q (q (q (q (w 0x11c06187d50522 0xa4c0238487034a 0x36606181a50522 0x2a12169c0b70fc9) (w 0x2af43054321803a 0x14bc30147d58dde 0x221e297868a9013 0x19aa177c2ef09e9)) (q (w 0x2740314a1788c6 0x17cc0828a2a9467 0x295c07f8c0094af 0x29860128a5694bb) (w 0x298e57f846f1815 0x24360ad80b71219 0x3fc3378a5d14c6 0xec0ad4a5d94ae))) (q (q (w 0x295c5318a5d14d7 0x279a536c66f01fe 0x5c04480e306e2 0xec012803f0036) (w 0x297452b80ff0142 0xa444fc89d4950b 0x19e421580dd13ce 0x6c00b815b08ea)) (q (w 0x3fc04a80890032 0xfc01d8a6d0cf6 0x25652e8a57150a 0x129426a88990ce1) (w 0x19d44f7834105c6 0x103420384690cf2 0x27a40ad85550816 0x9400d806b03c6)))) (q (q (q (w 0xfc01d8a6d0cde 0x2540538a5d14ae 0xe1c5dd409581fe 0xec06ec06100c6) (w 0xbc413815b11c6 0x19bc20384030e92 0x25404d8a5701fe 0x2bfc23a409b8ee2)) (q (w 0x8dc05e82ae881b 0x113441380e301d6 0xaba413ca5701fe 0x89c0ad4899838a) (w 0x24c5308a57104e 0x10ac39c4827812a 0x330c07189e7052a 0xfc00d80170112))) (q (q (w 0x295c33d80ff0076 0x1ce604a8a610126 0x2d4c66181c501b9 0x18c57f815b016e) (w 0x24c413873900c2 0x25452b80ff0cde 0x3ec0ad409394c2 0x2984337806315fe)) (q (w 0x3fc04980a300e6 0x1aa06eca570136 0x56c57f827702fe 0x25433780dd0076) (w 0x28c039823914c2 0x295c04d80ff0126 0x11d400b81ca8127 0x1540298a6b105a))))) (q (q (q (q (w 0x295c07f866f00ae 0x19ca029c093000e 0x7c54584cf10ea 0xd6c1c2812b003a) (w 0x295c33d80ff00ce 0x2fc51340558cea 0x101c11f82310a2a 0x71423a8a1b06e2)) (q (w 0x1406a805500ba 0x20b42aa80ff00a6 0x19bc52b8093000e 0x1cc04e840c80ab) (w 0x1f4204ac007105a 0x1c416802f00b6 0x3ac02a80e280b7 0x19bc416809500b6))) (q (q (w 0x24c0038a5701fe 0x14c4868a5680ab 0xb0453d405380aa 0x42c309405380a6) (w 0x15602985d50582 0xe743d44093992e 0x2204ac3e10f8a 0xbc033409b888e)) (q (w 0x16cc0f18645008a 0x102c23c85a70a9a 0x184c02a866f08de 0x28e099867b0582) (w 0x356099838104b1 0x28c06a84790b65 0x198416086130cde 0x24c33d85550cea)))) (q (q (q (w 0x2a2a051c67b0cc2 0x1b4531818d00ae 0x19d40fa81f10b66 0x26c203855508ea) (w 0x9b4099876f031e 0x1e3c2d3809304ba 0xdc402a866f0cda 0x19ec33080a30cf2)) (q (w 0x1b65ec880680af 0x21d414a89bb0ce5 0x19ec02b8055057a 0x155433a836703ea) (w 0x28e23e8bd88127 0x11dc18484c10ce5 0x222432887a50caa 0x1dc44fd809508de))) (q (q (w 0x24c33285290ce2 0x19e433a867b0cde 0xafa049c3710aaa 0x1540f684f30a82) (w 0x19cc23e894c812b 0x35633a84d509ae 0x35433c80950ce9 0xdc42aa867b0ce2)) (q (w 0xaf40b08828812b 0x19d402a8295130e 0x15c4dc80570aaa 0x16cc04a8645007a) (w 0x19e429486710126 0x24e0938c2880af 0x7a204acc3d08c5 0x2c437040d5833a))))))) (q (q (q (q (q (q (w 0x49e0a1820c81bb 0x29ba06ec0dd0c15 0x484420414394fa 0x464305411b8236) (w 0x3243d541198b96 0x48446a84f08243 0x19bc43f8a168243 0x225421583e900aa)) (q (w 0x218c484887c82b7 0x254c448847f0cd6 0xe8433780550a3a 0x56c44a842b0242) (w 0x1354418867a833b 0x235433085f3099e 0x10ac20f8b81135a 0x178a0e5c3a1112a))) (q (q (w 0x15420e5c1cb063e 0x17cc15082318856 0x11fc16f867b0e6a 0x19bc0ad87290242) (w 0x282c2314239912a 0x14541048b350c26 0x15433082390a32 0x17cc45c842b0742)) (q (w 0x19ec448866b0e6a 0x1ca4090847f05be 0x72c44a866f02b6 0x83c0f086448473) (w 0x251446a83090036 0x127c11c82c10c26 0x4841d081cb08fe 0x19940ad872905b2)))) (q (q (q (w 0x29fc60b4121833a 0x67647b872082b7 0x72e3478abd0c0d 0x1a142df8a710bfd) (w 0x96645d85be8473 0x1c1213bc9330ddd 0x6cc0cc42a18a4e 0x19bc296870486e3)) (q (w 0x103620389908817 0x102a20fc4471611 0x124c24682a1113a 0x102e29487048543) (w 0x64c2938aa30fb1 0x1244230894d0df2 0x1f1c1508689053a 0x1c140a98151029a))) (q (q (w 0x8643ec414d891a 0x1e44337853302a6 0x123420586f5029a 0x1df20a6c2a1091e) (w 0x339c3b24151807e 0xf7c297814f073a 0x16b409183430036 0x54e290814d0c4a)) (q (w 0x53c5cf877b0c29 0xc42d681eb18fa 0xadc31642a188c2 0xa8423085ad1502) (w 0x54e02581530686 0xd0c0a789990751 0xade3c7862e8543 0x16a44a58a3f057d))))) (q (q (q (q (w 0xf7c2aa87f50702 0x2bca205c7cb00fe 0x11be1ac862f063a 0x18a4237835b17b5) (w 0x1d342374479807e 0xf7c314847902a6 0x11be3e5840b0c3e 0xd6c0718a0d0bdd)) (q (w 0xd641ab8015003e 0x187c1ef81530276 0xf0403f840b1116 0x1f2c1cd861d077a) (w 0x11e41c18bda88f3 0x289223cc7cb07be 0xfc230848d910a 0x11bc0f1894b03da))) (q (q (w 0x1f2c1ef84790c52 0x11e61be8bda88df 0x534176875b19cd 0x123e0a6847885db) (w 0x7c1d388ad099a 0xbb403f831b0042 0x12463e583df08de 0x102c30f815306b1)) (q (w 0x54e3e583df0922 0x102e01f837d06a5 0xf7c237849102a6 0x6620a9c14d0f96) (w 0x125c2b584f309ae 0x169c343868b0ab6 0x125c5c74199827e 0x6644d58713099e)))) (q (q (q (w 0x74c11281710362 0x1d8c1fa801903aa 0x1ea4445803110ce 0xd0c0a78ce700fe) (w 0x6662308351029a 0x1a3c15e829d0e41 0x219c03f81991a0a 0xd0c0a78ce708c2)) (q (w 0x27c446e4199829a 0x7540e98157183e 0x6644e288ef06b6 0x219c00c8031029e) (w 0x270c1a1804b08c2 0x294a0ccc14d19ce 0x1c3c0a689c5119a 0x5c39181d502ae))) (q (q (w 0x12c23088670332 0xc44e183db19ce 0x162c3704199829a 0xaf414a80e90c16) (w 0x3c2938153072a 0xe6c1e083bd002e 0x37a0d8c199073a 0x1192237c0ff01c6)) (q (w 0x38c53981eb1922 0x227c1a8813b06b6 0x118423781b110ce 0x1fc5128017001e) (w 0xef41e0839b1386 0x16d20ccc3590332 0xe4c0d8c5bd0bd2 0xc241a185c30636)))))) (q (q (q (q (q (w 0x1246387814e8727 0x3094297877b0d15 0x13dc65f8ac48927 0xb5c40a82e9183e) (w 0x5041ad8493073a 0x2eac248831d029a 0x164c1128343065a 0xd6c01980510376)) (q (w 0xe541c984df03d6 0x259446686de80a3 0x7ac5d541bb892a 0xe4c14981b08727) (w 0x7c0dd815704a6 0xe54028831b0042 0x23441ab85a90612 0x54c1ed807f0332))) (q (q (w 0x4ec1e087a880a3 0x2bc21583f701d2 0x5341ca84190826 0x1a0c14e86e28277) (w 0x4ee14a828b0276 0x53c1ce88150ba5 0x1fc1a186d90a5e 0x17a462e4393829a)) (q (w 0x15544bf43f7872a 0x55410384991706 0xfdc0a7828b10ba 0x15cc00a813b0726) (w 0x7740f0825306ae 0xc6c010801f0ff6 0xc2403f805108c2 0x5341a181530332)))) (q (q (q (w 0x1a2a028c1990036 0x14bc24886d90bd2 0xf6c1ca83430376 0x126442c413b873a) (w 0x1b742f4868e83bb 0x118425482931312 0x94c0ee87fb1382 0x120c1ad83950276)) (q (w 0xe041be8383073a 0xfc184815306ae 0x8418e831b00a2 0x1460a68199003e) (w 0xd6209dc4470ef1 0xc6c300813b02a2 0x9445b80e28333 0xc1407f81510efa))) (q (q (w 0x5c007846e83bb 0x5400f80e2840f 0xe0410383588517 0xc1414581dd08ea) (w 0xe8c1d483c101fe 0x6660cc8a2715ae 0x8402887fb0ed5 0x4cc14541dd8036)) (q (w 0x17f40c98ce28727 0x2bc20c86db0d06 0xa5426f81b087ef 0xfdc14580e90262) (w 0x5400f81dd08c2 0x2141ca8309063a 0xe8c1e08ad702a6 0xaa20d8c0510542))))) (q (q (q (q (w 0x8940b88191019e 0x7ac2c98bab065a 0x1a344e185b509be 0x63c34186870c66) (w 0xcb20eeca2508c2 0xd62154c4610326 0x118426f82951426 0x27cc14143f7944a)) (q (w 0x17142de8193016a 0x774512846107ee 0x25ba066c9c3019a 0x284c47782950a6a) (w 0x270c06683590032 0x3365128461031e 0x14d40eec80312dd 0xd6401f801911de))) (q (q (w 0x1f221fbca2508c2 0x28da237c6e10faa 0xfdc51284610a56 0x2b5c1d183c1019a) (w 0xea4150818f0362 0x3360a980510332 0xd6c3d484650471 0x289423088670fea)) (q (w 0x102a0d8c14d19ce 0x10ac0d84239829a 0xc6c11c865f084e 0x109c22385568363) (w 0xe7c67381b1017e 0xc6c02882a10332 0x1de20ccc14d019a 0x3340cc83a5077a)))) (q (q (q (w 0x2fdc196405180a2 0x14ac3b585bb11de 0x9a447a40cd831e 0x11820ccc3311356) (w 0xfc0258019019a 0x107418d8a550636 0x45c0ee41b1829a 0x20544338198822f)) (q (w 0x45c36788ef13a2 0x2fc23083050a6a 0x2ac1438017003a 0xd0c1cf81b1084e) (w 0x14c40a6818f0636 0xf7c0a982a1031e 0x4c42c2411780a2 0x6c61a1814e8333))) (q (q (w 0xa540eeccd10f91 0x32c477813101ca 0x2ac143801f003a 0x11ba065c52b0362) (w 0x6c429580cb0332 0xe0409b84748197 0xf041ca80cb04d3 0xe8c16782e7031e)) (q (w 0x32e5138ad70752 0x392196c10d0b75 0xa5414d8c4b0266 0xcb462687c90e1a) (w 0xf0456b85550542 0xc242f4432d8746 0x118436087c9019a 0xe5440e87ff16a2)))))))) (q (q (q (q (q (q (w 0xfb418640cd859e 0x249c38185e90552 0x14ac36085bb0f7a 0xaa60c783d70206) (w 0x77c27f8af904bd 0xaa402587fb02ca 0xb641ca8343019a 0xaf2066c14d0756)) (q (w 0x6c406642a990ca 0xb3c17380cb065a 0x1e408b83a30752 0x1441ef808502a6) (w 0x32e1ad86c480a3 0x3362df8bc308c9 0x11e208bc0510111 0x53408b839d07be))) (q (q (w 0x75427a806e82a7 0x1354433803100df 0xd44267846106b6 0xc74176804b0032) (w 0x11f453741b1873a 0x27d4289430d95de 0xc340a981b0865b 0x54e028811707be)) (q (w 0xf7c0a9831d06b1 0x27644994153822e 0x19ea0d8c7bb08ca 0xafc0d8866b1236) (w 0x6c63fa835b03d6 0x1fd40d8835b0199 0x6c640b84da819b 0xc3623289270d09)))) (q (q (q (w 0x3360668aeb08c1 0x1df406685330cd1 0x45c1ef815300a2 0x33608b83df18d2) (w 0x23340b381491035 0x643208481099e 0x213418c85db15d6 0xc64673814d1182)) (q (w 0x14406683a10736 0x3360a6811707be 0xf7c0288a2502b5 0x33408b83a10906) (w 0x1446a941538636 0x1df4149876482b7 0x7c17e89c10a1e 0x125443c82d50042))) (q (q (w 0x5341ce837d102a 0x2e542828a4c82cf 0x59c018804b08c2 0xe7440a837d0c52) (w 0x56c1ef87c506b6 0x189a0b3c14d022e 0x7a218cc35b0946 0x12c38b831901fa)) (q (w 0x120c25084a914fe 0x1440ad87c502ce 0x56e066811707be 0x59e33485e90cc1) (w 0x29fc07e804b0919 0x1c5c51440fd8906 0x3f607e816d0096 0x5b20b3c53302cd))))) (q (q (q (q (w 0x7c0b3881314fe 0x207401f83590612 0x1441ca87f501fa 0x1c8c066848302b6) (w 0x54c08b83db07be 0x3fc145896281fb 0x3f453c8c1682cf 0x1440668483022e)) (q (w 0x5dc2bf815481fb 0x12c4058ad90376 0x5b60a687c5017a 0x5de0ab8bab09d5) (w 0x219c0bb87df0375 0x5b42308a7f0a1e 0x6641ce82ed0f8a 0x56c07e8083017a))) (q (q (w 0x14408b83db07be 0x2a841b7806e82ef 0xcc22a8bab09ae 0x24bc3fc846103de) (w 0x6640bb88191642 0xbb40ad80cd017a 0x20c08b83df073a 0x2a82037c0fd00a2)) (q (w 0x75440b81778d76 0x2064497803303de 0xa4a019cb2108c2 0xbf44e081bb8a1e) (w 0x12541ac86df0042 0x6ec53f41e98f8a 0x6ee0f4804b0032 0xcc0dd8017116d)))) (q (q (q (w 0x54c1ed806f091e 0x3f41ce82ed02b6 0xce028811707be 0x8cc03b823d0fb9) (w 0x6438b406f873a 0x5b453f850f0526 0x1de1ce82ed017a 0x118414a84df1031)) (q (w 0x5b449080e682db 0x1de05e80771642 0x1bc03b837d0171 0xf6c019808f0122) (w 0x3f41ce815b07be 0x5340288083022e 0x4c4666888e8067 0xdf401f8239004a))) (q (q (w 0x5b4148406f829a 0x27141a98b210042 0x1de1ce8c5b017a 0x5343e288cd12f1) (w 0x20640bb892e811f 0x219c0ea8157011e 0x1dc018804b08c2 0x10ac1ce82ed00de)) (q (w 0xc4c19a835080df 0x54c019806f08a6 0xf7c07e839d02b6 0xce0288083022e) (w 0x1be46289271225 0xd6c18684650da9 0x1be1ca806f0f8a 0xdf43718a651785)))))) (q (q (q (q (q (w 0x1a0c48986dd0f8a 0x1bc1ce82ed0daa 0x54c0ad80fd0066 0x534028811707be) (w 0xa1412585b280ef 0x23e27b825103de 0x19d438a824b1275 0x55c46e84a9011e)) (q (w 0x2d443c80310dfe 0x1184395843108aa 0x23e2f48309144a 0x2e634284310d29) (w 0x17a404783090471 0xbb41ca80770172 0x3f4019806f073a 0xf7c066815302b6))) (q (q (w 0x115203bc051022e 0x244c159866b0862 0x1bc03b835b138a 0xf7c0a9815b0066) (w 0xb5a019c051022e 0x8e41898015199a 0x1be0a6837d007e 0x20c01980ff0efa)) (q (w 0x3f41ce83df00a2 0xe3c1ce4033822e 0x45c1ef87f50f52 0xce0a680510066) (w 0x1492028cb5b0751 0x14e41604077893e 0x1ea41ce818f0066 0x1f4028408f829a)))) (q (q (q (w 0xf7c4f040b98066 0x23c23980b9010e 0x5343d483bd0066 0x3e41ef890a810f) (w 0xcc024887d06ae 0x169c3d64087810e 0x219c05cc7c9011f 0xb3c07f87ff08c2)) (q (w 0x21f41d180f91166 0x15542cd80490542 0x33601980870102 0x11845718cfb0171) (w 0x259c02480f9050e 0xf041c084730f82 0x2e60a687a9077a 0x3f60198081031d))) (q (q (w 0x77c06a816509c9 0x20405c80cc822f 0x21e019808700f6 0x2e602681170f85) (w 0x3360a68a990745 0xb3c16883fd0ffd 0xa1c07c80b9019a 0x21c02684c50542)) (q (w 0x1b7205cc0330102 0xaf41fa8a730396 0x11841ca811b1002 0x21c11380810542) (w 0xe7c05c803300f6 0x204028814d06fa 0x534019837d077a 0x45e1f983d680a3))))) (q (q (q (w 0x20741d180c50199 0xcc040808700a2 0x3202028c0330092 0xf5c46d83f10ad2) (w 0x21f416c80f901fe 0x21c1ca807906ae 0x12423080fd00f6 0xcc02880810542)) (q (w 0xc2419e41538172 0x1a140c9804906aa 0x2e423080810542 0x14464281530dd2) (w 0x119a028c0870066 0x48c05cc35b1156 0x541e08ae682a7 0xd541d18ad701f2))) (q (w 0x54c024859b10fa 0x48c0f582bd052a 0x964233404f809e 0x54e1ad83830b5e) (w 0x54c1ab82d9022d 0x1ec043839500f2 0xcc024805101fa 0xa3)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459644815663473045342135771150),(1,16949685328359529442341665865445228578),(4,995415378846400626),(19,6494033124652429222030),(20,114363102503057),(25,116012369559703),(26,927820696128839695),(32,8671010171515831754866),(39,4543789653333262970595955978919953),(40,7785458344843744649232),(41,100065826226209),(42,12214255649),(43,123707273224246),(44,37887237359087562859652910133361606792),(45,564568665895151981096003018889),(54,594282251809214597388112937128),(55,7822351841238105399441),(59,8523292077347652821106),(67,123709219790999),(71,117651703988256),(73,132503634886711),(74,6862873395895801954336),(77,8302030246898272804978),(79,126454306676795),(81,8855495628299160641650),(84,450590),(87,8043618172539943247899),(89,436899746691670033),(92,8265105230251302854688),(99,986391685037899935),(101,941318850158059568),(102,7896161342681060163726),(103,5829734127279257632800),(104,37782510941182860168790047),(105,15436824666),(106,113811266068653),(108,118210050777247),(109,67706708650214640843178016),(110,981870488727281691),(111,86871888756769),(114,544759510679549847462653173908),(119,10671472695),(120,123709487775768),(121,584374197137547163711541747852),(122,720663361889681553),(128,711654513233231905),(129,1008923976758140986),(131,569518614619144127645485342746),(132,1080993118353334442),(135,1080987066341130273),(137,15436873824),(140,85771571626017),(141,123155772538913),(143,968376734893449369),(144,986406528108871734),(147,65892287042749350055206967),(149,72544293924472767756083348),(151,1013428125940572305),(154,1058472919313989746),(157,1013430326574760093),(161,571997215260460432664879874222),(162,123155906494497),(163,14905419600110310195234),(166,229),(167,102816619053134),(168,1008920126588837921),(172,1035914785378320417),(174,70730425570698809547391072),(179,8265132248550935265313),(180,95665095409696),(181,1035927981665935533),(183,3947959048583220944913),(188,842273745968218226),(194,1058470170803470504),(195,1080990919330046118),(197,8892371075658583056529),(199,1753174),(202,11745468561),(203,32040223802814887383883816),(204,8117274542246364086417),(205,1080966727188471920),(206,8854941611871271845920),(208,8892389092256384262289),(215,579423646275164647812227350559),(216,554663030919919810373921423391),(218,2312459644815663563120083932143647),(219,1115162498626862554142646482961081441754259482),(222,70730241089731879131857010),(225,1013429227600052344),(230,4462667441652123926058495919726737),(232,131957033337013),(236,12550791288),(238,70730056491684550664486938),(251,8412728721339046895761),(254,1085492866602901679),(256,819687571465699354),(258,7933041304633146048545),(259,8117279042546852552737),(262,517946946456313882),(263,355825057190502431),(264,596756014607177867081553363110),(265,100617462112370),(266,102816485367922),(267,102816619585650),(269,8670811987840037240947),(270,8486340044054076768371),(273,8412539555311223431340),(275,10671595665),(276,68725651185696),(277,914274159763513375),(278,20771621605574722358532351492748804162),(280,121504424427580),(282,134702188298408),(284,954876934013632657),(289,8043618172539943731256),(291,1017933926738837618),(294,8301958157414907936913),(295,102266997989527),(298,103916131229862),(303,72846304054465343981478002),(304,1058472919918108847),(306,8523229028602338467990),(308,8302025743848468324497),(312,36269877760486248263516184),(315,123159933026397),(319,72845455256526777952116878),(323,963884131993116827),(324,8080520683831348682867),(327,69823103944628982751395872),(335,132506923425967),(340,1080959577744703520),(344,37783138157505163148353567),(345,1884215),(347,711601180475916318),(348,1277980),(352,12215115830),(357,14794739153262386675778),(361,96217939026070),(362,69823399137573463825432678),(374,1085485721925050566),(375,2434168959531839468935591106019362),(378,123155973857376),(379,131957033328807),(381,8855446081008154804368),(383,53198934889711963091353740),(384,1049459124130234482),(386,86871888511009),(387,321265106610177820609422879338280969666696),(392,1026923531123024026),(394,55011437963718945912832032),(400,990895283591422100),(401,15772434607),(402,297137347494716231541116469282),(403,914292853273387022),(404,1085494516071653521),(405,78620383592518),(406,72544293951498766519779442),(413,124258908258418),(415,120409074057391),(418,481935193277063238),(420,72846304054485687295729778),(422,100066161795102),(432,129208053096635),(438,53801811172329814988398618),(440,1342132619454136363),(444,91812375379982),(445,132505581248713),(446,1026937277300465809),(451,1085492868750647441),(453,1753203),(455,1491059),(457,8302025736698287300756),(460,86871888822305),(462,118211795902578),(463,120410819158130),(464,120410953375858),(467,119860996235379),(471,69823878811473873017741427),(472,526974488891007008),(473,123705729720470),(474,563016480049299488),(476,8523413693231168676015),(479,1026944424797200591),(481,85218258731082),(482,86871083253793),(485,1085494515534741673),(487,73752592532275843088703636),(489,29319845736439718850330655),(490,3579060207453001220110),(492,1085494518890553551),(506,62126433886240),(509,1040455772025577647),(511,2434136767347830231678982132613144),(518,1013428127752511641),(519,97314899492889),(527,1013430326775996573),(529,8412701701392563765405),(538,96768432914478),(555,508960090112655377),(560,1425454),(568,1040432681274695731),(573,194621209362531),(574,129208120270962),(575,15705358563),(576,15436898419),(577,15705333875),(578,8855495615104014434446),(579,6973675500414187045006),(580,986406527706718322),(581,100065759166496),(589,8338910223695510675570),(590,8855364976076176875535),(595,3948013104425213583391),(597,539789010548616072404778049552),(598,132505849684113),(599,563016477834666016),(600,941311152100073542),(601,13282196222757367775272),(603,579423644061276086305651294255),(604,95661538402321),(605,128108541313192),(606,131957033337000),(608,563012083009732682),(609,96768164479022),(613,1026941125456887965),(617,515043206896254627164032450700),(622,8523382168583667310797),(627,8855504637145870639246),(628,131957302050988),(630,131957301805228),(631,120408268603551),(636,1058466322915647630),(638,6862625694617493258272),(639,132503433502889),(640,1085494518957351078),(644,991347),(646,4612203985716956848159),(647,124808731189362),(648,134155586912370),(649,134155586650226),(650,134154512908402),(651,10469253151),(654,8080646800015688802418),(655,797195961876471822),(656,126458199785502),(657,1080966175620202557),(658,124256894992498),(669,14352107383980324208694),(670,986402681496395916),(671,69823841881953629843873951),(674,72543814313632103021019278),(675,37783396411922744837668895),(676,4464621025927287406624),(677,68727597342752),(678,563012079788089376),(684,15089887040847405711394),(686,544997680473178137),(687,4612167936026800947247),(688,14794739135668052885538),(689,129206173704365),(690,113811198918822),(691,355810211904405535),(694,508960090381475872),(695,968374535870169230),(696,8855419053355559501905),(698,1080990919330029743),(699,14757935753601934344246),(700,14905509706191610757174),(701,14942313105852063088706),(702,15052993570294320398402),(703,131953543487632),(704,851243555451494426),(705,4169319975268645077023),(707,932341340804661275),(708,1302583),(711,1026919682966675601),(713,30789479948305),(714,129757607059571),(715,1058466321506164850),(716,4624946529148891009929788924305553),(717,120410483581087),(718,747675611052834848),(719,15053083658781287170102),(720,85770228736031),(721,123314123386405014953541657),(722,4612122917624323768337),(723,68723436552224),(724,86871620321313),(727,123155504037921),(728,8523377665534265466995),(733,14362476560),(736,1008924524702572577),(740,508950193568604177),(743,837756395867996190),(747,7453272829182474403985),(749,1058471271926030543),(752,1062978720179241074),(753,986406529451376754),(754,1017933926604423282),(756,409872651033993247),(760,119861331779699),(764,1053962173599563979),(765,126458199769116),(768,113810057953313),(772,100065759158304),(776,1013423729169260689),(785,788221202644033568),(789,1013431425616298014),(795,563016481593065531),(796,539769061058762446553242501160),(797,6494033124652630605969),(798,70730646787499302584705038),(803,990912328907784307),(805,972895731106570441),(806,8560329705974331482318),(807,127005875372078),(808,1080990919330308294),(809,123616834470149993273892898),(811,842274297670320242),(812,941311152100073486),(813,70730204155700339211731036),(814,6752183903911109984282),(819,15436791990),(827,39881302521181481559271841915175305356),(832,127005874331694),(840,3948040130970779901969),(850,128657223237738),(853,103911969792025),(857,981897974974750798),(858,124259042738290),(864,14631485530),(865,8117414155484147163281),(866,544997684231667760),(867,117659825176744),(868,15436791923),(869,38884584363287158843326772909483229210),(870,8855473100955106795552),(872,72544183090835353116205070),(882,38884340952089902412507166854064029743),(886,1013410532143874201),(894,1058448729051447410),(896,123314123386405015691821122),(900,15705358442),(901,842273746773524594),(902,1040432126820319264),(903,1884275),(904,8671010171515966210162),(907,113812742430862),(910,571997215223593968314986627186),(914,436899196600541213),(918,8892389116448459006066),(919,508960089509019718),(920,125359158403281),(921,113813011112078),(922,1026942225773822109),(923,102264782405689),(925,1035951069798907993),(926,1080987066072694873),(927,932357836364963985),(928,66196436693305054948753422),(929,360331405596942367),(930,8264979067335235330075),(931,1058473471284658290),(932,1026940026482163865),(933,68726725247035),(935,797223999422857246),(936,837748703581560864),(937,124259646742642),(938,8523422700980246069390),(939,8412692695292820635790),(940,1053962167894270027),(942,124259109585010),(943,1058448728514699406),(944,842274297670189170),(945,62126165450784),(947,8855419001678512980000),(948,8338730024728659574810),(949,1884374),(950,129206576603281),(952,1753270),(953,1884342),(954,8855198355534348337206),(955,120960977551503),(957,481917598943272974),(958,123155906691105),(959,544988887400505376),(960,1013397337400287374),(961,1062978720179503218),(962,124257230536818),(963,62125561430054),(964,118211527385238),(965,69520134538887693346340978),(966,72544220187049265643176050),(967,68723436617760),(968,1044962122311065775),(969,1013428124329910414),(970,968361891486449817),(971,1080993118353596618),(972,995357646566055968),(973,932341340871843994),(974,14315123789751940145186),(975,86322065391674),(976,62871558931740610635374734),(977,8412728729038447321295),(978,1040449725382910154),(979,1008893737302753358),(980,1026944424327389391),(981,8338914727845095194738),(982,1753212),(983,13825917006),(984,43433863757841),(985,66524480462880),(986,12214829143),(987,1040432131183337622),(988,1008923976489705526),(990,15034138720),(991,113810192195741),(995,98967590600828),(996,14362820666),(997,14362591262),(998,123709622239385),(999,12215107614),(1001,120960977592474),(1002,8264843972540554166331),(1003,56220658931238753836417056),(1005,8670987639217533354032),(1008,102816283885727),(1009,96218407960608),(1010,96217939001494),(1011,563016477834477593),(1012,11812519982),(1013,594281948618137126052138016799),(1014,15033876576),(1015,837770147146154099),(1016,8855495628300301713522),(1017,436899196936232992),(1018,13960339654),(1019,120960977617103),(1021,1040432130981970062),(1022,1040443126635159694),(1023,7896143326083057901743),(1024,12483526717),(1026,842273747780182166),(1027,8560329705972183711912),(1028,126454307119132),(1029,113812004274351),(1030,8892375592454766067885),(1031,15436333086),(1032,8486340030308973068315),(1033,842273197621723251),(1034,1085492868750647503),(1035,123159933321309),(1038,1080987070167130256),(1039,68723235094557),(1040,4612167936026263920666),(1041,792727553399988360),(1042,968361341596418201),(1045,8265127745504016564378),(1046,1026944424931295389),(1047,932341340938920081),(1049,927828394321231905),(1050,8633616709034997047322),(1051,563013731203112989),(1052,563012083009683516),(1053,62126433755153),(1054,11878760480),(1055,11878727712),(1057,127006882013353),(1058,990912328639144095),(1059,1085485721589465289),(1060,8855491084563197567006),(1061,15772434587),(1063,8670879535235095822396),(1064,15772434575),(1065,66524144861216),(1066,1058469621383405766),(1067,1058448728581857422),(1069,463901001410535438),(1071,96218677321870),(1072,96218408771726),(1074,131953073455153),(1075,131951059410991),(1076,120960977551519),(1077,1017916332539568242),(1078,68917073721255864999002226),(1079,972895730905194646),(1080,1013428127551529110),(1081,71032952232058840738758770),(1082,563012083009585200),(1083,4169446089253156413471),(1084,1040449725315760270),(1085,1085496717980573866),(1086,13960339611),(1087,8412728729038447386839),(1088,8412710711340798935190),(1089,968388282987135177),(1091,126456320385082),(1092,1026944424662982860),(1093,123155906756641),(1094,120410617782426),(1096,1026944424931451080),(1097,14765744338),(1098,120960977657970),(1099,1099002568590942322),(1100,103916332548273),(1101,129204361674911),(1102,1099002566443196530),(1104,67707963312575267686416417),(1105,594281949282553230759247872096),(1106,846779546565165170),(1107,4612199482117329477663),(1108,8633918500793740501106),(1109,123159664853081),(1110,842273747041992818),(1111,508950193568473105),(1112,544757696257672149703024877713),(1113,123705729695889),(1114,119311374598343),(1118,1098993770350174322),(1119,32438814507037),(1121,1080957378722119729),(1123,1017928976990388338),(1124,562999985160208415),(1125,2535600812172468987102535841210397),(1127,32439150051353),(1129,123155772473377),(1130,120410953048178),(1131,1080943078560579598),(1132,481939042305957930),(1135,4612167956919938048026),(1136,109963579097225),(1138,986406529921523826),(1139,436892599530545169),(1140,93469629595694),(1141,1008859097048940576),(1142,8412701704137785655410),(1143,1058472919582457970),(1144,1085494518957400233),(1145,544988886527975456),(1147,563003285842886688),(1148,65893320042408579321774112),(1149,8486475169637500305608),(1150,563003285641101341),(1151,129207784521915),(1152,824246703410585742),(1153,66498742218954119836795020),(1154,113810125045910),(1155,114363102126230),(1156,114905475416096),(1159,990912325283471514),(1160,562999985160208413),(1162,16108011632),(1163,131949717233711),(1164,1080981022584717456),(1166,119303521927200),(1167,1017914133046280306),(1169,968374537346556018),(1170,1058472919582482546),(1172,563003285842837578),(1173,8855477611153751400563),(1174,8486484176836486152307),(1175,131956831862896),(1176,126458870571104),(1177,119854821285981),(1178,129207784669403),(1179,129207784571087),(1180,1008926173902381086),(1182,562999985160142879),(1183,1085496717980852429),(1184,360331405596811281),(1185,8855364939788803498016),(1186,120410617757883),(1187,8265132239754842243105),(1188,8855364983774905753642),(1189,1080950781651591198),(1190,15839617250),(1191,1080987069696835665),(1192,121502545084448),(1193,1040450275608510671),(1194,123157852938333),(1195,66524480274457),(1196,109406776320014),(1197,53330005327897),(1198,1026924631440031901),(1199,69823841746828046554751146),(1200,15089999657227509891106),(1201,123155906789409),(1204,4612167953620597465117),(1205,72543814002831494883180576),(1206,13825368142),(1208,103366643867762),(1209,8302030238648714027038),(1210,1008926171352203296),(1211,1080993118353318058),(1213,4612231017211802509404),(1214,8265069173412978876431),(1216,986406526565662834),(1217,8523413677836462268531),(1218,120407261962385),(1221,118207567044691),(1222,968376736504078450),(1223,120960977158287),(1225,7969961796231957798986),(1226,563016481593196636),(1227,118761684885575),(1228,986405980031377523),(1229,1085494518957662409),(1230,120960977641586),(1231,8412683683694915084441),(1232,990912328974811250),(1233,972895730301067417),(1234,1085496717980950733),(1235,120960977551517),(1236,129207382007965),(1238,1058466323385000050),(1239,127008761258150),(1240,508960090113040416),(1241,12415631392),(1242,16443408573),(1243,842273197286178931),(1246,571997215002210520882378014834),(1247,66498484090637877469454481),(1250,127008023118031),(1251,8523364149779661291552),(1252,87971601817742),(1253,103916131229846),(1254,8412701696994047139994),(1255,1058472920455176334),(1257,1058473471284396146),(1258,563016481593065532),(1259,15089945614031377539106),(1261,1026942225639629000),(1262,13893156945),(1263,8855364983772758269967),(1265,986405979695562867),(1266,1058466873409724530),(1267,8154429267762761384050),(1269,114905475383328),(1270,120410416423054),(1275,126456119107681),(1278,103366643802266),(1279,4612231007314720849945),(1280,1013428126947156118),(1281,14905419600110645796898),(1282,12215058489),(1283,4464621025927287398432),(1284,977349845126438944),(1287,100615783858237),(1288,8671010171516301705330),(1290,129208119681138),(1292,102816485294234),(1294,571996610391591634844800704626),(1295,1085463728873414798),(1296,562982392168710161),(1297,563003283695067153),(1301,12214255646),(1302,1013397337870123150),(1303,968391028141899890),(1304,436897547668422673),(1305,537328847096122236276697055372),(1306,1040428282691272873),(1307,8634058113479888273455),(1308,481935743771074586),(1309,1010196854678518973768973959200),(1310,486447590205251631),(1311,86871619608606),(1312,8412701705241055846598),(1313,1067482319471370445),(1314,62129386938385),(1315,968374537144442910),(1316,121509928083611),(1317,481939041164943407),(1319,103915862720668),(1320,103915862761628),(1321,8412701700842472407194),(1322,8412701699742960402574),(1324,1035927981598662798),(1325,1035946125889749142),(1327,120410416078998),(1330,563012079787966481),(1331,968374536943952026),(1332,1040432681274695830),(1335,1040455772025569454),(1336,32438814482449),(1337,8265082711149895884847),(1338,111607611670570),(1339,8855495622802609111210),(1340,1040455773166624934),(1343,8523413693780991590574),(1345,11031603344631304355874),(1349,93468018745393),(1350,508939196640264221),(1351,981871589849776161),(1352,8855495625550381531290),(1353,1040450275608436886),(1354,62125561430030),(1355,8043618185727237677083),(1358,1080950782457413665),(1359,2028481148540517493253328098009114),(1362,32988503212049),(1364,126458401571015),(1365,129207784546474),(1366,927828394320977935),(1368,123154966970401),(1370,554644290319046350903282720827),(1371,96768768688283),(1376,6973711525362110013470),(1379,563012083009675293),(1380,4612231017210728382493),(1381,436899746691678225),(1382,15772336283),(1385,100615985537177),(1386,101716571013289),(1387,121510666354899),(1388,842269349196808334),(1391,981868288160776281),(1396,1080950781652107297),(1398,436892599262240785),(1400,67705601931157303491952669),(1402,941318849084186656),(1403,66497598520821549844570252),(1405,7969961829223346978968),(1407,1026944424327389329),(1408,7859263322892843270280),(1409,12416573609),(1411,86871620124705),(1413,981871586695684126),(1414,1008908577555218464),(1415,8523233530552564129959),(1416,6863017556719449718934),(1417,8486340005566337114144),(1418,72544072590563283458965672),(1419,8892398125847945208020),(1420,8855446063958139985952),(1422,132501755133982),(1423,1040455772025569327),(1425,11812593830),(1426,100616052662425),(1427,1058472916629209118),(1428,129204831371294),(1429,129203220455454),(1432,8855364996965891448886),(1433,270248416590946333),(1435,65288783476248604570755208),(1436,7600878300365559554063),(1438,68725987016733),(1439,66526963531801),(1441,8670996655768945770638),(1446,11812593819),(1447,1080990919329906854),(1448,13960339627),(1449,96218006151325),(1450,355810761995763743),(1452,1013428124397068441),(1455,1013406134097330321),(1456,8855477611151603654824),(1457,98967590600824),(1458,1058472370632253582),(1460,539796867865386212505317269533),(1461,968375087236792473),(1464,8412728729038313152669),(1465,124806650757288),(1467,981870489063325789),(1483,563016481123041337),(1484,1040432681274720431),(1487,1040418382992457758),(1488,4612231017211802509372),(1490,8375664084311025746090),(1495,486447588594638895),(1496,3948017612972643278879),(1502,1035914785915191329),(1505,981863890114289680),(1506,968374535937319057),(1508,87971601760401),(1511,122408351372412926619615298),(1512,1753191),(1513,3948040130970779901981),(1514,819741997626818590),(1518,7600896313666168029216),(1519,12215091228),(1522,2535548817784198423396314847182882),(1527,584374197137547170308611612812),(1529,66196547657538609962229900),(1531,1053944579064004651),(1533,2914833288017047978015),(1536,7674566196924947480712),(1537,85771571437601),(1542,14362787964),(1544,1053962166686457949),(1545,7969817691493806317718),(1546,1026919682966642856),(1547,15436529779),(1548,1053944575439527979),(1549,14631223386),(1550,8855477611151536537768),(1552,1491068),(1553,7600896314764337471503),(1555,9664126992),(1556,12483739706),(1557,14362984526),(1558,10604044318),(1559,1080947480969617441),(1561,16107044919),(1562,16107618416),(1569,83571206004825),(1570,85769960824925),(1572,8855364980473217122336),(1573,14362574876),(1574,16107880560),(1577,37783396411922744770560031),(1578,8154384211972057055372),(1580,981886981669904411),(1582,15436562490),(1584,9664618512),(1586,837756402579472434),(1587,1053944575707963435),(1589,16107069552),(1590,131956831314032),(1592,1040450275608486038),(1597,1040455771018895529),(1602,129206576603295),(1603,8523422700980246143126),(1606,118209782218911),(1607,927820696128970767),(1620,12683968544),(1624,1966177),(1625,87421510402193),(1627,945838393240854617),(1630,11745411121),(1633,56825306493165181198278796),(1635,1008919576832491553),(1636,1035914782559707169),(1639,837735508972265504),(1640,70729023419943536560660506),(1642,824246153520562329),(1645,126458467917914),(1646,563016480049291296),(1647,4612231007314721071136),(1650,132506923425937),(1651,8892357580805170086086),(1658,68722698223645),(1661,85772108693537),(1667,100065759068192),(1672,123709756268689),(1676,65289816399338940839149704),(1677,837755302798901281),(1678,15704965226),(1679,70729023050632425472737306),(1681,70728875764892618084179994),(1685,15436726350),(1687,1008926173902356513),(1691,1053965468711075873),(1693,508965585724760078),(1694,981870490875019297),(1695,981871590655082529),(1702,481928594797748241),(1708,1884284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33416780b90ffd 0x48c0278461050e 0x204024807b010e 0xcc17a80510066) (w 0x106c56b404f810e 0x12407782c080a3 0xb02019c04f0066 0x14e40c7404f8152)) (q (w 0xf742018756810f 0xcc32540b9829a 0x3be01983e0819b 0x18f207ec3a70011) (w 0x53423084830286 0xac62a80e6822f 0x50e0a682d68247 0x1ea20a9c14d0e91))) (q (q (w 0x534444415b829a 0x5de0a6875682db 0x5520ddc14d0e21 0x5343984155829a) (w 0x7a60a687348397 0x267a0f7c14d0f19 0x5345204233829a 0x9460a687548497)) (q (w 0x295212cc14d14a5 0x53457f4285829a 0xa860a687a28517 0x276a16bc14d1029) (w 0x53444042f5829a 0xc4e0a688ec861b 0x273218cc14d190d 0x5346734331829a)))) (q (q (q (w 0xd4e0a6886c867b 0x22421abc14d1379 0x5345b843a5829a 0xeae0a6882c8753) (w 0x1621c3c14d070d 0x5344ae4059829a 0x7de0a681f687af 0xdf21edc14d1829)) (q (w 0x5342ed437d829a 0x88e0a6822287bb 0xc1a108c14d0421 0x5342654307829a) (w 0x7f60a681fc87e3 0xd221f9c14d1685 0x5345084349829a 0xc460a6831087ef))) (q (q (w 0xeba1fec14d0e39 0x5342cc43af829a 0x1060a680408817 0x108a12fc14d04bd) (w 0x5341df441d829a 0x108e0a6858e877f 0x21fa02dc14d00b5 0x1c4070414d829a)) (q (w 0xb14525846088a7 0x31c222ac67d0592 0x17a2237c9530066 0x279223cc2c7058a) (w 0x269444b81430792 0x1aa2246c47d0e5a 0xb142aa869d1252 0x185a247c69b058e))))) (q (q (q (q (w 0x11e434d449188f2 0x10642c386168927 0x11e616382c508f2 0x130224bc5290d4d) (w 0x126635182c9058a 0x128e16282c30e5d 0xf72254c72f0d39 0x28b42fb44c588fa)) (q (w 0x1eaa058c0ab0162 0x1a9a265c47d0146 0x11f449a44cd8a5a 0x1e0c26a874a89b7) (w 0x1aa42cb831f0cfa 0x133433184db0856 0x1aa426086a289b7 0x1a8416482c50aaa))) (q (q (w 0x19f445f85f68593 0x31406480bf060a 0xb2626d82c889bf 0xb2616484970d3d) (w 0x131435084990d51 0x1a6429a869f0d2e 0xb1416484a8892f 0x1a8c24b84998586)) (q (w 0x128e251869c892f 0x242224cc4990d45 0x7b426f44a98856 0x258c254853d0c92) (w 0x178c0628011017e 0x126434b831b1126 0x1a7435184970742 0x12a443e44978592)))) (q (q (q (w 0x1fdc1f885e31806 0x1a741bd84ad0636 0xdee1d084970592 0xd2c01c8a1f0c91) (w 0x5c059834b8b6e 0x185c24b82c50586 0xd2a059c2c90d3a 0x2cc2f1801b1596)) (q (w 0xb1416186170222 0x235424b82c90d3a 0x2602059c37b0d2e 0x10ac44942c98102) (w 0x198c16480b30697 0x1a9a059c3a1099a 0x125e34c837b8a56 0x10c42a340b38166))) (q (q (w 0x123e059848e8933 0xb1c16283c302f1 0x2cc34d84cd0cc6 0x1a7c0d287fa8787) (w 0x16dc2948649007a 0x185c14a883b041e 0x53c1e1808112e2 0xb14161837b0d32)) (q (w 0x123c35184cd0cc6 0x17a430b437b8d4e 0x20423c43c38092 0x2cc34d837b0cfa) (w 0x133433184970d2e 0x1a6c1bd867d0922 0xdec22a44798166 0xd54065869e88ab)))))) (q (q (q (q (q (w 0x1154350831d10f2 0x7b435384970d2e 0x123c35184790c92 0x1a6c16382c50786) (w 0x1a5c1bd867d0166 0x19f405984928197 0x128c06543c386f6 0x1a6a22ac48f0d46)) (q (w 0xdec33e80b30162 0x106422a83c30c2e 0x2cc34d82c7058a 0xb1416180cb0656) (w 0x2ce14d8b328163 0x32e23781cb0f49 0x1f8a161c5270d4d 0x10040bb42c584ba))) (q (q (w 0x2c20bbc2e108de 0xc8c53740b18586 0xb3c0dd42c388fa 0xcec11a887b03de) (w 0x1d1c0be847d0a22 0x21ec0f74235826a 0xb3c1ce849b02aa 0x4d43a3817d08fa)) (q (w 0xcb20f7c2c3046a 0xe8c58b83e504a6 0x2aac1fb823503de 0x1d1c09a847d0bc2) (w 0xb343f841ef8586 0x84c3ae8b17097a 0x7bc0108783030a 0x4d43a3817d08fa)))) (q (q (q (w 0xe8c0dd41358586 0x11f4555814305be 0xc74439417d826a 0x7be2768149097a) (w 0x23bc2f0839d0aaa 0x11f40be82cf1556 0x94c03688c6846b 0x5241f18b4f097a)) (q (w 0x17842aa84ed03de 0xb3c55583f711de 0x8d423e817d0eba 0x1b4010878280db) (w 0x7be2aa87f082fb 0x1b40be84c905a2 0x52c1098806846b 0x2c3c0c242c388fa))) (q (q (w 0xb0e23e89d30586 0x12f40c3814b1621 0xb1e23e82c305ee 0x149448f814b1629) (w 0xf7c19181ab058e 0x50c27081bb05c6 0x5f4264813508fa 0x7ba09ac23500da)) (q (w 0x1b40be84c9059a 0x11f4521814280db 0x8d40be806d026a 0x4d6223847480db) (w 0x5f61cd828b08e9 0x26c20f7c39b0285 0x28640aa4235996e 0x69e0d3875f15b2))))) (q (q (q (q (w 0xb1e22883bd0619 0x93217bc1ef0619 0x23dc335432b9162 0xcee085862e865b) (w 0xdee0a183f71525 0x19d438f84af0d1d 0x74416143a38e42 0x52c60e41d18432)) (q (w 0xccc0d481d10a4a 0xe741bd82cd1556 0xf8a0e8c47d118e 0x8661fb837b073a) (w 0x138419988ff03a1 0x25220e8c21908fa 0xb0c63d818900ca 0x11f4428852502aa))) (q (q (w 0x159c4a1418988c2 0x90445083211002 0x2d3c2898157136a 0x2c9c0c4814b0426) (w 0x118427081d10ade 0x24dc428801313ce 0x68c0d58783066e 0xb4400e80210352)) (q (w 0x11f410c8aab031a 0x86455588d500da 0xdf43b6418988fa 0xfc0b682fa8347) (w 0x7461ac835107c2 0x2a42109c2e10ca1 0x6ac477847d003e 0x9060d589768433)))) (q (q (q (w 0x19a161c40707c5 0xe040fb806900b6 0x1a605888ca80b7 0x15ea165c0b10595) (w 0x2c42be42fb8162 0x8b6058822c8643 0x168a199c0b1179d 0x2c41ff43518162)) (q (w 0xdee058870086b3 0x28ea0dbc0b1036d 0x2c454f43c38162 0x2c60588be487bf) (w 0x22b2188c0c30621 0xad40c683ff817a 0x52c0a4897103ae 0x97432b878b02ae))) (q (q (w 0xaea20cc19b08c2 0x1064228c971052a 0x66c230810b13be 0x1e7222ac629125e) (w 0x195c0ab8b550a76 0xaec12e826f04ce 0x25c431482950216 0x9140cd8461131a)) (q (w 0x1ae41e8863f0df6 0x3241894479892a 0xa5459f871e891f 0x1bac03e80c70bce) (w 0x1222063c8d5091e 0x83c2308a190846 0x54c2e383e105b2 0x31c314808311ce))))))) (q (q (q (q (q (q (w 0xc2418d88ad0d72 0x123c214888d11aa 0x31e1d086eb0192 0x118419f848713f9) (w 0x1ae410788d50036 0xe941f0851d05b2 0x10a42128309029a 0x3241d080c7083e)) (q (w 0x5341fe892e890f 0x2040618845111a 0x31c1d084870c52 0x272c13c40c7891e) (w 0x96c4b882570eea 0x1c7c61a852d042e 0xff62038915092a 0x1156497898d08a9))) (q (q (w 0xd0c243c14f125d 0x11e461a445588aa 0xff42f3845508de 0x248c03b825a88ab) (w 0xff41f28c35042e 0x1a4303407788aa 0x4b409987210c52 0xba43c484750e3e)) (q (w 0x1bec004807705ca 0xf9406386dd0c7e 0x121a034c45507fa 0x1a403bc34308de) (w 0x47c314406987fa 0x1bac0878c2f0222 0x1bac4948720821f 0xb940c487150616)))) (q (q (q (w 0xf8c1ca80770d72 0x31c36e806907ca 0x1dc16f891480ef 0x31c3b3407787ca) (w 0xfa4034810f0dd6 0x53c61a406980ee 0x12542bb40778686 0x99c20c826f0ac2)) (q (w 0xaf415d817303ca 0x18a44ef82950216 0x2044b884610bce 0x30d4122819b00fe) (w 0x18fc37d806900ee 0x3b4057406987a2 0x24e122809280ef 0x2b5a057c0ed0c01))) (q (q (w 0xa244b840c781fa 0x297c019842881fb 0x21f208fc31b018a 0x148c55285c706fa) (w 0x5a2099c28708c2 0x2fc18281331002 0xd0c0a7811f073e 0xd52099c3a1050e)) (q (w 0xc6c00b813305ae 0x2a942dd4133873e 0xfc4182880108c2 0x47c1a1814f05ba) (w 0xe7c19e84ad0bc6 0xc6c142804b0852 0x2a9429a85c282d3 0x14d434541738536))))) (q (q (q (q (w 0xc140c785fb02e6 0x9f40e9417388c2 0x5a43b5419b857a 0x1e820b4c31b0bc6) (w 0x1df4445815106fa 0x3fc18283f1088e 0x1940df81ac84b7 0x9417c80230a7a)) (q (w 0xfc1be81a30472 0xc6c14240658636 0x53c14786cc835b 0xd0c0a78b0d0686) (w 0x6b4025886508c2 0x178c1a1814f00ca 0xe7c12d81690856 0x47c18d84270852))) (q (q (w 0x10a41cf82cd08b6 0xaa2032c31b084e 0x1ffc4008285007e 0x53c032825907e2) (w 0x96c0b485e30686 0xc6c2138429073e 0xb743fa4065823e 0xfc025817302d3)) (q (w 0x111c0ad83a5035a 0x109c2f1839f00ca 0xd0c0a7831b0852 0x5c4f64065823e) (w 0x2924449417380ca 0x18ea0dfc0650266 0x13ec24285450ac6 0x133c186807f0272)))) (q (q (q (w 0x1d4c23f8b6509f2 0x5c00e81bf0286 0x224c0b983a50636 0x47c0328133017e) (w 0x8242958c64837f 0xcd40a183c90a2a 0x6fc43c8355031e 0x5c099889302e6)) (q (w 0x53c08f8065017e 0x92a032c31b0686 0xb8423782ed0776 0x19208fc0650716) (w 0xac29e41338a62 0xe6c0a182d7043a 0x211c032841d0066 0x12c25c41738636))) (q (q (w 0xc6c2cd83550c4a 0xdfc57886e6837f 0x5cc30181bf06b6 0x1a2c2e18713053a) (w 0x194099818f0a5e 0x2032099c11f095a 0x293c52881490976 0x6417b82910526)) (q (w 0x211c142803303d2 0x26640648945084e 0x19418d811f0266 0x47c43382bc823f) (w 0x299438941339002 0x221c636852f0b86 0x19409984610ff6 0x4ce00b801d023e)))))) (q (q (q (q (q (w 0x50c404852f020d 0xc6c39f87fb0e66 0x5c00e80ab00ca 0x21e45898c6c820f) (w 0xc6c298852f031e 0x118408f8065002e 0x19a083c133020e 0x37c1cc838103ee)) (q (w 0x31408380ff12c6 0x18b2083c0170022 0x2a7431786271742 0x3fc1f980f90267) (w 0x12406f40af815e 0x47c03280af007e 0xfc02582a8815f 0x200408380af023e))) (q (q (w 0xa12057c107035a 0x2bc05f831b0096 0xb3416d81d081f3 0x872083c31b083a) (w 0x1b2403281070066 0xc6c4f1403380ca 0x41e05780bf00ca 0x32c4d484831255)) (q (w 0x2bc07c8033020e 0xce08f80650636 0x266408f83bf0aad 0x2962019c03300ca) (w 0xcc025831b10f2 0x196025831b050a 0x3244b188010579 0x2d340f180bf018a)))) (q (q (q (w 0x37c580848a815f 0x11cc00584211002 0x2bc30883a502b6 0x12c1aa873310be) (w 0x32405f801d0636 0x19401980c50112 0x2c0447080a48017 0xa12032c3bb0782)) (q (w 0x2e18d804b0016 0x19cc34684af0e31 0x1240a840af8e36 0x346408040f9835a) (w 0x4d407c410181fe 0x2aa416782f90202 0x3fc01f834f05ce 0x6b402480330112))) (q (q (w 0xfc06f80f90276 0x5a2080c1ad0092 0xc6c21383a50542 0x6b4024810102a2) (w 0x4041df80f88203 0xbe468c8d0681f3 0x11a423687f510ce 0x118401980890aaa)) (q (w 0x111c07c803f0016 0x1f4c22182a1074a 0xa8444181ad0092 0x40618d87d3074a) (w 0x178c21380cb182d 0x118a083c0330636 0x3e429c866b0f72 0x41c019818f0202))))) (q (q (q (q (w 0x3e618d84270856 0x2d9424082b30241 0x3e400b803307ba 0x305c3d586668203) (w 0x3e4064810108fe 0x348c33041018066 0x2ac00584610a72 0x21e40c780c9017e)) (q (w 0xc6c4778033002e 0x14c408080f9003a 0x5c0808879031e 0x1092005c31b01f2) (w 0x97422840338742 0x196a080c69501f3 0x32400f895511de 0x22b41ff872713ee))) (q (q (w 0x195c0ab81d7031a 0xd0c076845d0202 0x41e34a814f0072 0x1eb43b0807f0bd9) (w 0x1c9c15f825d04de 0x41c3788555122e 0x22a43e341078d2a 0x25c40d582ad0556)) (q (w 0x7044b8411f87fe 0x47c13982750f8e 0x42c18285ed07fe 0x41c230411f81da) (w 0x1d643b4410784f6 0xaf40f1885708fe 0x2ac19f80170dc6 0x2e640d28295115a)))) (q (q (q (w 0x404083821712e2 0x1c9a080c14f04f6 0x173445986f1167e 0x6340d284610f62) (w 0xa5406185ed0526 0x3e412b897100f6 0x85c080862f029e 0x3fc10b87e081f3)) (q (w 0x3e607c811f0c5e 0x136425982fb0b21 0x40627b84f502ea 0x41e06180b71001) (w 0xaf208fc5350da5 0x2d340f1810701fe 0x3ec040811e820f 0x7402387fb0e26))) (q (q (w 0x162433d4107820e 0x252c2e74107820e 0x4ee43b8460823f 0x5a621180711985) (w 0x18ba0b9c1110c29 0x2dcc0c241758222 0x6fe04480a6835b 0x2cdc05084070111)) (q (w 0xbc4192408980e2 0xaf415f89b1044a 0x7061328a688143 0x51c15e81b90aa5) (w 0x193a0dcc22912c2 0x14520e8c1e31406 0x177a0fbc23b045e 0xea4481421d81e2)))))))) (q (q (q (q (q (q (q (w 0x10dc15c422f8802 0x2e4237423993aa 0xc5c19840b984a2 0xf942f883e68477) (w 0x96623f86b48497 0x9360178af70499 0x1a1212dccc90dcd 0x5fc1ed417382e6)) (q (w 0x258a0f0c1df03c2 0x149c0a24265934e 0x2c05f89e704e7 0x1bc2132c26512c6) (w 0x1c444c417582ea 0x9f6012819901ce 0xbcc13e841b07c1 0x50c003806300c2))) (q (q (w 0x6c18b8bf302a6 0x258c44580ff004a 0x258c13280bf0efa 0x1184556811684cb) (w 0x128403f816b1186 0xbcc3c48899055e 0x1c41c880e705fa 0x8400a801b0516)) (q (w 0x109c1cd8393065e 0x120c20384751126 0x3fc2aa80bf0066 0x99400584471352) (w 0x22c41e088928043 0x842d4802501c6 0x99407f8447017e 0x10ac0be84208043)))) (q (q (q (w 0x18b409989d5063e 0x3fc15c81050c5e 0x101c2aa80df060a 0x8440081178732) (w 0x261467d402184ca 0x243a099c0ff0f2a 0x3fc0628133088e 0xc4c29980548267)) (q (w 0x18a0b5c07d19aa 0x11fc47283570606 0x26b4224844b03d2 0x15429980330f56) (w 0x16bc5e2803b004a 0x8409980ff02d6 0x234c03e80f482d7 0x4cc07f816b0236))) (q (q (w 0x8601080c50042 0x46c03e8bc911a5 0x60400640f581fe 0x3d2006c06300ce) (w 0x1940a140f58b82 0x3fc11983e305b6 0x33ea032c15300fa 0x4ce22c83bd081a)) (q (w 0x220b5c11d0b69 0x173414e87bf13aa 0x3fc215811d0b96 0x194063416b82d6) (w 0x11340b580f1081a 0x3fc0b684750266 0x2dc015822e80cb 0x3fc2278475080e))))) (q (q (q (q (w 0x4ce5ac8cfa8057 0xac032416b81fe 0x155433b402b82d6 0x2724007846b104a) (w 0xac07f80b70f7e 0x3d401080ff0266 0x3c408a82b8801f 0xae07a800f044e)) (q (w 0x3d4015807d0f01 0x1852007c00f0076 0xa54055820d0216 0xe741e080e501c6) (w 0x8407f805515f6 0x189a015c00f0732 0x42c58386291742 0x4ac14a859509a2))) (q (q (w 0x3fc1ce83c101ca 0x8400f833b0732 0x2122032c01d001e 0x18a40f684f51656) (w 0x1f6230810b160e 0x7403288fb0ff6 0x9a032c00f0676 0x38c11e82af1132)) (q (w 0x9407f806501ce 0x1f2013c00f0732 0xcec0158027007a 0xe64078844d004a) (w 0xe241c6835b001e 0x9e1c2816d0516 0xae0c9878718d5 0x1a4a032c7430d6d)))) (q (q (q (w 0xae015807d8a4e 0x118401580650c4d 0xb943f787fb02ae 0x1fc1f28a2f05b2) (w 0x2a2c619402b801e 0xd1433f40f58abe 0x1f3c03280f50f3e 0x14cc1ce83e105b2)) (q (w 0x222032c055001e 0x2d34157805d046e 0x11340398199032a 0x194610405d8516) (w 0x133c015805d08c2 0x6640958017003a 0x1134039840b01ca 0xd6c007802101fe))) (q (q (w 0x5b41458389071a 0x18ba013c027070a 0x41430a402b8b42 0x81402a81270bea) (w 0x8401383051002 0x4346134027801e 0xd3408f405d804e 0x3c013855500ba)) (q (w 0x4342e2405d848a 0xe9c0368345173e 0xf941f182d905ca 0x17402a807f0f12) (w 0x20cc20385551232 0x8401385a9151e 0xe9a013c35b001e 0x1cc0cc405d85a2)))))) (q (q (q (q (q (w 0x258c02e8143058e 0x176445807f0efa 0x5144ea87431271 0x5c00e87fb08c2) (w 0xd1469b818900ba 0x34bc0b9835b053a 0xb9416c8cc70042 0x9c445807f05e6)) (q (w 0x3c0138175001e 0x842588d2e80bb 0x3c01382d9198e 0x253424f87ee80cb) (w 0xcdc0328d370312 0x1fc02e83e302a6 0xb9400780271116 0x14b402a405d85e6))) (q (q (w 0x9c02e8065828a 0x108c591405d801e 0x155a044c1c102ca 0x222c201877d070e) (w 0xf8207ac00f004e 0x268c032411f873a 0x3c01380f51116 0x1fc517402780ba)) (q (w 0x14e29b852f00a6 0xdf40a9846f04b6 0x3c445877d06ee 0x14c2e1405d804e) (w 0x56c203846f021a 0x9c1c0800f0b52 0x1b14316405380ba 0xd6c029894b0c4a)))) (q (q (q (w 0xdfc203846f15d2 0x9c00783810b52 0x334438402780ba 0x17623a83ab00a7) (w 0x16a43be80df080e 0xeac28b406581fe 0x3fc23a80530c56 0x1182066c00f004e)) (q (w 0x14a40a240f5808a 0x3c066812784b6 0x3342038126819b 0x5b402e40cd801e) (w 0x33444583990052 0x9c00780ff00ca 0x38c12680748053 0x5b4017800d002e))) (q (q (w 0x2423a8401080a 0x3fc01380210e1e 0xa444585a90732 0x22c4071405d801e) (w 0xbc006801700cb 0x146c14e854e801b 0x49e0078126819b 0x24093840708e9)) (q (w 0x3fc014805d0e1e 0x19a014c0270042 0x3940cc8899002e 0x5c13e405d804a) (w 0x49e012806b00c6 0x16c41d785170c55 0x8407f84750012 0xa42378027001e))))) (q (q (q (q (w 0xa744ea81448257 0x240ba842b02e6 0x4ac014802108de 0x8dc02e4133801e) (w 0xe9c03980a501ca 0x8407f807f07c6 0x4ac3be8963004e 0x160202ec133001e)) (q (w 0x5ae07180e50156 0xe9c1f18091024d 0x258c01380ff00e6 0x4cc007812b0efa) (w 0x17402a816b0042 0x940b9802101fe 0x3c095877d12c6 0xf3c08f405d8266))) (q (q (w 0x2ebc0ff8460823f 0xd0426a84e7024f 0x8dc052811f0286 0x34dc0aa830b047e) (w 0x23bc0028007038a 0x5c00e806300ce 0x3fc071816701ca 0x846978173004e)) (q (w 0x94014846f198e 0x3c095877d12c6 0x34da052c05d0266 0x6423088ef0ef6) (w 0x78c21180310036 0x3fc048806b00c6 0x940148173004e 0x294038805d0efa)))) (q (q (q (w 0x176007812b12c6 0x14035817f014d 0x22640e480f28123 0xb7c0a1809102aa) (w 0x9c07f805d07ca 0x4cc3be80250052 0x258c052807300e2 0x2fba02ec00f0256)) (q (w 0x1c0aa8143038e 0x5c0318067000a 0x1c4039805d1142 0x1df40128133014a) (w 0x3c07f812b12c6 0x5c519405d804e 0x258c07f88a101d6 0x101c13940918efa))) (q (q (w 0x24417a80cb0012 0x842048029004e 0x101c3be8963004a 0x5d2048c00f00ba) (w 0x732052c42b13aa 0x258c07f80a504fa 0x147c69b40a58efa 0x29400488ef039a)) (q (w 0x6401e801708c2 0x9c01881510036 0x50c01081730052 0x258c0a284030812) (w 0x3c02e84070efa 0x13a2053c091052a 0xd0418584d5024e 0x240c481671a6e))))))) (q (q (q (q (q (q (w 0x1df44b180251a5e 0x135406640cb998e 0x940b38340819b 0x292072c77d12c6) (w 0x32c06680e501ae 0x26404e81c502ea 0x29c16a806300ce 0x5140128091052a)) (q (w 0x258c3be81730286 0x17420384030812 0x9c007802101fe 0x32010c029092a) (w 0x5b420084050752 0x222c1cc85a90256 0x3fc00780270042 0x239400d8c00801b))) (q (q (w 0xcc2f181e9000e 0x258c44580ff0182 0x39a007c00d0efa 0x2f40d180250012) (w 0x96a010c00d01fe 0xa647780278a6e 0x18c1c38219004d 0x55400280290036)) (q (w 0x3fc01082ad0556 0x1df4012800f1116 0x2f437e80550356 0x29da010c00d12c6) (w 0x24156831d19ca 0x84039894701c2 0x3c44580ff0356 0x258c012800d017a)))) (q (q (q (w 0xb7c12d40218efa 0x54c0a1885b060e 0x1ac1a081e30306 0x11841ff805501fe) (w 0x251c03980310bae 0xab41558155000a 0x8c0a880091142 0x258c01280bd001e)) (q (w 0x19643be888b001a 0x8469b8d2f09d2 0x22841568cc70062 0x3c01181510012) (w 0x343be8025017a 0x80c035402792c6 0x5540028027070e 0x251c15682ab00e6))) (q (q (w 0x8c0a880091142 0x2f4007888b01fe 0x1df44b18025001a 0x1c415580e0804f) (w 0x24e441c81748053 0x74c4508039052a 0x1cc1be8cc70012 0x80c0bf810f00b2)) (q (w 0x14411806303c6 0x69400c846102aa 0x34dc007818d033e 0x1df401280290042) (w 0x344458963017a 0x1cc02c405d81fe 0x1842fc817f06fa 0x50a002c00500c6))))) (q (q (q (q (w 0x24039806f05b6 0xab407380e10246 0x9c00d800502aa 0x94010802900ba) (w 0x3407f800f017a 0x9cc3be89631116 0x10041d48064800b 0xf04145400f804a)) (q (w 0x31a010c47501c6 0xeac223844d00a6 0x1cc14540218042 0x26da013c19908ea) (w 0x14c03180090032 0x9c23583ab000e 0x8420f83e300fe 0x3407f80bd004a))) (q (q (w 0x562003c005080e 0x4c46183c50d8a 0x2ba4039820701c6 0xd6c1c0815b0b52) (w 0x9e07f83ab08ea 0xae4134810512e5 0x9c182839901be 0x9e002846f00a6)) (q (w 0x5b41cc832b0b51 0x9c203840108d2 0x37a013c00501fe 0x9c05e887d0702) (w 0x1732013c005001a 0xcec08680f1000e 0x9a015c02b0c5e 0x12013c0050aaa)))) (q (q (q (w 0x4342e5402b8056 0x16602a852d0f9e 0x16a420382f31346 0x1fc609405d800a) (w 0x39c156815500b2 0x1740a183390052 0x9c07f846b1232 0x101c00680bd0aaa)) (q (w 0x1c3a014c0050b52 0x4d423a8009075e 0x3fc2d484070052 0x2122014c005004e) (w 0x26541d784810482 0x22f202cc42b0136 0x38c14583cd0a4e 0x42c57d805908ea))) (q (q (w 0x940788b070042 0x2f40148007001e 0xac013800d01fe 0x34fa003c0050aaa) (w 0xa9c31681170472 0x1c18282b9020a 0x152002c0050056 0x30c07b80810b12)) (q (w 0x1600280ff001a 0xaf2003c1f908c1 0xedc17d400d8532 0x23423187f303a2) (w 0xf0a007c8cf057e 0x7940f388cf0ab2 0x1182010c29d057a 0x28c2304027834e)))))) (q (q (q (q (q (w 0xae14e870c8053 0x17ca02cc3b908c1 0x1d1436a405d92d2 0x18e4c18b6080c3) (w 0x196341810309f9 0x19e0a0813f03ad 0x1b84305843307a5 0x63c29587bd0d26)) (q (w 0x1be0f08a6880d7 0x1c9a032c0650d09 0x1dfc35e4071914e 0x10cc1ef40738ada) (w 0x1bbc349860b011b 0x149c38186430dc2 0x24603b80ed12c6 0x1be0b281c100dd))) (q (q (w 0x19e204cc9b304bd 0x2643f6867b0a8e 0x3b44b188171002 0x1ba204ec0910126) (w 0x437b8605011a 0x258c0338077035e 0x1040c2408d81da 0x105c1ca88f10612)) (q (w 0x62440b81b1143a 0x1dc24a808d08fa 0xaf2020c0ed08c2 0x88421f82fb03a2) (w 0x23cc21d829b0166 0x19a42fe824307be 0x1b5c36a86830dc2 0x118401c80670082)))) (q (q (q (w 0xd0c0358093013a 0x24403b80ed12c6 0x1a4c28687268083 0x149c370806b8dde) (w 0x624127878480ef 0x7fc591408d88fa 0x23434686910b6a 0x2a5c3e4816504be)) (q (w 0x2460498061016a 0x97c218808d1a3d 0x1a143e48c290d2a 0x26bc04682e2813b) (w 0x11f40b2825f07f6 0x1fb421883b4811b 0x28e33c8c21053a 0x28c0b282c504bd))) (q (q (w 0x24c03b8091013a 0x16d44df81528123 0x1a3418586911326 0x2414a807f0312) (w 0x1f2421883b511f2 0x2d454b8c590d26 0x1861a180ab00c2 0x1a540c4807f11f1)) (q (w 0x27634287c91852 0x310c2f6826f001d 0x1fc47988a70e0e 0x14ac0c7818900f2) (w 0x9bc10e400f80e2 0x1bc40c4878f00fe 0x28c00787bd0dde 0x237c346400f813a))))) (q (q (q (q (w 0x304462940718d0a 0x1c40da86e90e32 0x184033800f0dca 0x24c04884610072) (w 0x1041a1849501da 0x14ac0a2400f80ee 0x3b40078005031e 0x1a0c14e8098801f)) (q (w 0x2cfc2ee40418dc6 0x152c31c406180fe 0x74c0f381e511e6 0x1840c486db0326) (w 0x10f402084610072 0x1b8c14e83b50872 0x1b8434186c11836 0x1dc00786d51a5e))) (q (q (w 0x32f415e400f81da 0x1554007404182ca 0x232412e8470801f 0xa7402040618f1e) (w 0x1554293806a80e3 0x199425786be80d7 0x1bba03bc67f0d7a 0x36a03cc3e908ce)) (q (w 0x24623783d907d2 0x1554342810311ed 0x28e4f587f4813b 0x29623783e905c2) (w 0x29e35f86b30769 0x1af405385550d5d 0x3c33f86bf053a 0x126c49281ac8167)))) (q (q (q (w 0xfdc237847d063a 0x31e23e88f1127e 0x12e02587170ff5 0xfa447b85550d09) (w 0x2cc04886948197 0x27604e86948123 0x29cc25b40918122 0x27141ad838308ce)) (q (w 0x155423783e901da 0x31c170804b08c2 0x336048806b0166 0x1c6206bc0610f59) (w 0x24f43d640db8a56 0x35c23080db0326 0x31c04880cd031e 0x1a52035c06b0166))) (q (q (w 0x1e3c37840918196 0xdd40a98a0508ce 0x11bc1f489c506b6 0x2cc23780910aaa) (w 0x344377409180d6 0x12bc3dc832c8167 0x63c2aa87b50166 0x1ae048809d00d6)) (q (w 0x1b52025c2e10095 0xb842aa83e90146 0x3c35686c108de 0x141c5400f80d6) (w 0x24600287bc80d7 0x3e00781110aaa 0x154043c005010d 0x2460888090813b))))))))) (q (q (q (q (q (q (q (q (w 0xa5c52282eb0649 0x250441d82bf0532 0x190c2e581f506ce 0x2ce01587268147) (w 0x1f429380cb8e3e 0x1522066c38f001e 0x1182068c1f506de 0x115c2e540d784c2)) (q (w 0x120a06dc3e90dde 0xb8449581c310aa 0x37e293838b08de 0x2ba42f3803f00b5) (w 0x1ac06640e181fe 0x38e01880b8819b 0x1fac0c4807f12d5 0x313461a86eb129e))) (q (q (w 0x1b7439e819c81cb 0x1182073c00f0dd6 0x62438a81b50112 0x14b407280e700fe) (w 0x1ae424a8c35189a 0x3c38f86dd0d1e 0x18439040e5819a 0x30d429681b508c2)) (q (w 0x1b438a871f092a 0x1ae434786dd01ca 0x8d2072c0cd001e 0x29a43db81870a1e) (w 0x1f5a073c1650d26 0x281c23080e700fe 0x1a4c34287c906c6 0x28427b40e78cfe)))) (q (q (q (w 0xdec2cf40a186c6 0xa6414b80a113ae 0x1194233842f0e1a 0x3ae1b18245092a) (w 0x1bba079c06f08c1 0x1c0c32186bd01d6 0x281c340854881d7 0xf43fd40f786c6)) (q (w 0x1ba445188d9031a 0x3b42ba847708fa 0x62403f821c821f 0x6d43b186e904de) (w 0x125407b810f08c2 0x3ac295818f048a 0x103c59140f781ce 0x2240b2807f0bb2))) (q (q (w 0x51c21682fa8113 0xdac2a1826d08c6 0x1184503876306d2 0x16e414c82970112) (w 0x18d435880d10e1a 0x14ac0c780f70d5e 0x8a044c0e701d6 0xc2401281a910a2)) (q (w 0x231c1ca85e91096 0x265c1a2402388fa 0x2f7c0118719094e 0x1194233843307d2) (w 0x118461487710fda 0x125433c80a30b06 0x30a43d787ed06c6 0xaec32983208047))))) (q (q (q (q (w 0x10bc2a183f90a92 0x18c42328467085a 0xd8c011852d0cda 0x2243f687af1852) (w 0x22623e85748047 0x29a2051cadf1361 0x594051807f058a 0x306c2b88a0708c2)) (q (w 0x1ab437086d50d82 0x394066800f0046 0x130423b85748047 0x1b434680a38616) (w 0x8c00780e50d2a 0x1fc50040d1819a 0x83c15f82d90e6e 0x394068846103da))) (q (q (w 0x8c036868d0616 0xb0c13c40d1819a 0x1edc0c38b030a1e 0x39e0b28a690382) (w 0x1672068c0d10f91 0x1fc078803d04de 0x1eb445780e70b9a 0x59403087270eb2)) (q (w 0x8c03680e5001e 0x74a030c0d1019a 0x7b401c85a718ce 0x1b4072806108c2) (w 0x18606880cd0046 0x19fc386829d0d7d 0x1b8a030c0e500c2 0x4ec34181650c46)))) (q (q (q (w 0x18435686830db6 0x334011806d01ca 0x346100867880c3 0x10dc61040e5816a) (w 0x14b402b85f31762 0x306c3d78c2901ca 0x8c03680611a3a 0x2943754023819a)) (q (w 0x27745034061989a 0x12c072c461014b 0x1a4c34287c905c2 0x63426a85e081cf) (w 0xa6414b800305de 0x91424a870d0ec6 0x190c044846103da 0x8c03080e70e06))) (q (q (w 0x11ba075c00f019a 0x3ac295818f0426 0x8c066800f08fa 0xafc1f6810081d7) (w 0x12540fa836f08ae 0x21207bc3d3085a 0x77c00e801302d2 0x172c02287fb00de)) (q (w 0x594025818f01ee 0xa5438c870301da 0x3de386829b0c16 0x2fdc0f680030ec5) (w 0xa6414b80f708c2 0x1c0c12284950e1a 0x18407386ef0c86 0xe075800f0046)))))) (q (q (q (q (q (w 0x7c00a80e90bfd 0xaf443c82950536 0xdf400083c70062 0x281c0e584b70dd2) (w 0x2714230835b03da 0x14ac0c7846f0096 0x18407380eb0006 0x334007849501da)) (q (w 0x1182001c023048a 0x5dc02580310002 0x12543478c4d0e2a 0x1d8a000c06d048a) (w 0x12c20384610e6e 0x3c200ac7c908de 0x12c20384610aba 0x2cc295818f08de))) (q (q (w 0x3c0018001002a 0x1e92000c023019a 0x1b54200815b14ea 0x12c230819301ca) (w 0x194423b847d0db6 0x1b74360846f05c2 0x3c00086830dc2 0x20a000c023019a)) (q (w 0xe02282510172 0x30d406d852d0629 0x1e200ac7ed07d2 0x11844e2835b140e) (w 0x3b43f680150006 0xe3b8846f186a 0x11bc00187cd0c11 0x8c00787711852)))) (q (q (q (w 0x143e440018002 0x1b43de40038002 0x7e0888015800a 0x135c5d780a308c1) (w 0x313438c830b0e4e 0x140c78c2b0a56 0x21412a84528047 0x1bc211801d004a)) (q (w 0x1860b281df0ff6 0x3c001801f0045 0x143608001019a 0x400287710002) (w 0x44406680148007 0x11403040158002 0x8e0488000803f 0x7c0188d3b08c1))) (q (q (w 0x1f24583871900b6 0x63c07f852b0b76 0x38400a810d000a 0x42c06683050046) (w 0x3b400780010006 0x600080050ee2 0xa6c0208aa508c1 0x182c4a889a88007)) (q (w 0x1a4c37783650006 0x4293896d18c2 0xc7c215884e8007 0x1192007c0191352) (w 0xf0a00ac35d087a 0x99c2ac801986a2 0x2fcc1c34023802a 0xb6098802d04fe))))) (q (q (q (q (w 0x9c40c5821f16c6 0x1e3c00780230bd6 0x79c0f28727053a 0x190c38182450336) (w 0x2b430580ab08c2 0x3e293832912da 0x82c018c02304e1 0x1e3c14081e703ca)) (q (w 0x3c393829d0b4e 0x190c381896d048a 0xe4293832908c2 0x1a4c377832908c2) (w 0xc000852712da 0x17d44008ac88007 0x1c4393400f8d2a 0x155c001838e808b))) (q (q (w 0x424687c88007 0xc9c3ed405b8006 0xd8c0768c2303da 0x132c081846680df) (w 0xd8c03784610112 0x4342805b0d1e 0x134a02dc00308fa 0x21442e5882b004a)) (q (w 0xaf40f181eb063e 0x50c25a87470c9a 0x11f447889a50bca 0xa745668025891a) (w 0x1234046872708c2 0x12340c7805b0a56 0x12343b880030002 0x16e2ab80030002)))) (q (q (q (w 0xc02006c00d0141 0x91c12989d31096 0x30ac037c47d0312 0x1ebc001805b0002) (w 0xe000800b00b6 0x32a02dc8010e19 0x149c00186930aaa 0x1e62aa800280e3)) (q (w 0x6ea038c071071d 0x11f4221879700a2 0xc0378079126a 0xe038847d0002) (w 0xc23e87ab0ee1 0x244001c00100e2 0xae422389a880a3 0x1440008003020a))) (q (q (w 0x1a4c00786848007 0x2b40208cd0801f 0x10640085270c16 0x3e1c78003001e) (w 0xc241899b0715 0x312420489a280a3 0xb7c1fd84611632 0x1dfc039871e80df)) (q (w 0x1bc44bd86ea80e3 0x63c03886e90dde 0x1bc2037c48300de 0x2bc2b686ef12f6) (w 0x14403780770746 0xc000800f03d2 0x18dc378400f8856 0x3c0b981450222))))))) (q (q (q (q (q (q (w 0x1f2007c0ed0856 0x191a020c0030082 0x7ba028c2cf1336 0xe2c05f84250476) (w 0x144000800f0082 0x3c00184830002 0x7b4006400f871e 0x1af434986ef0e3e)) (q (w 0x18c28484610c86 0x3c0018483092a 0xe2a006c06b071e 0x2c006400f9256) (w 0xd943a0400d8002 0xd635e85cb006a 0xccc2a883b10595 0xd7c1ae85770af2))) (q (q (w 0xca423080390e82 0xe84393829d006a 0x1a4c3818495031e 0xd635e82450dde) (w 0x1a4c056829b03b9 0x11602286928083 0x26740a1802f0681 0xc2428384b503d2)) (q (w 0x28f4263835b09aa 0x16ec30581e307aa 0xe43d8804103a6 0x1a4c022846117ee) (w 0xf4435e87190dde 0x3b40a28477006a 0xbe0008003001a 0x117c1bd82fb0371)))) (q (q (q (w 0xc243bb405187d6 0x11ec36384c704fe 0x1564098858d043e 0xf0c2f5842b0666) (w 0xd7c028802108c6 0x79c1ea801506b6 0x1040e9860b03ca 0x2fdc3d880390b76)) (q (w 0x1254393804508c2 0x1c6434986430e06 0xbc47883d10d7a 0x514000800d006a) (w 0x155c00186ef01da 0xbe00580008043 0x86000800b0041 0xd601080930cf1))) (q (q (w 0x1bbc3b887991129 0x401a871f0d7a 0x840768145001a 0x11042a34021805e) (w 0x842fa86951002 0x10ac04a402f8d0a 0x1e7c189803300fe 0x3401787c90822)) (q (w 0x118a017c6850002 0x200415d85430696 0x400683a10042 0x1fc05f8312806b) (w 0x97c58181f704f2 0x24741ab40418742 0x224c21584490896 0x3400080350742))))) (q (q (q (q (w 0x2644108460806b 0x11614e85ff015a 0x12d416f83790949 0x11840f4897d0326) (w 0x1bc402280411126 0x3b41d080350dd2 0xbc00680010006 0xd61948460805f)) (q (w 0xbc020c52b031d 0x182017c5570042 0x2440174045807a 0x1862968120805f) (w 0x4030802f0ee1 0x2c0178021001a 0x1843b8400d8002 0x2fdc01c8a948043))) (q (q (w 0x155438f806308c2 0x34241852712da 0x1554006402f8006 0x11140a6835680c3) (w 0xe8444980638886 0x313401587ac80df 0x34030806f0f92 0x4ea015c001005e)) (q (w 0x31342dd8719008a 0x3b42958c2b0f92 0x3fc002818f021a 0xbc07683050aaa) (w 0x2c001802b001a 0xae1c780038002 0x18c01980ab01a1 0x343b88c290042)))) (q (q (q (w 0x6000802b0006 0x2006c1210ee1 0x1c3c000c003013a 0xeac1d480528007) (w 0xbe0008c5c8057 0xfd2022c0b501a5 0x46ac4053813e 0x18e1d08a5a80c3)) (q (w 0x8840f881f3032d 0xa0c46485a707ea 0x1c605a829d0f1e 0x155437740738e3e) (w 0x1a4c370829d0562 0x1c0c00184bf00e6 0x1ce03086930dc2 0x1de14e84991261))) (q (q (w 0x1e662e855519b6 0x245429486f300e1 0x1e429486d9097e 0x4030807318ba) (w 0x1ce14e86ca80e3 0x135c14e8b970f1d 0x1b6403b8555122a 0x11438480730a52)) (q (w 0x1c40308001005e 0x1dcc000876b0006 0xc7c12c40458002 0x26a038c60b0892) (w 0x14a440886e70056 0x178c019807113ee 0x2b43b580ab0742 0x3b402280030002)))))) (q (q (q (q (q (w 0x8c44f2402b805e 0x91c28a847f0a32 0xa741d082810412 0x4017802b0ed6) (w 0x1dcc02280610006 0x262c47b40038002 0x50a015c431082a 0x1182017c15310de)) (q (w 0x143b54045853e 0x6001800100c3 0x118a001c797084d 0x1224230405180a2) (w 0x20dc285891080e3 0x1de55a86f080e7 0x10203cca0908dd 0x3bc017407d800a))) (q (q (w 0xbe0a182db02a6 0x137418783351341 0x2262778460810b 0x2361f4846f0e75) (w 0x22aa048c32308c1 0x57c230408d811a 0x2560d484608127 0x118204cc1db08c1)) (q (w 0x594230409b834a 0x11e02384608143 0x1182026c04d08c1 0x584230403d807a) (w 0x2b60fd84608147 0x1182057c80b08c1 0x226c23040b38ffe 0x2e60e7878a816b)))) (q (q (q (w 0x29fa05fc81308c1 0x28d423040cb839e 0x34655b8460819b 0x1182069cad508c1) (w 0x2d7c23040db8ff6 0x3963c8846081c3 0x1182073cba508c1 0x299c23040eb96c2)) (q (w 0x3c63f2846081df 0x118207bc4ff08c1 0x1e6c2304101969a 0x4161e584608207) (w 0x1182086c82f08c1 0x2e64230410f8446 0x45e10884608223 0x118208fc56508c1))) (q (q (w 0xc44230412383fa 0x4ae5a98460824f 0x1182098c95f08c1 0x97c230413383b2) (w 0x35606a8460826b 0x118206cc0d908c1 0x2184230413b85a6 0x41e0838460827f)) (q (w 0x11820a0c7fd08c1 0x7c230404b8096 0x50e002818e803f 0x1de37780770da9) (w 0x18ba017ca2f005d 0x4aa0a2c6290a9a 0x430a412b8252 0xc7c0628002828f))))) (q (q (q (q (w 0x135c15282ee8007 0x54629f846e829b 0x2a20acc22d08c5 0x32c408940a98002) (w 0x57e05482c082b7 0x56c309804b0f95 0x57c025c0a90002 0x1d465480e882c3)) (q (w 0x4f42a2857f103a 0x2d4408181e300be 0x504261807b0026 0x28407980db027e) (w 0x56c025804d02c2 0x12e06a810e8027 0x3fc3be801f12c5 0x7e0548055000a))) (q (q (w 0x17e023813f0205 0x1540ad80a1003e 0x4e054801301fe 0x28aa03ac001101d) (w 0x241a06ac0a90002 0x1d43b5808106a6 0x36e00980d50e1e 0x78c4a580f50985)) (q (w 0x1854317829d057a 0x36c06a80a10002 0x2d44239810281d3 0x3a402688e9027e) (w 0x36c00980d50142 0x1400087ca8027 0x28402f801301d3 0x36c00980ff00aa)))) (q (q (q (w 0x430940138152 0x27dc06a40db8152 0x458e80010c5a 0x1c02540f58026) (w 0x12e00980f702aa 0x3ec09d810d0279 0x134040856f1246 0x1554005804b0936)) (q (w 0x3d4009804508fe 0x35c022c0d50e1e 0x140c059404b81aa 0x39453c89af0fd2) (w 0x284009804b0906 0x1852025c0d5008a 0x409a825d056e 0x11406a80130096))) (q (q (w 0x13441f84c28167 0x4d412e80a10166 0x35400980450096 0x1142aa801e8097) (w 0x28402f80130096 0x12c02a80ff008a 0x27c15e40138152 0x7b40408905016e)) (q (w 0x1d448a8c5d0ed6 0x7e03080130ee6 0xe0c1ba802f0279 0x241c05b855501f6) (w 0x1dac04089050092 0x1d43b9801f0e1e 0xb840528628803f 0x5b41b987f4805f)))))))) (q (q (q (q (q (q (w 0xb84237802f0c3e 0x3372017c62d0f96 0x18b4005862f1616 0xbc58e80010c2a) (w 0xbe000801f0026 0xbc022c0050f95 0x2a4160802f8002 0x12e04083188093)) (q (w 0x3212026c02f003e 0x1340c7802f15ea 0x1e9c480405f8092 0x255c2ef40a5824a) (w 0x1dc378829d014a 0xbc026806500be 0x17e1a180490016 0x118c0468ad30fa9))) (q (q (w 0x1b843778933072e 0x1340c7806500be 0x12401784950016 0x1314063404d803e) (w 0x155c024804d003e 0x2345698a36809b 0xbc00f84950026 0x1eb436088f70a56)) (q (w 0x12c0c787bd0016 0xbc00f804d0092 0x54402580ca8093 0x14ac0c7846f0802) (w 0x124017801f0026 0x7b4025808e809b 0x1a4c33c85550e3e 0x4c0548049009a)))) (q (q (q (w 0x46a009c02f003e 0x4a00fc2271202 0x24042f5404980fa 0x182c08c81150086) (w 0x3fc01787bf0092 0x4e054801300aa 0x1852017c54d0cf5 0x8940a64043828a)) (q (w 0x198401786748093 0x2a342f9402f8152 0x1c34312404b80ae 0x18a4317829d0a5e) (w 0x13606d81470002 0x225429080a10985 0x10ac49c81e3007a 0x29942b682bd0b5a))) (q (q (w 0x18a430f862f053a 0x4c00086150c32 0x10a01ec04d01b6 0x3c201ec03d0002) (w 0x2844968081018a 0x10e00980810fde 0x2c32026c01317b9 0x20409d405f83da)) (q (w 0x41c54585a680cb 0x7602380ef003a 0x18a03bc04701e5 0x20403b40638102) (w 0x2360628cb280fb 0x23e6588bd10dcd 0x1a14047801d0dd5 0x2a4658866b007a))))) (q (q (q (q (w 0x7665886eb00be 0x2843f481e311d5 0x2a4658866b0d0a 0x32c4375805f003a) (w 0x2a40318120803b 0x1d4387876b0026 0x95c2bf8278807b 0x143c3c98093086a)) (q (w 0x11c05a80950122 0x204070801314b6 0x41c53284aa808f 0x4ac023870901de) (w 0x245462e808101c2 0x4c3b98d2b0ed6 0xf403a870f003a 0x3232017c02f008f))) (q (q (w 0x1dac00e805f8252 0x31740298075005e 0x18ba017c047122a 0x18a430a870d053a) (w 0xbc00080a90c26 0xbc095805a808f 0x14e00e804702be 0x16e37680171201)) (q (w 0xc0364063825a 0xe017801d08fa 0x4c33f85c90b69 0x2843a787e880eb) (w 0x405486130c2a 0x1f4626408f805e 0x2a404780530cea 0x12c3304053805e)))) (q (q (q (w 0x149c667404b8152 0xc2c097807480fb 0xb24341806d0d1a 0x12c009867f0f92) (w 0x11c03e800280eb 0x15343d6400380a6 0x1f403a804b025e 0x740178053008e)) (q (w 0x181453885c4811f 0xa6c0b785aa8123 0x7b4026809107ea 0x1c62026c01d00be) (w 0x16ec29580370ef6 0x23c026818f1856 0x7b403e80750006 0xbc00e80130096))) (q (q (w 0x1b42001c04700a6 0x4bc0368867093a 0x19d46358c4d0592 0x2a402980470006) (w 0xe017801d0026 0xec00f401d81d2 0xc02a801d01fe 0x184001401f8152)) (q (w 0xde07f805a805f 0x1b2023cb250235 0x7c68881430a62 0xbe001801d005e) (w 0x15400e8063003d 0x20d2025c0a90006 0x30ac3d680dd16ee 0x12c68d8d3d0a56)))))) (q (q (q (q (w 0x89c00f8d11005e 0x740a180050026 0x2b4c2d7401f8006 0x2a4001805511a6) (w 0x7401b801f003a 0x7600180a900aa 0x14ac2dd811d0bd5 0x50c002801f003a)) (q (w 0x149c31640038006 0x24e200fc001003b 0x1f2c1da842b112a 0x1854316862f053a) (w 0xc2aa801f0002 0x62000c001008a 0x1f9c2ef4019802a 0x7e34286ef0de2))) (q (q (w 0xbe05080b50001 0xbc241804300b1 0x1c3c000801302be 0xde03d808c805f) (w 0x1c9a021c0810119 0x22ac00f852711fa 0xdc11382b90086 0x1d4200fc001071e)) (q (w 0x7e017801f0a4e 0x1a142df8a210de1 0x182c03987268087 0x7c29386930dc2) (w 0x92a022c001044e 0x323c040836512b2 0x149c1c5896d18c2 0xe3c00f802f0026)))) (q (w 0x11402180450002 0x1ac0018555005e 0xbe1138000803f 0x1b62021c0650001) (w 0x116294871319be 0x1142e58a230e4d 0x1dac021822718ba 0x12e06a8001007a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523870),(1,1966266),(2,1761313),(3,132503030833198),(4,995415378846400626),(5,1794255),(6,120408737988662),(7,1080990919330226291),(9,1695930),(10,563003285037490208),(12,123315045737123897560793113),(14,10604142622),(15,1523827),(16,120408738046066),(17,20771215915283921690592547077647237145),(18,22016489064315682414849040934225277587011343343648),(19,1058448727105191982),(20,8855495628299160141870),(21,64985297390511716848369690),(22,596753294007457792766359249038),(23,12483534993),(24,1393959927061603533463202827682964212740800544),(25,990912328974418034),(26,1085494516071407662),(27,986388934379643025),(30,15436832954),(32,1753209),(33,968376186748248110),(34,8486484125152124035104),(35,8264965591725289734177),(36,2535598340221989761005131152097314),(37,1035930179413483552),(39,12215115806),(40,170157800778038081998664433868884704247840),(42,12214255649),(43,123707273224246),(46,450657327019011344221692411935),(51,3154403342),(52,1080982120619196528),(53,942113),(54,1058472921126355058),(55,1040455223679311986),(56,986406527706218542),(59,1040432129908064302),(60,69823399115010378799210528),(66,8523382168583600185458),(67,450593),(68,120407261962286),(70,120407194779793),(74,15771983918),(76,96768433111086),(77,12550758446),(78,1490977),(79,126454306676795),(80,127005875298350),(81,127004935774254),(83,65894057772544544817512480),(84,1523767),(86,97318121644078),(87,113812004274222),(88,309515236545922659105659748386),(92,69520134538887692943245359),(95,842273196212117550),(101,8523413693780991590447),(102,1040428282355720238),(103,5829734127279257632800),(104,96768433020974),(105,101716235460654),(106,1523894),(108,118210050646062),(110,981870488727281691),(111,1080990919263117427),(113,1040449725315358735),(115,8375664084310824402990),(117,8855477611151603597358),(124,102816619135090),(126,986391685038006431),(128,11812429870),(130,1085494515199189038),(132,1080993118353334442),(136,1040432681274720302),(137,15436873824),(139,72844680538322124657705006),(143,113810863341614),(144,986406528108871734),(145,132503232192558),(147,12550660142),(152,69823841746828046554710062),(153,12550340654),(154,8892371076209278074926),(161,704545),(167,102816619053134),(169,119311441690777),(170,12081004712),(172,20771621605574722358554871140153098272),(174,70730425570698809547391072),(188,842273745968218226),(196,1058472920454709362),(197,8892371075658583056529),(199,1753174),(208,8892389092256384262289),(219,136128234695661931065241579828655627149338),(222,70730241089731879131857010),(223,534854781291855223646099546248),(263,355825057190502431),(266,102816485367922),(267,102816619585650),(269,8670811987840037240947),(275,10671595665),(276,68725651185696),(277,914274159763513375),(288,131957167767739),(293,981902929555538035),(312,36269877760486248263516184),(315,123159933026397),(348,1277980),(352,12215115830),(356,986406528176349298),(375,2434168959531839468935591106019362),(383,53198934889711963091353740),(384,1049459124130234482),(386,86871888511009),(408,986399382491603098),(420,8892371096552592826482),(428,297135835857889432578000748568),(432,129208053096635),(438,53801811172329814988398618),(440,1342132619454136363),(453,1753203),(455,1491059),(464,120410953375858),(473,123705729720470),(474,563016480049299488),(481,123315045737123898165157920),(490,3579060207453001220110),(491,103916399558813),(511,842273747042017394),(555,508960090112655377),(567,127008090284239),(574,129208120270962),(575,15705358563),(576,15436898419),(577,15705333875),(589,8338910223695510675570),(640,1085494518957351078),(649,134155586650226),(675,37783396411922744837668895),(684,15089887040847405711394),(695,968374535870169230),(705,4169319975268645077023),(708,1302583),(713,30789479948305),(722,4612122917624323768337),(724,86871620321313),(733,14362476560),(752,1062978720179241074),(807,127005875372078),(811,842274297670320242),(814,6752183903911109984282),(840,3948040130970779901969),(850,128657223237738),(853,103911969792025),(864,14631485530),(865,8117414155484147163281),(901,842273746773524594),(903,1884275),(914,436899196600541213),(928,66196436693305054948753422),(940,1053962167894270027),(942,124259109585010),(945,62126165450784),(949,1884374),(952,1753270),(953,1884342),(958,123155906691105),(967,68723436617760),(982,1753212),(983,13825917006),(984,43433863757841),(985,66524480462880),(990,15034138720),(996,14362820666),(997,14362591262),(999,12215107614),(1014,15033876576),(1024,12483526717),(1026,842273747780182166),(1031,15436333086),(1035,123159933321309),(1039,68723235094557),(1041,792727553399988360),(1045,8265127745504016564378),(1050,8633616709034997047322),(1054,11878760480),(1057,127006882013353),(1061,15772434587),(1064,15772434575),(1065,66524144861216),(1075,131951059410991),(1076,120960977551519),(1077,1017916332539568242),(1082,563012083009585200),(1085,1085496717980573866),(1093,123155906756641),(1102,1099002566443196530),(1106,846779546565165170),(1108,8633918500793740501106),(1109,123159664853081),(1110,842273747041992818),(1113,123705729695889),(1114,119311374598343),(1131,1080943078560579598),(1144,1085494518957400233),(1147,563003285842886688),(1150,563003285641101341),(1151,129207784521915),(1154,113810125045910),(1190,15839617250),(1197,53330005327897),(1200,15089999657227509891106),(1204,4612167953620597465117),(1206,13825368142),(1208,103366643867762),(1210,1008926171352203296),(1222,968376736504078450),(1223,120960977158287),(1229,1085494518957662409),(1233,972895730301067417),(1234,1085496717980950733),(1242,16443408573),(1250,127008023118031),(1251,8523364149779661291552),(1255,1058472920455176334),(1258,563016481593065532),(1275,126456119107681),(1279,4612231007314720849945),(1282,12215058489),(1283,4464621025927287398432),(1287,100615783858237),(1290,129208119681138),(1292,102816485294234),(1297,563003283695067153),(1304,436897547668422673),(1308,481935743771074586),(1311,86871619608606),(1315,968374537144442910),(1319,103915862720668),(1345,11031603344631304355874),(1354,62125561430030),(1366,927828394320977935),(1368,123154966970401),(1376,6973711525362110013470),(1379,563012083009675293),(1381,436899746691678225),(1398,436892599262240785),(1411,86871620124705),(1423,1040455772025569327),(1428,129204831371294),(1432,8855364996965891448886),(1436,7600878300365559554063),(1438,68725987016733),(1450,355810761995763743),(1457,98967590600824),(1460,539796867865386212505317269533),(1461,968375087236792473),(1502,1035914785915191329),(1505,981863890114289680),(1513,3948040130970779901981),(1514,819741997626818590),(1519,12215091228),(1533,2914833288017047978015),(1542,14362787964),(1544,1053962166686457949),(1547,15436529779),(1548,1053944575439527979),(1549,14631223386),(1552,1491068),(1557,14362984526),(1558,10604044318),(1562,16107618416),(1570,85769960824925),(1573,14362574876),(1574,16107880560),(1582,15436562490),(1584,9664618512),(1589,16107069552),(1597,1040455771018895529),(1620,12683968544),(1642,824246153520562329),(1658,68722698223645),(1678,15704965226),(1702,481928594797748241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x27c02280dd0cb9 0x1dac04081130096 0x406a803d18ba 0x22201ec0030aaa) (w 0xd403b807b027a 0x20aa022c0010006 0x11f44d2884b063e 0x138c24d81548097)) (q (w 0x23c4428894d0ade 0x7c001847d142a 0x28c42e5404d8002 0xd6001803d006a) (w 0x172c3d880251831 0x33544558035044e 0x4c61587bd0176 0x1f240c7852b053a))) (q (q (w 0xf400f82c90f5a 0x9600080d50006 0x16ec01b88ab11f9 0x312c0258c190f62) (w 0x1eb42958025008a 0xb240c787bd1856 0xc01e801f0026 0x1f22012c00101aa)) (q (w 0x10c12e87ad0f1e 0xc01e801f026a 0x2040c4403581aa 0x1ef451187c8806f) (w 0x29a021c7ad0b76 0x19fc35e86bf053a 0x16942da40458026 0x1732025c6830d2a)))) (q (q (q (w 0x2f0a029c71b1a9a 0x172a02ccc111a9a 0xa7402c83b51446 0x12e022804b00a6) (w 0x1abc2df8d4d0dd1 0x10c01b804b0d0a 0x7c009802f006a 0x9400080d5007a)) (q (w 0x1a4c1da8694803f 0x1b8c3ac8724806b 0x37441a40378c1a 0xd401b83b50dc2) (w 0x205c026815d008a 0x354012801f1002 0xc2aa803d0026 0xbc2958ab08027))) (q (q (w 0x3fc02380130286 0x2a400980550002 0x9ec000c0030aaa 0x4e1b080008007) (w 0x200fc0bf0001 0x6ac0004025842a 0xd60648000805f 0x201bc0c10001)) (q (w 0x2f4000403d8186 0x11614680008087 0x2023c2910001 0x85c000404b8526) (w 0x14e04d8000809b 0x202ac2ad0001 0x1c2c0004059815e 0x17e05c800080b7))))) (q (q (q (q (w 0x2030c86b0001 0x22940004063913a 0x1ce32b800080cb 0x203ac8a90001) (w 0x684000407781ce 0x226560800080fb 0x2047c9710001 0x22b4000409191fe)) (q (w 0x26e1eb80008127 0x33a04fc21b0001 0x53c00040a58006 0x2a608b8000814f) (w 0x2057c1790001 0x49c00040b3900a 0x2de4c68000816b 0x205cc1310001))) (q (q (w 0x4cc00040bb9432 0x2fe07e8000817b 0x2001c00306e1 0xa400040c181b2) (w 0x30e1ff80008053 0x2013c0270001 0x3e400040c58482 0x60348000818f)) (q (w 0x262034c9b50a25 0x112064c18102f6 0x10c182406980d2 0x24c2408850819f) (w 0x9e04a8773004e 0xc1414a883d0201 0x212c240804300ca 0x9e01380950ee6)))) (q (q (q (w 0x1c3c026875d00d1 0x14c013847f0ee6 0x9c060876a804f 0x12e029804a804f) (w 0x1ebc296802116d1 0x1643e78c211a3a 0xa40e280550572 0x14c00f80bd008e)) (q (w 0x214c02b4065804e 0x3340f18557149e 0x12c012806502aa 0x14c00f80bd008e) (w 0x22d40df4065804e 0x47c05688430b52 0x28c06680d30192 0x14182805502aa))) (q (q (w 0x94023806501fe 0x9c0258053003e 0x10603880408097 0x19943348bd30cd5) (w 0x1045ea87b30ce6 0x178418282b900b2 0x48c05e81c900aa 0x11c05d829502aa)) (q (w 0x7c2aa8053020a 0x34400fc0270096 0x2b1c60d404180a6 0xae461a8c211a3a) (w 0xa400f8043006a 0x112014c38f004e 0x1c0aa80251952 0xa4082804103c6)))))) (q (q (q (q (q (w 0x33c029838f004e 0x193a00fc01f071e 0x2f2012c0eb18f6 0x14c05c40298a4e) (w 0x7c0128029009a 0x1dc2804025804e 0x26405480070222 0x7c01280a100a6)) (q (w 0xa003c0b5004e 0x5c417781b31506 0x74c15f82a3054a 0xe40f682bd16aa) (w 0x149c39386430e06 0x25b46358495097e 0x312001c01d000e 0x1d8a001c0030902))) (q (q (w 0x7e0f682bd0092 0x1c9a012c9610575 0x149c38c8643003e 0x1c3c0018007092a) (w 0x8c012400398d6 0x6600c81e503ce 0x207a00fc35f06b1 0x3114305822904e2)) (q (w 0x1fc0598b6300fa 0x6463085eb0316 0x9140f281eb03ce 0x1c9c38186430716) (w 0x5c401840258a4e 0x754013c225054a 0x91401282bf057a 0x149c39387030c86)))) (q (q (q (w 0x149c37780070072 0xc2c19886e0804b 0xf9416c820f0612 0xf0c40f83e90c16) (w 0x1c0c321855904e2 0x9dc4c7802c8053 0x8a45b1842b188a 0x1c9c3778029043e)) (q (w 0x1b82014c5eb000e 0xa4055802b006a 0x6463085eb00fe 0x9140f281eb03ce) (w 0x1c9c37787030c86 0x266c47885270e32 0xe2c00180250906 0xafa012c007071e))) (q (q (w 0x945aa82bd004e 0x1c0c3218007048a 0xe3c29387270dde 0x1c3c4b680030aaa) (w 0xfc6304003803a 0x273c23783e908ae 0x31ac06f838b0dde 0x3a00ec0030a4e)) (q (w 0x3e001801d0906 0x1c3a00ec31d0121 0xfa44ba400f801e 0x1554293838b08de) (w 0x1c3c001800f0016 0x2e04f800380d6 0x3182007c5270ddd 0x1bc2012c96d1596))))) (q (q (q (q (w 0x10ac01286ef13aa 0x6c05f8869052a 0xe2c040856f011a 0x318200dc38f0006) (w 0xb64007896d15da 0x15bc040824b0076 0xe3c00d8003000e 0x32c60b400f8716)) (q (w 0x2c241800f000e 0x2041c5400b8716 0xc482800b0006 0x1ac001803d001e) (w 0x182c0f58cf48017 0xec2938c610e4e 0xe2c040856f0766 0x1c001800b071e))) (q (q (w 0xe001803d00d6 0x1a005c0830311 0x2c3b8400f8ec6 0x552005c7730006) (w 0x58c11f810910f6 0x184039808f005e 0x6e001847d00c6 0xad40eb818d0185)) (q (w 0x23c0a5814902ae 0x1c001805f00e6 0xaec14a808e804b 0x29c01c802504ba) (w 0x9e00d80070006 0x187c00d89f70c59 0xae3b180008053 0x222c014c0270051)))) (q (q (q (w 0x43b5402d8016 0xe4012825d0ec6 0x9600180a7000e 0x3e2aa800f0c51) (w 0x155400d8025147e 0x179a012c00b005a 0x29c01c810b152a 0xc061818d000e)) (q (w 0x941828bbd185a 0x2c00d802d0aaa 0x190c00c400b8006 0x14b45fd87030bd6) (w 0x19e44ff8668804b 0x308401285d50242 0x1ebc00380030fda 0x64401140259116))) (q (q (w 0x6415f81d304d6 0x2ce433285d50cd6 0x1a9429c86310cda 0x2c012818f181a) (w 0x256a011c88b000e 0x1884307862f0032 0x174430c861f0c26 0x66003888b0046)) (q (w 0x1c2c185550001 0x17433440238006 0x19cc33d812100ae 0x2c3d780030046) (w 0x8e04e87710032 0x184c2e88263001d 0x640118613010e 0x9740ab8072801f))))))) (q (q (q (q (q (q (w 0x1c0f6876303aa 0xbfc2de40198006 0xd4008801706da 0xae40c680930156) (w 0x55c04d81d70272 0x78c0f5807300ea 0xa5415d82bd04ba 0xe4063804d011e)) (q (w 0x222c00180a7000e 0x23a005c00f0016 0x1744001862d0d56 0x2e007800b0c3e) (w 0x62008c00300dd 0xc05380070072 0x5c5238762802f 0x1c00285550002))) (q (q (w 0x2c0078003009a 0x5c2aa8c4c800b 0x50c2958b068033 0x3c002800b0032) (w 0x13a002c0050f96 0xc7c048400b81da 0x12007c00308fa 0x6600282c10b12)) (q (w 0x1ef2011c003016d 0xc06382b9167a 0x1ec42dd40258046 0x30c113818d005b) (w 0x1401188ab004a 0xc00c8007014e 0x634459802c804b 0x1c00180a70126)))) (q (q (q (w 0x640028023007a 0x28140154005804a 0x1c0018343014e 0xe0c4e24019800a) (w 0x9629685cb0047 0x6401280230b65 0x1dc40038a050b26 0x140018343014e)) (q (w 0x141a180a70f9e 0xd0c05387730006 0x29c04e8003000a 0x6600180050686) (w 0xc1a180a70015 0x4a002c0050032 0x92415f400f801e 0x8ac048401383aa))) (q (q (w 0x1c3d78b1f05b2 0x11f400e800308fa 0x6659487730006 0x1b43b9401d8052) (w 0x3e00e8003001e 0x3c00d8027101d 0xc01780c2801f 0xc00783050032)) (q (w 0x1ebc0718012801f 0x1dc461a858303da 0x1dc200cc007000a 0x281c1ad8b31138a) (w 0x6433586790cea 0x13540ac4019800e 0xc0401985070856 0x23f40db881e8037))))) (q (q (q (q (w 0xdc5ef8c45054e 0x1c0c610801b0156 0xd6c0f180210c86 0xe43a0835d06be) (w 0x1c3f687af17f6 0x6e00183a10032 0x6c237808502a5 0x343b880050006)) (q (w 0xeb400f400d8006 0x104c1a38975002a 0xe418587030862 0xf44002808b000e) (w 0x271c3d7401b8a5a 0x306c61084310036 0x3c00687ed1a3a 0x2ac361401b8ee2))) (q (q (w 0x19943488a390b66 0xd2403c8431000a 0x17cc3b886690006 0x10c42a38295054e) (w 0x19cc33c867b0cd2 0x64006801b0cd6 0x363e78773001e 0x75c0c680350125)) (q (w 0x6f402d401982ae 0xc026800500fe 0x79c05880508037 0x1ca00ec2bf0576) (w 0xd7c00e825d0032 0x63c29583d50e06 0x19c00d87bd002a 0x1c00180a70072)))) (q (q (q (w 0x66052818e802b 0x9740218a0f0575 0x1403f8b6b015e 0x1b0200ec003009a) (w 0x31c00a801d0032 0x56001800d001e 0x186a00cc01b0f95 0x18b447b83ef003a)) (q (w 0xc00c80c70c3a 0x3c00680150c3e 0x208a00ac09d001b 0x78c02d8073012e) (w 0x1c0eb81d302ae 0x660c680050006 0x14001827500e9 0x76001808e8037))) (q (q (w 0x6e007801b0029 0x6401c80890039 0x5405380c30036 0x3407f83050efa) (w 0x4a006c003000e 0x443b8401390ce 0x21d46104011801a 0x41ad81ed1a3a)) (q (w 0x1c09b855508ea 0x101c2378009001e 0xc008800d000a 0x15c2aa80128013) (w 0x30843d7896917be 0x245568d1d1836 0x14003840708de 0x1dc4008800d001e)))))) (q (q (q (w 0x2604e87cf0ee6 0x3e00480171899 0x2400780170001 0x6446b40018006) (w 0x30c0c680070012 0x155400080ff060a 0x29c0038039001a 0x182000c0030012)) (q (w 0x2dac4d1805b093e 0x134002840700fe 0x3400487cb0006 0x6000880f0002) (w 0xf405740078016 0xc000800700f6 0xa 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h32 h59 h67 h69 h95 h96 h124 h126 h128 h143
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1224,Z2250,Z3954⟩,⟨Z557,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R Z2538 u81 81) u97 97),Z4054⟩,⟨Z778,(R u98 Z1839 98),(R u128 Z2903 128),Z4148⟩,⟨(R u82 Z1008 82),Z2046,Z3691,(R u82 Z1008 82)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u18 Z1290 18),(R (R Z2323 u111 111) u125 125),Z3973⟩,⟨Z612,Z1510,(R (R Z2641 u119 119) u123 123),Z4093⟩,⟨(R u32 Z796 32),(R Z1899 u97 97),Z2989,(R Z4164 u126 126)⟩,⟨Z1058,Z2102,Z3856,Z1058⟩⟩,⟨⟨Z334,(R u82 Z1334 82),Z2345,Z4011⟩,⟨Z654,(R (R (R u32 Z1632 32) u64 64) u160 160),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4114⟩,⟨(R u18 (R u1 Z836 1) 18),Z1955,(R u59 Z3080 59),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1107 82),(R u98 Z2152 98),Z3910,(R u82 Z1107 82)⟩⟩,⟨⟨Z400,(R u32 Z1399 32),(R (R (R Z2456 u47 47) u64 64) u176 176),Z4034⟩,⟨Z718,Z1789,Z2782,(R Z4131 u124 124)⟩,⟨Z950,Z2017,Z3493,Z950⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3933,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z187,Z1235,Z2258,Z3958⟩,⟨(R (R Z564 u67 67) u73 73),Z1481,(R u34 (R u18 Z2560 18) 34),Z4058⟩,⟨Z782,Z1852,Z2912,(R Z4152 u126 126)⟩,⟨(R u82 Z1012 82),Z2055,Z3756,(R u82 Z1012 82)⟩⟩,⟨⟨(R u69 Z277 69),(R u18 Z1303 18),(R (R Z2328 u111 111) u125 125),Z3977⟩,⟨Z617,Z1525,Z2647,(R Z4101 u126 126)⟩,⟨Z807,(R u34 Z1918 34),(R u63 (R u59 Z3023 59) 63),Z807⟩,⟨(R u69 Z1065 69),(R (R Z2116 u73 73) u97 97),Z3895,(R u69 Z1065 69)⟩⟩,⟨⟨(R u69 Z341 69),(R u59 Z1350 59),Z2362,Z4020⟩,⟨(R u69 Z664 69),(R u34 (R u1 Z1669 1) 34),Z2736,Z4118⟩,⟨(R u82 Z906 82),(R (R (R Z1983 u47 47) u55 55) u167 167),Z3091,(R u82 Z906 82)⟩,⟨(R u82 Z1120 82),(R u98 Z2160 98),Z3915,(R u82 Z1120 82)⟩⟩,⟨⟨Z404,(R u32 Z1407 32),(R u128 Z2473 128),Z4040⟩,⟨Z722,Z1799,(R Z2801 u126 126),Z4136⟩,⟨(R (R Z966 u67 67) u81 81),Z2025,Z3500,(R (R Z966 u67 67) u81 81)⟩,⟨Z1189,Z2223,Z3937,Z1189⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1262,Z2276,Z3963⟩,⟨Z593,(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z4062⟩,⟨(R u32 Z787 32),Z1881,(R (R Z2959 u123 123) u125 125),(R Z4156 u124 124)⟩,⟨Z1027,Z2060,Z3799,Z1027⟩⟩,⟨⟨Z300,(R u82 Z1319 82),Z2332,Z3983⟩,⟨Z628,(R (R Z1549 u96 96) u126 126),Z2670,Z4106⟩,⟨Z814,(R u98 Z1936 98),(R u63 (R u59 Z3030 59) 63),Z814⟩,⟨(R u18 Z1081 18),(R u34 Z2131 34),Z3900,(R u18 Z1081 18)⟩⟩,⟨⟨(R Z377 u136 136),Z1375,(R Z2376 u126 126),Z4025⟩,⟨(R Z695 u142 142),(R u98 Z1739 98),(R Z2751 u125 125),(R Z4122 u124 124)⟩,⟨(R u82 Z912 82),(R (R Z2005 u111 111) u119 119),(R (R (R Z3200 u61 61) u64 64) u190 190),(R u82 Z912 82)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2170,Z3919,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z497,Z1418,(R u128 Z2480 128),Z4044⟩,⟨Z755,(R u34 Z1813 34),(R (R (R Z2880 u55 55) u64 64) u184 184),(R Z4140 u126 126)⟩,⟨(R u18 Z972 18),Z2033,Z3582,(R u18 Z972 18)⟩,⟨(R u32 Z1197 32),Z2230,Z3943,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R (R Z1282 u73 73) u81 81),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3969⟩,⟨Z600,(R u32 Z1502 32),(R u59 Z2614 59),Z4081⟩,⟨(R u32 Z791 32),Z1892,Z2965,(R Z4160 u124 124)⟩,⟨(R Z1048 u5 5),Z2088,Z3849,(R Z1048 u5 5)⟩⟩,⟨⟨Z320,(R u82 Z1328 82),Z2341,Z3997⟩,⟨Z647,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z2696,Z4110⟩,⟨(R Z826 u96 96),(R u98 Z1944 98),(R u63 (R u59 Z3037 59) 63),(R Z826 u96 96)⟩,⟨(R u18 Z1089 18),(R u34 Z2137 34),Z3906,(R u18 Z1089 18)⟩⟩,⟨⟨Z389,(R (R Z1392 u95 95) u123 123),(R Z2380 u126 126),Z4030⟩,⟨Z711,Z1746,Z2756,Z4127⟩,⟨Z924,(R (R Z2010 u111 111) u119 119),Z3328,Z924⟩,⟨Z1161,Z2198,Z3928,Z1161⟩⟩,⟨⟨Z512,(R (R Z1446 u96 96) u124 124),Z2511,(R Z4048 u124 124)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1829 98),(R u128 Z2896 128),Z4144⟩,⟨(R u82 Z998 82),Z2042,Z3637,(R u82 Z998 82)⟩,⟨Z1212,Z2240,Z3949,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1227,Z2253,Z3955⟩,⟨(R (R Z559 u67 67) u73 73),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R Z2539 u81 81) u97 97),Z4055⟩,⟨Z779,(R u98 Z1840 98),Z2904,(R Z4149 u124 124)⟩,⟨(R u82 Z1009 82),Z2047,Z3697,(R u82 Z1009 82)⟩⟩,⟨⟨(R u69 Z244 69),(R u18 Z1293 18),(R Z2324 u111 111),Z3974⟩,⟨Z613,(R u32 Z1513 32),(R (R Z2642 u119 119) u123 123),Z4095⟩,⟨(R u32 Z797 32),(R u34 Z1906 34),Z3001,(R Z4165 u124 124)⟩,⟨(R u69 Z1059 69),(R (R Z2112 u73 73) u97 97),Z3857,(R u69 Z1059 69)⟩⟩,⟨⟨Z335,Z1337,Z2356,(R Z4013 u124 124)⟩,⟨(R u69 Z658 69),(R u34 (R u1 Z1663 1) 34),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4115⟩,⟨(R u18 (R u1 Z838 1) 18),Z1958,(R u59 Z3081 59),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1109 82),(R u98 Z2154 98),Z3912,(R u82 Z1109 82)⟩⟩,⟨⟨Z401,(R u32 Z1400 32),(R (R (R Z2458 u47 47) u64 64) u176 176),Z4036⟩,⟨Z719,(R (R Z1794 u67 67) u97 97),Z2783,(R Z4132 u126 126)⟩,⟨Z952,Z2019,Z3495,Z952⟩,⟨Z1182,(R (R Z2219 u111 111) u123 123),Z3934,Z1182⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1242,Z2262,(R Z3959 u124 124)⟩,⟨Z565,(R Z1494 u95 95),(R u34 (R u18 Z2561 18) 34),Z4059⟩,⟨(R u32 Z783 32),Z1866,(R u59 Z2916 59),Z4153⟩,⟨Z1021,Z2056,Z3765,Z1021⟩⟩,⟨⟨(R u69 Z282 69),(R u18 Z1305 18),Z2329,Z3978⟩,⟨Z618,Z1532,Z2652,Z4103⟩,⟨Z808,(R u34 Z1922 34),(R u63 (R u59 Z3024 59) 63),Z808⟩,⟨(R u69 Z1069 69),Z2117,Z3896,(R u69 Z1069 69)⟩⟩,⟨⟨(R u69 Z342 69),(R u59 Z1356 59),Z2364,Z4022⟩,⟨(R Z667 u73 73),(R u34 (R Z1729 u2 2) 34),(R (R Z2747 u119 119) u125 125),Z4119⟩,⟨(R u82 Z907 82),(R (R (R Z1984 u47 47) u55 55) u167 167),(R (R Z3097 u64 64) u188 188),(R u82 Z907 82)⟩,⟨(R u82 Z1121 82),(R u98 Z2161 98),(R Z3916 u124 124),(R u82 Z1121 82)⟩⟩,⟨⟨Z405,(R u32 Z1411 32),(R u128 Z2475 128),Z4041⟩,⟨Z723,(R u34 Z1802 34),(R Z2804 u126 126),Z4137⟩,⟨(R (R Z967 u67 67) u81 81),Z2028,Z3517,(R (R Z967 u67 67) u81 81)⟩,⟨(R u32 Z1190 32),Z2224,(R Z3938 u124 124),(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1265,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3964⟩,⟨Z594,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),(R Z4063 u124 124)⟩,⟨Z788,(R u69 Z1882 69),(R (R Z2960 u123 123) u125 125),(R Z4157 u126 126)⟩,⟨Z1038,Z2063,Z3800,Z1038⟩⟩,⟨⟨Z308,(R u82 Z1322 82),Z2333,Z3985⟩,⟨Z631,(R (R Z1550 u96 96) u126 126),Z2671,Z4107⟩,⟨Z816,(R u98 Z1937 98),(R u63 (R u59 Z3031 59) 63),Z816⟩,⟨(R u18 Z1083 18),(R u34 Z2132 34),Z3901,(R u18 Z1083 18)⟩⟩,⟨⟨Z380,Z1381,Z2377,Z4027⟩,⟨Z701,(R u98 Z1740 98),(R (R Z2752 u119 119) u125 125),(R Z4123 u126 126)⟩,⟨(R u82 Z914 82),(R Z2006 u111 111),(R (R (R Z3201 u61 61) u64 64) u190 190),(R u82 Z914 82)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R u59 Z2173 59),Z3922,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z498,Z1423,(R u128 Z2481 128),Z4045⟩,⟨(R Z771 u95 95),(R u98 Z1826 98),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4141⟩,⟨(R u18 Z981 18),Z2039,Z3602,(R u18 Z981 18)⟩,⟨(R u32 Z1200 32),Z2233,Z3944,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R (R Z1285 u73 73) u81 81),Z2307,Z3970⟩,⟨Z601,(R u32 Z1503 32),Z2623,Z4083⟩,⟨(R u32 Z793 32),(R u69 Z1893 69),Z2966,(R Z4161 u126 126)⟩,⟨Z1051,Z2091,Z3850,Z1051⟩⟩,⟨⟨(R u69 Z328 69),(R u82 Z1329 82),Z2342,Z4005⟩,⟨Z648,(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),(R Z2697 u124 124),Z4111⟩,⟨(R Z828 u96 96),(R u98 Z1948 98),(R u59 Z3042 59),(R Z828 u96 96)⟩,⟨(R u18 Z1093 18),(R u98 Z2145 98),Z3907,(R u18 Z1093 18)⟩⟩,⟨⟨Z392,(R (R Z1393 u95 95) u123 123),(R Z2381 u126 126),Z4031⟩,⟨Z713,Z1777,Z2762,Z4128⟩,⟨Z935,Z2011,Z3488,Z935⟩,⟨(R (R Z1177 u95 95) u119 119),Z2200,Z3929,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z544,Z1447,Z2512,(R Z4049 u126 126)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1836 98),(R u128 Z2899 128),Z4145⟩,⟨(R u82 Z999 82),Z2043,Z3639,(R u82 Z999 82)⟩,⟨Z1214,Z2241,Z3950,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z1230 u96 96),Z2254,Z3956⟩,⟨(R (R Z560 u67 67) u73 73),(R (R (R Z1473 u31 31) u61 61) u157 157),(R u34 (R u18 Z2551 18) 34),Z4056⟩,⟨(R u32 Z780 32),(R u98 Z1841 98),(R u128 Z2905 128),(R Z4150 u124 124)⟩,⟨(R u82 Z1010 82),Z2052,Z3703,(R u82 Z1010 82)⟩⟩,⟨⟨(R u69 Z275 69),(R u18 Z1299 18),(R (R Z2325 u111 111) u125 125),Z3975⟩,⟨Z614,(R u32 Z1515 32),(R (R Z2645 u119 119) u123 123),Z4097⟩,⟨Z804,(R u34 Z1910 34),(R (R Z3017 u124 124) u126 126),(R Z4166 u126 126)⟩,⟨(R u69 Z1063 69),(R (R Z2114 u73 73) u97 97),Z3866,(R u69 Z1063 69)⟩⟩,⟨⟨Z336,Z1341,Z2357,Z4017⟩,⟨(R u69 Z659 69),(R u34 (R u1 Z1666 1) 34),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4116⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z1979 u47 47) u55 55) u167 167),Z3086,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1113 82),(R u98 Z2157 98),Z3913,(R u82 Z1113 82)⟩⟩,⟨⟨Z402,(R u32 Z1401 32),(R (R (R Z2459 u47 47) u64 64) u176 176),Z4038⟩,⟨Z720,(R (R Z1795 u67 67) u97 97),Z2795,Z4134⟩,⟨Z961,Z2020,Z3496,Z961⟩,⟨(R u32 Z1184 32),(R (R Z2221 u111 111) u123 123),Z3935,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1248,Z2267,(R Z3960 u126 126)⟩,⟨(R Z588 u140 140),(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z4060⟩,⟨(R u32 Z785 32),(R Z1875 u5 5),Z2922,Z4154⟩,⟨Z1023,Z2057,Z3773,Z1023⟩⟩,⟨⟨Z287,(R u18 Z1306 18),Z2330,(R Z3979 u124 124)⟩,⟨Z621,Z1534,Z2664,Z4104⟩,⟨Z810,(R u34 Z1924 34),(R u63 (R u59 Z3025 59) 63),Z810⟩,⟨(R Z1071 u81 81),(R u34 Z2119 34),Z3897,(R Z1071 u81 81)⟩⟩,⟨⟨Z346,Z1369,Z2368,Z4023⟩,⟨Z671,(R u98 Z1735 98),(R (R Z2748 u119 119) u125 125),Z4120⟩,⟨(R u82 Z909 82),Z1988,(R (R (R Z3198 u61 61) u64 64) u190 190),(R u82 Z909 82)⟩,⟨Z1126,(R u98 Z2163 98),(R Z3917 u126 126),Z1126⟩⟩,⟨⟨(R u1 Z423 1),(R u32 Z1412 32),(R u128 Z2477 128),Z4042⟩,⟨Z724,(R u34 Z1810 34),(R Z2805 u126 126),Z4138⟩,⟨(R (R Z969 u67 67) u81 81),Z2029,Z3521,(R (R Z969 u67 67) u81 81)⟩,⟨(R u32 Z1191 32),Z2228,(R Z3939 u126 126),(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1268,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3965⟩,⟨Z595,Z1500,Z2594,(R Z4064 u126 126)⟩,⟨(R u32 Z789 32),Z1886,(R (R Z2961 u123 123) u125 125),Z4158⟩,⟨(R Z1044 u5 5),Z2064,Z3823,(R Z1044 u5 5)⟩⟩,⟨⟨Z309,(R u82 Z1323 82),Z2335,Z3993⟩,⟨Z634,(R (R Z1552 u96 96) u126 126),Z2679,Z4108⟩,⟨Z818,(R u98 Z1942 98),(R u63 (R u59 Z3035 59) 63),Z818⟩,⟨(R u18 Z1087 18),(R u34 Z2134 34),Z3902,(R u18 Z1087 18)⟩⟩,⟨⟨Z385,(R (R Z1389 u95 95) u123 123),(R Z2378 u126 126),Z4028⟩,⟨Z703,(R u98 Z1742 98),Z2753,Z4124⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2008 u111 111) u119 119),(R u128 (R u127 Z3298 127) 128),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R u59 Z2178 59),Z3923,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1428,(R Z2483 u111 111),Z4046⟩,⟨(R Z772 u111 111),(R u98 Z1827 98),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4142⟩,⟨(R u18 Z985 18),Z2040,Z3632,(R u18 Z985 18)⟩,⟨(R u32 Z1202 32),Z2235,Z3945,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R (R Z1286 u73 73) u81 81),Z2309,Z3971⟩,⟨Z606,(R u32 Z1504 32),Z2630,Z4085⟩,⟨(R u32 Z794 32),(R u69 Z1894 69),Z2977,Z4162⟩,⟨(R u69 Z1052 69),Z2093,Z3854,(R u69 Z1052 69)⟩⟩,⟨⟨(R u69 Z329 69),(R u82 Z1331 82),Z2343,Z4007⟩,⟨(R u69 Z652 69),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),(R Z2699 u124 124),(R Z4112 u124 124)⟩,⟨(R Z829 u96 96),(R u98 Z1949 98),(R u59 Z3074 59),(R Z829 u96 96)⟩,⟨(R u18 Z1095 18),(R u98 Z2148 98),Z3908,(R u18 Z1095 18)⟩⟩,⟨⟨Z398,Z1394,Z2435,(R Z4032 u124 124)⟩,⟨Z716,Z1778,Z2767,Z4129⟩,⟨Z941,Z2013,Z3489,Z941⟩,⟨(R (R Z1179 u95 95) u119 119),Z2205,Z3930,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z545,Z1455,Z2525,Z4051⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1837 98),(R u128 Z2900 128),Z4146⟩,⟨(R u82 Z1000 82),Z2044,Z3641,(R u82 Z1000 82)⟩,⟨Z1215,Z2242,Z3951,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨Z185,(R Z1234 u96 96),Z2256,Z3957⟩,⟨(R (R Z562 u67 67) u73 73),Z1479,(R u34 (R u18 Z2557 18) 34),Z4057⟩,⟨Z781,Z1850,(R Z2908 u119 119),(R Z4151 u126 126)⟩,⟨(R u82 Z1011 82),Z2053,Z3726,(R u82 Z1011 82)⟩⟩,⟨⟨(R u69 Z276 69),(R u18 Z1302 18),(R (R Z2326 u111 111) u125 125),Z3976⟩,⟨Z616,(R u32 Z1516 32),(R (R Z2646 u119 119) u123 123),(R Z4099 u124 124)⟩,⟨Z805,(R u34 Z1916 34),(R u63 (R u59 Z3019 59) 63),(R (R Z4167 u124 124) u126 126)⟩,⟨Z1064,(R (R Z2115 u73 73) u97 97),Z3868,Z1064⟩⟩,⟨⟨(R u69 Z340 69),(R u59 Z1345 59),Z2359,Z4018⟩,⟨Z660,(R u34 (R u1 Z1668 1) 34),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4117⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R Z1982 u47 47) u55 55) u167 167),Z3087,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1115 82),(R u98 Z2158 98),Z3914,(R u82 Z1115 82)⟩⟩,⟨⟨Z403,(R u32 Z1406 32),(R (R (R Z2460 u47 47) u64 64) u176 176),Z4039⟩,⟨Z721,(R (R Z1796 u67 67) u97 97),(R Z2800 u126 126),Z4135⟩,⟨(R (R Z964 u67 67) u81 81),Z2021,Z3498,(R (R Z964 u67 67) u81 81)⟩,⟨(R u32 Z1187 32),(R (R Z2222 u111 111) u123 123),Z3936,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1259,(R Z2275 u124 124),Z3961⟩,⟨Z592,(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z4061⟩,⟨Z786,Z1880,Z2958,Z4155⟩,⟨Z1025,Z2059,Z3774,Z1025⟩⟩,⟨⟨Z288,(R u82 Z1316 82),Z2331,(R Z3980 u126 126)⟩,⟨Z622,(R (R Z1548 u96 96) u126 126),Z2665,Z4105⟩,⟨Z812,(R u98 Z1932 98),(R u63 (R u59 Z3029 59) 63),Z812⟩,⟨(R u18 Z1077 18),(R u34 Z2125 34),Z3898,(R u18 Z1077 18)⟩⟩,⟨⟨Z353,Z1370,Z2370,Z4024⟩,⟨(R Z694 u142 142),(R u98 Z1736 98),(R (R Z2750 u119 119) u125 125),Z4121⟩,⟨(R u82 Z910 82),Z1991,(R (R (R Z3199 u61 61) u64 64) u190 190),(R u82 Z910 82)⟩,⟨Z1129,Z2166,Z3918,Z1129⟩⟩,⟨⟨(R u1 Z426 1),(R u32 Z1413 32),(R u128 Z2478 128),Z4043⟩,⟨Z751,(R u34 Z1811 34),Z2859,(R Z4139 u124 124)⟩,⟨(R u18 Z971 18),Z2031,Z3553,(R u18 Z971 18)⟩,⟨Z1192,Z2229,Z3940,Z1192⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z1274,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3967⟩,⟨Z599,(R u32 Z1501 32),(R u59 Z2603 59),Z4079⟩,⟨Z790,(R u69 Z1887 69),(R (R Z2964 u123 123) u125 125),Z4159⟩,⟨(R Z1046 u5 5),Z2076,Z3848,(R Z1046 u5 5)⟩⟩,⟨⟨Z310,(R u82 Z1325 82),Z2339,Z3995⟩,⟨(R u69 Z646 69),(R u32 Z1617 32),Z2680,Z4109⟩,⟨Z821,(R u98 Z1943 98),(R u63 (R u59 Z3036 59) 63),Z821⟩,⟨(R u18 Z1088 18),(R u34 Z2135 34),Z3904,(R u18 Z1088 18)⟩⟩,⟨⟨Z386,(R (R Z1390 u95 95) u123 123),(R Z2379 u126 126),Z4029⟩,⟨Z707,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2755,Z4125⟩,⟨Z917,(R (R Z2009 u111 111) u119 119),(R u128 (R (R (R Z3316 u96 96) u124 124) u126 126) 128),Z917⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R Z2192 u47 47) u171 171),Z3924,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z1442 u96 96) u124 124),Z2488,Z4047⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1828 98),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4143⟩,⟨(R u82 Z997 82),Z2041,Z3633,(R u82 Z997 82)⟩,⟨Z1211,Z2236,Z3947,Z1211⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z1288,Z2311,Z3972⟩,⟨Z611,Z1507,Z2636,Z4091⟩,⟨Z795,(R u69 Z1898 69),Z2978,(R Z4163 u124 124)⟩,⟨(R u69 Z1057 69),Z2096,Z3855,(R u69 Z1057 69)⟩⟩,⟨⟨(R u69 Z330 69),(R u82 Z1332 82),Z2344,Z4009⟩,⟨(R u69 Z653 69),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),Z2700,(R Z4113 u126 126)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1950 98),(R u59 Z3075 59),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1103 82),(R u98 Z2151 98),Z3909,(R u82 Z1103 82)⟩⟩,⟨⟨Z399,(R u32 Z1395 32),Z2446,(R Z4033 u126 126)⟩,⟨Z717,Z1780,Z2768,Z4130⟩,⟨Z948,Z2016,Z3491,Z948⟩,⟨(R (R Z1180 u95 95) u119 119),Z2211,Z3931,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z548,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R Z2537 u81 81) u97 97),Z4053⟩,⟨Z777,(R u98 Z1838 98),Z2901,Z4147⟩,⟨(R u82 Z1007 82),Z2045,Z3661,(R u82 Z1007 82)⟩,⟨Z1218,Z2247,Z3952,Z1218⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
