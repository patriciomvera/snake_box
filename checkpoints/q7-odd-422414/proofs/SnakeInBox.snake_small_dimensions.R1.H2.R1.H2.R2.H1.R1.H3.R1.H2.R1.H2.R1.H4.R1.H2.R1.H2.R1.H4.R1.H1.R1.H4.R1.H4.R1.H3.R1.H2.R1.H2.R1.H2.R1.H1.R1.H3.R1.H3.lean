import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2261233 : Store4 := (node (node (node (node (node (lf 155655) (lf 7852171315) (lf 132506789159081) (lf 16107044918)) (node (lf 43433863667727) (lf 13893181639) (lf 134156727763122) (lf 43433863667727)) (node (lf 32437673615371) (lf 62128917192783) (lf 3350935) (lf 32437673615371)) (node (lf 126455045701766) (lf 4501428942933745811482) (lf 131951596797976) (lf 126455045701766))) (node (node (lf 13355786375) (lf 31339772813337) (lf 129758144512170) (lf 16107044931)) (node (lf 7674638256168252850312) (lf 15638077641) (lf 8121147495) (lf 7674638256168252850312)) (node (lf 6936696433977169445004) (lf 123709085556881) (lf 3227973) (lf 6936696433977169445004)) (node (lf 32438747488267) (lf 6376087631) (lf 376862) (lf 32438747488267))) (node (node (lf 1138699) (lf 549471593488007194) (lf 7584211047) (lf 126458870415456)) (node (lf 117108257235091) (lf 120410416439435) (lf 136905574121656) (lf 117108257235091)) (node (lf 53328528744465) (lf 120410819158163) (lf 3285391) (lf 53328528744465)) (node (lf 15906218125) (lf 106993846205060452603936802) (lf 13825761358) (lf 15906218125))) (node (node (lf 86321394720907) (lf 1515681) (lf 132507057660081) (lf 133057014022256)) (node (lf 84122774184073) (lf 15906480269) (lf 1056879) (lf 84122774184073)) (node (lf 1859747) (lf 1720518) (lf 126453501706256) (lf 1859747)) (node (lf 132503030800529) (lf 127558852821190) (lf 14630469678) (lf 132503030800529)))) (node (node (node (lf 1204359) (lf 16443154611) (lf 1117020816129196200) (lf 13825065018)) (node (lf 113259295359110) (lf 15503843527) (lf 13724918087123332661300) (lf 113259295359110)) (node (lf 120407060603019) (lf 62127843385361) (lf 3178789) (lf 120407060603019)) (node (lf 12416524455) (lf 14698561690) (lf 10940022812) (lf 12416524455))) (node (node (lf 11208417415) (lf 66524279136281) (lf 13429720636300764741676) (lf 123159127523406)) (node (lf 10134659219) (lf 1663051) (lf 7986798647) (lf 10134659219)) (node (lf 846763051944411276) (lf 132505178546321) (lf 3211591) (lf 846763051944411276)) (node (lf 94569476931722) (lf 53332555800657) (lf 13825064990) (lf 94569476931722))) (node (node (lf 10403029131) (lf 1423171021246464044) (lf 7449960527) (lf 136354475212896)) (node (lf 954862087519248530) (lf 1053955576194228362) (lf 8255332443) (lf 954862087519248530)) (node (lf 15100813469) (lf 16309182611) (lf 3187075) (lf 15100813469)) (node (lf 495422350444249102) (lf 128658297348258) (lf 15704342563) (lf 495422350444249102))) (node (node (lf 95118293082253) (lf 103366442483872) (lf 132506990543024) (lf 95118293082253)) (node (lf 101715094446217) (lf 4058707078566841499662) (lf 1007711) (lf 101715094446217)) (node (lf 1482915) (lf 14094483606) (lf 136349106503696) (lf 1482915)) (node (lf 32439284441139) (lf 127008761233574) (lf 15704342574) (lf 32439284441139)))) (node (node (node (lf 1335443) (lf 16443154581) (lf 59930564976683) (lf 15435874362)) (node (lf 2951695242168969052168) (lf 1035941177416278150) (lf 16443662549) (lf 2951695242168969052168)) (node (lf 119857170497674) (lf 114912858316945) (lf 3326245) (lf 119857170497674)) (node (lf 11879653513) (lf 53332555817037) (lf 113260167282716) (lf 11879653513))) (node (node (lf 40133852274697) (lf 12416524441) (lf 132507057873069) (lf 133054732320846)) (node (lf 12013723795) (lf 99740291233316286277107722) (lf 4722911483303528562776) (lf 12013723795)) (node (lf 18144022470673) (lf 8855446076609906966672) (lf 3244381) (lf 18144022470673)) (node (lf 7315267629) (lf 4722803383716721328160) (lf 15704342558) (lf 7315267629))) (node (node (lf 11476787339) (lf 1548461) (lf 7449731119) (lf 16643981413)) (node (lf 30238650327047) (lf 7315497035) (lf 8255135803) (lf 30238650327047)) (node (lf 15100813457) (lf 7852433491) (lf 9663922192) (lf 15100813457)) (node (lf 26941189333009) (lf 860261) (lf 16241279011) (lf 26941189333009))) (node (node (lf 918828892453707914) (lf 11953940565911115726914) (lf 64329148424243) (lf 918828892453707914)) (node (lf 828750302635278472) (lf 114912858300559) (lf 576527830432464990) (lf 828750302635278472)) (node (lf 98967590600866) (lf 66526963769417) (lf 10200924184) (lf 98967590600866)) (node (lf 63225610002451) (lf 108807751456828358694338600) (lf 475190) (lf 63225610002451)))) (node (node (node (lf 4764852231) (lf 531455546046693398) (lf 4501501008774590709802) (lf 16643981370)) (node (lf 6493974569610265067656) (lf 7047028745) (lf 136905641074869) (lf 6493974569610265067656)) (node (lf 86322065875085) (lf 132506252353743) (lf 3277117) (lf 86322065875085)) (node (lf 8560118009301034123400) (lf 12839352759550854397980) (lf 131951865233436) (lf 8560118009301034123400))) (node (node (lf 92919001391241) (lf 67623924949035) (lf 16175177901) (lf 128657491050586)) (node (lf 14161436819) (lf 129207314784459) (lf 136905641238713) (lf 14161436819)) (node (lf 53328528793617) (lf 14698586323) (lf 3309929) (lf 53328528793617)) (node (lf 15906218155) (lf 15101198496) (lf 1335342) (lf 15906218155))) (node (node (lf 13624500363) (lf 1548473) (lf 4722875450107926216752) (lf 136354877866086)) (node (lf 1253401) (lf 15906480331) (lf 1999036) (lf 1253401)) (node (lf 811043) (lf 16443416787) (lf 9664151568) (lf 811043)) (node (lf 16174686381) (lf 4353927054535982596166) (lf 442414) (lf 16174686381))) (node (node (lf 43432789811215) (lf 14228750536) (lf 4501537041969656250418) (lf 43432789811215)) (node (lf 32437673631771) (lf 114363102445710) (lf 3162371) (lf 32437673631771)) (node (lf 56628540203047) (lf 1794139) (lf 119856968712216) (lf 56628540203047)) (node (lf 98968060313746) (lf 136904835915977) (lf 15033172022) (lf 98968060313746))))) (node (node (node (node (lf 155659) (lf 12416622771) (lf 136904835670185) (lf 16241279030)) (node (lf 113809185431691) (lf 127007486189767) (lf 133605831098546) (lf 113809185431691)) (node (lf 50029859659787) (lf 53331750412305) (lf 3178773) (lf 50029859659787)) (node (lf 1384489) (lf 4501428942383386017818) (lf 133051108442136) (lf 1384489))) (node (node (lf 10134610055) (lf 66524279136309) (lf 129758144315562) (lf 16241279043)) (node (lf 7674638256168252833928) (lf 14027399305) (lf 8121147447) (lf 7674638256168252833928)) (node (lf 720662262378037388) (lf 132505178579089) (lf 3260741) (lf 720662262378037388)) (node (lf 58827831894059) (lf 6376087583) (lf 442398) (lf 58827831894059))) (node (node (lf 5033517067) (lf 1548349) (lf 7584211023) (lf 128657893703776)) (node (lf 99516339658901) (lf 129206509461643) (lf 16712007864) (lf 99516339658901)) (node (lf 10805813401) (lf 133604958691475) (lf 3309941) (lf 10805813401)) (node (lf 8707709976289488486540) (lf 106994141352965631956762658) (lf 14631067738) (lf 8707709976289488486540))) (node (node (lf 95117487743115) (lf 1450145) (lf 132506789224625) (lf 136355548954736)) (node (lf 101715094462613) (lf 1062963875027697804) (lf 1056863) (lf 101715094462613)) (node (lf 10773348927599370633250) (lf 14094483606) (lf 128652524994576) (lf 10773348927599370633250)) (node (lf 16174686353) (lf 127558852821158) (lf 15033172014) (lf 16174686353)))) (node (node (node (lf 1335431) (lf 12685090997) (lf 1117024664621220008) (lf 14630469690)) (node (lf 1187857) (lf 13893165191) (lf 16712114419) (lf 1187857)) (node (lf 85772310036618) (lf 62128917192721) (lf 3195173) (lf 85772310036618)) (node (lf 11342766217) (lf 14698496154) (lf 10469359644) (lf 11342766217))) (node (node (lf 13355901063) (lf 12416622745) (lf 13429734148748914294828) (lf 126457662455886)) (node (lf 10403094675) (lf 58829040082955) (lf 2039929) (lf 10403094675)) (node (lf 846764701413179532) (lf 132506252353681) (lf 3162443) (lf 846764701413179532)) (node (lf 1417261) (lf 53332555800609) (lf 14630469662) (lf 1417261))) (node (node (lf 11476770955) (lf 12685058205) (lf 7449960495) (lf 15704342629)) (node (lf 1237015) (lf 1053962173263995018) (lf 8255332411) (lf 1237015)) (node (lf 10805780625) (lf 133605361344659) (lf 3219847) (lf 10805780625)) (node (lf 495421800352890894) (lf 133056343859362) (lf 15704809578) (lf 495421800352890894))) (node (node (lf 112710479126669) (lf 581699) (lf 132506722107568) (lf 112710479126669)) (node (lf 6789122479188201341064) (lf 4058707078566841466894) (lf 974959) (lf 6789122479188201341064)) (node (lf 1417385) (lf 66526963769429) (lf 85772107743256) (lf 1417385)) (node (lf 63225610018867) (lf 1908841) (lf 16107044910) (lf 63225610018867)))) (node (node (node (lf 89070240874630) (lf 31339772796967) (lf 4501501009324950700106) (lf 15704342586)) (node (lf 79724190736521) (lf 5973286983) (lf 16443662517) (lf 79724190736521)) (node (lf 1286173) (lf 123709085573321) (lf 3211559) (lf 1286173)) (node (lf 15637815465) (lf 53332555816989) (lf 119857237147676) (lf 15637815465))) (node (node (lf 84122371432583) (lf 16711622825) (lf 15906726093) (lf 136353267253326)) (node (lf 14161207443) (lf 120410416455883) (lf 4722911483303528562744) (lf 14161207443)) (node (lf 53328528793629) (lf 8855446076609906933904) (lf 3318163) (lf 53328528793629)) (node (lf 11879686315) (lf 4722803383716452892704) (lf 16107044894) (lf 11879686315))) (node (node (lf 13624270987) (lf 1548445) (lf 1974385) (lf 128658296356966)) (node (lf 10268893331) (lf 6241787981) (lf 16443613373) (lf 10268893331)) (node (lf 319523) (lf 6241853525) (lf 10939924496) (lf 319523)) (node (lf 62125695688745) (lf 893029) (lf 16241680498) (lf 62125695688745))) (node (node (lf 1171471) (lf 1679561) (lf 4501537042520553046098) (lf 1171471)) (node (lf 828750302635262088) (lf 114363102478534) (lf 8658034801) (lf 828750302635262088)) (node (lf 1368103) (lf 53332287234073) (lf 10200989720) (lf 1368103)) (node (lf 92487031301390908245950482) (lf 136905372803303) (lf 548918) (lf 92487031301390908245950482)))) (node (node (node (lf 4765048839) (lf 531455546046595094) (lf 130307900334283) (lf 13825065027)) (node (lf 7674566190327676371080) (lf 14027399367) (lf 16443416757) (lf 7674566190327676371080)) (node (lf 103914386186389) (lf 123709085573265) (lf 3350935) (lf 103914386186389)) (node (lf 1400875) (lf 6510338139) (lf 133051376877596) (lf 1400875))) (node (node (lf 110511187435657) (lf 549472143847866410) (lf 15906480301) (lf 131956025983066)) (node (lf 15944596496403) (lf 120410282221707) (lf 16712106216) (lf 15944596496403)) (node (lf 18143888220177) (lf 16309199059) (lf 3244397) (lf 18143888220177)) (node (lf 12685025453) (lf 15101198496) (lf 1335350) (lf 12685025453))) (node (node (lf 15944059559947) (lf 1548465) (lf 4722875450107926020144) (lf 131957099724906)) (node (lf 3246879176145877778452) (lf 13758980237) (lf 1933500) (lf 3246879176145877778452)) (node (lf 1368227) (lf 16443416725) (lf 113259361976336) (lf 1368227)) (node (lf 132503030833297) (lf 4353927054535982596134) (lf 475182) (lf 132503030833297))) (node (node (lf 43433863553039) (lf 1630279) (lf 134706483716307) (lf 43433863553039)) (node (lf 50029859676187) (lf 113813011087502) (lf 3187075) (lf 50029859676187)) (node (lf 88859811120682653817520134) (lf 67626206978123) (lf 123155503644696) (lf 88859811120682653817520134)) (node (lf 133052988022946) (lf 136904835915945) (lf 827446) (lf 133052988022946))))) (node (node (node (node (lf 9518817198302440800262) (lf 12685058227) (lf 1117024664621465768) (lf 16643981366)) (node (lf 113809185431687) (lf 113812943986823) (lf 2007157) (lf 113809185431687)) (node (lf 50031738740763) (lf 62127843434513) (lf 3277077) (lf 50031738740763)) (node (lf 3288670247) (lf 120410684874907) (lf 136349643374616) (lf 3288670247))) (node (node (lf 11208351879) (lf 31339772715033) (lf 129207784521898) (lf 16643981379)) (node (lf 3422724115) (lf 15638012041) (lf 7986896999) (lf 3422724115)) (node (lf 846764701413228692) (lf 132506252353737) (lf 3293509) (lf 846764701413228692)) (node (lf 58827026554891) (lf 6375989279) (lf 475166) (lf 58827026554891))) (node (node (lf 2730307288387953983499) (lf 33539064504349) (lf 7584210991) (lf 131956428636256)) (node (lf 117108525703317) (lf 129207314768011) (lf 136905574121656) (lf 117108525703317)) (node (lf 10805813393) (lf 16309248211) (lf 3342709) (lf 10805813393)) (node (lf 495422350444281894) (lf 106994141370980030466244642) (lf 15033720928) (lf 495422350444281894))) (node (node (lf 95118293049483) (lf 12685090977) (lf 132506990739664) (lf 136355683172466)) (node (lf 101715631349911) (lf 1695823) (lf 1007735) (lf 101715631349911)) (node (lf 1384611) (lf 1720470) (lf 131951059927056) (lf 1384611)) (node (lf 1080961228892078224) (lf 1044962122311188646) (lf 827438) (lf 1080961228892078224)))) (node (node (node (lf 1204363) (lf 16443187381) (lf 1925227) (lf 15033172026)) (node (lf 44533509398537) (lf 127007486173319) (lf 136905641320661) (lf 44533509398537)) (node (lf 119857237680274) (lf 123709085573325) (lf 3260709) (lf 119857237680274)) (node (lf 15637749927) (lf 120410617757850) (lf 10469425180) (lf 15637749927))) (node (node (lf 13356032135) (lf 16711622837) (lf 16175177963) (lf 128656685744206)) (node (lf 12013707411) (lf 58829979639883) (lf 66528440295513) (lf 12013707411)) (node (lf 1318945) (lf 8265082710607389065360) (lf 3244363) (lf 1318945)) (node (lf 3288703019) (lf 4722803383716721393744) (lf 15033171998) (lf 3288703019))) (node (node (lf 13624254603) (lf 1548469) (lf 7449927759) (lf 16107044965)) (node (lf 30238650343447) (lf 5436448843) (lf 8255266907) (lf 30238650343447)) (node (lf 123705863905425) (lf 1089990970819895442) (lf 83572547584016) (lf 123705863905425)) (node (lf 1450033) (lf 133056612294818) (lf 16107044899) (lf 1450033))) (node (node (lf 112711552966797) (lf 614467) (lf 1990771) (lf 112711552966797)) (node (lf 720660063086346376) (lf 4058707078016750108686) (lf 974943) (lf 720660063086346376)) (node (lf 1482921) (lf 53332287332377) (lf 10200793112) (lf 1482921)) (node (lf 32439284424723) (lf 66528037642343) (lf 16241279022) (lf 32439284424723)))) (node (node (node (lf 1105927) (lf 65424633258023) (lf 4501501009324950700074) (lf 16107044922)) (node (lf 97316511015053) (lf 5973352521) (lf 16712114389) (lf 97316511015053)) (node (lf 2213753419977885646860) (lf 132505178595529) (lf 3162411) (lf 2213753419977885646860)) (node (lf 15637881001) (lf 53332555767837) (lf 123155772080156) (lf 15637881001))) (node (node (lf 92919001325703) (lf 16711622809) (lf 15906726061) (lf 123159932829786)) (node (lf 12013756563) (lf 129206509478091) (lf 4722911483303528431672) (lf 12013756563)) (node (lf 18144022437905) (lf 8855446076609772716176) (lf 3162467) (lf 18144022437905)) (node (lf 12684992683) (lf 1843408) (lf 16241279006) (lf 12684992683))) (node (node (lf 11476885643) (lf 12685058205) (lf 70926084153393) (lf 131956831289446)) (node (lf 10268893319) (lf 7315628109) (lf 1999084) (lf 10268893319)) (node (lf 352291) (lf 7852499029) (lf 9664053264) (lf 352291)) (node (lf 62125695688721) (lf 958565) (lf 16643981347) (lf 62125695688721))) (node (node (lf 43431850270727) (lf 1745097) (lf 4501537042520553046066) (lf 43431850270727)) (node (lf 1269787) (lf 936862535504150670) (lf 8658034785) (lf 1269787)) (node (lf 30239724216359) (lf 66526963769369) (lf 10201022488) (lf 30239724216359)) (node (lf 92487031319405306755432466) (lf 132506789404873) (lf 13825065014) (lf 92487031319405306755432466)))) (node (node (node (lf 9597689991) (lf 531454995955236886) (lf 130307900137643) (lf 15435874371)) (node (lf 7674638247921714299016) (lf 15638012103) (lf 1117027414004367540) (lf 7674638247921714299016)) (node (lf 103914386186381) (lf 132505178595473) (lf 3178821) (lf 103914386186381)) (node (lf 32438747504683) (lf 6510338127) (lf 136349911810076) (lf 32438747504683))) (node (node (lf 900812294115631238) (lf 549472143847866394) (lf 1080994218401956012) (lf 133055537627226)) (node (lf 10182981059645553156114) (lf 129206375243915) (lf 136905574121656) (lf 10182981059645553156114)) (node (lf 53328528777241) (lf 14295916691) (lf 3309933) (lf 53328528777241)) (node (lf 15906250925) (lf 1859683) (lf 475171) (lf 15906250925))) (node (node (lf 24740957921293) (lf 1548449) (lf 4722875450107657584688) (lf 133056611369066)) (node (lf 3246879176145877778440) (lf 15906513101) (lf 1056891) (lf 3246879176145877778440)) (node (lf 1400995) (lf 134154714497172) (lf 119856431841296) (lf 1400995)) (node (lf 11879653521) (lf 4353927054535982366758) (lf 548910) (lf 11879653521))) (node (node (lf 25840603750411) (lf 56630151028807) (lf 134156727894226) (lf 25840603750411)) (node (lf 50031738724379) (lf 1712209) (lf 3293443) (lf 50031738724379)) (node (lf 127004935774343) (lf 4501428942933745877066) (lf 126454038577176) (lf 127004935774343)) (node (lf 1482805) (lf 136905372803273) (lf 15435874358) (lf 1482805))))) (node (node (node (node (lf 1138823) (lf 12148170901) (lf 1080992019110232232) (lf 548922)) (node (lf 79174434898054) (lf 15503794375) (lf 13724904574675183108148) (lf 79174434898054)) (node (lf 120407060603027) (lf 62127843418129) (lf 3293461) (lf 120407060603027)) (node (lf 11879653543) (lf 14698561738) (lf 10469228572) (lf 11879653543))) (node (node (lf 13355835527) (lf 66524279136297) (lf 1941613) (lf 119860592590926)) (node (lf 3025491222364862709779) (lf 1044949476249747592) (lf 7986896951) (lf 3025491222364862709779)) (node (lf 846764701413228684) (lf 123709085524113) (lf 3342661) (lf 846764701413228684)) (node (lf 90068884532266470469812234) (lf 1843297) (lf 548894) (lf 90068884532266470469812234))) (node (node (lf 9597722763) (lf 33539064438813) (lf 7449960551) (lf 133055940280416)) (node (lf 954862087250813074) (lf 981897982156300426) (lf 8255332459) (lf 954862087250813074)) (node (lf 123705863938193) (lf 14698569875) (lf 3252619) (lf 123705863938193)) (node (lf 495422350444281870) (lf 133606435250403) (lf 15436374118) (lf 495422350444281870))) (node (node (lf 112710479093899) (lf 12416589985) (lf 132506990739632) (lf 112710479093899)) (node (lf 101715094462601) (lf 4058707078566841499718) (lf 1007727) (lf 101715094462601)) (node (lf 1417379) (lf 1622166) (lf 133050571571216) (lf 1417379)) (node (lf 1466419) (lf 127558852591782) (lf 15435874350) (lf 1466419)))) (node (node (node (lf 1335435) (lf 16443220149) (lf 67627280851019) (lf 827450)) (node (lf 2951695242168969052172) (lf 15503777927) (lf 136905641320629) (lf 2951695242168969052172)) (node (lf 119857237680266) (lf 132505178595533) (lf 3309861) (lf 119857237680266)) (node (lf 12416589993) (lf 53332555817045) (lf 10469457948) (lf 12416589993))) (node (node (lf 13745036271623) (lf 136901614280857) (lf 132507057873101) (lf 131955220676686)) (node (lf 10403111059) (lf 58829174300683) (lf 66527500640313) (lf 10403111059)) (node (lf 18144022470681) (lf 8855378520966094717072) (lf 3211609) (lf 18144022470681)) (node (lf 4094042157) (lf 4722803383716721393696) (lf 15435874334) (lf 4094042157))) (node (node (lf 10403045515) (lf 12684992669) (lf 7449927727) (lf 16241279077)) (node (lf 30238650327059) (lf 6241755211) (lf 8255266875) (lf 30238650327059)) (node (lf 15100813465) (lf 6241820755) (lf 85771570872336) (lf 15100813465)) (node (lf 62125695688749) (lf 827491) (lf 16107462768) (lf 62125695688749))) (node (node (lf 918828891648401546) (lf 811075) (lf 67627817787443) (lf 918828891648401546)) (node (lf 828746454143238280) (lf 114912858300615) (lf 909407) (lf 828746454143238280)) (node (lf 1482925) (lf 66526426865689) (lf 10939990040) (lf 1482925)) (node (lf 63225878470707) (lf 108807456308923179341512744) (lf 16643981358) (lf 63225878470707)))) (node (node (node (lf 2617319431) (lf 531455546046693414) (lf 4501501009324950503466) (lf 16241279034)) (node (lf 97316510998665) (lf 7047094345) (lf 16712114357) (lf 97316510998665)) (node (lf 3394471143134332141588) (lf 114912858284177) (lf 3162419) (lf 3394471143134332141588)) (node (lf 15637749897) (lf 53332555702301) (lf 128653330300956) (lf 15637749897))) (node (node (lf 110511187370119) (lf 1116994424494424216) (lf 16175177933) (lf 126458467762266)) (node (lf 14161240211) (lf 113813212455051) (lf 4722911483302723125304) (lf 14161240211)) (node (lf 53328528793625) (lf 1728595) (lf 3342691) (lf 53328528793625)) (node (lf 11611234445) (lf 1843360) (lf 16643981342) (lf 11611234445))) (node (node (lf 13624369291) (lf 12684992669) (lf 4722875450107926216784) (lf 133056342933606)) (node (lf 83573018345606) (lf 14027432139) (lf 16376496316) (lf 83573018345606)) (node (lf 417827) (lf 7852433429) (lf 9664118800) (lf 417827)) (node (lf 11879686289) (lf 1892455) (lf 16644333688) (lf 11879686289))) (node (node (lf 25840603766799) (lf 1745101) (lf 4501537042520552914994) (lf 25840603766799)) (node (lf 17044376608787) (lf 114363102478478) (lf 8657969249) (lf 17044376608787)) (node (lf 30239724199943) (lf 12691900403601361141784) (lf 113259898847256) (lf 30239724199943)) (node (lf 133602810945683) (lf 132506789404841) (lf 14630469686) (lf 133602810945683)))) (node (node (node (lf 10134560903) (lf 1515577) (lf 129758144512202) (lf 15704342595)) (node (lf 7674638256168252850316) (lf 13490512009) (lf 8121147507) (lf 7674638256168252850316)) (node (lf 103914386137229) (lf 132506252353741) (lf 3195205) (lf 103914386137229)) (node (lf 58827026571307) (lf 6510338079) (lf 1335326) (lf 58827026571307))) (node (node (lf 900812294652502150) (lf 549472143847800858) (lf 7584211051) (lf 136354072559706)) (node (lf 86321931657363) (lf 129207314800843) (lf 16712106168) (lf 86321931657363)) (node (lf 53328528777233) (lf 133605361361107) (lf 3342701) (lf 53328528777233)) (node (lf 15906349229) (lf 63229100089443) (lf 1335354) (lf 15906349229))) (node (node (lf 42333143965709) (lf 1515697) (lf 132507057856721) (lf 136355146301546)) (node (lf 88520954929301) (lf 14027432077) (lf 1056887) (lf 88520954929301)) (node (lf 1466531) (lf 14161600663) (lf 123154966773776) (lf 1466531)) (node (lf 16174686377) (lf 4353927053985891008550) (lf 13825065006) (lf 16174686377))) (node (node (lf 25840603750407) (lf 12027736542807803314182) (lf 134156727894194) (lf 25840603750407)) (node (lf 32437673615379) (lf 53331750412361) (lf 3326211) (lf 32437673615379)) (node (lf 92370185240710) (lf 4501428942933745877018) (lf 128653061865496) (lf 92370185240710)) (node (lf 4094074931) (lf 136905372803241) (lf 15704342582) (lf 4094074931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178a333c34506c1 0x10a2334c55f03aa 0xe74173466b87a6 0xd82173c3010886) (w 0x12841ec466d84f6 0x195422285e68cdf 0x110422785ea8ce3 0x1dc0e346718ce2)) (q (w 0x19d60bc83de8ce7 0x160233bc3750af9 0x19e6331864506ea 0xbda33dc051010d) (w 0x19dc320467d8622 0xf1c1f046778cb2 0xfb425084b08cff 0x1a061cf83b28963))) (q (q (w 0x1542341c4d109e1 0xe1a342c5b30616 0x6342054687857e 0x1a2e01182f88d13) (w 0x1a36188831704f1 0x14ea15bc2b704f1 0x9c421485210a8e 0x14ee0bc81c48853)) (q (w 0x1a3e26684cf0c15 0x1a4621f84470ca9 0x1a4e25084a30bf9 0x1a4c30284a90cb1) (w 0x1a56027838a8d27 0x1a5e1cd839f0b55 0x1a5c31a83a30b59 0x1a660d181c68d2f)))) (q (q (q (w 0x145a34dc5a10b4a 0x7cc28485178a92 0xa6c1b341f382c6 0x1a7e1f683dc8d3b) (w 0x7e2350c30f04f1 0x10b423246a38406 0x1a9e216841e8d4b 0x4a354c39f0761)) (q (w 0x16fc30581070212 0x170e2e180128d57 0x4a356c5c50025 0x140429345bf8b7e) (w 0xbca293c51104e2 0xacc1c546af8512 0x43c006810c8d63 0x43e1868278821b))) (q (q (w 0x17d2359c1ef0439 0x4a35ac6330946 0x147413845bb8b76 0x1ade25185b68a3b) (w 0x110c2d446b98b46 0x113c1f746bb8b66 0x140428843ef888a 0x122c25f450182c6)) (q (w 0x17e425186488a23 0x1afe245847e8d7b 0xbe2360c3c70841 0x122c25d46c38502) (w 0x16b427a85b68d8b 0x13cc27b86488d8f 0x17e427a86048d93 0xbcc02980868d97))))) (q (q (q (q (w 0x134431c46cd85f2 0x168231cc68f0c26 0xe1a347c5df074a 0x10fc2d846cf8582) (w 0x11342d446d18b66 0x11242d846d38b5e 0xe8c31f46d58b52 0xe9431946d78b6e)) (q (w 0x16e400946d98b6e 0x17062e080128db7 0x1b76320839f0b5d 0x1b7e2da83bf0b61) (w 0xe7c32383bf0c85 0xe7c2cf46df8dbe 0x13d432c45c58b8a 0xcf41b246e18c82))) (q (q (w 0x111c220865a8dc7 0x191427a86628dcb 0x112c2f546c98d92 0x10fc2f446e78cb6) (w 0xf32373c6e7088a 0x190a374c0570846 0x108a375c5e30896 0xcd2376c1b5037e)) (q (w 0xbe2377c27504ee 0x5bc11b46f1851a 0x7bc11e423782d6 0x12c02880988de7) (w 0x1bd619c83628097 0x1bde2fb81790c6d 0x13e237cc3750969 0x58c00285090a92)))) (q (q (q (w 0x6960cf81a50df7 0x1237ec0cd0435 0x116a27cc4fb09f2 0x8a437c44fb8616) (w 0x1bfe01582f88df3 0x86a380c1ef0475 0x79c10c47038452 0x18640d185ee8e0b)) (q (w 0x1c260bc821a8e0f 0x902385c31504f1 0x5e40e5470d83de 0xf2e0b083ca8e1f) (w 0x1c4602a80570849 0x1092389c2bf05f5 0x117238ac05100a6 0x138c185871783aa))) (q (q (w 0x10b4210471989de 0x1c7624284748e37 0x1c7e1ce839f0b51 0x1c7c31483a50b59) (w 0x1c8634b82bf0e3f 0x85a391c48509a9 0x10b426a472583de 0x17e41cf85a28e4f)) (q (w 0x1cae0f784788e53 0x4a396c1d5038d 0x5e40e445c58b8a 0x1cc606682188e5f) (w 0x34c1b147338452 0x1cd60f7821886c7 0x1c8a395c72b0c19 0x168239bc473084e)))))) (q (q (q (q (q (w 0x16c239cc5e3073e 0x135239dc643073e 0x135239ec4db041e 0x77404c473f884e) (w 0x1d0e21384da8e83 0x11aa3a2c42708c9 0x15242954747839a 0x1d2618c83b48a57)) (q (w 0x12ca3a5c49509b1 0xa041b3474d890a 0x1d4614482fa8e9f 0xe2c3a9c04f05ed) (w 0x1d5e1f684b28eab 0xd923acc28105e5 0x64c204475b815e 0xda2204c46508d2))) (q (q (w 0x2dc1c3475d8516 0x1d860bc83da8ebf 0xe1a3b1c2ef06c1 0x1cdc209476580ae) (w 0x1d9e1f684588e6f 0x12ec25f8195080d 0x1da61de8412880f 0x4a087c313021d)) (q (w 0x7b437d456f8ade 0x93c090476b83d2 0x594009476d80ca 0x1dbe192827882cb) (w 0x58a3b8c1d50391 0xe742f145278a4e 0xd141b247738bbe 0x1dde15c838a8eeb)))) (q (q (q (w 0x12ea3bcc2bf05e5 0x65425f477b8806 0x1dc2ab477d8976 0xd141c3477f8bb2) (w 0x1be625186f88f03 0xf9a3c1c49f09e1 0x11f23c2c2a10536 0x3e411f4787878e)) (q (w 0x13640df84d48f13 0xe1c02b82c88f17 0x77c23342c98712 0x110c18082e88f1b) (w 0x8414f803e8f1f 0x1dbe18f876e8f23 0x1e4e2a681310ad5 0x28c04f801d007d))) (q (q (w 0xfe1448368803b 0x13c23a9c0570ea5 0x10cc20f479588a2 0x115a3ccc2b50f2f) (w 0xc0c174479b8602 0x10b42f5479d80f2 0xbfc1d9479f89e6 0x13c4216867085ff)) (q (w 0x1e8e09b85708f43 0x13c23d0c4d10f41 0x1e842ed47a5889a 0x1e9e01980ea8f43) (w 0xf1c3d4c49108f9 0x12c625885ea8f57 0x17ac33883ed0cdd 0x2c435184be8f5b))))) (q (q (q (q (w 0x1ebe246848106ca 0x1e823d6c7ad0bcd 0xe6c2f385d90952 0x1ec617e83b08f43) (w 0xeda3d0c7a10bc1 0x53c1dd47b3829e 0x9ec06b87ad0632 0x178c1b283610162)) (q (w 0x11f424083bd0f42 0x16e43d785ef0922 0x1ebe22f84ba8f43 0xd823dac6830bb5) (w 0xe1c3d082918522 0x1e8420d87a88f43 0x12c625885e68f43 0xae1b0802b06c9))) (q (q (w 0x1ea617b802705e5 0x1d74145802305f5 0x1eac01587a08f6f 0xf1c21684068f43) (w 0x1e7c2f7848d08fa 0xac14847a18f42 0x1eae21982788523 0x13dc3cd47a18f42)) (q (w 0x10cc19d82788f37 0xb741da47a18f42 0x1eee154837c8f73 0x121c29285330a85) (w 0x148413847bd84e2 0x12b625684568a43 0x1a261f0868907d1 0x15c23dfc3f30975)))) (q (q (q (w 0x1f062ec8229029e 0x16823e1c48b09a9 0x4c06987a38f46 0x4e42d047c58b72) (w 0x1f263d087c28f8f 0x17843e5c2b9070d 0x1f3e08282408f9b 0x9c23e8c7c70aa9)) (q (w 0x19b433745258a4a 0x1e8415a841f077a 0x19c414885ef04f2 0x17ac3e485ef07da) (w 0x6c4214466d8bce 0x10a609b85a08363 0xdd41b280d30ae1 0x113427a87b48cdf))) (q (q (w 0x1dbc2ef85e30ee6 0x17bc20484a1061e 0x9e42f387a10f86 0x1e4174466d8cda) (w 0x1f4e08285da8ee7 0x1f323eac07905d5 0x1552336c2790cda 0x1f5e09c87cd83c6)) (q (w 0x1f662aa87c70761 0x19b23edc2fd063a 0x3141ae466d8922 0x1f7e3d084d48fbb) (w 0x164163466d8cda 0x1352163c421083e 0x6d40d447e18922 0xf1c20f805909b6))))))) (q (q (q (q (q (q (w 0x16e43d0866d0d82 0x19b614483608b73 0x1552258c4b10bdd 0x5841e447e380f2) (w 0x5fe0ad817e8793 0xf320c0c15b0301 0x5740d443cd82c2 0x7ee0af81fa8353)) (q (w 0x1a8a0fcc15f03f1 0xf5424346a382be 0x9fe135827e890f 0x69a158c26d0561) (w 0xf441f841a782aa 0x12261ea848887e3 0x10aa0fac15703e9 0x54c0bd442b87a6))) (q (q (w 0xf0e0ac83c282f7 0xf121e0c1590781 0xf441f743c582b2 0xfbe06986e287a3) (w 0x7ca371c4f50df1 0x58437441f382ae 0x6960aa81a48dd3 0xdfa37cc39d0765)) (q (w 0xe943ea437f8736 0x13f627e80048fab 0x58a002c4ff0009 0x142c0b144ff8a12) (w 0x142e28681628a13 0x9c20b1c50f02c5 0x148c138450d8a3e 0x143e2a4853484e3)))) (q (q (q (w 0x142228ac5490a29 0x152c28645098a96 0x147e2a385208a1b 0x9c2285c5410a15) (w 0x14cc28342718a82 0x13f629984fc8a0f 0x12290c5330a49 0x56c00940058a36)) (q (w 0x5a60b4801282b7 0x4a0b0c1610025 0x57c009415d82ba 0x59e0b3801282bf) (w 0x4a28dc59f0025 0x174c00945238b8e 0x14ce2e780128a4b 0x4a29ac5890025))) (q (q (w 0x172c00945418bae 0x4e2a980128a8f 0x5c2005c00b02e1 0x440b8400f801e) (w 0x5c613783c28023 0xf121e0c26f0781 0xf3c0b843c384de 0xf061e783c082e3)) (q (w 0x1e3a1e1c3cf0785 0x15437443c5873a 0x152e25187328a93 0x16e413c835909a9) (w 0xb5c1da45538f42 0x154c3d0847b083e 0x14436d45538b72 0x154c3ef458985ee))))) (q (q (q (q (w 0x167e39f84568aa7 0x57a2e3c25d09b1 0x13c22e5c00f0016 0x133427845cf888e) (w 0x175e21b84088ba7 0x120a374c48b08f9 0x13c239fc47f06b2 0x1124278478f8dce)) (q (w 0xbcc02982ca8fbf 0x37c06b47e585f2 0x2b41db83650056 0x124413c848106ba) (w 0x6fc21e40ad84f2 0x13541aec4d901bf 0x9e419d80ac8fcf 0x1fa63ef85e8815b))) (q (q (w 0x1b6a3f5c33b0cd9 0x1f8c17447ed851a 0x1dca3f1c2fd0656 0x1b9c2e947ef860a) (w 0x128c27845d38bd2 0x4400586da8fe3 0x5cc1f347f3801e 0x15543b985a08feb)) (q (w 0xc3437385df055a 0x17a417e8321063e 0x136a2a9c0ad0aa6 0x154c1da477384ba) (w 0x178416b87808aa7 0x154e1da80ad0aa6 0x16823fbc2d7070d 0x1a3a3fcc5e10746)))) (q (q (q (w 0x1fe41a283870566 0xeda056c0ad0aa6 0x132427845538b8e 0x1fca3fdc49f0d1f) (w 0x11a23fec22d0466 0x110c27847ff884e 0x1cd606687349003 0x15c42ec87c10bb6)) (q (w 0xedc24f814f0b42 0x1f0605685ed0bde 0xb1a3c1c7830bdd 0x14c36d4803885a) (w 0xac05786da900b 0xe1c1c4805706ca 0x17aa404c339100f 0x1ea436d480b9002))) (q (q (w 0x13c2406c3850ea6 0x94c092480f8996 0x204e10587f29023 0x12fc26a84d9086a) (w 0x1f0440ac4950efa 0x1ebc06f481784f2 0xed424a84d509b2 0x1f0640b82790f82)) (q (w 0x135240bc4950fcd 0x13244004819892a 0x83c26d481b893e 0x207e107849c903b) (w 0x31a1bec4c906f9 0x2ae09581270156 0x31e26a881f09b5 0x135426c87a101bd)))))) (q (q (q (q (q (w 0x176206fc2790922 0x17ac400881f8946 0x208e2ef88218bde 0x11ec12b81a90841) (w 0xe4c26a84db0b16 0x209e12984da904b 0x20a61c9858b086e 0x107a415c81f0fbd)) (q (w 0x1354412847b057a 0x20b623d8726904b 0x20b4417c7bb083d 0xcdc19d8279104a) (w 0x20ac2f487a10b72 0x177c41185ed0bde 0x13442ed48238bc2 0x208e2f088231057))) (q (q (w 0x119c23281e10659 0x6413f482d87ee 0xc0422182e905ce 0xb9e40d85ee8033) (w 0x1fca3c1c4c90f05 0x126c13b8257105a 0x10b439380c709b6 0x113422485e70bd2)) (q (w 0x162c17385eb0f06 0x11b42ef85e30726 0xc0c3e684689037 0x10b41d687cd85fa) (w 0x17ac3c184490bd2 0x177c2f1881b1002 0x208c26485ef093e 0x162a40dc5e10bc6)))) (q (q (q (w 0x10b41c98823904e 0x110c22485eb0bd2 0x4cc411482d8f06 0x1f363e683b09047) (w 0x20c621688230b41 0x1f4e1c087d30b41 0x17a421688310f99 0x1fec22184490bd6)) (q (w 0x17bc2f085df105a 0x109c25684f08f9b 0xcdc41744ad8602 0x1f4a3fdc5b9078e) (w 0x179c3fd85e9055a 0x12b43e9c4f10942 0x1da423e44ad8bc2 0x9e415684910676))) (q (q (w 0x109c3d084370bd2 0x177c25685eb0fa6 0x17bc2f0882b0bc2 0x136a256c7cd0bda) (w 0xb5c0d484690376 0xb1c210841f057a 0x17ac2f483c70f42 0x113422184490bce)) (q (w 0x128400c42bd8bbe 0x133400cc2ad09e2 0x1da61b887a10bd2 0x17b406f88250b71) (w 0x37c00c85e881bf 0x17ac3b485db09a2 0xe4428685290bda 0xdc41b585dd0bca))))) (q (q (q (q (w 0x124419d87dc8033 0xdae0cb80f081bf 0x6406f882904f1 0xaf425683930b16) (w 0xdd42b887cd0bda 0x177c2f785e31036 0x140429f40198bc2 0xd84059834c895b)) (q (w 0x1da6143853f86ce 0x9cc13a82c70796 0x661d38019085a 0x1f3614383f507c1) (w 0x623a2c3eb0e89 0x17a4236837905ca 0x1e0c17385eb0892 0xb9e014817e8033))) (q (q (w 0xd9a3c1c28707c1 0xf1c3e647d3850e 0xa7414d84648fbb 0xaf43ee85e68ff7) (w 0xde417284f1089a 0x17b43ef85e91042 0xa8423340198032 0xcec1b242bd88d2)) (q (w 0x17bc40f80188fbf 0x206e0f1846a8033 0x11f2410c3c7083d 0x1682412c4910676) (w 0xcfc2dc48298266 0x14c41cc482d84f2 0x1f742dc43998a3e 0x20240634531868a)))) (q (q (q (w 0x17ac2f48531085a 0x113422184490bce 0x3a298c0190bc2 0x3543d147dd8496) (w 0x14c427847a38f8a 0x1f161a288068a63 0x17bc298849f0bda 0x6c200cc0190bc2)) (q (w 0xfb422b845d05aa 0xb5613d83668363 0xd82298c1e304d1 0x6a2403c5b9050e) (w 0xa741f1482f836a 0xc041d9483187d2 0x20d614783669067 0x17b441bc4cb0bb5))) (q (q (w 0x20ee3e280191073 0x1fee21687fb06c1 0x20ec41ec82b0bc1 0x34c36d40198032) (w 0xc7c3e0483b81aa 0x14fa41fc3b5064a 0x1da2420c2750536 0x20dc278476984ea)) (q (w 0x110c2f785ed093e 0x642f1883f0bd6 0x3cc05480c8906f 0x20fc2f140a981e2) (w 0x17bc40f880b0032 0x20dc3e2883c8033 0xc041d840198032 0x179c25287a48193)))))))) (q (q (q (q (q (q (q (w 0x1fcc0c784c28f4b 0x136c23384970376 0x202c216872707e6 0xb6016817e9017) (w 0xe2c19b82a90e6d 0xb41f047378712 0x10bc20f402d87c6 0x20f602a81a8906f)) (q (w 0x11923c1c3f90f05 0x63c3f9483f885e 0x10d437684da831f 0x202e40580188ddb) (w 0x202c421c4a70bb1 0x20f4212480b8bda 0x8d4261483d8dda 0x17b440587a4908b))) (q (q (w 0x202e08383888f4b 0x1fa2423c18902fd 0x1e962f688430f4a 0x1e923f4c83d0715) (w 0x1a3c2f647a59072 0x10d412b84da9073 0xdf6154837c907b 0x1fca424c7fd0985)) (q (w 0x9dc3e0484b892e 0x1dbc35247c184ea 0x95412b87f2909b 0x214621d84da909f) (w 0x214e1c9883d0b15 0x1f2241fc76f107d 0x213c2c547c987f2 0x26242ac39309b2)))) (q (q (q (w 0x10c40c7485780d2 0x135a0c7c46508d6 0x6fc40948598872 0x1df425f87c309b2) (w 0x6600c87a50916 0x19c23d2c3c70f05 0xad435783cb106e 0x1b9c1f985e69027)) (q (w 0xf8242dc5e9088e 0x210c2f6485d8512 0x21860dc81a890bf 0x35a24cc499097d) (w 0xbe419e80231076 0x1da4144827906ce 0x1a2c1b348638cda 0x1254203468b8516))) (q (q (w 0x10cc216827910cb 0x1abc14083cb083e 0x9d4432486785e6 0x10840d981a890cb) (w 0xf2c338842d08d2 0x204c43382c310c6 0x111c42e85e69027 0x204c2f483cd10b6)) (q (w 0xde400c85df1072 0x216e04182fa9027 0x14fa41cc85f1071 0x1e5a431c289102a) (w 0x210429f827905de 0xd9c17383e885df 0x1e5e144885d07f6 0x210604280830db5))))) (q (q (q (q (w 0x1bbc42087bb05f5 0x14fc1ac833d0f7e 0xde43368289066e 0x177a3ddc5ed0992) (w 0x1eec33880190fb6 0x642ef885f1026 0x9e23ddc8390bc6 0x10d426b4813892a)) (q (w 0xbf442087d89073 0x177c15f82f305f6 0xf343cb47d98032 0x19b414483470fb2) (w 0x1a1a3cbc0190bbe 0x94423486986b2 0x1e141fc82fb0986 0x205c13c48478506))) (q (q (w 0x17843cb85e2902f 0xafc3f447978f76 0x1e8e3d183ae90d7 0x9e2436c3cb10d5) (w 0x210c2e748199032 0x21b42f685e9098e 0x642ef85e10bce 0xbe23cbc7bb0f2e)) (q (w 0xa24357868b100a 0x1a3e338868e8f77 0xd9a402c5cf0bcd 0x19b414487bb0166) (w 0x210e00c85df0f77 0x21b613c8433018d 0xcf4420837d05f5 0xa2419b853f0dde)))) (q (q (q (w 0x210c2f085ed0cda 0x127c34780190bbe 0x17842f687970bde 0x14fc1ac872686fb) (w 0x642ef82890cda 0x9d4140853e90df 0x21ce02882f690e3 0x1e8a43ac2c3084a)) (q (w 0x1b6c19e83650cde 0x1024217827910ea 0x642ef85ef0d16 0x21bc43887db0796) (w 0x178c1be80190bbe 0xd1c3ec437d8f2e 0x642ef82890cda 0x19bc1e587e88cdf))) (q (q (w 0x178c00c85df057e 0x2104377437d86fa 0xa24336853f067a 0xd9c41d8570867b) (w 0xad441b466f86ea 0x21d434586da8f47 0x1f6e05b880c8fb3 0x1fa615f86870716)) (q (w 0x210c17e83ad0bc5 0x19bc003817e875b 0x21741f4818d075a 0x1e5c2f785e30512) (w 0x642ef837d079a 0x17bc24f8804875b 0xeb42f685e9098e 0x1fca1bec79706fa)))))) (q (q (q (q (q (w 0x13621d6c251049a 0x20362c5879784a6 0x9e241bc2810b71 0xa0c36d85b90686) (w 0xa1436d483b851a 0x9e415a882090df 0xf1c3d288250f42 0xc5c3f582788f4b)) (q (w 0x1f1c3dd85550622 0x2036099880c8fd7 0x122c159835d0f85 0xd2415087d886bb) (w 0xf1c403867f0d12 0x207c27847d98512 0x4cc405858a900f 0x21de420834b0b42))) (q (q (w 0x1eec17e87eb0761 0x1b6c16182f68fd7 0x20dc1b048799082 0xbe41428878906f) (w 0x20b2142c841062e 0x210414282f70622 0x12a42ec4285857e 0x1ed42f0482d8bce)) (q (w 0xa8417982bf0f6b 0x19c4203882d053a 0x12ec00c85df0f92 0x1f262f7837d0916) (w 0x178c00c87eb0bbd 0x21e641687eb86fa 0x13342f0835d05e5 0x101c14e82a10f1e)))) (q (q (q (w 0x1f242f488790fd6 0x177c2f7848b0976 0x174a14ec37d0032 0xa2433385e10fb2) (w 0x642ef84ab103e 0x174e15a867c86bb 0x177c41b83450f69 0x19c4403467d8032)) (q (w 0x1f142f084cd06ba 0xd74338867d0bd2 0xa761be829d103e 0xbca1aec5cf0bd1) (w 0xc3c385467d856a 0xc3c34585888e17 0xcec3d082790846 0x1d622c4c8370692))) (q (q (w 0xd241b24759862a 0x130c247818e8f1f 0xb0c2c4418f8976 0x1a2c0c786db07fa) (w 0xcec38588370692 0x1ebc3e1418f906e 0x6ec26b45898916 0x80c21b87f308d2)) (q (w 0xf24412847f04f2 0x1efc3be84bf031e 0x162424584bb07fa 0x177c14e837d0bde) (w 0x941f4418f8032 0xcec38545898db6 0x1f923d7c66d0f76 0xbe23dac2730502))))) (q (q (q (q (w 0x9e441d83430b12 0x16e41e387a310ea 0x8140fc43438812 0x1e8e1fb878c8b13) (w 0xbcc029866f075d 0x642ef87c985f2 0x207e41282788fd7 0x1e8441bc4370792)) (q (w 0x177c3f582890812 0x1ec63d884ab0032 0xd8a1a1c42d0685 0x1fae17c88410692) (w 0x1fac14488370811 0x13621a1c31d0686 0xd0c2aa4205840a 0x1ec421487c70ae2))) (q (q (w 0xd0e00c85df0956 0xd0c18a82810f91 0xaf23d8c0190bbe 0x1f940f182bd885a) (w 0xc5413982f910ee 0x1ec43e385550502 0x177c14e818f0686 0x63e1be85e30032)) (q (w 0x19b214ec34b1015 0xd0e14483670166 0x177c1d982fd0f75 0xf9a1a5c5e30032) (w 0x213c1fb8467030e 0xfa1bec42d09b6 0x6a201fc0b7015e 0x214c20f84210586)))) (q (q (q (w 0x1a3c1ae87b1885a 0x13241a585e70796 0x178c2f0885f0bda 0xd7600c85df031e) (w 0xbec2f782c30cdd 0x14fc1be833d102a 0xcf62f182890f76 0x6c61d483710361)) (q (w 0x9e417782b510cd 0x6c42f7881510e2 0xf2c3d885eb0ce2 0x1794206833d0bce) (w 0xe4c2c5838f0bba 0x177c0c785e30bc2 0x63417341b18032 0xa241f483e106ce))) (q (q (w 0x17a41e6880505cf 0x177c42f835d0362 0x17842f684c90032 0xbbe24284768363) (w 0xcf6429884b10a9 0x13c36d80231069 0xafc1a3838b05f6 0x642ef82890d0e)) (q (w 0x1b6c02782fa86bb 0x9e401482b30d62 0xa84404834306ce 0xf3442e83e90f76) (w 0x177c0d8828906ba 0x61c0bf435d8032 0x17a426385ce86fb 0x6443585de88ef))))))) (q (q (q (q (q (q (w 0x6c61ae83cb0362 0x11da2e7c2dd04f1 0xd742f384a50362 0x1e943ec41b18bda) (w 0x177c1e387b106bb 0x178c2f0818f0032 0x1dec3d044778362 0x17bc24587c3067a)) (q (w 0x1a9219ec5e10942 0x213c2dc8401062a 0x10b439384db08f6 0x16e61c9858b0f62) (w 0x20ac338833d09e1 0x17842dc84770bce 0x177c2f1818f0362 0x1df442a433d8032))) (q (q (w 0x12842f784778916 0x10dc3e184088bcb 0xf2441287b504f2 0x111c2f284f08cdf) (w 0x63c0d8834b0bce 0xcf42f484cd0bc6 0x122c258433d8bc2 0x5ac21e434b890a)) (q (w 0x217423d817f09aa 0x9e400382a10f0a 0x12c619d82d70596 0x1f0c26a847b0d11) (w 0x17ba2f2c33505ba 0x21042f28847100e 0x19b41a184b105f6 0x133437382890f76)))) (q (q (q (w 0x177c0d8835d0bd2 0x6c43d785e10032 0x209a1aec0190bbe 0x19c41f68457084e) (w 0xea41c9858b0bd6 0xea60c785e30bce 0xea42dc870b0cdd 0xdd41ae857101be)) (q (w 0x642ef84770bde 0x17841c9858b0362 0xcf619e85e3031e 0x6c619e87c50361) (w 0xacc35887db070d 0x176c267823c867b 0x79c21e86b101ea 0x136423f8243037e))) (q (q (w 0x17a400c85df09aa 0xd04405435d8696 0xb043f6434184f2 0x3b21d4c2f705f2) (w 0x49409580af0126 0x4ac03081108127 0x15c40628253024a 0x9e42d0812d026e)) (q (w 0x162c4218311062e 0x6c40c785e10726 0x11de00c85df0bc6 0x11dc21483ef0ae1) (w 0x210c188831704f2 0x642ef85e30362 0x11de2f181b10fa2 0x178442f868f0bd9))))) (q (q (q (q (w 0x644427447788ee 0x49c258c09f0136 0x136a2dcc75300c2 0x9e416c82db0962) (w 0xa0414586db07de 0xfbe17b82f90b72 0xc4418b80df04f1 0x10a42b882890fd6)) (q (w 0x642ef85e30362 0x1e8412b843c8963 0x9e424884d509b2 0x162a2f2c311062e) (w 0x63c2f183930962 0x12c41a587968963 0x63c1c9858b0756 0x11dc3e885e30362))) (q (q (w 0xd2e2f185e10362 0x10a42b8812d07dd 0xe4c2c5834b063a 0x642ef818f0bc2) (w 0x24a1a5c5e30362 0xd2c42080bf04a6 0x162c09680190bbe 0x15c40c785e10726)) (q (w 0x15542f181b10852 0x24e2f181b10f8e 0xbe414183410751 0x205c083886e8683) (w 0xefc3d685ef0e6e 0x131c1a085e7094a 0x16e42f486e704f6 0x4b43f4833d05f2)))) (q (q (q (w 0x24c00c85df0362 0x21a40e0843c8697 0x94c411880d0256 0x9e4062812d0b42) (w 0xc4418b84290ae2 0x24c00c85df0696 0x20421a5c5e30362 0xfbe4208107017e)) (q (w 0x10a42b8812d0696 0x177c2f180930362 0xf241ae434b8032 0x21dc2f283a9050a) (w 0xeac1a585ed053a 0x20a42c580190bbe 0x178c0c781b10126 0xf643a28412831f))) (q (q (w 0x9ec2f38447077e 0xbdc17c83410552 0x642ef87e90bd2 0x15c409683ee850b) (w 0xd2e414858b0852 0xcc2d087d70141 0xa142f6829d0db6 0xd2c2dc8341105a)) (q (w 0x1fa419e85e9099e 0x4b40c7831d0bb6 0x642ef84290ae2 0x6c404988290b16) (w 0x6c42f187d10bc6 0xa041a483608127 0x6c61258120831f 0x1362142c28106c1)))))) (q (q (q (q (q (w 0x43c1da433d893a 0x642ef87c10683 0x125c25f40198126 0x136421b88128127) (w 0xffc1d6834b89b6 0x125c262435d87fa 0x10e40ef87fd0fe6 0xea61ae846508d6)) (q (w 0xeae26d878d0759 0xeb43f9849709ad 0xf66233878d03b2 0xd741ec84391091) (w 0x17ac27a85ef07b3 0xed41f7c5e309ee 0x1ee43b944298032 0x11de1db8151065e))) (q (q (w 0x122c2ec87350bd9 0x12ec2ed821f0ae2 0x137c2d084c3108a 0x11de21484770542) (w 0xfbc2f584f30bde 0x124c26c44b18032 0x162e24984d68aab 0x1dbc24a845f09a9)) (q (w 0x16e63b784950976 0xeac1d683f70795 0x17a43cf84db058e 0x17bc2d087e3055a) (w 0xc7c19280ad0b72 0x178427084b10852 0xeae00c83ef0bbe 0x136426282330759)))) (q (q (q (w 0xc5413c849506ba 0x17ac1d48315861e 0x6427a84f70bde 0xed42f1435d8756) (w 0x35a1f7c35d075b 0xf341b383e90052 0x219443183430512 0x13cc2f78313015a)) (q (w 0xc642f5814f021e 0xeac1db801907de 0x17aa056c35d0bc6 0x13d427b85ef0752) (w 0xea611984c286bb 0x6427b83d90bd5 0x11dc00c43ab8bc6 0x20243b743d98756))) (q (q (w 0x2b41d583d907df 0xfbc2f543ab8852 0x17bc27a84f30bc6 0x2b400c84290756) (w 0xd7418a85ea815b 0xd761d6831589ee 0xc4c18c8815102d 0x178c1ae830d021e)) (q (w 0x1d242f54315862a 0x17bc27a84f30bc6 0x6600c80ad062a 0x1a22056c2db00dd) (w 0x2cc0ad42db878e 0xa2c1b343158052 0xeae0cd81c686bb 0x10921d6c3930761))))) (q (q (q (q (w 0xab42fb43d9878e 0x4400785ba87df 0xdf6012837c8853 0xe2a214c00b0851) (w 0x95426c44778ebe 0x12c616b82ca84ab 0x1e4218dc31b0771 0x26e04d809f0322)) (q (w 0x28c0cb82a50039 0x6ec0de84da898b 0x8ac11884288b73 0x8042a184868bb7) (w 0x150e1a3875a890f 0xfac18787190b65 0xf9c2a8873904f2 0x9404283390d3a))) (q (q (w 0x13c2e287b70046 0xfc357828905f6 0xfe1cf86970e3e 0x1de420f869d0b9d) (w 0x16cc0ea869a8bbf 0x9e42a88739061e 0xbec34e8073010a 0x177c39d84ef0f52)) (q (w 0xce401f83450796 0x1a5c1cf828b0eba 0x1c8c23945e18e3e 0x161a239c4e909da) (w 0x17841c5413f827e 0xe1a2f0c5ad0d2e 0x1d8c34b82790672 0x1a5c13c83390e3e)))) (q (q (q (w 0x179638f8311062e 0x109c2f3c1a30829 0x13a427782e30b4a 0x1c7c04182f68bd3) (w 0x21417a45ef8bca 0x11dc34b466f8516 0x1a3c2f785c48d1f 0x17be2f2871f0cde)) (q (w 0x19be145808505f1 0x179433785430b89 0x1c7c34b85ef0582 0x19bc2e283470712) (w 0x1c7c2f782c10bca 0x5cc0e445438d2e 0x13b427787368bcb 0x1d6c2e245ef89d2))) (q (q (w 0x1a3e1c483610516 0x21d22f0c0230bc1 0xa042e2827905ba 0x1c8438f841f0516) (w 0x8c02885c48d4b 0x109435285df05f6 0xd1c1a283390796 0x1a5c38f87210d0e)) (q (w 0x1a5634a85c48bbf 0xd1c38f82fb0bc2 0xb7423945e18d2e 0xe2c02483370bd2) (w 0xd1436f85b50e76 0xa2c2e283d70bbe 0x17841408279068e 0x1ce434b83390e3e))))))))) (q (q (q (q (q (q (q (q (w 0x16d42f7873a8517 0xf5c2ef83450dbe 0xa2e34b828b070a 0x1a5c38f86cf0d1d) (w 0x16ca145c28b070b 0x1d6439c81730ee2 0x1cc35882790f0a 0x13bc35782fb007e)) (q (w 0xa242a185510b5a 0xce438f828b0b5e 0x20c201fc697070a 0xb041e68279062a) (w 0xd9c01f87210566 0x1a5c1c283450672 0x1c7c14585af0512 0xd8418a8366807f))) (q (q (w 0x150e11486fc8517 0x177e17987590d41 0x8c2e2804f0d61 0xe141a3836705f6) (w 0x11ca2f0c71f0d2e 0xe141a28647066e 0x1b7c01f839f0d2e 0xa2436e83cb0d4a)) (q (w 0xd1c38f82dd0bc2 0xe1419c8279068a 0x1a5417b44738d2e 0xd1c38f84730d16) (w 0x1a52239c697070a 0xa041b382fb0046 0xe141a3871f08e6 0x13b439544738d2e)))) (q (q (q (w 0x1ca4323833709d2 0xa2c3c286dd0dbe 0xce415982790502 0xfc1cf871f0582) (w 0x1c8434b8385068a 0xb042e2868b08e6 0xe141a3871f08e6 0xb5c196403f8d2e)) (q (w 0xcb6058815e8567 0x120c23e820903f1 0xe7e25882f8870b 0x120a239c3450905) (w 0x12c61a2847d0412 0xd1425881f90905 0xfa40c6817e8963 0xa241b345c587c2))) (q (q (w 0x17a60d186428bc3 0x18322f7c4ed0435 0xafc1c545e98bd2 0x1a56029838a8d1f) (w 0x1a5e2128861083d 0x17ba350c28907d1 0xa1c13c45ef82f2 0x1ac61a283888d4b)) (q (w 0x71236dc2890b89 0xef41ef41c583aa 0x1b760ea855887bf 0xf9a36fc3eb07b5) (w 0x1d3c13c47198512 0x99613284be8e3f 0xfa211dc1a30475 0x108a390c025004e))))) (q (q (q (q (w 0x5e432043ab8756 0x16c02e86fa8e47 0x2e435184be80b7 0x176245847f08fa) (w 0xb6621082d90849 0x11f603d80810aa1 0x11f42d480770ab5 0x1bee39185f888fb)) (q (w 0x1e6a391c4f71065 0x3e42cc47298886 0x1302395c6150b66 0x2c29244c18542) (w 0x2c2df4735801e 0x146a39bc011001e 0x1ce6008800b001e 0xf8a39dc3c707d1))) (q (q (w 0x10d42104745878e 0xc0c185862e8e9f 0x1d6e3b7846a8ea7 0x135a3aec42d08cd) (w 0xb7c038475f8916 0x24216fc0990142 0xef420a40318062 0xd9401580d68ef7)) (q (w 0xc8419382788f23 0xc9e222845c8643 0xcc619882730665 0xcce04180850a35) (w 0x1e6e216881d0e4d 0x42a3cfc43909b5 0x1e861c3838900ae 0x1e9621c825109b5)))) (q (q (q (w 0x168a3d4c76f0769 0x82c26c47ad894e 0x10b426b47af892e 0x1ebe3d784be8f63) (w 0x8cc25e47b7892e 0x1f0615685aa8f77 0x6a2194c32904f1 0x6d426d47c580b2)) (q (w 0x107620e87c50f8f 0x107416c8287103d 0xf1c412441d878e 0xa1c20e88210f56) (w 0x1eae1e3805c883b 0x10741e380070b89 0x1f240b781a88f93 0x7e400485c48fa3))) (q (q (w 0x1f5c1a484828faf 0x1f6620e83c70fa2 0x1c8404e81c50aa1 0x111415082a50a36) (w 0x1e942d9840b0fb2 0x16843eb847f0916 0x1f4439c81b3036e 0x6340b9819b0f92)) (q (w 0x107433f83c707d2 0x15b41148216836f 0x5cc2e2802901de 0x81c35c85a307d2) (w 0x124c23f81e70406 0x16dc2058739054a 0x6343d5842d086a 0x108420e867f07d2)))))) (q (q (q (q (q (w 0xbda077c3c7036e 0xa8420541b7857e 0x9d413b832e838b 0x93c1258738840f) (w 0x124170806e842f 0x1076092812b09b6 0x1c860ef81d90e71 0x1f2618c832b08f9)) (q (w 0x1f46119822d0e71 0x16bc3ebc0ef0b69 0xa7e14f803c8fb3 0x10a23edc0c30255) (w 0x136a3f1c1df03b2 0xc042fa47e58866 0x66c21147e98c02 0xc9a3f6c5ff0fd7))) (q (q (w 0xbf41db85f909ee 0x73423186010bb2 0x97c26183eb04c6 0x155c18583268ffb) (w 0x13dc2ec81cd100b 0x1f8a403c1d70c02 0x97c0494809892e 0x201e40384289017)) (q (w 0xeec2fc88091016 0x130c1f581930ffa 0x1ff612f8263097e 0x2012403c7e3100d) (w 0x18040e6880703ba 0x203a402c5d90fc6 0x17fc3608603093e 0x116c0cd81a3084e)))) (q (q (q (w 0x1dfc2ab830b038e 0xc2e27985d9088a 0x1b060eb81dd0851 0x201418583ed0bf9) (w 0x1f8c30084f3039a 0xedc2fc430b8d82 0x17c4131830b0fc7 0xc2e2d187fd0c0a)) (q (w 0x201616b82dd0845 0xfa403c1390fc5 0x30c0794809876e 0x203604085f49017) (w 0x17fa407c2830ef1 0x111422586010f36 0x180c24f84cb09e2 0x176412d84d90926))) (q (q (w 0x202418586050be2 0x1ff413183b90d96 0x68c15487ec9023 0x116c0e382e9084e) (w 0x126c13c47ed88a2 0x1fb2409c2dd09b2 0x7340f1860109e6 0x20243fe86050be2)) (q (w 0x20440882fd04c6 0x136a2ecc5a30bb2 0x1764230c1e508c2 0xc2c0b7816d04b6) (w 0x176640882631012 0x118234cc44b0d31 0xc2c0b7816d04b6 0x118640882631012))))) (q (q (q (q (w 0xc5c3f6c81309b5 0x2024185825b08c2 0x17642fa881104c6 0x2b602680ac8617) (w 0x121a230c0110b95 0x13dc064446f88de 0x121e26785e68193 0xeca2e5c3a50fdd)) (q (w 0xe7406445d989ea 0x121e22584868193 0x172a2f3c39d0e45 0x2408545cb8886) (w 0xc0437c4723800e 0xf8c418840a8df3 0x16b40a885508817 0x10843e2841e8fdf))) (q (q (w 0x1d603a80908f8b 0x2462af83050c51 0x1ff632b83ed0cc9 0x2c00780110a81) (w 0x20461ac83649013 0x1c2409c2ad082d 0x440b0407185c2 0x56a170c00b001e)) (q (w 0xc14318415b8022 0xefc23c48158ace 0x207e1a2802a903b 0x1542411c2a10985) (w 0x3bc2d8482983aa 0x8b4170482b8b6a 0x15ba3ddc4bd0f76 0x20b6005800f0022)))) (q (q (q (w 0x20ce1c580f50481 0x44007800b0a8d 0x44005815c906f 0x12f426984669077) (w 0x210e21b84da9083 0x112c1df84a90ec1 0xd2e1fe834a8ec3 0x112c32943fd8986)) (q (w 0x3e42c94847889e 0xefe1df84869093 0x8ea425c3f30059 0x20dc3f981ef0996) (w 0x57439b82430e36 0xb8423086bf0e6a 0x944008800f0016 0x94421483fd049a))) (q (q (w 0x72211dc3fd049a 0x133c11f484f80ee 0x1bce26586f290a7 0x2102424c1051091) (w 0xff411d81df07fe 0xff625c84d68477 0xd2e1a582590475 0x8cc11684390fe5)) (q (w 0xefc39b43ff8476 0xd2c1ff802d0a46 0x2c41b86bf0a4a 0xb8400784610022) (w 0x8b4213842d0872 0x1c921a5c23b0466 0x1cd439b84a902f2 0x87c0af85230d7e))))))) (q (q (q (q (q (q (w 0x8b411982e10852 0x8cc116800b0476 0x8b4119800f0476 0x8cc11680110476) (w 0x8cc170884b0476 0x8b43f9823b045a 0x21621ffc23b0466 0x76411d84670972)) (q (w 0x8ee1a583ff04a2 0xd2e26584c70c25 0x8621ffc4a90cad 0x17fa233c1ef094e) (w 0x1ab225cc5f10346 0x135e00780110016 0x4ac092804900dd 0x1c96253872480df))) (q (q (w 0x1fce07e81050b0d 0xe861d083a30b51 0x210609a81370abd 0x148a425c00f0025) (w 0x215600780110016 0x1cba39ac0110e69 0x156430885a500ee 0x217e18e846a90b3)) (q (w 0xbb2430c29b0ccd 0xfec1d442ed874a 0x114404081c890c7 0x17fc0bc865290cf) (w 0x18b2437c1c90d32 0xd9243ac4510896 0xdc417f48778162 0xdc604286f085ff)))) (q (q (q (w 0x13e2378c2c10629 0xad421141018202 0x104a43dc42f10f3 0x16c0474413855a) (w 0x1ebe24787ae811f 0x136243ec3f70eb9 0x1f9413c487f8916 0xd461a884889103)) (q (w 0x121a244c4f30ead 0x78c42f4757884e 0x3fe07f810090bf 0x6840bb81750ed5) (w 0xd4423c4101833a 0x143c2a283c108ea 0x136a1a8c4ff0a02 0xfec3dd43c1885a))) (q (q (w 0x1406216846888f3 0x1c7218dc1510635 0x1dc3964545877a 0x143429783768e3b) (w 0x6cc0de842286ef 0xc8e19183288a5f 0x10aa194c1b50f3d 0x10d426d442b895a)) (q (w 0x220e2008278895b 0xd02442c8230769 0x5341db434190ca 0x2226034812a910f) (w 0x1a4634886e50ca5 0x3be36a80ef0da5 0x10fe224843f0c5d 0x1592152c2a50079))))) (q (q (q (q (w 0x156e3a9855b0602 0x1b4e228844f0c55 0x20ea36ac80d0b45 0x8bc25f46e5801e) (w 0x10cc43c422f892e 0x2036227872e8ea7 0x18ba41dc2fd0a01 0x11aa43cc451088a)) (q (w 0x16ba200c2790802 0x128c2ce482b9056 0xfcc261488b8b1a 0x223e01c8098911b) (w 0x212e00580111095 0x2600380090221 0x224633883c70dcd 0x197a449c495097d))) (q (q (w 0xfdc23547078e0e 0x10d412b875e912b 0x226601c80ea912f 0x1f6625484a70fb1) (w 0x3c00580110a69 0x2c00885329137 0x1884293489d801e 0x12f2293c5cd0c9a)) (q (w 0x68c3e744bd891e 0x64c0d986e48f9f 0x4425385248367 0x1b96214800b001e) (w 0x17f23d6c7ad0b69 0x180a252c4a7094a 0x163a1ffc4a507fe 0x133c32e489f8266)))) (q (q (q (w 0x197a450c34b0c2e 0x18b2451c65b0476 0xb82452c609099e 0x2022453c251049a) (w 0x8ac11885db0946 0x18fc25185f69153 0x22b61fd88a69157 0x22be2d884cf0b49)) (q (w 0x22c609981390a9d 0x22ce128824d1011 0x196a414c8290b65 0x79245ac6150346) (w 0x154245bc16d02de 0x169209fc8b1027e 0x1852458c6090102 0x132c2da46dd8dba))) (q (q (w 0x22ee3ec85a29173 0x22f62d284d10b55 0x22fe2f884a30c31 0x592460c1310b29) (w 0x134430b48c3858a 0x132c31e44c98992 0x15d2462c4c90c16 0x198a463c57909a2)) (q (w 0x17c2464c6010946 0x15aa465c5f709a2 0x161a2b5c1370266 0x4f62b5856d027a) (w 0x18622b5c42d0f45 0x6e441048cd86ea 0x23342ba41b987b2 0x75c0f1889c919b)))))) (q (q (q (q (q (w 0x4e40a0856c919f 0x154409b854c8283 0x75c13441418282 0x92c39a48d1828a) (w 0x118623086be91a7 0x4aa46ac42d0f89 0x93c03281c304ce 0x234612788d084cf)) (q (w 0x15412780650251 0x93c3ee412984ce 0x1f76161885a84cf 0x19b43b486f10d5d) (w 0xa2442e8689038a 0xd6429f41c58816 0x56a344c2890cda 0x20e20adc00f0016))) (q (q (w 0x134431346f184a2 0xd6416448398c12 0x136426d849d0876 0x235e12884ac90b7) (w 0x127246cc2a704f1 0x51409248119022 0x23760de81e491b7 0x237e0a1826704d1)) (q (w 0x22a2038c1c100e1 0x77446741c1846a 0xbfe1ce82fe9153 0x4021cec4f30ecd) (w 0x13343e7410182ae 0x10ae1e9842a899b 0x71a3b3c4f50969 0x55c3b547cf88a2)))) (q (q (q (w 0x1e561d287948ed7 0x20021cdc39b0759 0x132c41943ad874a 0xbfe27a82fe9003) (w 0x1f9a1cec4410739 0x211c43748338922 0xe6e099839a90df 0x81a3cfc2570f3d)) (q (w 0x136424e83b510d2 0x23862658558919f 0x160c471c4cb0ae9 0x15fc267857491cb) (w 0x1564268855c91cf 0x1dc603b877091d3 0x68c45a81d50ac5 0x23b622281c891d7))) (q (q (w 0x15b209ac1350a9d 0x92c26b454f8f26 0x23be12582688f27 0x4d62a7812f0269) (w 0x16b2478c4770a49 0x230609f855f1182 0x1652184c3090a41 0xc1c184412f825e)) (q (w 0x17840c681c4860f 0x5ea0e2c85d0d42 0x14240f985130002 0xf4c243400182ae) (w 0x7fc0c28001079e 0x133442981cb035e 0x41422581a30d32 0x55e224862a8003))))) (q (q (q (q (w 0x18da0bdc69b0b61 0x15420c2c61109a2 0x4d42a785870276 0x18542208610826b) (w 0x7ce45c85a48277 0x7fe39b84cb0e69 0xc2630684cb0c8d 0xf4e33284cb0c31)) (q (w 0x190a284c3930c7d 0x16aa289c60d099e 0x22a7c7f31092 0x77413440018102) (w 0x161e16283868aa3 0x1a6629984410a45 0x1a6e2df84d10b85 0x182245cc33b0901))) (q (q (w 0x134431d48f38996 0xc0435448f58c2a 0x21ce02c887291ef 0x151e29184470a8d) (w 0x1ed42ebc5d704f1 0xca438d47b58e16 0x23e61e5832991aa 0x23ee0b0815d0e35)) (q (w 0x23f638d81b511a9 0x194a102c2090409 0x1134316415782ae 0x16c20abc157088e) (w 0x120a104c5af088e 0x57a47fc0b5016e 0xd0401f47658eca 0x16ac1d286269203)))) (q (q (q (w 0xa341e543a18742 0x1c15f87130d2e 0xc34419810e851b 0x16bc1d2862a9207) (w 0x15b41d285768c57 0x18dc1d185ae920b 0x146c1d285c08c6f 0x18ec1d185b2920f)) (q (w 0x22e624888b89213 0x15b2485c05305f1 0x101a486c5790746 0xed401f4407891a) (w 0x24463ef810e921f 0xce43b1c763070d 0x6fc42d4913821e 0xce4063843d02de))) (q (q (w 0x1ee4063443d8592 0xe1a063c03f087a 0xe94318443d8576 0x16c41d2862c90b7) (w 0x216e42d85b4922b 0x1a823aac2c10ea9 0xa241a1828b02c2 0x14e17c8053122f)) (q (w 0x246630483a50b49 0xb2221ec43d0591 0xce408745878b0e 0x168c1d285f49237) (w 0x1fde3fb82c8874b 0x9e43dc82ef09a9 0xfc27484ed0f06 0x207431542ef83de)))))))) (q (q (q (q (q (q (q (w 0x13b40f780c705de 0x24541d2885b09d2 0xce43b78337079a 0x2464487803f0fee) (w 0x161c0578906818f 0xac1b287cb0712 0x1ee43f5880085df 0x2412274c03f05ae)) (q (w 0xe9401f8229029e 0x1a7406584668c57 0xedc36c886d0c56 0x18ae42d83a5007e) (w 0x32c36cc21f08cd 0x13a413c869d1046 0xe9442d81ef0c56 0x31c48782ef0672))) (q (q (w 0x33423340c79232 0x31c489890e874b 0xe8c2fb40c7807e 0x53c06b43a38b46) (w 0xd9c1a1803f0046 0x2432274c3a10512 0xe8c01f8229029e 0xa407280d68c57)) (q (w 0xd0c3508367097e 0x3961d082890d12 0xe843448261097d 0x18dc2f783a28f07) (w 0x138c3a687e68747 0xc341db862b09da 0xf340e2863707da 0x243c18c89090dae)))) (q (q (q (w 0x17be06383a1007e 0xedc2f780e51201 0xe841e6890f0632 0x1d42072c0c7007e) (w 0x1a2426a841b09d2 0x243c1db8319038a 0x31c1d0803f01ca 0x13bc271859e81cb)) (q (w 0x1b5c072863707da 0xbf401f83191212 0x1d3406383a1121e 0x18ac072863707da) (w 0x242427684e30dae 0xfc48783b70632 0x2402072c0c70742 0xc641db80e50f06))) (q (q (w 0xfc06383a1121e 0xfc3fb83b4818f 0xed2072c0c7068a 0x31c1a280e50ec6) (w 0xc6448140e5807e 0xd1434382ee838b 0xeda072c0e5018e 0x19b420386d70c56)) (q (w 0xc64189810f0676 0xfc06383a1121e 0xe8c3fc42ef81ca 0xcec065866d05de) (w 0xe84487810f1222 0xfe01f80c701ca 0xbca063c6a50ccd 0x128c2ff40e58836))))) (q (q (q (q (w 0xc4e01f87f085df 0x196a1d0c03f09e1 0x1f3a1d1c43f0886 0x203430844078346) (w 0x8c1b344e38be2 0x21042d644e9804e 0xec20a0c1410af6 0xfc1d743b1807e)) (q (w 0xbbe177865e875f 0x13b601f88750031 0xe8e21f83a30c59 0x17fa21fc1d51019) (w 0x1a8a277c6530952 0xc0431d44f18162 0x2c4241459f8c4e 0x3b21c2c365070a))) (q (q (w 0x1a0a2f7c0bf01a6 0xc042d9462b807e 0x1af41d046378b52 0x18cc279862e8ccf) (w 0x197c279865a8c5f 0x18fc279863a8d07 0x18a427a86328daf 0x135c27a88088e9b)) (q (w 0x16dc27985b28ec7 0x1c1c27a86428f07 0x1f2e01f80190346 0x1f3e31f84f50c69) (w 0x196632c84f30ca9 0x1f9e27983050ad1 0x1fc626887f30479 0x155a23cc4790791)))) (q (q (q (w 0x1e723fbc56102f2 0x78439b479d807e 0x5e430041db83b6 0x38c09041e18caa) (w 0x1f063e085b08ff3 0x1992230c2e108c1 0x1812400c4a3094e 0x20364008603093e)) (q (w 0xe021d9c03f0765 0xfc1c14381807e 0xba601f82e88707 0x62175c03f05d5) (w 0xfc2ec4019807e 0x13dc11d8660807f 0x126611684988bb3 0x11a240ec8590be1))) (q (q (w 0xeea297c4310a5e 0xba2231c26308c6 0x21061c388238552 0x16ba42cc849047d) (w 0x89410d485b8e1e 0xdc417e86a8844b 0x137c1a1836701ae 0xdc61ff82890f5a)) (q (w 0x1eb41b888f70c61 0x137c0a8814b0c8e 0xfac3fa4371825a 0x1d4404189168feb) (w 0xfcc38b866090db 0x17b40bf83e707d6 0xbf414484eb09be 0xffc43685670d5e)))))) (q (q (q (q (q (w 0x1a2426a486d9002 0xa41f483cd0836 0xd761ff828906ba 0xafc1e6828b0d41) (w 0xffc003835d0512 0x1efc438881686bb 0x245c16188010d12 0xa2429f827706ba)) (q (w 0xffc48b82c107fe 0x218c436435d86ba 0xffc003835d1002 0x1efe274891687d3) (w 0xffc1ae875107d2 0xfa613d82ea86bb 0x137c2b388150e2d 0x191a38bc35d09d6))) (q (q (w 0x21b617e83010776 0x21c627584df08b9 0x9a410782510dc9 0x52c4368871039a) (w 0x218c1ae86310e2e 0x198442283eb097e 0x20041ff8235111a 0x8ec400420f8032)) (q (w 0x21c604080189003 0x35c294801504fd 0xdcc1b384770a1a 0xba41d9827b0552) (w 0x18f42f6808105d6 0xe5c1c983950602 0x5141b886470b36 0x188c327812d02a2)))) (q (q (q (w 0x18c425484eb09be 0x1984107858306ba 0x19aa1b8c7ad1002 0x73c1f887290822) (w 0x13ac43381cb03a6 0x14a413f801b0032 0x148428685390a7a 0xecc167836d06e6)) (q (w 0x4dc17582e90192 0xedc43688710c8e 0x137c311864f06e2 0x18c425184a909d6) (w 0x1984107858306ba 0x6e2b387ad1002 0x75438b87f510cd 0xc14175827b0bda))) (q (q (w 0x198400d808b00f2 0x18c41ff84eb1002 0xeda00dc7ad06ba 0x20c17c41d3825a) (w 0xc1604082ea841f 0x180a1aec30105d5 0x11141d0436d8036 0x1cd21b9c66106e3)) (q (w 0x93c125811d0e82 0xdb427b837087e3 0x23440ee873487ff 0x38407180c30132) (w 0x78c1ff86608823 0xe407388de87ff 0x23142f683ff0132 0x160c030804f0212))))) (q (q (q (q (w 0x8ac39a43ff8ace 0x19ae208812a8a7b 0x77439a822b01e5 0x1c5e2cd811900d2) (w 0x9a429ec2310a79 0xfc433580690e2e 0xffc2928023003e 0x166c2b38583015e)) (q (w 0xffe129826887e3 0x1c5e034866b8a7a 0x1cd4061824b11b5 0x166c034871703ba) (w 0x1cd40ee888e8e2f 0x1044090824f0496 0x6c2208c59b0e2e 0x2540ee87350186))) (q (q (w 0x1fe446840958cd6 0x104404a8069049e 0x160c2b3859b07e2 0x16d409b81390266) (w 0x93c0934095825a 0x7741ff41b180d2 0x14f4061873507e3 0xe446944118362)) (q (w 0x14f420880eb0242 0x154439a44118362 0x47e29e80c3023e 0xe404b88ef0e69) (w 0x14f4208811f01d6 0x4cc2b3859b0362 0x25409685b50272 0x9a404b80ea823f)))) (q (q (q (w 0x149208cc11d0232 0x2fc04c804f09d2 0x93c468812b01d2 0x1cd208ec1d700d2) (w 0x14f4125811b1132 0x7743ed87348237 0x14f408c811b04d2 0x4cc2b3859b023a)) (q (w 0x47c04a812d0272 0x4dc2da40958b6a 0x191a04ac0950b06 0x86a04ac09503a6) (w 0x11441d041198202 0x47608081c88237 0x160a08fc6f90c61 0x20417641b18dc6))) (q (q (w 0x103c1d5865c85db 0xdb43ca84270552 0xeae22182e908b6 0x1992207c4450e39) (w 0xbea208c4f50bb2 0xfdc2eb439f873e 0x9cc13b831f107e 0x175e441884c8aa3)) (q (w 0x1f522ecc2ad0705 0x134038466b89c2 0x1852026c2f7013a 0xc841dc407183de) (w 0x51e0a383b6813b 0x205a190c07905d1 0x117c1da46f98f72 0x1c7619c88408e2f))))))) (q (q (q (q (q (q (w 0xed4394c2fd05d1 0xe0e08283828e83 0x138a3a0c2ad0e81 0xb5c16344e390de) (w 0x132c1d042c7883e 0x1eb618e8468883f 0x1e7615684490f39 0x43a25ec22d0979)) (q (w 0x1ee61da84d9092a 0xeda1c0c3930701 0x8a43b347db82a2 0xf941be82f88feb) (w 0xf9624d84d886fb 0x14ea3fcc44b0741 0x23ac36e453b889e 0xe02400c1c90396))) (q (q (w 0x112417440fd81fa 0x25c0954381855a 0x159403b85ea812f 0xbf42d983b902a2) (w 0x191417e83b8902f 0xdbc1668526907f 0x1dac06e8045052a 0x8fc0e38247011a)) (q (w 0x7b40ba810100b6 0x152c10d817703d2 0x18543958229019a 0x173431086010bd6) (w 0x198c2cc85b30c9a 0x205c27084df09ba 0x5442b28149025a 0x191441f814f0b02)))) (q (q (q (w 0x16e168842a808b 0x10fa046c4a70741 0xdb43ca429580ee 0x6d421042cd8b6a) (w 0x5241db41b589b6 0x109c157841685a3 0x5d40bb84db0ed6 0x9040e58243048e)) (q (w 0xb442cd80f910a6 0x204228864f0c46 0x104432381a30b6a 0xabe3018019059a) (w 0xb361db82611109 0x9740a887e5065d 0x199416683b7076a 0xdbe172866109e6))) (q (q (w 0x136c21fc25d076d 0xe841b78527885a 0x197400c845106da 0x10443ca42af855e) (w 0x16d41b682af0c8e 0x118c23242af8032 0x1974216831908d2 0xe84222844b0cc2)) (q (w 0xabc318801906da 0x1d5c32e436f8c2e 0x71c0e683c108d2 0x1dac287807d02e2) (w 0x8fc121824709fe 0x5e40ba81770202 0x8a410c821b03d2 0x188c11d83190cca))))) (q (q (q (q (w 0x641b685d10c9e 0x1ecc2c180f9019a 0x180c2da82af0c62 0x1ee20f4c2d10b36) (w 0x43c24a83b704ca 0x19842798665076a 0x18c41b784e103d2 0xdca0f4c617055e)) (q (w 0x191c208801906da 0x94c1e0423f83d2 0xbf41cd82478b36 0xa242da841105e6) (w 0xaa407e824684cb 0x195c225865d04ca 0xabc31883a1089e 0x3f600c836d0822))) (q (q (w 0x1a3c389804f0f7d 0x195c14480fd0c7a 0xe84225844f0cba 0x7a43238411047e) (w 0xdb400c82af0c62 0xf0445040fd8c2e 0x17b20f4c25b01fa 0x1cbc32b423f8bca)) (q (w 0x18c4040823f07ce 0x17b4150829b062e 0x79439a87ed0c06 0x1bbc19e423f839a) (w 0x64c0ee84c3119e 0x235c11f424782da 0x8fe12f825b048e 0x1ff4180880f0c61)))) (q (q (q (w 0x126c13c845908b6 0x16e42138735092e 0x73426c84db0fca 0x91e11f866104b6) (w 0x77421384fb0acd 0xee4323824709b6 0x96c0f48661047e 0x139c26e81cd04c6)) (q (w 0x3f445088c503e6 0xdd4434811e83d3 0x160c1198665093a 0x83421a853d0e6a) (w 0x47e13484d909b6 0x8fe04083010755 0x1d54013847702c9 0x91e3bc81b7057e))) (q (q (w 0x14ac020c0410561 0x1474391816504cb 0xa4c1a9838b08ee 0xecc1d882a9059e) (w 0x20418082e905d6 0x94439a82470c62 0x193c3118253049a 0x133c26884e7012a)) (q (w 0x231445085ed03e6 0x91e07e84dd0c2e 0xabe24e88630795 0x161c1c583590e22) (w 0xaba18bc16d058a 0x23141c3869706b2 0x208c0b680fd1142 0x1f9426c84e7062e)))))) (q (q (q (q (q (w 0x20417288c5048e 0x3f445085ed03e6 0x52c0d842af8602 0x199411f81d50ace) (w 0x47c15781ff092e 0x2540f9860303d2 0x136c21a84d9090a 0x23142f68661048e)) (q (w 0x47e07e88a109ba 0xafc3aa802711e1 0x47c3188779036e 0x9e07e88c51142) (w 0x21419a80250f09 0x14943a983cb051a 0x228446281a90d2e 0x1d441e5402581fa))) (q (q (w 0xe9c0128711009e 0xe2c3768477004e 0x9607e88c51142 0x44c29580410215) (w 0xd4c16783990a3a 0xbac1d983b10526 0x94318808105d2 0x193c311838b08ee)) (q (w 0x133c26884e7012a 0x185c46285ed03e6 0x9c17e80fd09ba 0x18c404082e8804b) (w 0xbf401282a9057e 0x23140f984e7004e 0x9607e88a10bda 0x159c0a887290771)))) (q (q (q (w 0xafc31880810b96 0x5441dc40278552 0x262020c2fd102a 0xf9c0a8817f0316) (w 0x7541f5827b0ace 0x1041d5845705d6 0x1062f682e50102 0x109c02087510c61)) (q (w 0x13c02483cb0a92 0x11dc391810b0e22 0x191c16880270716 0x139c26e8661004a) (w 0x22842f688c503e6 0x229a012c1e901fa 0xca426d83cb0f46 0x3f44508025085a))) (q (q (w 0xe2401586aa804b 0x136446284c906b2 0x9426588a11102 0x10619c8388804f) (w 0x202a013c253004d 0x9a420e8085812e 0x134c450883d0286 0x1274108820d104e)) (q (w 0x17c204ac02704ea 0x132c27288cd0fea 0x23941e98485004a 0xb441844095812a) (w 0xea40ff4095812a 0x7fc20188a1107a 0x9c04a883d092e 0xba2013c7971142))))) (q (q (q (q (w 0x139c26e83b106f6 0xfb43ae863a812b 0x52c051409787d6 0x16cc27b85ac81fb) (w 0x190409b857c8227 0x23141d0411f8b5e 0x6de1ac834c8363 0x12fa0f4c1970151)) (q (w 0x244322423f836e 0x19a442740918ab6 0x18d2123c4450abe 0x13d4306428d89a2) (w 0x1d32157c7070f96 0xb5c17c43178476 0x13cc40442d785f6 0x13d42b44335913a))) (q (q (w 0x220c3ad433d8abe 0xdbe05c8388869b 0xcfe248833f0901 0xdce0ee823104d1) (w 0xdca00dc4a70035 0x9dc419414b8296 0xc16228830486e7 0x1a7a176c45105d9)) (q (w 0x1b3c21e43a98882 0xf4e36785868757 0x1d02208c4d10705 0x12841d4443d8892) (w 0x8c4115800a8753 0xaec05781608893 0xf240638389070e 0xd14239881f06ca)))) (q (q (q (w 0x19ba063c8a11172 0x31c31c44598d1a 0x118e03d81ca818f 0x1862022c7e70089) (w 0x1cac279859d01f2 0x15a427985648993 0x1496126855489f7 0x14ae2ce84f30b31)) (q (w 0x14f630a84f30c31 0x1a522a4c5e50031 0x13c42404555809e 0x4f4097857a8ab7) (w 0x11a40d98464825f 0x6ce16c842f058e 0x44408680490255 0x119608285d8821b))) (q (q (w 0x200a088c04f0221 0x12a430841b38366 0x6fc3e145678be2 0x104c17741bf90fe) (w 0x492209c8ab0d6a 0x8cc0ff410d821a 0x132c30145838416 0x20bc21145878be2)) (q (w 0x15415c843309b6 0xae421984230eee 0x12fa15cc8a1118a 0x12543a584350b06) (w 0xae445082791032 0x573 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312459644815663563120083932143647),(2,15089733908562725388294),(4,14631002247),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(12,46),(13,16241319991),(14,515043509127709532471063355532),(18,1982578),(19,16241631355),(21,1720455),(22,127558852821160),(24,24181209833117721066348558),(31,544988887132012576),(32,14698586266),(34,74962255901851660701016143),(37,6494024117452704669832),(38,586846450401634976841080094856),(41,8523332624589384106118),(45,33853944677216247882252322),(46,16712098018),(55,61662153550824910076674192),(56,1080927140004159539),(58,24181431194046605044023303),(66,3813548622131395265269571767140497),(70,576527830231138359),(71,9135277352969270286453754396185645645999775006726),(72,1080987069696835665),(73,16711614645),(74,37178048031371698632917006),(75,71032435475475663296454746),(77,62871485144761566481203340),(78,123709286514833),(84,64079857652130375701569672),(85,64080005226082965445083276),(86,111611974123661),(99,15704932475),(100,508960090381475872),(111,133604958249113),(114,8744815161659289624774),(119,133604488110110),(126,7674638252319962136712),(127,117570471193471488694116358),(128,247607957310063223079140941863),(134,8043627180838777684114),(135,123709286916303),(136,119857170497679),(137,131956428775454),(140,19608141342213793200166123206951133206),(141,576527830432210991),(142,18278913346428877290350811951474761742),(143,1035951069798907937),(148,8707696463840265011339),(151,1008892088638775327),(154,85772108693537),(157,131956831281210),(158,85772108308513),(159,85771571437601),(160,123155504037921),(163,15100780689),(165,103365435662481),(171,128658297176175),(173,98967590600871),(174,94018043199622),(175,98416089710726),(176,124804368777350),(177,14905419600110310195234),(178,92918531571846),(179,95117554827398),(180,99515601338502),(184,194621209362531),(189,1053902789165694990),(191,11275657350),(192,15436406918),(194,126458467934310),(199,133604555956371),(210,2170465435547780508135207559380998),(211,10994736881380184383498),(212,11544125578),(216,1089990965181988974),(217,8892389113699881304244),(218,129758144512173),(219,1103514964244193426),(220,1094503917571096749),(223,16712097965),(224,101716369547383),(226,1094503367412687055),(233,1843233),(237,1085466478122246202),(240,1080990361922691111),(244,576944138164639343426764243097),(249,16241352734),(250,11289920815357093109778),(252,12081062034),(253,16241819827),(255,1089970077414260859),(258,1482931),(259,1080981022584717456),(260,128658296397854),(263,936862535235281035),(267,103915124400158),(274,4353679321917498269718),(279,16711590041),(283,136351858401432),(285,2040049),(287,9187568539678109270162),(291,67705159069671999739838495),(298,16376045725),(306,14352192947974392348747),(307,103915124400267),(312,14794739153262386675778),(319,1468229558448218118),(322,14094557385),(325,13288923274),(326,1008926171553595451),(328,126457931743432),(330,4169428061659701960721),(334,133605360902291),(335,896308694488260742),(338,1049431081818857606),(343,1117021365481775147),(344,12175328519691929477130),(345,8265082710607321956496),(347,954876934080757899),(348,136905439641723),(350,132506923376816),(355,8707921672962785812686),(356,1053962723422486732),(358,16711950537),(360,1843357),(362,1228871),(363,113813212414094),(364,129207784546474),(365,74962367014719950362837190),(367,435806883542358030672054009992),(368,124806650757288),(371,15503999183),(372,495439944778072078),(373,495439944778039310),(374,355825057190502431),(375,136355146293354),(383,544988886527975456),(386,360331405596942367),(387,122407908650548009959440401),(388,133055940354144),(389,1450038),(393,576527830633791543),(394,116009685147786),(395,1085490669324083278),(397,15101190289),(400,4058644027621966602257),(401,132505379938449),(403,4722875446807511826479),(404,16175161570),(406,98416425255046),(408,1080987069898670224),(409,932325396946477086),(410,9150666023438097121409),(414,1117015862554927120),(415,133605361361074),(416,1121528264047468751),(417,15503843475),(421,15704481907),(422,8892344070006086434985),(424,1360508812254935739502189928356846109486022690),(430,4169459609948985540622),(433,115462009725075),(437,8597011493599558443158),(438,16241320050),(439,120408536989843),(440,576527830432489519),(441,133606770819285),(443,297135835857880420980431011864),(446,70126220951338424833982641),(447,4501442453732627988506),(448,481935193277063182),(449,4501415426636164587551),(450,16309305554),(460,247616118703174372530829410332),(461,4722803382066648178717),(462,544997684567400496),(463,8634058125027579117706),(464,70376932425838),(465,131957100494959),(466,4243016880121228550169),(468,544997684231585830),(469,128657559011467),(470,4722915986902954401823),(471,576514084792107040),(472,576514084792041504),(473,576514084523606048),(479,4243237584543737667631),(480,16175161532),(481,194621209395299),(482,508960089509019662),(484,15705358563),(485,16242229475),(486,16242262243),(488,13282155690358707970088),(489,120410617774219),(492,1094503917571096746),(495,8375353294700218466342),(498,14295728309),(500,896276804355612686),(503,981843547941068854),(504,828755250907422865),(510,1121526065225236665),(511,101166882226333),(512,8892285521011907362985),(515,3947959048583220944910),(516,9150670557827942711496),(517,9150666051479267508390),(519,508932599234945041),(520,409872651033993247),(521,5030617003538057600167812329734242),(526,6936750478822166659216),(527,576525631207882811),(532,98967590600758),(533,33853944681719847509622818),(542,1013368746138001422),(543,1843389),(548,101716369547399),(556,116562125267079),(560,1121529909959033000),(561,4058639506428005761041),(562,36876185511350615042121759),(563,517946396499173398),(567,1819521877275213875),(569,133605831172274),(571,14698496147),(572,9187577555674530676905),(574,113259361722383),(579,486447590205251631),(580,4464643554372999766072),(588,16711852213),(594,15436013683),(598,15772123309),(600,133605831172242),(604,128646484713515),(606,136905507012789),(608,1121530461661241528),(610,70427603630808318149271692),(612,9150666010241070784539),(614,3948013091778883608607),(619,1008905284121591904),(625,1053968759863500814),(628,1171591),(630,15705161839),(631,128658296463466),(632,12416606359),(636,14351864145614343323654),(637,1117024658647949328),(638,14942159955973048975366),(639,14315123789751604543522),(640,132506923434160),(643,3318037),(644,9150566911255912357917),(645,14794739135668052885538),(646,14499591248083033849922),(647,3187043),(648,16712097976),(649,128657893843040),(650,3186987),(651,3186995),(653,80273610948638),(654,14315123807345938333762),(655,14647165200672710262850),(656,14942313105852063088706),(657,1035908187906162790),(658,1990837),(659,16175161569),(661,1117024659453255708),(663,1085496716772851885),(664,1085470876638642321),(665,1080944184179867760),(666,702641815480746012),(669,463901001410535466),(670,136355549028410),(671,133055538430150),(672,1116972981198831736),(673,4464643520832861364249),(674,9039926980311222476850),(675,8634112134683976319087),(676,91816603287566),(677,544965794837291033),(679,119857236893723),(680,9150670557277851328681),(681,1999073),(682,14698012811),(685,1099011913835552919),(691,15436013626),(693,132506923622569),(695,684627416971264024),(707,16241352758),(708,12685041810),(709,133606502006965),(719,8855419053355559501905),(732,1450157),(733,80273610948662),(735,80273610948666),(736,927821796849270862),(737,981864992377716826),(738,127008761233542),(739,1999009),(741,508950193568473105),(743,130306356682952),(745,1058459725644046478),(747,8892389113149722820777),(749,101716369547318),(751,1085484072322023622),(752,15503843478),(755,508960090113040416),(756,1053965464549842987),(759,720662262310920328),(789,576525630872182843),(791,1117024662808698958),(795,1080977166776803358),(796,15705260155),(812,1117024664419311718),(819,9150593937253400952928),(821,4759620302422661128209),(822,15503868111),(823,114363102011527),(824,16108011631),(825,4058499894839557218321),(826,35667370426252419142180911),(827,9150621011629736509529),(828,9150666047626010296409),(829,94017909022854),(830,1058460275534569670),(831,1094503917638443206),(832,4722803380417380745247),(833,1117024664687747178),(834,1080943081916342302),(835,129207314825423),(836,1103514965116666063),(837,13960339591),(838,116562259992721),(840,131957100691567),(841,16644882551),(844,8855473063568490938479),(845,981864992377716859),(846,14027399318),(848,127008761307302),(849,12416606354),(850,127007821758663),(851,132506923581642),(852,4722803382616404000799),(854,1008886590141939808),(855,127007553347786),(856,16309248154),(857,4353949547791886106646),(858,136353267245134),(859,136347428249630),(860,16643973150),(861,131955220668446),(862,136354475204704),(863,136905506963634),(864,98967925956662),(865,114363102470286),(866,16712098024),(867,136354475286558),(868,136355549806721),(869,136354475286582),(870,936862535235272838),(872,131957099716638),(873,126457662529583),(874,113253321924623),(875,1117024663614005338),(876,833229156942012438),(877,127008761307270),(878,1080943079298834479),(879,8596714223584733315110),(880,1117019166458519654),(881,544999333096251417),(882,1089970077414260855),(883,16108044399),(884,136905506963666),(885,128657893744736),(887,1080987070167130256),(888,16376488109),(889,517946946456313882),(890,120410819051670),(891,1035947767102824487),(892,9187559542925758832840),(893,1035951066040360999),(894,4353683833213707083801),(895,936862532081139847),(896,4501523500931586908202),(897,4464643520832861315094),(898,806209208243904534),(899,136355146301483),(900,4353895502947090292758),(901,132505379938511),(902,4501523500381562552346),(903,4058747597217444741134),(905,1058466322848465038),(906,129207784038539),(907,132507057856737),(908,127558852665510),(909,132506923581610),(910,8080633231483922407438),(911,116562125750422),(912,132503232192542),(913,10470252679),(914,517946396499173414),(915,16376537323),(918,4169459582458711384078),(920,4353683833214512390169),(921,4464643520833666670617),(923,98967590600762),(924,98967590600734),(925,1094503917571063974),(926,1933493),(927,133605831123122),(929,1540205),(930,1094503917638443174),(931,132506722107441),(932,16175079631),(933,16711852220),(935,129207784284330),(936,127007486197902),(940,132505044336841),(941,1085495068646342832),(943,136905507045564),(944,4243233079294842822703),(945,9150593965844059193473),(946,8080619758623225168006),(947,4464643554371925901368),(948,133056410894537),(949,2028404386284037923462673126735878),(950,6383294111765882896523),(951,132506252378321),(952,4169459582458443063313),(953,1933473),(954,16309248150),(957,8375371309099063795754),(958,16712106153),(959,79168461332495),(960,16309248202),(961,136355549028382),(962,127007620407462),(963,1099011915513651410),(964,4501275802401184669725),(965,1999021),(966,132506990739625),(967,16308682899),(968,14094106770),(969,8264992619920727711840),(970,4722915986900672438303),(971,1999005),(972,129207784562893),(973,16175161525),(974,3948040130970779901969),(975,16174653597),(976,120410617381010),(977,132506990731433),(978,1974445),(979,55616491349509745386070151),(980,16175079636),(981,136905507037415),(982,1085497266461343889),(983,16712097973),(984,134156593750204),(985,1843353),(986,74962293200719308109021391),(987,2039989),(989,1121530463204958380),(990,289712427268365160154757873716),(991,127007485714570),(992,1053962164874338334),(994,129758144512172),(995,15839109291),(996,1085491219280551951),(998,132506655146185),(999,1117015867520983130),(1000,136901614207006),(1001,15503794326),(1002,4058644027621698166801),(1003,129208119345182),(1004,129200602669086),(1005,1843345),(1006,1058459725174284427),(1007,16309198998),(1008,16309387477),(1009,10738204726),(1010,15772262588),(1012,1080977166776803382),(1013,129758144315435),(1015,88517128732688),(1016,702611573675876402),(1017,85768014356507),(1019,1035907082286850064),(1020,576527830432440367),(1021,132506923450569),(1023,132505111232621),(1024,72544182901683069187833870),(1025,8892389113699881304268),(1026,129206643695786),(1027,720605629408075793),(1028,1116991675178483832),(1029,6789217058629136621704),(1030,16644980855),(1032,1117027414004105366),(1033,36876296268389995665547306),(1037,132506722107537),(1038,8486150852729767329839),(1039,16309248135),(1040,1094504467595583690),(1042,16309305557),(1044,1080943078694838302),(1045,62679277158430),(1046,810742502202212376),(1048,127008761258150),(1050,15503376519),(1051,1053941280395296874),(1052,119860592861262),(1053,132506923171921),(1054,15772000413),(1056,8080619720685040295950),(1057,16174915772),(1058,16712007833),(1059,128658296397871),(1060,981870484633411611),(1061,810742502202146832),(1063,4058499894839288782865),(1064,13758857389),(1066,1035926881885814886),(1067,53199119357155448965939336),(1068,65892213102620431249391647),(1069,69517293159261214494408718),(1070,127558852821199),(1071,132506722099345),(1072,133605361328329),(1073,16711999657),(1074,136905305669845),(1075,355810761995763743),(1077,129207784661199),(1081,114363102224523),(1082,128656685785135),(1083,14094327955),(1084,131955220668463),(1085,1085496716705767594),(1086,1085496718316142761),(1087,16712097980),(1088,129206844981436),(1091,15100747921),(1092,6936754982421794029713),(1093,136349911801884),(1096,133606770761839),(1097,16711852216),(1098,1085494517749383337),(1099,1121529913650028701),(1101,810742502202245148),(1102,1080962878159519856),(1103,702614872076328991),(1104,16242262139),(1105,128650914431082),(1106,128656685883470),(1107,15235260584),(1108,98967925956720),(1109,136354072551514),(1110,1121524415823896765),(1111,15704481822),(1112,113253590360079),(1113,136352126795896),(1114,1080992560945946667),(1115,131953543487632),(1116,16309199026),(1117,15771557918),(1118,14630739998),(1119,16643973178),(1120,123155772473377),(1121,8670956114573656211590),(1122,16242131067),(1123,119856968982552),(1124,136355548946544),(1125,14630740022),(1127,5030636817228848549214688766230672),(1128,101166680875153),(1130,132506923581612),(1131,1925293),(1132,8560244127685135614088),(1134,1080994214576455824),(1135,6789194545029046280331),(1136,79173092532240),(1137,83571139043352),(1138,133051108515864),(1139,128653062004760),(1140,119856432111632),(1141,72544182901655031775617067),(1142,508933149326360590),(1145,113257952993358),(1146,131956026073200),(1148,133057082122470),(1149,1085496712611577990),(1150,132506923581629),(1151,133605830647955),(1157,936862535571259531),(1163,127007485673606),(1165,1013430326843285711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2261233,get4 s2261233 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2261233 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf2c450874f03fd 0x100c0ff84350f8e 0x1edc45082b907f2 0x7fc46b88a08573) (w 0xae426182330f6e 0xae6180861483ff 0xcb405781610905 0xac16283650712)) (q (w 0x1df2162c781068a 0x160e0ff84838916 0x160c230820b0a21 0x7fe0ff81bf10fe) (w 0x7fc30c84d10c7d 0x1c2c48587588b07 0x127c1d0459b8502 0x1fcc2c7449f9142))) (q (q (w 0x3ee424860b01f6 0xc122cec1df1129 0x1f842eb45b584f6 0x75433145d1885a) (w 0x1a2c02986ae8baf 0x6d621a81b480a7 0x1444241820b08c1 0xa2c418420b90fe)) (q (w 0x19d2145c3c7050e 0x5e44764483889e 0x82e0df820a8bb3 0x16ca152c1970549) (w 0x1bfa2f2c56500ee 0xa3430645eb8046 0xb0c4398422851b 0x180e27a88a28bdb)))) (q (q (q (w 0x1b1230bc8ad0f75 0x188e253836d07e6 0x16e40ef85251011 0x128c31184a706da) (w 0x136c3d188b28b73 0x1f344128279086e 0x128c31184a706da 0x18f616b82788c63)) (q (w 0xd141c480af0ee9 0x18fc40f85408c7f 0xf1c25183450756 0xc8231fc4a706da) (w 0x2c42c4464789d6 0xd9424888b909b2 0xbf432385690646 0x19b431982ad0b6e))) (q (q (w 0x129c1b683c70cbe 0x18c431f88ab0946 0x1ffc20946478c46 0x1394275866d0c8e) (w 0x129c1b683c7077a 0x188c2dc86310c7e 0x16dc27284648827 0x22ac25183c70cbe)) (q (w 0xcdc31186310c7e 0x1196253836d0826 0xa242ef82a90821 0xcdc19d84650c66) (w 0x18c431f88ab0826 0x188c2db84a706da 0x156c25f44118946 0x104e19d848d06ca))))) (q (q (q (q (w 0x14bc0d4446584f2 0xad6187887b056a 0x14be253820b06d9 0x1046208855b8d26) (w 0x1dbc192833b0521 0xdb410586928523 0xdb6144863c864b 0x19ca017c02f00e9)) (q (w 0x127c0124075823a 0x1d2414883b4823b 0x9d613a859a8523 0xc6424fc28900a5) (w 0xd9405881f88b37 0x1ea445c833b040a 0x200c21e857e8163 0x9dc05883cb0af2))) (q (q (w 0xcac2a6856d00f2 0x1ea43a48577076a 0xbf42b680790e3a 0x15f43a48577089a) (w 0x1ea41da832b0a9a 0xac057856e84ef 0xce402083d306ca 0xc7e1da87a9063e)) (q (w 0x10f42bf842d0ee5 0x15dc1db856d00f2 0xcac2a685790b36 0x1e613b831f076a) (w 0x6213bc20b0049 0x23941d0431f888a 0x239c16288c68657 0xe2c39180d687a7)))) (q (q (q (w 0xd9c1b0853f0166 0x1f54190827b0552 0x5442a682070ada 0x15dc22183b705a2) (w 0x82c17e80790b02 0x1e41a08207876a 0x8fc36c80248417 0x19b406583390676)) (q (w 0x43c10583430bc2 0x15d42b98207076a 0x15e418f862a840f 0x15d4087866d0672) (w 0x128c03c858109e6 0x82e2b982070b0a 0x161425184f30655 0x15dc2218573040e))) (q (q (w 0x8fe03c85810416 0x8fc190c3d30741 0x13cc10585770886 0x161425180790b02) (w 0xc82105c573040e 0x81c2c284a309e6 0x82c2be84410ae6 0x110419580790b02)) (q (w 0x1604279820b0afa 0x81c2c284a300f2 0x13cc20f420b8ae6 0x15cc10385850946) (w 0x127c2be84410aea 0x8fe03c85810416 0x110411f83210049 0x1604279849f0afa)))))) (q (q (q (q (q (w 0x81c2c284a300f2 0x2392105c20b0ae6 0x82c2bb83ad07a6 0x161427984a30ada) (w 0x1e42c08573040e 0x81e39d802480f3 0x92105c87f0049 0x1ac04d423f811a)) (q (w 0x9204dc31105ae 0xa743c8405d80ba 0x6e2b9801b068a 0x8fa14ec4730049) (w 0x8fe20b82a90f02 0x13dc2c2823b0b01 0x68c11f432189ea 0x15c211fc4cf0896))) (q (q (w 0x160416288e506e2 0xc8411f857f085a 0x6c12984db084e 0x15c42ba856d025e) (w 0x16b200dc5730af6 0x6427b86fb048e 0x18040f0821c847f 0x17e211fc019047e)) (q (w 0x15ea123c60109ee 0x4e432443218642 0x17a2195c5b70ad2 0xabc11d88b509ee) (w 0x2d41b742af8032 0x18e4063820503f2 0xd0e45384d88683 0x1dc316831b0ac5)))) (q (q (q (w 0x464399431b8102 0xd4410541198452 0x90c0bc84ab09be 0x13fc07f84dd047a) (w 0x5dc0aa819d02ea 0x68c30f864b0202 0x180a07fc0190972 0x8ec32d410189ee)) (q (w 0x16c40668118847b 0x187c32585ff09be 0x4643d9857e8233 0x190c309823d0e0e) (w 0x88407f41198202 0xc6c03a81c90e62 0x15fc2b188eb0b62 0x138426f814f02a2))) (q (q (w 0x184c30f864b0bfe 0x190c08c84530d06 0x40432183b70202 0x3fe1db82ae80eb) (w 0x69208cc70910a9 0x5d40bb81f103d6 0x8f626f821b0432 0xc6e30084f30c09)) (q (w 0xd3c18380310a41 0x92408a811700be 0x146405d80f7014e 0x8840b1850b034a) (w 0x68c0aa84df0e62 0x7240bb8175033e 0xc603b80cd09c2 0xc4109823d04ed))))) (q (q (q (q (w 0x169406680770392 0x15d42c785590dba 0x14f40a7814902a2 0x183c30382af116a) (w 0x1d40d184e10972 0x1cda018c0ff025a 0x10e421b8491069a 0x97429284db09b2)) (q (w 0x8a411e802504c6 0x53c11d85750e0e 0x68c3078607055e 0xc601880ff00ea) (w 0x334157814f0ae9 0x68c07f85f10062 0x68c2d2403180ea 0x1d82018c03100ea))) (q (q (w 0x404321405f87d6 0x29e066807880eb 0x54405dc67309f5 0x132412040f789c2) (w 0x4061db86c881ff 0x21da08ac4270ef5 0x2e610281f90172 0x90202fc05f0dc1)) (q (w 0x7141dc411781f2 0x55404e847c82ab 0x183427a861882ab 0x68e270870e833f) (w 0x920d2c747038d 0x1cc430481ef0162 0xedc0a785770452 0x137c31985f50b52)))) (q (q (q (w 0xf92058c7490476 0x10dc3b18279049a 0x1d8a0e2c23b0872 0x136c234873d0376) (w 0xf341be41bb8476 0xfd4141852508d6 0x6ec21c81c50ec6 0x1b820ddc23b0b3a)) (q (w 0x13840dd82138e1e 0xc5c11d86cb0062 0x1cf43b1423d8162 0xc427082128493) (w 0xcf403b82138d96 0x98e058823b0d8e 0x92611d87a30491 0x1e94124845f10b9))) (q (q (w 0x1dc11e8263079a 0xc5c11d86c7067a 0x94c42c42638162 0x67c19f84d90486) (w 0x8f438582630922 0x1dc05c803109ba 0xc5c11d86c7067a 0x71412442638162)) (q (w 0xefc0dd86e08493 0xc7403a8525004a 0x78c3d6819f084e 0x98c11d80b1062e) (w 0x2840a2804c833f 0x1d8c0cb823d00e6 0x1eb418e8439033e 0x8ec13181e310be))))))) (q (q (q (q (q (q (w 0x1d8a026c0b1062e 0x17a058c251049a 0x8ec365878d0f46 0xc8c231833c80bf) (w 0x65e365817909c2 0x11a402f80250e7e 0xc43d183c90dc2 0x1d4026823b0172)) (q (w 0x65c200405f83be 0x13405c80310e7e 0x17c21b81df0476 0x1b1a0cbc3d70792) (w 0x137420b419f8102 0x5cc0e541bb89c2 0x1f3c19f82790f0a 0x13840cf81bb055a))) (q (q (w 0x1d402680b90062 0x225402f8437084e 0x77c11d81970dc2 0xbf427083e880bf) (w 0x1b841fb889507c2 0x17c1e6819f0346 0x1b2c026803103be 0x71426d405f8476)) (q (w 0x1b820cbc23b0162 0x11b40d183cd005a 0x17c11d80310d96 0x7144308024838b) (w 0x6ec15687cf032e 0x8ec03a804d0062 0x17c0cb82a100be 0x71611d8212832f)))) (q (q (q (w 0xc427083f50349 0x204a0cbc1c5032e 0x9220d2c4e109ba 0x7140cb805f0f4a) (w 0x17c058819f0e86 0x1ea202fc04d0476 0x10e429282e10e7e 0x65e02f80b909b6)) (q (w 0x68c42a87170059 0xc421487390102 0x65c1e6805f009a 0x126c3d441978872) (w 0x136c0cb805f09b2 0x13743c48738832f 0x944126889b0e6e 0xc40cb824304a6))) (q (q (w 0x184c0d2860a832f 0xee20cfc04d0062 0x20403d87c90fde 0x10fc02f407b874e) (w 0xaa41c383ee8347 0x109c3d4841706b2 0x138426e84db09b2 0x17c02680310bfe)) (q (w 0x1c340cf41a58346 0x1244164802501f6 0xd3421384d906b2 0xb9426e84db1086) (w 0x68c1db814903be 0xc4026805f032e 0xb243e040fb834a 0x10dc26c81bb06b2))))) (q (q (q (q (w 0xfdc3d1875b084e 0x216c0ef85b105ca 0x68c07d85a3009a 0xc4270805f032e) (w 0x13602f804d00f6 0x121c20c82ab0855 0x5e40bb817109fa 0x1cb42ab405f83da)) (q (w 0x13401884e10c02 0x185427b860c80f7 0x166427b859481f7 0x227427b84d682ef) (w 0x1fdc0ea81e0832f 0xc427081cb038e 0x1e243c1419f809a 0x68e026803109ba))) (q (q (w 0x1dc2af84f70bc9 0x7740cb41a58226 0x1c0407d41bb83ae 0x190427b8654838b) (w 0x9e442881968427 0x5cc1f1883107f6 0x5140d2823f0396 0xc427084df0e96)) (q (w 0x5da0a2c04d0f6e 0x3340a28117822e 0xf34089803109ba 0x13407d802503de) (w 0xc840a18116828b 0x44c01884dd028a 0x13407d802503de 0x6ec0d281c6822f)))) (q (q (q (w 0x1edc01884e1039a 0xe941904145809a 0x514134821f046a 0x44c07d8025022e) (w 0x4543af4117809a 0x138426e81170d7e 0x1be208ac0b90062 0x45408bc4db059a)) (q (w 0x13408b4115809a 0x1ea03ac11500ea 0xc4207407b8efe 0x91c3ed85570c02) (w 0x1d42d18075009a 0x1f6c03d85a280eb 0x1d203dc04d048e 0x11e4230411584ba))) (q (q (w 0xeda08bc6bf0916 0x45c01281c5022a 0x13405c803109ba 0x1d412682510486) (w 0x5540cf407580f6 0x1343648373013a 0x1dc0cf407b80ea 0xf5c03d815109f6)) (q (w 0x1d402686c90f06 0x106402d841480f7 0x193427f850f02e2 0x14ac0ea82450b9a) (w 0x13740a8814909f6 0x14f4341803109c2 0x1d402686c90306 0x1ec36483b7035e)))))) (q (q (q (q (q (w 0x16e0268075004a 0x138407b809d0175 0x1b243c183730062 0x40203dc075009a) (w 0x14aa04ec075009a 0x16c04e81490346 0x9429e86c900f6 0x17a02dc075009a)) (q (w 0x8a439881cb0a1e 0x198c2c0816309fe 0x7542e6864d0c42 0x1dc339824503a2) (w 0x13ec29587830346 0x2740a781510292 0x137c26e83350356 0xc6c364803109c2))) (q (q (w 0x149403a853d0d06 0x16e02d804d004a 0x7bc01884dd01fd 0x1d418d805b0a7a) (w 0x13403a8783009a 0x16e16886c88063 0x17e128824d0669 0x13403a805b0061)) (q (w 0x137c0ba82248063 0x20143c2832e809b 0x137c26e835080b7 0x11d203ac031081a) (w 0x137c26e83d5079e 0x13403a407b83de 0x1d61668880809b 0x1d204ec6dd1039)))) (q (q (q (w 0xc4130825d1126 0x8a42eb4075876e 0x13ec066821b109e 0x9a40a883c10636) (w 0x2e601884e109be 0x8343d886fd0635 0xc426f80b9043e 0xf043c140bb849a)) (q (w 0x3fe279858081ef 0x3dc05d85850782 0x2ee12680750062 0x1614279879b0b01) (w 0xc208ac03100ea 0x1f6c45b41178f36 0xd4205dc0bb022e 0x9040ce807b0e66))) (q (q (w 0x940f782d10992 0x14f42058783078e 0x4540ba81790cb2 0x5cc0a981170636) (w 0x137c26e81fd0176 0x2ee0188075081a 0xc405d84ad0669 0x235202fc07500be)) (q (w 0xf0208ac03105c2 0xc402f811504a2 0x6a402d405f8176 0x2cc06b800702fa) (w 0x16e0b5836706c2 0x3dc0b981890171 0x2e6018807500be 0xa2431780450cd5))))) (q (q (q (q (w 0x1362022c08b04f6 0xed4467805b0d12 0x5b41d380450e76 0x1d402f80f70ad6) (w 0x11605c808b0062 0x13ea02dc0ff0b09 0x15ac02d80450fb6 0x11603a803100be)) (q (w 0x54c0ce82450099 0x19cc2a5807b0fe2 0x1e0c29580cd109e 0x16c1eb84e105a2) (w 0x940f784fb039a 0x233c36b831b0a7a 0x5b40c381930e8a 0x15ac03a804503ba))) (q (q (w 0x402022c03100be 0x15ac03a804504ba 0xf6a022c03100be 0x143c0e483c308aa) (w 0x6743b584ff00fe 0x103427084df0342 0x1360f781790062 0x1fc03e81cf0ed5)) (q (w 0x175402681cb0a76 0x87433186250ca2 0x137c10d82210452 0x33429e817909c2) (w 0x17c0c1831b0f06 0x13602280750cb2 0x1ee2a885d111f1 0x11403d804d00b5)))) (q (q (q (w 0x1ecc018807500be 0x65c0c98268808b 0x114018843509a6 0x94c0f48196809b) (w 0x125402684db04a2 0x211425f823b092e 0x65a026c235008a 0xb6421a82790806)) (q (w 0x11d40cd83bd0842 0x3e401281ef0482 0x5dc0498511092a 0x137412380fb0226) (w 0x50c018804509be 0x12fc2428845009a 0xb2026c23b046a 0x137c26e84bb0a8a))) (q (q (w 0x9641fe402d90c6 0x65c12887e480b7 0x218c219805b0126 0x9407d81ef005a) (w 0x8ec12380310f56 0x1bc40cb405b808a 0xfe413c84950932 0x940f7802d00b6)) (q (w 0x3ec01887ab10c6 0xb6022823b048e 0x12fc3be822d032d 0x16e02280310de2) (w 0x16c24586b30049 0x334016821302f2 0x8ec12380fb0226 0x114026832109be)))))))) (q (q (q (q (q (q (q (w 0x4b42988140805b 0x15ac05884da809b 0xb43648031085a 0xf04364405b808a) (w 0x23f40188045005a 0x11401686c90062 0x229c36f878c80bf 0xc421684e109be)) (q (w 0x1b2c37081790d92 0x17c1de8045005a 0xb436483c100b6 0xb600c8031008a) (w 0x1e3c01240318742 0x16e016811a808b 0x23202fc02d0f29 0x12143d84075805a))) (q (q (w 0x22e016831280f7 0x92046c3450049 0x123c012409383ee 0x2e624980248163) (w 0x9205dc47f0049 0xf1c01240f78902 0x3ee236849c81f3 0x9207fc46d0799)) (q (w 0xb41d9410188f6 0x45601683ae8227 0x9208bc48b0049 0xb425a411b8922) (w 0x52601684b6828b 0x920a9c02d0965 0xd2401241558676 0x5ae016845a82c7)))) (q (q (q (w 0xec20b8c02d08ad 0x11b40fd4177805a 0x61e246802482fb 0x1aa20cbc02d08b9) (w 0x11b41e5419b805a 0x67e0168680833b 0x14fa0d1c7e10049 0x209401241a588da)) (q (w 0x6ae33f80248353 0x9206fc0df0049 0x11b43b441af9042 0x71616d80248377) (w 0x920c7c18f0049 0xb431541c78962 0x7460168326839f 0x920f4c6bf0049))) (q (q (w 0x1ac401241f7903e 0x7f6288802483f7 0x92109c7ab0049 0x3bc012422187b2) (w 0x896448802481df 0xe6a11ec46d0dc9 0x6e4012423f805a 0x91623688108373)) (q (w 0xc22123c7870049 0x22e4012424988da 0x7ce23681f284c3 0x2032131c8ff0049) (w 0xe1401242ab88da 0xb263c08024855f 0x92166c8970049 0x1b1401242db8dd2))))) (q (q (q (q (w 0xc1e3d7802485cb 0x92184c7450049 0x11b44624313897a 0x6de23681b6862f) (w 0x920dfc1bf0049 0xb14012431b88c2 0xc862928024858b 0x1fe2193c46d0b0d)) (q (w 0xb43334335805a 0x9e23680268677 0x92145c28b0049 0x1dd4012433d8826) (w 0xd163ef8024867f 0x6c6016846d0361 0xb6236802d0239 0x9208ec2910049))) (q (q (w 0x162c012429188ca 0xd262848648804b 0xc21a6c3a30061 0x12a4018434f894a) (w 0x55a1b7c52306a3 0xc20abc3a307e6 0x21d401843718556 0xdf6225801886e7)) (q (w 0xc2053c14f014d 0x4cc2d8414f8d22 0x1b9c01843858b2e 0x94c44485da8737) (w 0xc9e19380308743 0x221c2ab43a38556 0xc2e1858268874b 0xeb609b8573046a)))) (q (q (q (w 0xe8413c80e30d39 0x1b0426d826905ba 0xebe129832101be 0x8ac1d0835b01f5) (w 0xebc1d6830b09b2 0x16342b9855704a6 0x17e409981370272 0x3ee09685a303a6)) (q (w 0x4cc09883a50bf1 0x3ec07e41318b46 0x176c36080e900d2 0x94c185822b0742) (w 0x4c42c640fb825a 0x4dc3f140fb81f6 0x4b407d85730b46 0x4b440385a281f7))) (q (q (w 0xc207dc0fb0aae 0x111401840fd9196 0xd6e24f86928263 0xc21d0c411117d) (w 0x12140a943a583fe 0xeb6423803082a7 0xc21d7c065024d 0x111c0e743b1889e)) (q (w 0xece2fe85f10bee 0xee61158231001d 0xefe35681330a69 0x4e35681390025) (w 0xf1e00386a50b89 0x16b21e5c4450b41 0x4cc31a43cd827a 0x129c09843cf8b26)))))) (q (q (q (q (q (w 0x92409885e287a7 0x3ec25381330c8a 0xf5626583d28263 0x4c42c785990032) (w 0x98c0fd413181f6 0x2bc19f41c7838e 0xe2402b81f70b76 0x1292057c08d0592)) (q (w 0xd407541f785ce 0x9d415b85de806b 0x20c34682f484c7 0x9d61f581968107) (w 0x113c42382c30a45 0xb9e1d68018856f 0xbd631a83830c19 0xc21c4c5550e25))) (q (q (w 0x109c0b543d98a26 0x1c6c18d840487c3 0x5a413c803b054e 0x5740b2816102ce) (w 0x127c107867d01ae 0xd7c059868d08b2 0xbc446c403b82aa 0x23ec21282d9080a)) (q (w 0x83e0ae816502c2 0x1dc21f1c4350845 0x16ac2ae863b0dee 0x7240b581e087cb) (w 0xee40cc416b80e6 0xf8c007816b039a 0x109c16e82790542 0x89400c818105fa)))) (q (q (q (w 0x98c02882f30846 0x55410782c30e2a 0x66607c85c482d7 0xb0c15185cf0845) (w 0x5ac04386cd0cf6 0x66401d81550166 0x13020b5c35f01aa 0x40416e8279046a)) (q (w 0x19ec16187150846 0x5ac0aa80870d9a 0x5ae06a803b06be 0x5a438a81010685) (w 0x354059816b02da 0x12a40e785be82d7 0x16ec2e185230d32 0xbec17c82c30e16))) (q (q (w 0x2cc06a819902d6 0xf920b5c15506be 0xb94349809d039e 0x81c01d80190ce2) (w 0x9e4150870b0052 0x5541af802305ae 0x2cc0b580d70d16 0x1a2c39386ee8077)) (q (w 0x69405981b701ae 0x48a04ec35f0076 0x1a6401841238286 0xbcc25282c302d7) (w 0x146a0f0c6ef093e 0x1c9c0f040138026 0x2cc0db809d01aa 0xd7c01d81a5062e))))) (q (q (q (q (w 0xc5c393816a813b 0x59c0b48917047a 0x2cc0db80d502ca 0x19c401841698076) (w 0x1a8420d84d482d7 0x19da107c86503c3 0xc417d844103c2 0x8c15581130cf2)) (q (w 0xbd42d64225862e 0xbec154820f044a 0x19bc01182fd063a 0x6dc19b816901ae) (w 0xec0d283170166 0x5a618a809d06be 0x136412d825305bd 0x35c00f80230de2))) (q (q (w 0x1e5c1df401f825a 0x7e00f80d50a36 0x6962d281370ae9 0x2cc0db801f0139) (w 0x2743ee803b02d2 0x584212401f86be 0xafc011838902ba 0xd7c059801f0e26)) (q (w 0xee252814e803f 0x2761a583150d42 0x177c37381f70061 0x3fc1a5833906be) (w 0x2720a7c01f011a 0x7c07f814f0582 0x151c018409d811a 0x2cc04e870b0bd6)))) (q (q (q (w 0x1a84252834b0672 0x3fc0a782c1062a 0x16ba04ec08d003e 0x18e410485a306a2) (w 0xdb20a7c01f013a 0x14c18a87bf0f0a 0x12ec35b416986be 0xa8442e81010062)) (q (w 0xf9a0dbc15506da 0x64414854904ea 0x1b442d981b700e6 0x18e40aa870b0d1a) (w 0xbf400f85a3013a 0x14e0a7835f00a6 0x3fc35080290db5 0x14e00f814f00a6))) (q (q (w 0x3fc01486db0301 0x18e4173414f803e 0x53c35084a5013a 0xc20a7c01f01fe) (w 0x9dc4554181864a 0x155a0dbc09d029e 0x23ac0ea8241042a 0x13320cbc4eb032e)) (q (w 0x65c300865b042a 0x20040b9871907d6 0x414275875100e6 0xe0c1548019064a) (w 0x65e13b88be820b 0xe0c08282a90105 0x18e419b81b7032e 0x14c0a7815504c6))))))) (q (q (q (q (q (q (w 0x14e1af801f013a 0x14c17e827706b5 0x27431c839b029e 0x53c0aa8263003e) (w 0x151c1b7405386be 0x8c1cf40838b76 0x18e41af80b30106 0x14c0b4801f013a)) (q (w 0xd4200fc14f02aa 0x14e2a38523018e 0xea041c91b05f1 0xc340aa82cb0ea2) (w 0x18e417c810f0632 0x14c2dd40838106 0x20c01187bf065a 0x14e00f835f0166))) (q (q (w 0x35c1dd814d010d 0x20e059801f0046 0x58404182f10849 0x14c059802302ba) (w 0x20e252816a8047 0x5541ac831703c2 0xbe417d810f0632 0xc5402980230e26)) (q (w 0x35a011c01f06be 0x2cc01180070f66 0x1c14063401f803e 0x31c10281f88047) (w 0xb04084838c80a7 0x27600f8284810f 0xeb2059c01f06c1 0xc5c252819d0e2a)))) (q (q (q (w 0x9e40628122820b 0x41415783c910f6 0x21c028804f008e 0xc5c1a740478cda) (w 0x144353884680a3 0xbdc38580df033a 0x19b40438019008e 0x17f41e98654808f)) (q (w 0xea430c4105862e 0xfac0f788450c2a 0x3f40bc83dd043a 0x6406584a5020a) (w 0x21c336867104f6 0x41600380d7003e 0xf2412980df1101 0x19b40238105055e))) (q (q (w 0x35c059801f013a 0x1441574047800e 0xf2400c82b7010e 0x7c33680470586) (w 0x6441ff4047800e 0x1c06b80e70286 0x19403081e480a3 0x14446f82670242)) (q (w 0x1c06b814301ce 0x3cc3b683b880a3 0x1c06b814300a2 0x3fc1e384e280a3) (w 0x50c1d740878032 0xaec4618086813b 0x3140fd838b000e 0x9a4061800f039a))))) (q (q (q (q (w 0xaaa043c14301c6 0xbac41c40df908a 0x9ec14386930062 0xcc40488279054e) (w 0x49c1db884500ce 0x6443c847d010e 0x274007814b0326 0x38c023814304d2)) (q (w 0x14406280c301c2 0x15a2028c00701ae 0x1af435a88ab0f3a 0x19e35c84a305de) (w 0xbba028c25300a1 0x1ad445f8221080e 0x21e06f88450d26 0x23d2048c6390699))) (q (q (w 0x27601881850bb2 0x27404881b10441 0x21e423e808701fa 0x21e13481cd0032) (w 0x8c40a582690326 0x38c09440df8286 0x50c0f288dd010e 0x15c084805501be)) (q (w 0x3fe071810c81c3 0x50c07f80e104d1 0x11c028810904a6 0x62070c00701ae) (w 0x6e4048410590f2 0xcc417182790376 0x31400783b7013a 0x38415280f31016)))) (q (q (q (w 0x9a446e81cd0092 0x11f408280fd01fe 0x15c06f81430032 0x42402a804704a6) (w 0x24600380d700a2 0x276073825f0131 0x234400780c30219 0x13c0a18091013a)) (q (w 0x15412980df0092 0x11c02880570212 0xa42027c00701ae 0x21c03382e307f2) (w 0x3c0de88d10662 0x88408683b70186 0x9a418584a70ab6 0x50c07f40678286))) (q (q (w 0x35c02882530212 0x37c0278067000e 0x42402a804904a6 0x1c06b805100ae) (w 0x77c1ff4047808e 0x202a027c1430462 0x1ba01ec007007a 0x3c061803d04e6)) (q (w 0x50c46f81e303b2 0x42407f403d84ce 0x38c1dc80650242 0x11c0278267007a) (w 0xf600380d70286 0x432023c0270061 0x5843518047053a 0x50c00c845104a6)))))) (q (q (q (q (q (w 0x8d42a084a30b82 0x38c01e80d50b76 0xb843508118809f 0x32c0e085db02b6) (w 0x59a028c22b043e 0x1e7c028405581aa 0x18d2027c04f0032 0x113c4154051839e)) (q (w 0x178202bc01906fa 0x492032c66d003e 0x9ac1764067820e 0x1774032861b04da) (w 0x234343406f8b4e 0x2461f58152810f 0x9bc13584830bb9 0x17cc037861d0952))) (q (q (w 0x7143cd815a80df 0x1c109828b036a 0x81c0d5818d01f2 0x54419740078332) (w 0x2761da83b70536 0xedc13c811b0b8d 0x10cc216809d0506 0x43c1634007800e)) (q (w 0x3e400381a3076a 0x2761918468800f 0x37e1c584770215 0xafc43587510339) (w 0xd2c18b80191162 0x572070c0730996 0xc7433740ff82c6 0x146028860c8217)))) (q (q (q (w 0x1ef2087c31706e1 0x4660378391071e 0x3e418480910175 0x86c0f38173018e) (w 0x1d92048c4a30432 0x7ec1b480b5051e 0x2d631c80c7011a 0x3fa05dc7d304f1)) (q (w 0xb6402c8365106a 0x6a405d8433035e 0x2d605a805981f2 0x6ca05cc0b9048d) (w 0xa3c10340bb8f36 0xe2a014c8350052 0xbc04740ad815a 0x94c0a5402f80de))) (q (q (w 0x80414b8118811f 0x8640a28149022a 0x1bc00240ff833e 0x4660378398800b) (w 0x9c2090c06f0a3d 0x1bc290412980de 0x516037851c8287 0x13e20a6c06f0a19)) (q (w 0x1bc1bb414f80de 0x54e13d83de80df 0xf32006c00d0079 0x1284244403d825e) (w 0x5562538334825f 0x71a0adc44305d5 0x17b415a415d894a 0xdfa0b4c30f085e))))) (q (q (q (q (w 0x7d4081839108e2 0x145c0a7812908de 0x2f428185050a0e 0xa6400b80a506ae) (w 0x80409b80dd01b6 0x1cc437181490436 0x6200bc375019a 0x78c28040a588a2)) (q (w 0x16c42d485b3063a 0x11441be80d90282 0xe9c09b8019088a 0x159409c85b2817b) (w 0xdf41e085b081b7 0x16c42d7856b042e 0x37600c844f06fa 0x15841be856b0ac5))) (q (q (w 0x212a081c019089e 0x40c1e0824f0496 0x36c06e81390ac6 0x4fc00c837d088a) (w 0x1a412b812a81bb 0x4a618088408207 0x17fa038c0710c01 0x227c2d2413f907a)) (q (w 0x161409b85b6829f 0x5ce05e808a82d7 0x63607d813d004e 0x22bc164841b038d) (w 0x63426d8173117a 0x94c07d813702d6 0x63c199416b827a 0x1a3200ec09f003a)))) (q (q (q (w 0x47a00ec01d067a 0x74392817900ca 0x1f4403481d70b42 0x50407d821f0466) (w 0x156c018401d825a 0x61c2018278813f 0xc1c25f84c30e72 0x24c05880f6823f)) (q (w 0x62c38c809e8127 0x1ce40ee80a3098a 0x26c19981630126 0x1d408f831100d6) (w 0x7fc0d2801d11a2 0x3ec0968141027a 0x5ac09b80bd074e 0x11e2538046803b))) (q (q (w 0x1ce418983eb03a1 0x18dc03a85b3039a 0x3ec10b8269009a 0x16840ff801d017a) (w 0x1f4409683a7027a 0x1f441f8816b026e 0x5ac1d38141027a 0x2aa00ec137025a)) (q (w 0x1a4023804d867a 0x740b7824f0127 0x2f40b58141027a 0x761d380fb025a) (w 0x9a204dc3d501f5 0x15d2055c1dd0466 0x8ec2c080190136 0x2f6125820a8163))))))))) (q (q (q (q (q (q (q (q (w 0x47e00e813d0162 0x47c41682530155 0x7409e8141025a 0x1a402640ab874e) (w 0x2c4055816f049e 0x4f41d38141025a 0x8dc468404d803a 0x113c032857c8157)) (q (w 0x6c46340b18032 0x15da00dc3a7003a 0x29601880a50162 0x2c6106820301ed) (w 0x1342c284a30149 0x6e00e801b01f6 0xc200ec0790af5 0x1e6253804d8996))) (q (q (w 0xc2052c6b70061 0x3de10186eb018e 0xa2418e80e50db5 0x1914320810b0f5a) (w 0x1144222844f0c52 0x23414640e58032 0x39402380310162 0x135c125826901ee)) (q (w 0x135a055c6bd0156 0x2ac1168047059a 0x23443c940b181ca 0x1bac04940e584d2) (w 0x8b412c80b109ae 0x6c09680ab01ca 0x144c19d409381f6 0x4b41ff82330dd6)))) (q (q (q (w 0xffa055c0930036 0x1c6432040b1825a 0x396228844f0c52 0xc2407bc6fb0435) (w 0x8cc35e80e5008e 0x2c410f81950312 0x16b406680930156 0x6400d801d01f6)) (q (w 0x3dc00c4093828e 0x144c19a40ab8d7a 0x2ac01480b18c86 0x191422280470d7a) (w 0x1114023820b0032 0x92c00c81e30c8a 0x3960eb81dd09ae 0x8a4324809b060d))) (q (q (w 0x33432280e501ef 0x51c30684d70b5a 0x24c0f181dd03ae 0x3ec00d801d0032) (w 0x7407b80fa81cb 0x6c30680190c8a 0x1641af820681ef 0x1af405580b10172)) (q (w 0x5fc07b8047017a 0x135c066844501ca 0x75c0a385ad0c8a 0x3ec04981e303ba) (w 0x6e00c801b003a 0x6e00d81d30079 0x6c09a82d10281 0x35400681648037))))) (q (q (q (q (w 0xf6047801a803b 0x284035869d04f1 0x31407480e30132 0x42023c269021a) (w 0x222047c0bf0206 0x1ac03082790502 0x13a40888367024e 0x43402380c501c6)) (q (w 0x94c134822b011e 0x1862748166808f 0x14cc26c804f0489 0x2c0e3801907aa) (w 0x3ec1dc82e10e6e 0x9a41158235007a 0x13e00d812d04a6 0x59c019806110ad))) (q (q (w 0xcc08481268067 0x94c00d804f00d2 0x2fc0334033825a 0x4b400d82530066) (w 0x4b4023801a8067 0x1e9a019c033007a 0x30c042404781aa 0xf540e3404f8456)) (q (w 0x186170873701f6 0x26c18d808b1011 0x4422280610d36 0x1cdc454800f0016) (w 0x4b407d801b009e 0xcc00c81d7007a 0x4cc26b401184a6 0x112019c89b0e72)))) (q (q (q (w 0x6c06987a50262 0xa6c21d8278807b 0x18c02580a30386 0xd941b0816701ce) (w 0x234028402b8056 0x4c422282610056 0x8d435e87a50c8a 0x1a8c09980190036)) (q (w 0xf409681d704d2 0x74c008814b0066 0x73c1e7403d8036 0x9840154045811a) (w 0x1141b280d309e2 0x8d444587a50262 0x4b42c781d704d2 0x74c00d814b0066))) (q (q (w 0x1eb2015c03d0022 0xe142c880458862 0x111422584510b32 0xf42ca80190056) (w 0x6c0a5803303ae 0x16a2015c1d30022 0x11442d885b3008a 0x75c00c837d088a)) (q (w 0xcfc06987a0807b 0x13401888bd011a 0x9a411a80fb0d6e 0x4b40a781d7007a) (w 0x4400d814b0066 0xae0e9802b0b5a 0x944015403d84b2 0x9840608588808b)))))) (q (q (q (q (q (w 0x12e01c80a901e6 0xac008812d0e72 0x13e00d803d008a 0x3d42a780410151) (w 0x53c01c82430de6 0x74c09687390b5a 0xf4022802b0022 0xe607d804f0036)) (q (w 0xf646a856b0339 0x74c00881310071 0x5541c286428073 0x640be803d018e) (w 0x4407d80330072 0xe6015825103a6 0xf621980f90f89 0x4401c804b0065))) (q (q (w 0x74c12c812d0036 0xae01582510056 0x78c019c24d04d1 0x6c015822b025a) (w 0x16cc09985988073 0x8ac09680328083 0x1912019c01b0056 0x4c419040418082)) (q (w 0x74c00880390056 0xef420585ae808b 0x12142138475073a 0x1adc0f784d909b6) (w 0x11a025c5b701f6 0x12c26c817f0422 0x1694126822f0642 0x4b401981cd008a)))) (q (q (q (w 0x6c015822b02da 0x74c00880390082 0x1140f983208023 0x1072008c02b0022) (w 0x230412580c302de 0x4b400d81d30022 0x112401a800a8057 0x34009403381aa)) (q (w 0x44460801b01a6 0x644134403583a6 0xd8a01cc23101d6 0x2dc01c85ef053e) (w 0x12400480350026 0x6c09681250256 0x94c0e980111182 0x260e980111182))) (q (q (w 0x230408481070025 0xe405681228073 0x6c096824f0066 0xac0e980111182) (w 0x1bd413c40418012 0x1b407680370042 0x4ac01c80d50066 0x4b40048041024a)) (q (w 0x74c00888c10036 0x4e426b40098056 0x77c0ec87211096 0x2c00780128067) (w 0x1e9413482310017 0xcc460812d04a6 0x6c00480bf0056 0x3e0e980111182))))) (q (q (q (q (w 0x211411a801d06d5 0xd9c01082a48027 0x3402a401d81e2 0x2114009800b003a) (w 0x2fc015812d046a 0x44460801b0012 0x35401a400983a6 0xf54306400b8036)) (q (w 0x191400580fb00b2 0x360e98019001e 0x3432082950abd 0x128c2d6831f07b2) (w 0x191400880fb0656 0x6400481d3001e 0x20a41f084da801b 0x3c06d80dd0d0a))) (q (q (w 0x2304129800d0032 0x23a2009c1d30022 0xcac2518031067e 0xf5406e800b0012) (w 0x4e400780db0ab2 0x3400c80fb0026 0x62004c1d30022 0x1294192400b8762)) (q (w 0x3e11a81fc801b 0x462ff84a705de 0x194009c8470031 0xd2c018884502ae) (w 0x197a007c011001e 0x4c007c00f005a 0x4c03284ec8027 0x44005400f801e)))) (q (q (q (w 0x71c31c400b8ca6 0xf24007800b0027 0x6e04088408017 0x2a008c0110061) (w 0x4600884ed00ca 0x4405a80d300a5 0xc2005c00b001e 0x211c1d2400f8c72)) (q (w 0x4600c806509de 0x760ff801906e6 0x196c180801b0b61 0x742538411011a) (w 0x21d431685ff0c26 0x17fa00dc0190022 0x6c31c80310a5e 0x4600c801110ea))) (q (q (w 0x5c39881ef01fd 0x192c2e485b1019a 0x17fc11482ef0012 0x15fc008865f06ea) (w 0xb4c08c40178016 0x52408a8355052e 0xdd4114819f0dc6 0xbbc32f80090c96)) (q (w 0x17fc2d880170022 0xc200bc00b0afe 0x6e0a1853907a2 0x15fc2ff80cd0b61) (w 0x8a4011401d8016 0x6c14b81128043 0x1e2c41b81830292 0xdd41148019090a))))))) (q (q (q (q (q (q (w 0x197c177801d0042 0x17fc005857f0022 0xe5c1ca864b0012 0x8a43b380170642) (w 0x4432f82ef06ea 0x4542ff800b0afe 0x15fc008865f06ea 0x184a00bc0090016)) (q (w 0x8a400e801708ce 0x2c2bf80110cbe 0xc5c03a400b8bfe 0x5e07c80ba8023) (w 0x14da00dc1f30061 0xc2002c3c3000a 0x21f439b401d8d6a 0x863d2879b03b6))) (q (q (w 0xeac0af81610539 0xae25180ae8047 0xc2016c3410061 0x40447e40338492) (w 0xd6216872709b6 0xde34686c304f1 0xe61e481a90f69 0x5a4140834504f1)) (q (w 0x102201cc03906ce 0xe1a020c42d0ff6 0x2743b782b3006a 0x10b40d182bd0a02) (w 0x198c0948648806b 0x11e065833e808b 0x126385811b0e4d 0xba42c682ad027d)))) (q (q (q (w 0xae4304404b847e 0xbac13e8120809f 0x1461e282b10a5a 0xc2029c5670061) (w 0x125c12a405582ba 0x18625383a480b3 0x3e0878007001d 0x18e2e587db0ad1)) (q (w 0x1ad446488ab055a 0x3c1d082ef0946 0x62007c10f000e 0x17c42ff80018002) (w 0x1c00785f70bea 0x132003c3d7021e 0x754017400f8556 0x5d403881eb03e2))) (q (q (w 0x150c2a588e10782 0x238c0a882fd04ba 0x1ecc1db83b50032 0x9c1a580e10b1e) (w 0x16f430782ab0062 0xc9c00786090c32 0x3e4016400f8556 0xbe003800f038e)) (q (w 0x2341c382a900c5 0xe8401586b51192 0x2bc003800f005e 0x184003c007001e) (w 0xbe13b8006801f 0x10d43f5400f801e 0x8f420784b90552 0x18043db80190b96))))) (q (q (q (q (w 0x1f6c2ab88630476 0xbc00785f50062 0x185a003c00703fe 0x45c02e820b037e) (w 0xbbc1f581aa801f 0x109c1c0827b02e2 0x6426d8081060a 0x66c1a4888b04a6)) (q (w 0x232435e83011156 0x1c1d084a30d6a 0xf4352402f801e 0x3e40d485c5036a) (w 0xbc01886390052 0x61eb8000805f 0x1fa400c85b50b89 0x2c01480f9002e))) (q (q (w 0x17d42fb85f90002 0x6003802f0be2 0xaac07e40118022 0xa61828018802f) (w 0xc0c1f9881b0aad 0xbe2fa82fd0fd2 0x20402580590851 0x66c1c9858d0032)) (q (w 0x17d400b8863005e 0x400885f90bee 0x1c0194001800e 0x844704011894e) (w 0x5e1a5804f0606 0xaa40a2826501bd 0x5dc1748397072a 0x6445882ff002e)))) (q (q (q (w 0x1d401384c70b1e 0x4403c860f0c32 0xc2008c00106f2 0x4600884a711e6) (w 0xd7445f84111191 0x64040805b0d7a 0xda413d80b5000e 0x32c0088001011a)) (q (w 0x4406580b5003a 0x10440468044802f 0x17c040802b117e 0x400880070032) (w 0x860058512803b 0x9e0e582390439 0x84015c0f9038d 0x34c0114033899e))) (q (q (w 0x71c05a80f901aa 0x2441148575011a 0x1c00e80330c32 0x5e00b80010022) (w 0x1ad4018802b1149 0x460008011002e 0x9dc008401780c2 0x5e1d18011802e)) (q (w 0x17d41b3827b0051 0x5406b401d805e 0xd1c29480d904fe 0xb3c1b0814d00de) (w 0xc14174827b0526 0x1b540bb811306a6 0x41eb801d0032 0xbc25585fb0bea)))))) (q (q (q (q (q (w 0x4400385f9002e 0x1940008011015e 0x403281048003 0x15ac45383c0800f) (w 0x400c88750652 0xeda000c065000e 0x240004007814e 0x4626780208003)) (q (w 0xea005c00b0c85 0x15200ac0110002 0x4400086910792 0x7a40b181f8802f) (w 0xc841d9869305b6 0x5400580010792 0x4348809f002e 0x404f40158022))) (q (q (w 0x160ac8004802f 0x20a00ec5d3006d 0x433881810002 0x20416a815a8043) (w 0x12011c6270b3e 0xa61ed81cb0342 0x1cc03b801d11d1 0xfb41a280230052)) (q (w 0x23d414685830dee 0x33c0688047030a 0x132c272840d0196 0x64338802109a2) (w 0xb1200ec001002a 0x7b400240238996 0x8741ed807f00fa 0x160c37b83ed004e)))) (q (q (q (w 0x74011818511ea 0x19c400c8015081a 0x134426584e50002 0x2bc46540058042) (w 0x1601084cb000a 0xc400ac23b0d25 0x14000800b06fa 0xae0ce8328803b)) (q (w 0xbe000801d000a 0xe400f80490081 0xc436980870476 0x7400080190ab6) (w 0xd3a00ec02f000a 0xbe00c85fd089e 0x113c057801501f9 0x7401780190bfa))) (q (q (w 0x25a00ec001000a 0x20426d802904b6 0x1bdc06880cf085a 0x61446585831072) (w 0x13942738001008e 0xa626584cf09a2 0xbe0ff80870071 0x132c00080cb0052)) (q (w 0x1bdc04080268053 0x139427388cb1072 0x94170402789a2 0xd40ef81d9114e) (w 0x4013842d0652 0x4400c80290996 0xd82012c005003a 0x1bdc00f832902a6))))) (q (q (q (q (w 0x139c043802f030a 0x4012801909ca 0x7400884d10996 0x113c00b4005800a) (w 0x17c400086110032 0x40294011800a 0x6744358316802f 0xa04059871e803b)) (q (w 0xef43cc81a904f2 0x5e4273801d07b6 0x14200fc6110032 0xd4c167804306f6) (w 0x3242f381cb078a 0x7c304804f1162 0x18342b3860f081a 0x186430a83ed09ce))) (q (q (w 0x640bc801103fe 0x400286110be2 0x9600480110682 0x7401280cb005d) (w 0xfa00ec0010022 0x11ac17e821b095e 0x217c2ac884f039a 0x5e400e801f07d6)) (q (w 0x42b386110032 0x1864273860d0be2 0x94002801103fe 0x182c41d8094803b) (w 0x22c40e481cd067e 0x32c015801902f2 0x18342f880010c22 0x1824012801109ce)))) (q (q (q (w 0x7d200fc005003a 0x145c10e81a70006 0x88c11384ff0a2a 0x219c10d81cb035a) (w 0xac00c81791162 0x183c00e8609003e 0x42b386110b7a 0x7fc30c84e70be2)) (q (w 0x103401280050022 0xd2c00940038012 0x400183c90022 0x162f880070007) (w 0x5e43d987030ae9 0x17c42b380030032 0x1430881ff0c32 0x8c000813b002e))) (q (q (w 0x12142a940058042 0x1ecc4638229025e 0x6142c188cb0006 0x8400288f50002) (w 0xc000811c800b 0x40154003800a 0xb4001c003000a 0x4348800d000b)) (q (w 0x5400240078006 0xc0008019108e 0x7cc0434001800e 0x445e8001115e) (w 0x1adc253800e8007 0x16ca002c0010ab6 0x2a003c0010796 0x229c26d400986fa)))))))) (q (q (q (q (w 0x10b446a819d0ad6 0x400387a500ae 0x2400180050062 0x168c00180050062) (w 0x16c2d040038002 0x7cc25380030b52 0x1ec23a40058002 0x15ac19483bd114e)) (q (w 0xb1445e4009894e 0x22ec077800b8062 0x4052400d8002 0x156c00786b68023) (w 0x22bc00080ef0062 0xc002800d0002 0x6a001c0010b46 0x16cc2d784410ab6))) (q (q (w 0x11042ad800b0002 0xb400085b30b5e 0x42d985af0882 0x156c17340058ab6) (w 0xc00285270682 0x19435d808a8017 0x43eb81f30b6e 0x20a423e817a801b)) (q (w 0x2a007c6d10032 0x149c002400b80ca 0x2400640058006 0x143eb81f303de) (w 0xe9400080058b4a 0x42004c0010fb2 0x3a006c0090682 0x1f6c00580010012)))) (q (w 0xe006823b0006 0xdf42d84007800e 0x400280030002 0x42d180070476) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h95 h96 h97 h107 h108 h110 h114 h126 h143
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have good : Claims4 f s2261233 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z1297 18),Z2692,(R Z4046 u91 91)⟩,⟨Z320,(R u107 Z1777 107),(R (R Z2961 u123 123) u125 125),Z320⟩,⟨Z632,Z2019,Z3328,Z632⟩,⟨(R (R Z969 u87 87) u91 91),(R Z2300 u173 173),Z3936,(R (R Z969 u87 87) u91 91)⟩⟩,⟨⟨(R u65 Z118 65),Z1397,(R (R Z2748 u119 119) u125 125),Z4095⟩,⟨Z404,(R u98 Z1837 98),(R u63 Z3023 63),Z404⟩,⟨Z718,Z2052,Z3635,Z718⟩,⟨Z1037,(R u63 Z2396 63),(R (R Z3963 u79 79) u87 87),Z1037⟩⟩,⟨⟨Z194,(R (R Z1473 u31 31) u157 157),(R u63 Z2811 63),Z4135⟩,⟨Z489,Z1893,(R (R Z3121 u108 108) u123 123),Z489⟩,⟨Z795,Z2097,Z3823,Z795⟩,⟨(R u82 Z1121 82),Z2511,Z3994,(R u82 Z1121 82)⟩⟩,⟨⟨Z275,(R u96 (R u95 Z1638 95) 96),Z2901,Z4162⟩,⟨Z593,(R u98 Z1950 98),(R u63 Z3234 63),Z593⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3912,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1227,(R (R Z2641 u119 119) u123 123),(R Z4024 u87 87),Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z1323 82),(R Z2697 u114 114),(R Z4053 u93 93)⟩,⟨(R (R Z352 u79 79) u87 87),(R u107 Z1789 107),(R Z2991 u62 62),(R (R Z352 u79 79) u87 87)⟩,⟨Z653,Z2030,Z3488,Z653⟩,⟨(R u82 Z998 82),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3942,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1404,(R Z2778 u62 62),Z4105⟩,⟨(R u65 Z434 65),Z1852,(R u63 Z3036 63),(R u65 Z434 65)⟩,⟨(R Z722 u110 110),Z2056,Z3644,(R Z722 u110 110)⟩,⟨(R (R Z1070 u87 87) u93 93),Z2446,(R Z3969 u79 79),(R (R Z1070 u87 87) u93 93)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1522 u32 32) u62 62),(R u63 Z2820 63),Z4139⟩,⟨(R Z510 u66 66),(R Z1901 u97 97),(R u63 Z3136 63),(R Z510 u66 66)⟩,⟨(R u96 Z819 96),(R u107 Z2106 107),Z3866,(R u96 Z819 96)⟩,⟨(R (R Z1154 u31 31) u151 151),(R (R Z2537 u97 97) u114 114),Z4007,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨Z287,(R (R u96 Z1658 96) u128 128),(R (R Z2909 u119 119) u128 128),Z287⟩,⟨Z605,(R Z1982 u167 167),(R u63 Z3239 63),Z605⟩,⟨(R u82 Z903 82),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3916,(R u82 Z903 82)⟩,⟨Z1236,(R (R Z2646 u119 119) u123 123),(R Z4029 u87 87),Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1334 82),Z2710,(R Z4059 u93 93)⟩,⟨(R Z378 u136 136),(R Z1795 u97 97),(R u126 Z2997 126),(R Z378 u136 136)⟩,⟨(R (R Z670 u79 79) u93 93),Z2041,Z3496,(R (R Z670 u79 79) u93 93)⟩,⟨(R u82 Z1008 82),Z2331,Z3949,(R u82 Z1008 82)⟩⟩,⟨⟨Z159,(R u96 Z1437 96),Z2783,Z4111⟩,⟨(R u65 Z446 65),Z1877,(R Z3092 u188 188),(R u65 Z446 65)⟩,⟨Z779,Z2061,Z3745,Z779⟩,⟨(R u18 Z1089 18),(R Z2459 u176 176),(R Z3976 u79 79),(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u126 (R u96 Z1541 96) 126),(R u63 Z2826 63),Z4149⟩,⟨Z529,(R u34 Z1911 34),(R u63 Z3140 63),Z529⟩,⟨(R u96 Z823 96),(R u34 Z2125 34),(R Z3897 u79 79),(R u96 Z823 96)⟩,⟨Z1188,(R u34 (R u18 Z2557 18) 34),Z4011,Z1188⟩⟩,⟨⟨(R Z298 u66 66),(R u34 (R Z1729 u2 2) 34),Z2922,(R Z298 u66 66)⟩,⟨(R Z616 u108 108),Z1988,(R (R u63 (R Z3247 u31 31) 63) u191 191),(R Z616 u108 108)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2240,(R Z3922 u87 87),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1251,Z2671,(R (R Z4034 u91 91) u93 93),Z1251⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1364 u31 31) u155 155),(R Z2726 u181 181),(R Z4063 u93 93)⟩,⟨Z400,(R u34 Z1815 34),Z3007,Z400⟩,⟨Z702,Z2045,Z3602,Z702⟩,⟨Z1021,(R Z2354 u62 62),Z3957,Z1021⟩⟩,⟨⟨Z184,Z1465,(R u126 Z2794 126),Z4128⟩,⟨(R u65 Z452 65),Z1886,Z3112,(R u65 Z452 65)⟩,⟨Z786,(R u107 Z2091 107),Z3799,Z786⟩,⟨(R u82 Z1109 82),(R (R (R Z2485 u110 110) u111 111) u128 128),(R Z3982 u87 87),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u96 (R u95 Z1633 95) 96),(R Z2881 u184 184),Z4156⟩,⟨Z565,(R u98 Z1937 98),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z565⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2151 98),(R Z3902 u93 93),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u96 Z1223 96),(R Z2615 u179 179),(R (R Z4017 u87 87) u91 91),(R u96 Z1223 96)⟩⟩,⟨⟨Z309,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2938 u185 185),Z309⟩,⟨Z621,(R (R Z2009 u111 111) u119 119),Z3317,Z621⟩,⟨Z935,Z2276,Z3930,Z935⟩,⟨(R (R Z1282 u91 91) u93 93),Z2681,(R Z4041 u91 91),(R (R Z1282 u91 91) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u82 Z1316 82),Z2693,(R Z4047 u91 91)⟩,⟨Z330,Z1778,(R (R Z2964 u123 123) u125 125),Z330⟩,⟨Z633,Z2020,Z3412,Z633⟩,⟨Z970,(R Z2302 u173 173),Z3937,Z970⟩⟩,⟨⟨(R u65 Z125 65),Z1398,(R (R Z2750 u119 119) u125 125),Z4097⟩,⟨Z405,(R u98 Z1838 98),(R u63 Z3025 63),Z405⟩,⟨(R Z719 u110 110),Z2053,Z3637,(R Z719 u110 110)⟩,⟨Z1038,(R u63 Z2398 63),(R (R Z3964 u79 79) u91 91),Z1038⟩⟩,⟨⟨(R u1 Z213 1),Z1500,(R u63 Z2814 63),Z4136⟩,⟨Z497,Z1894,(R (R (R Z3122 u108 108) u123 123) u128 128),Z497⟩,⟨(R u96 Z815 96),Z2100,Z3848,(R u96 Z815 96)⟩,⟨Z1126,Z2512,Z3998,Z1126⟩⟩,⟨⟨Z276,(R u96 (R u95 Z1640 95) 96),Z2904,Z4163⟩,⟨Z594,(R Z1955 u110 110),(R u63 Z3235 63),Z594⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3913,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u96 Z1228 96),(R (R Z2642 u119 119) u123 123),(R Z4025 u87 87),(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1325 82),(R Z2699 u114 114),(R Z4055 u93 93)⟩,⟨Z353,(R u107 Z1790 107),(R u126 Z2992 126),Z353⟩,⟨(R (R Z665 u79 79) u93 93),Z2031,Z3489,(R (R Z665 u79 79) u93 93)⟩,⟨(R u82 Z999 82),(R (R (R Z2326 u110 110) u111 111) u125 125),(R Z3943 u87 87),(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1432 96),(R Z2779 u62 62),Z4108⟩,⟨(R u65 Z437 65),Z1862,Z3071,(R u65 Z437 65)⟩,⟨(R Z723 u110 110),Z2057,Z3661,(R Z723 u110 110)⟩,⟨Z1076,Z2448,(R Z3971 u79 79),Z1076⟩⟩,⟨⟨(R u65 Z226 65),(R u96 Z1538 96),(R u63 Z2821 63),Z4143⟩,⟨Z512,(R Z1903 u97 97),(R u63 Z3137 63),Z512⟩,⟨(R u96 Z820 96),Z2109,Z3868,(R u96 Z820 96)⟩,⟨(R (R Z1155 u31 31) u151 151),(R (R Z2538 u97 97) u114 114),Z4008,(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨Z288,(R u34 (R u1 Z1663 1) 34),(R (R Z2910 u119 119) u128 128),Z288⟩,⟨Z612,(R Z1983 u167 167),(R u63 Z3241 63),Z612⟩,⟨(R u82 Z906 82),Z2235,Z3918,(R u82 Z906 82)⟩,⟨Z1239,Z2647,(R Z4030 u87 87),Z1239⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1343,(R Z2721 u181 181),(R Z4060 u93 93)⟩,⟨Z380,(R u34 Z1801 34),(R u126 Z2998 126),Z380⟩,⟨Z671,Z2042,Z3500,Z671⟩,⟨(R u82 Z1009 82),Z2333,Z3951,(R u82 Z1009 82)⟩⟩,⟨⟨Z172,(R u96 Z1438 96),(R u126 Z2787 126),Z4112⟩,⟨(R u65 Z447 65),Z1880,(R Z3093 u188 188),(R u65 Z447 65)⟩,⟨Z781,Z2062,Z3756,Z781⟩,⟨(R u82 Z1103 82),(R Z2460 u176 176),(R Z3977 u79 79),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u126 (R u96 Z1542 96) 126),Z2859,Z4153⟩,⟨(R u107 Z542 107),(R u34 Z1916 34),(R u126 Z3221 126),(R u107 Z542 107)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2128 34),Z3899,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1189,(R u34 (R u18 Z2560 18) 34),Z4012,Z1189⟩⟩,⟨⟨Z300,(R u98 Z1735 98),(R Z2933 u185 185),Z300⟩,⟨(R Z617 u108 108),(R (R Z2005 u111 111) u119 119),(R u63 Z3269 63),(R Z617 u108 108)⟩,⟨Z917,Z2241,(R Z3923 u91 91),Z917⟩,⟨Z1259,Z2678,(R Z4036 u91 91),Z1259⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1366 u31 31) u155 155),Z2732,Z4079⟩,⟨Z401,(R u98 Z1826 98),(R u126 Z3010 126),Z401⟩,⟨Z703,Z2046,Z3613,Z703⟩,⟨Z1023,(R u63 Z2385 63),Z3958,Z1023⟩⟩,⟨⟨Z185,(R (R Z1469 u31 31) u157 157),(R u126 Z2799 126),Z4129⟩,⟨Z460,Z1887,(R (R (R Z3118 u108 108) u123 123) u128 128),Z460⟩,⟨Z788,(R u107 Z2093 107),Z3813,Z788⟩,⟨(R u82 Z1113 82),(R (R (R Z2486 u108 108) u111 111) u128 128),(R Z3984 u91 91),(R u82 Z1113 82)⟩⟩,⟨⟨Z249,(R u96 (R u95 Z1634 95) 96),(R Z2883 u184 184),Z4158⟩,⟨(R Z588 u140 140),(R u98 Z1938 98),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),(R Z588 u140 140)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2163 98),Z3906,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1224,(R Z2616 u179 179),(R (R Z4018 u87 87) u93 93),Z1224⟩⟩,⟨⟨Z310,Z1746,Z2946,Z310⟩,⟨Z622,(R (R Z2010 u111 111) u119 119),Z3318,Z622⟩,⟨Z941,Z2284,Z3931,Z941⟩,⟨(R (R Z1283 u91 91) u93 93),Z2682,(R Z4042 u91 91),(R (R Z1283 u91 91) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1319 82),(R Z2695 u114 114),(R Z4048 u91 91)⟩,⟨Z333,Z1779,Z2965,Z333⟩,⟨Z634,Z2021,Z3417,Z634⟩,⟨(R u18 Z971 18),Z2320,Z3938,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1402,(R (R Z2752 u119 119) u125 125),Z4099⟩,⟨(R u1 Z414 1),(R u98 Z1841 98),(R u63 Z3029 63),(R u1 Z414 1)⟩,⟨(R Z720 u110 110),Z2054,Z3639,(R Z720 u110 110)⟩,⟨Z1039,(R u63 Z2402 63),(R (R Z3965 u79 79) u93 93),Z1039⟩⟩,⟨⟨(R Z218 u133 133),Z1506,(R u63 Z2815 63),Z4137⟩,⟨Z498,Z1898,(R (R Z3123 u108 108) u128 128),Z498⟩,⟨(R u96 Z817 96),(R u107 Z2102 107),Z3849,(R u96 Z817 96)⟩,⟨(R (R Z1151 u31 31) u151 151),Z2513,Z4000,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨Z281,(R u96 Z1644 96),(R (R Z2906 u119 119) u128 128),Z4165⟩,⟨Z597,Z1958,(R u63 Z3237 63),Z597⟩,⟨(R u82 Z901 82),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3914,(R u82 Z901 82)⟩,⟨(R Z1231 u87 87),(R Z2643 u119 119),(R Z4026 u87 87),(R Z1231 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1329 82),Z2700,(R Z4056 u93 93)⟩,⟨Z372,Z1791,Z2994,Z372⟩,⟨(R (R Z667 u79 79) u93 93),Z2039,Z3493,(R (R Z667 u79 79) u93 93)⟩,⟨(R u82 Z1000 82),(R (R Z2328 u111 111) u125 125),(R Z3944 u91 91),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1433 96),(R u126 Z2781 126),Z4109⟩,⟨(R u65 Z440 65),Z1866,Z3079,(R u65 Z440 65)⟩,⟨Z777,Z2059,Z3665,Z777⟩,⟨(R u18 Z1077 18),(R Z2456 u176 176),(R Z3972 u79 79),(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u126 (R u96 Z1539 96) 126),(R u63 Z2823 63),Z4145⟩,⟨Z518,(R u34 Z1906 34),(R u63 Z3138 63),Z518⟩,⟨Z821,(R Z2115 u97 97),Z3895,Z821⟩,⟨Z1182,(R (R Z2539 u97 97) u114 114),Z4009,Z1182⟩⟩,⟨⟨Z293,(R u34 (R u1 Z1666 1) 34),Z2912,Z293⟩,⟨(R Z613 u108 108),(R Z1984 u167 167),(R u63 Z3242 63),(R Z613 u108 108)⟩,⟨(R u82 Z907 82),Z2236,(R Z3919 u79 79),(R u82 Z907 82)⟩,⟨Z1247,Z2652,(R Z4031 u87 87),Z1247⟩⟩⟩,⟨⟨⟨Z88,Z1356,(R Z2722 u181 181),(R Z4061 u93 93)⟩,⟨Z382,(R u34 Z1810 34),(R u126 Z3003 126),Z382⟩,⟨(R Z692 u142 142),Z2043,Z3517,(R Z692 u142 142)⟩,⟨(R u82 Z1011 82),Z2342,Z3952,(R u82 Z1011 82)⟩⟩,⟨⟨Z175,(R u96 Z1439 96),(R u126 Z2788 126),Z4124⟩,⟨(R u65 Z449 65),Z1881,(R Z3094 u188 188),(R u65 Z449 65)⟩,⟨Z782,Z2063,Z3765,Z782⟩,⟨(R u82 Z1107 82),(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),(R Z3978 u79 79),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u126 Z1545 126),Z2877,Z4154⟩,⟨(R u107 Z547 107),(R u34 Z1922 34),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),(R u107 Z547 107)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2134 34),(R Z3900 u87 87),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1192,(R u34 (R u18 Z2561 18) 34),Z4013,Z1192⟩⟩,⟨⟨Z307,(R u98 Z1736 98),(R Z2934 u185 185),Z307⟩,⟨Z618,(R Z2006 u111 111),(R u63 Z3270 63),Z618⟩,⟨Z922,Z2242,(R Z3924 u93 93),Z922⟩,⟨Z1260,Z2679,(R Z4038 u91 91),Z1260⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1367 u31 31) u155 155),Z2736,Z4091⟩,⟨Z402,(R u98 Z1828 98),(R Z3015 u114 114),Z402⟩,⟨Z705,Z2047,Z3632,Z705⟩,⟨Z1025,(R u63 Z2390 63),Z3959,Z1025⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1470 u31 31) u157 157),(R Z2802 u114 114),Z4130⟩,⟨(R Z484 u2 2),Z1888,(R (R Z3119 u123 123) u128 128),(R Z484 u2 2)⟩,⟨Z790,(R u107 Z2094 107),Z3816,Z790⟩,⟨(R u82 Z1115 82),Z2488,(R Z3985 u93 93),(R u82 Z1115 82)⟩⟩,⟨⟨Z261,(R u96 (R u95 Z1635 95) 96),(R Z2884 u184 184),Z4159⟩,⟨(R Z590 u140 140),(R u98 Z1943 98),(R u63 Z3232 63),(R Z590 u140 140)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2166 u108 108) u110 110),Z3908,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u96 Z1225 96),(R Z2619 u179 179),(R Z4020 u87 87),(R u96 Z1225 96)⟩⟩,⟨⟨Z314,Z1752,(R (R Z2959 u123 123) u125 125),Z314⟩,⟨Z628,Z2011,Z3325,Z628⟩,⟨Z953,(R Z2297 u173 173),Z3934,Z953⟩,⟨Z1288,Z2690,(R Z4044 u91 91),Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1322 82),(R Z2696 u114 114),(R Z4051 u93 93)⟩,⟨(R (R Z347 u79 79) u87 87),(R u107 Z1780 107),(R Z2990 u62 62),(R (R Z347 u79 79) u87 87)⟩,⟨Z651,Z2027,Z3418,Z651⟩,⟨(R u82 Z997 82),(R (R (R Z2323 u110 110) u111 111) u125 125),(R Z3940 u79 79),(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1403,Z2753,Z4104⟩,⟨(R Z429 u137 137),(R Z1850 u108 108),(R u63 Z3031 63),(R Z429 u137 137)⟩,⟨(R Z721 u110 110),Z2055,Z3641,(R Z721 u110 110)⟩,⟨Z1048,Z2435,(R Z3967 u79 79),Z1048⟩⟩,⟨⟨(R u65 Z221 65),Z1508,(R u63 Z2817 63),Z4138⟩,⟨(R Z509 u66 66),(R Z1900 u97 97),(R u63 Z3135 63),(R Z509 u66 66)⟩,⟨Z818,(R u107 Z2103 107),Z3854,Z818⟩,⟨(R (R Z1153 u31 31) u151 151),Z2525,Z4006,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨Z282,(R u96 Z1649 96),(R (R Z2907 u119 119) u128 128),Z282⟩,⟨Z599,(R Z1979 u167 167),(R u63 Z3238 63),Z599⟩,⟨(R u82 Z902 82),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3915,(R u82 Z902 82)⟩,⟨Z1235,(R (R Z2645 u119 119) u123 123),(R Z4028 u87 87),Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1332 82),Z2708,(R Z4057 u93 93)⟩,⟨(R Z377 u136 136),(R u107 Z1792 107),Z2995,(R Z377 u136 136)⟩,⟨(R (R Z668 u79 79) u93 93),Z2040,Z3495,(R (R Z668 u79 79) u93 93)⟩,⟨(R u82 Z1007 82),Z2330,(R Z3945 u93 93),(R u82 Z1007 82)⟩⟩,⟨⟨Z146,Z1436,Z2782,Z4110⟩,⟨(R u65 Z443 65),Z1868,Z3091,(R u65 Z443 65)⟩,⟨Z778,Z2060,Z3726,Z778⟩,⟨(R u18 Z1087 18),(R Z2458 u176 176),(R Z3975 u79 79),(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u96 Z1540 96),(R u63 Z2824 63),Z4147⟩,⟨Z524,(R u34 Z1910 34),(R u63 Z3139 63),Z524⟩,⟨(R u96 Z822 96),(R u34 Z2122 34),Z3896,(R u96 Z822 96)⟩,⟨Z1186,(R u34 (R u18 Z2551 18) 34),Z4010,Z1186⟩⟩,⟨⟨(R Z296 u66 66),(R u34 (R u1 Z1669 1) 34),Z2919,(R Z296 u66 66)⟩,⟨(R Z615 u108 108),Z1985,(R u63 Z3244 63),(R Z615 u108 108)⟩,⟨(R u82 Z910 82),Z2239,Z3921,(R u82 Z910 82)⟩,⟨Z1248,Z2670,(R Z4032 u87 87),Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1363 u31 31) u155 155),(R Z2724 u181 181),(R Z4062 u93 93)⟩,⟨Z391,(R u34 Z1811 34),(R u126 Z3004 126),Z391⟩,⟨(R Z694 u142 142),Z2044,Z3553,(R Z694 u142 142)⟩,⟨(R u82 Z1012 82),Z2344,Z3956,(R u82 Z1012 82)⟩⟩,⟨⟨Z176,(R Z1444 u91 91),(R u126 Z2793 126),Z4127⟩,⟨(R u65 Z450 65),Z1882,(R Z3096 u188 188),(R u65 Z450 65)⟩,⟨Z784,Z2064,Z3774,Z784⟩,⟨(R u82 Z1108 82),(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),(R Z3979 u79 79),(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u126 Z1546 126),(R Z2880 u184 184),Z4155⟩,⟨(R (R Z559 u79 79) u91 91),(R u98 Z1932 98),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R (R Z559 u79 79) u91 91)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2137 34),(R Z3901 u91 91),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u96 Z1222 96),Z2594,Z4014,(R u96 Z1222 96)⟩⟩,⟨⟨Z308,(R u98 Z1739 98),(R Z2935 u185 185),Z308⟩,⟨Z619,(R (R Z2008 u111 111) u119 119),(R u63 Z3272 63),Z619⟩,⟨Z934,(R Z2247 u43 43),Z3928,Z934⟩,⟨Z1271,Z2680,(R Z4040 u91 91),Z1271⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1394,(R (R Z2747 u119 119) u125 125),Z4093⟩,⟨Z403,(R u98 Z1829 98),(R u63 Z3019 63),Z403⟩,⟨Z714,Z2051,Z3633,Z714⟩,⟨Z1027,(R u63 Z2392 63),(R Z3962 u79 79),Z1027⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1471 u31 31) u157 157),(R u63 Z2808 63),Z4131⟩,⟨Z486,Z1892,(R (R (R Z3120 u108 108) u123 123) u128 128),Z486⟩,⟨Z792,Z2096,Z3817,Z792⟩,⟨(R u82 Z1120 82),Z2499,(R Z3986 u93 93),(R u82 Z1120 82)⟩⟩,⟨⟨Z262,(R u96 (R u95 Z1637 95) 96),Z2897,Z4160⟩,⟨Z592,(R u98 Z1944 98),(R u63 Z3233 63),Z592⟩,⟨(R u82 (R u65 Z864 65) 82),(R u107 Z2211 107),Z3909,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u96 Z1226 96),(R Z2620 u179 179),(R Z4022 u87 87),(R u96 Z1226 96)⟩⟩,⟨⟨Z317,(R Z1770 u43 43),(R (R Z2960 u123 123) u125 125),Z317⟩,⟨Z630,Z2016,Z3327,Z630⟩,⟨(R (R Z964 u87 87) u91 91),(R Z2299 u173 173),Z3935,(R (R Z964 u87 87) u91 91)⟩,⟨(R u18 Z1293 18),Z2691,(R Z4045 u91 91),(R u18 Z1293 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
