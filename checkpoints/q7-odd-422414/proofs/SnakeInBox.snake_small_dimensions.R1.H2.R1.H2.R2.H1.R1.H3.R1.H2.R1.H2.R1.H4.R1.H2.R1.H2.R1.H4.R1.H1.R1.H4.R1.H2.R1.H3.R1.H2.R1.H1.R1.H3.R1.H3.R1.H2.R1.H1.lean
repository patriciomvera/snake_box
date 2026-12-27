import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2049251 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359083) (lf 90119) (lf 90119)) (lf 88521357631633) (lf 106115557073053) (lf 15101305049)) (node (node (lf 774704907479523466) (lf 1875992) (lf 774704907479523466) (lf 774704907479523466)) (lf 1400875) (lf 58829979639883) (lf 139104396091597)) (node (node (lf 10403111059) (lf 102266258800686) (lf 10403111059) (lf 10403111059)) (lf 62125695688745) (lf 123709085573325) (lf 1711436585662906428)) (node (node (lf 120407060603027) (lf 133054732320846) (lf 120407060603027) (lf 120407060603027)) (lf 16443154581) (lf 51133398278219) (lf 3522863))) (node (node (node (lf 4764917767) (lf 3309941) (lf 4764917767) (lf 4764917767)) (lf 1368227) (lf 106115557105825) (lf 893029)) (node (node (lf 96216999387275) (lf 10469810204) (lf 96216999387275) (lf 96216999387275)) (lf 129204361715851) (lf 1679437) (lf 132507057660081)) (node (node (lf 17044108140563) (lf 113261912113206) (lf 17044108140563) (lf 17044108140563)) (lf 132504104607919) (lf 1728595) (lf 3326211)) (node (node (lf 85835946946058649289785356) (lf 138553095848026) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35737953558569) (lf 53332555817037) (lf 3408193))) (node (node (node (lf 110512261177481) (lf 85771570872336) (lf 110512261177481) (lf 110512261177481)) (lf 1026919682631073954) (lf 1745101) (lf 16175145129)) (node (node (lf 44533509398541) (lf 123155906297886) (lf 44533509398541) (lf 44533509398541)) (lf 11879686315) (lf 14027432077) (lf 133605898215603)) (node (node (lf 100066162565266) (lf 12483076154) (lf 100066162565266) (lf 100066162565266)) (lf 32439284441139) (lf 5973385237) (lf 3277077)) (node (node (lf 1288047087694594070) (lf 133057014022256) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 846779546229620890) (lf 139103053766869) (lf 3293515))) (node (node (node (lf 10403045515) (lf 133050571571216) (lf 10403045515) (lf 10403045515)) (lf 1384489) (lf 7047094345) (lf 129758144512202)) (node (node (lf 7674638256168252850312) (lf 13825064995) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1360113478899384334) (lf 936862535504150670) (lf 9298262528114529304756)) (node (node (lf 32437539397651) (lf 138551351017536) (lf 32437539397651) (lf 32437539397651)) (lf 8929061900174174208146) (lf 5839151175) (lf 3178789)) (node (lf 18144022437905) (lf 35738221912093) (lf 1843407) (lf 3490139)))) (node (node (node (node (lf 1204359) (lf 3506539) (lf 1204359) (lf 1204359)) (lf 106113677893777) (lf 139100905906333) (lf 15101272225)) (node (node (lf 25840603766799) (lf 16912449560) (lf 25840603766799) (lf 25840603766799)) (lf 58827831894059) (lf 99740291233316286277107722) (lf 9298240007368016167116)) (node (node (lf 14161240211) (lf 11677646894) (lf 14161240211) (lf 14161240211)) (lf 35737416605713) (lf 132506252353743) (lf 139104597410012)) (node (node (lf 102815008776339) (lf 827478) (lf 102815008776339) (lf 102815008776339)) (lf 3825655847) (lf 1558296054712647706) (lf 3359031))) (node (node (node (lf 10134610055) (lf 3309943) (lf 10134610055) (lf 10134610055)) (lf 368681) (lf 106115489988768) (lf 1941733)) (node (node (lf 113809185431687) (lf 133051376877596) (lf 113809185431687) (lf 113809185431687)) (lf 8633913990596238000266) (lf 6241787981) (lf 1085497268139327664)) (node (node (lf 47830836387863) (lf 12214640694) (lf 47830836387863) (lf 47830836387863)) (lf 132503030833297) (lf 50033618214931) (lf 3514795)) (node (node (lf 103914654638235) (lf 131956428636256) (lf 103914654638235) (lf 103914654638235)) (lf 11511056563710617616424) (lf 51133398294557) (lf 3522881))) (node (node (node (lf 1006739467) (lf 100065222246416) (lf 1006739467) (lf 1006739467)) (lf 10846928731713944436742) (lf 1630279) (lf 16175145129)) (node (node (lf 82209907429036952849055752) (lf 131951999451166) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12685025453) (lf 8707854109071898132620) (lf 1099011914909499570)) (node (node (lf 48930482233367) (lf 133053390143546) (lf 48930482233367) (lf 48930482233367)) (lf 102816619602099) (lf 14832804051) (lf 3244315)) (node (lf 10805829787) (lf 102816283967642) (lf 139103053766813) (lf 3457359))) (node (node (node (lf 13624369291) (lf 286744) (lf 13624369291) (lf 13624369291)) (lf 3825606697) (lf 14564270279) (lf 129207784521898)) (node (node (lf 1812111379) (lf 14630469667) (lf 1812111379) (lf 1812111379)) (lf 97318524477583) (lf 44535523155985) (lf 205616325509174)) (node (node (lf 32437673615379) (lf 15033172035) (lf 32437673615379) (lf 32437673615379)) (lf 3557187605) (lf 1777753) (lf 3309861)) (node (lf 53328528793617) (lf 95509714830349899516968988) (lf 1695903) (lf 3375457)))) (node (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (lf 1008894837821505680) (lf 9298023808193998979228) (lf 1013430876934635680)) (node (node (lf 43432789794827) (lf 100066027552796) (lf 43432789794827) (lf 43432789794827)) (lf 102816082665643) (lf 129207314800843) (lf 9298240007367613317292)) (node (node (lf 29139004497941) (lf 15369355310) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446929) (lf 132505178579089) (lf 1139544861982818492)) (node (node (lf 120409073868939) (lf 16241279062) (lf 120409073868939) (lf 120409073868939)) (lf 3691307031) (lf 14832853195) (lf 3359035))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (lf 1417379) (lf 680003) (lf 15571108038)) (node (node (lf 113811198697611) (lf 95668115193886) (lf 113811198697611) (lf 113811198697611)) (lf 4094009387) (lf 6241755149) (lf 7852679267)) (node (node (lf 47830836371475) (lf 133053121708086) (lf 47830836371475) (lf 47830836371475)) (lf 132504104607889) (lf 133604958691475) (lf 3244301)) (node (node (lf 6936696433977169445004) (lf 16108003440) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 33539064422427) (lf 68725987057741) (lf 3227973))) (node (node (node (lf 2885804043) (lf 113259361976336) (lf 2885804043) (lf 2885804043)) (lf 100616656707719) (lf 13893181639) (lf 1630362445917470794)) (node (node (lf 97317584773261) (lf 11678277678) (lf 97317584773261) (lf 97317584773261)) (lf 15906349229) (lf 1504246261309063182) (lf 16980549875)) (node (node (lf 84628054252200188107210772) (lf 12885606464) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 133603213615283) (lf 16443449557) (lf 3490077)) (node (lf 10671579279) (lf 35738222026781) (lf 123709890863261) (lf 3359063))) (node (node (node (lf 9887797121270329483274) (lf 12482723864) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 7046897705) (lf 15638077641) (lf 68726792478765)) (node (node (lf 3422740499) (lf 1876131) (lf 3422740499) (lf 3422740499)) (lf 792729753094504590) (lf 62128917192783) (lf 1999064)) (node (node (lf 50031738740763) (lf 16912449603) (lf 50031738740763) (lf 50031738740763)) (lf 7852204085) (lf 53332287348761) (lf 3309863)) (node (lf 53328528777241) (lf 139101174472891) (lf 53332555800609) (lf 3514795)))) (node (node (node (node (lf 1543626759) (lf 3482023) (lf 1543626759) (lf 1543626759)) (lf 319523) (lf 1441187618913452080) (lf 1089999767986790562)) (node (node (lf 43433863536647) (lf 113260167282716) (lf 43433863536647) (lf 43433863536647)) (lf 129205167038635) (lf 981897982156300426) (lf 1657386792527724592)) (node (node (lf 117110136348821) (lf 138550143057966) (lf 117110136348821) (lf 117110136348821)) (lf 106114751783081) (lf 132506252353681) (lf 3195139)) (node (node (lf 8043618172539877081226) (lf 15369715802) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 12282380438) (lf 14698569883) (lf 3522875))) (node (node (node (lf 22541666230281) (lf 3506557) (lf 22541666230281) (lf 22541666230281)) (lf 1876137) (lf 11953940565911115726914) (lf 1908841)) (node (node (lf 7600842271574514024582) (lf 10603749406) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 4094009357) (lf 15906480331) (lf 7718199347)) (node (node (lf 84023517546404981246148614) (lf 113262180548666) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 8855301943827497320592) (lf 5973385299) (lf 3293455)) (node (node (lf 8117414155484147122316) (lf 16913309820) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1414162721943142426) (lf 123709890978005) (lf 3211591))) (node (node (node (lf 9597722763) (lf 9664503824) (lf 9597722763) (lf 9597722763)) (lf 12282355879) (lf 1646665) (lf 130307900334283)) (node (node (lf 6493974569610265067656) (lf 12483584058) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26941189349391) (lf 13893198023) (lf 139104664576181)) (node (node (lf 17044376608787) (lf 15369502784) (lf 17044376608787) (lf 17044376608787)) (lf 133602945163411) (lf 16443416725) (lf 3440927)) (node (lf 18144022470681) (lf 68723570860077) (lf 9298167940976811344076) (lf 3359067))) (node (node (node (lf 95118293082253) (lf 704536) (lf 95118293082253) (lf 95118293082253)) (lf 15637749927) (lf 15638012041) (lf 132507057873069)) (node (node (lf 10134659219) (lf 16241680498) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 53331750395921) (lf 2072701)) (node (node (lf 87421711769747) (lf 13825253454) (lf 87421711769747) (lf 87421711769747)) (lf 12148170901) (lf 15101272277) (lf 3359023)) (node (lf 35736342700049) (lf 139100906021037) (lf 1585320401323098144) (lf 3342691))))) (node (node (node (node (node (lf 155655) (lf 3391851) (lf 155655) (lf 155655)) (lf 106113677910173) (lf 139101174472877) (lf 15101305041)) (node (node (lf 918828891648401546) (lf 15704342552) (lf 918828891648401546) (lf 918828891648401546)) (lf 32438747504683) (lf 50033081278475) (lf 139104396091565)) (node (node (lf 12013723795) (lf 105564793733166) (lf 12013723795) (lf 12013723795)) (lf 35737416622097) (lf 132505178595533) (lf 1711436585126035516)) (node (node (lf 102814874558603) (lf 138552290541646) (lf 102814874558603) (lf 102814874558603)) (lf 1098981675319574676) (lf 51133398278171) (lf 3162419))) (node (node (node (lf 9597689991) (lf 3342709) (lf 9597689991) (lf 9597689991)) (lf 1400995) (lf 106115489988768) (lf 958565)) (node (node (lf 113809185431691) (lf 15369207836) (lf 113809185431691) (lf 113809185431691)) (lf 129205167022219) (lf 5436448843) (lf 132506789224625)) (node (node (lf 47830433718291) (lf 12214517814) (lf 47830433718291) (lf 47830433718291)) (lf 132503030849681) (lf 50033618231379) (lf 3350935)) (node (node (lf 85837127663781805736280084) (lf 15033213024) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35737953558553) (lf 68725987057755) (lf 3440961))) (node (node (node (lf 109962438189190) (lf 86871082516496) (lf 109962438189190) (lf 109962438189190)) (lf 1368103) (lf 1876173) (lf 1908937)) (node (node (lf 82209907356971112272592904) (lf 10604027934) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 12684992683) (lf 15906611405) (lf 134156727894226)) (node (node (lf 100065692762246) (lf 15369453626) (lf 100065692762246) (lf 100065692762246)) (lf 32439284424723) (lf 6241820693) (lf 3277079)) (node (node (lf 1288047087694594062) (lf 138554572243056) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 103366643826858) (lf 121510733455517) (lf 3342667))) (node (node (node (lf 11476787339) (lf 138548129792016) (lf 11476787339) (lf 11476787339)) (lf 3288670247) (lf 7047159881) (lf 129758144512170)) (node (node (lf 7674638256168252833928) (lf 13825761358) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1360112928808026126) (lf 1712209) (lf 942167)) (node (node (lf 50029725442067) (lf 13825065027) (lf 50029725442067) (lf 50029725442067)) (lf 1482805) (lf 5839151127) (lf 3195173)) (node (lf 35736342749209) (lf 68723839311917) (lf 1843359) (lf 3539291)))) (node (node (node (node (lf 1335431) (lf 3539307) (lf 1335431) (lf 1335431)) (lf 123705863938193) (lf 7084401006900703232156) (lf 15101206689)) (node (node (lf 43432789811215) (lf 86871887822876) (lf 43432789811215) (lf 43432789811215)) (lf 58827026554891) (lf 129206509478091) (lf 9298240007368016167084)) (node (node (lf 14161436819) (lf 119858445107246) (lf 14161436819) (lf 14161436819)) (lf 62126769446957) (lf 132505178595473) (lf 139104597409980)) (node (node (lf 102815008776331) (lf 1876054) (lf 102815008776331) (lf 102815008776331)) (lf 3825655831) (lf 1558296054712582170) (lf 3424567))) (node (node (node (lf 11208351879) (lf 3342711) (lf 11208351879) (lf 11208351879)) (lf 434217) (lf 12953452704) (lf 2007269)) (node (node (lf 96217938927759) (lf 138548935098396) (lf 96217938927759) (lf 96217938927759)) (lf 8633913991695749628042) (lf 7315529805) (lf 132506990543024)) (node (node (lf 47830433718279) (lf 15369420854) (lf 47830433718279) (lf 47830433718279)) (lf 106114751733905) (lf 63228026183699) (lf 3547567)) (node (node (lf 121506840682651) (lf 133055940280416) (lf 121506840682651) (lf 121506840682651)) (lf 1531963) (lf 68725718605853) (lf 3547567))) (node (node (node (lf 2885787659) (lf 102264245534736) (lf 2885787659) (lf 2885787659)) (lf 100617059377319) (lf 47834058006599) (lf 15638012073)) (node (node (lf 88520417992845) (lf 133051511095326) (lf 88520417992845) (lf 88520417992845)) (lf 11879686285) (lf 1695823) (lf 133605831098546)) (node (node (lf 48932092846103) (lf 138550948364346) (lf 48932092846103) (lf 48932092846103)) (lf 100617462112403) (lf 16443416787) (lf 3277083)) (node (lf 10805829783) (lf 1548349) (lf 139103322218709) (lf 3490127))) (node (node (node (lf 13624500363) (lf 1335320) (lf 13624500363) (lf 13624500363)) (lf 3288670217) (lf 15638012103) (lf 1941613)) (node (node (lf 3422724115) (lf 14631067738) (lf 3422724115) (lf 3422724115)) (lf 96218744414351) (lf 53331750412361) (lf 16443580633)) (node (node (lf 50029859659795) (lf 15704342595) (lf 50029859659795) (lf 50029859659795)) (lf 7852171315) (lf 53332287348821) (lf 3326245)) (node (lf 53330676293663) (lf 106115557187765) (lf 123159933730974) (lf 3408225)))) (node (node (node (node (lf 89070240874630) (lf 3375473) (lf 89070240874630) (lf 89070240874630)) (lf 1008911880453079196) (lf 1581121) (lf 1859683)) (node (node (lf 43433863536651) (lf 102265050841116) (lf 43433863536651) (lf 43433863536651)) (lf 96218878664843) (lf 129206509461643) (lf 1974385)) (node (node (lf 46731190542357) (lf 128654538260526) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783085) (lf 132506252353737) (lf 1139544861982818492)) (node (node (lf 8043492070650799079562) (lf 16912449622) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 11437233557518980268054) (lf 14832853147) (lf 3391803))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (lf 1482915) (lf 811075) (lf 15571108006)) (node (node (lf 96217938911367) (lf 100066161770526) (lf 96217938911367) (lf 96217938911367)) (lf 3020251149) (lf 7315496973) (lf 7852679251)) (node (node (lf 30238650327047) (lf 138550679928886) (lf 30238650327047) (lf 30238650327047)) (lf 7084346957107568115856) (lf 133605361344659) (lf 3293453)) (node (node (lf 8117288054694580748428) (lf 16241279077) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1414163272303001642) (lf 53332555702301) (lf 3260741))) (node (node (node (lf 2885902347) (lf 9664380944) (lf 2885902347) (lf 2885902347)) (lf 12282306727) (lf 13490512007) (lf 1630362445917470762)) (node (node (lf 114910844559501) (lf 12214255651) (lf 114910844559501) (lf 114910844559501)) (lf 15906218125) (lf 1504246261309030414) (lf 16443662549)) (node (node (lf 84628054252200188107210760) (lf 119859653066816) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 133602810945683) (lf 14564368533) (lf 3522845)) (node (lf 10671546511) (lf 68723839311931) (lf 139103322218653) (lf 3424599))) (node (node (node (lf 9887797121271134789642) (lf 12885426200) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 7046766601) (lf 14027399305) (lf 110016824868412175078228012)) (node (node (lf 3422773267) (lf 16107044899) (lf 3422773267) (lf 3422773267)) (lf 96768768688270) (lf 53331750412305) (lf 16376463576)) (node (node (lf 50031738707987) (lf 13825130574) (lf 50031738707987) (lf 50031738707987)) (lf 4094074901) (lf 48934106505241) (lf 3162411)) (node (lf 35736342732817) (lf 103916399665309) (lf 53332555735073) (lf 3539297)))) (node (node (node (node (lf 2617368583) (lf 3506545) (lf 2617368583) (lf 2617368583)) (lf 352291) (lf 1441187618913452064) (lf 1876069)) (node (node (lf 43433863667727) (lf 10469687324) (lf 43433863667727) (lf 43433863667727)) (lf 129204227498123) (lf 1053955576194228362) (lf 1657386792259289136)) (node (node (lf 116558702747794) (lf 102266795671606) (lf 116558702747794) (lf 116558702747794)) (lf 97318524493969) (lf 8855446076609906966728) (lf 3227907)) (node (node (lf 1286173) (lf 128657491050586) (lf 1286173) (lf 1286173)) (lf 12282282134) (lf 990912328639266970) (lf 3277117))) (node (node (node (lf 40133852274697) (lf 3539325) (lf 40133852274697) (lf 40133852274697)) (lf 1482925) (lf 1679561) (lf 1621353596925313064)) (node (node (lf 1187857) (lf 113260301500446) (lf 1187857) (lf 1187857)) (lf 7315365933) (lf 13758980237) (lf 134706483716307)) (node (node (lf 100615985488019) (lf 12482953274) (lf 100615985488019) (lf 100615985488019)) (lf 8855301943827497287824) (lf 6241820755) (lf 3457297)) (node (node (lf 8117414157133615890572) (lf 131957099724906) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103916399648939) (lf 123709890977997) (lf 3293511))) (node (node (node (lf 10403029131) (lf 15369109520) (lf 10403029131) (lf 10403029131)) (lf 11745419399) (lf 7047028807) (lf 130307900334251)) (node (node (lf 7674566190327676371080) (lf 12885426211) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 26941189316623) (lf 113813078204559) (lf 16980549845)) (node (node (lf 17044376608779) (lf 128655746220096) (lf 17044376608779) (lf 17044376608779)) (lf 133603213598867) (lf 5973401683) (lf 3473695)) (node (lf 18144022470673) (lf 68723570860061) (lf 8265136760400524181660) (lf 3391835))) (node (node (node (lf 112710479126669) (lf 14630469656) (lf 112710479126669) (lf 112710479126669)) (lf 15637815465) (lf 8560262142083443769480) (lf 139104127639757)) (node (node (lf 10403094675) (lf 16912449571) (lf 10403094675) (lf 10403094675)) (lf 35737416622125) (lf 62128917192777) (lf 68726792364093)) (node (node (lf 87421711769739) (lf 15369617486) (lf 87421711769739) (lf 87421711769739)) (lf 16443154611) (lf 15101272265) (lf 3408175)) (node (lf 53328528744465) (lf 139100906021021) (lf 1585320401323032608) (lf 3211625))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3441003) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 106113677910161) (lf 139101174472861) (lf 15101304993)) (node (node (lf 918828892453707914) (lf 16107044888) (lf 918828892453707914) (lf 918828892453707914)) (lf 58827026571307) (lf 99739700883462732043010058) (lf 132507057627309)) (node (node (lf 14161207443) (lf 11677491246) (lf 14161207443) (lf 14161207443)) (lf 62126769446959) (lf 123709085573321) (lf 139104664527037)) (node (node (lf 120407060603019) (lf 14630469718) (lf 120407060603019) (lf 120407060603019)) (lf 1499191) (lf 50033349713947) (lf 3309875))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (lf 1466531) (lf 12953551024) (lf 1876195)) (node (node (lf 87420906365063) (lf 128653330300956) (lf 87420906365063) (lf 87420906365063)) (lf 6862972516324592599178) (lf 6241755211) (lf 132506990739664)) (node (node (lf 17044108140551) (lf 119858981978166) (lf 17044108140551) (lf 17044108140551)) (lf 106114751766673) (lf 47834460741651) (lf 3449251)) (node (node (lf 85837127663781805736280076) (lf 15369764960) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35737953542169) (lf 53332555816989) (lf 3473729))) (node (node (node (lf 109962438246537) (lf 10939924496) (lf 109962438246537) (lf 109962438246537)) (lf 30239724216359) (lf 1876181) (lf 1908905)) (node (node (lf 82209907429036952849072140) (lf 15369224222) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11611234445) (lf 14832738445) (lf 134156727894194)) (node (node (lf 100066162565254) (lf 128655343566906) (lf 100066162565254) (lf 100066162565254)) (lf 63225878470707) (lf 7852433429) (lf 3424537)) (node (node (lf 1288047087694561294) (lf 138554706460786) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 103366643826842) (lf 139103053766861) (lf 3359055))) (node (node (node (lf 13624270987) (lf 10469212184) (lf 13624270987) (lf 13624270987)) (lf 3825541159) (lf 7047028745) (lf 129758144315562)) (node (node (lf 1204243) (lf 704547) (lf 1204243) (lf 1204243)) (lf 97318524510375) (lf 53331750412365) (lf 942135)) (node (node (lf 32437539397643) (lf 704579) (lf 32437539397643) (lf 32437539397643)) (lf 3825639475) (lf 5839052823) (lf 3227941)) (node (lf 53328528793625) (lf 68723839311901) (lf 1794255) (lf 3244381)))) (node (node (node (node (lf 1204363) (lf 3244397) (lf 1204363) (lf 1204363)) (lf 123708011454621) (lf 9298023808194401697964) (lf 123709890961569)) (node (node (lf 43433863553039) (lf 10469269532) (lf 43433863553039) (lf 43433863553039)) (lf 90068884478223274941366282) (lf 129207314784459) (lf 8855504637150434525356)) (node (node (lf 1220629) (lf 123156980039726) (lf 1220629) (lf 1220629)) (lf 35737416572945) (lf 132506252353741) (lf 139104597278908)) (node (node (lf 120409073901723) (lf 15704342614) (lf 120409073901723) (lf 120409073901723)) (lf 3691405351) (lf 1558295504352788506) (lf 3522871))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (lf 10773348927599370633250) (lf 581699) (lf 15638225063)) (node (node (lf 113811198713999) (lf 10603487262) (lf 113811198713999) (lf 113811198713999)) (lf 1417261) (lf 5436448781) (lf 132506722107568)) (node (node (lf 47832447000599) (lf 128655075131446) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607913) (lf 102158438002440724053245970) (lf 3383707)) (node (node (lf 121508719763613) (lf 138553498501216) (lf 121508719763613) (lf 121508719763613)) (lf 33539064487979) (lf 68725987057749) (lf 3178821))) (node (node (node (lf 5033271307) (lf 105562780467216) (lf 5033271307) (lf 5033271307)) (lf 96218610196615) (lf 47834057990151) (lf 1925227)) (node (node (lf 97317584773263) (lf 138549069316126) (lf 97317584773263) (lf 97317584773263)) (lf 15906250925) (lf 44535523139599) (lf 2007157)) (node (node (lf 48932092846101) (lf 12885450816) (lf 48932092846101) (lf 48932092846101)) (lf 133602945179827) (lf 14295916693) (lf 3375389)) (node (lf 10805829775) (lf 35738222026805) (lf 123709890928797) (lf 3539279))) (node (node (node (lf 15944059559947) (lf 11677319192) (lf 15944059559947) (lf 15944059559947)) (lf 7046832169) (lf 13490512009) (lf 68727060930667)) (node (node (lf 5570207763) (lf 15033172003) (lf 5570207763) (lf 5570207763)) (lf 792729753094504590) (lf 62127843434569) (lf 16376463576)) (node (node (lf 32437673615371) (lf 16107044931) (lf 32437673615371) (lf 32437673615371)) (lf 4094107701) (lf 48934106603545) (lf 3162407)) (node (lf 18143888220177) (lf 106115557187757) (lf 1843297) (lf 3473761)))) (node (node (node (node (lf 1105927) (lf 3408241) (lf 1105927) (lf 1105927)) (lf 1008911880453079184) (lf 35738222010417) (lf 13060808269526108487714)) (node (node (lf 25840603750407) (lf 105563585773596) (lf 25840603750407) (lf 25840603750407)) (lf 129204361732267) (lf 129207314768011) (lf 1657386792527921232)) (node (node (lf 10182981059645284720658) (lf 131953073193006) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 97318524526737) (lf 123709085524113) (lf 3162371)) (node (node (lf 8043618172539944263826) (lf 123159932829786) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 100617327796375) (lf 121510733439179) (lf 3473723))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417385) (lf 630857) (lf 15570878630)) (node (node (lf 113811198697607) (lf 102265185058846) (lf 113811198697607) (lf 113811198697607)) (lf 4094042157) (lf 14027432139) (lf 64329148424243)) (node (node (lf 47830836371463) (lf 105565599039546) (lf 47830836371463) (lf 47830836371463)) (lf 8855301943827497320616) (lf 119860996235410) (lf 3326221)) (node (node (lf 8117414157133615939732) (lf 16242221170) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1414163272303001626) (lf 68725987057693) (lf 3293509))) (node (node (node (lf 5033385995) (lf 119856431841296) (lf 5033385995) (lf 5033385995)) (lf 11342766215) (lf 13893165191) (lf 1630362445917274154)) (node (node (lf 114910844559497) (lf 12215148598) (lf 114910844559497) (lf 114910844559497)) (lf 8707709976289488486540) (lf 1504245711217672206) (lf 16443662517)) (node (node (lf 84628054252200188107194376) (lf 123158187999296) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 102816619585683) (lf 16443482325) (lf 3359007)) (node (lf 720663361889681550) (lf 33539064504349) (lf 139103053717661) (lf 3473751))) (node (node (node (lf 86321394720907) (lf 548888) (lf 86321394720907) (lf 86321394720907)) (lf 11879653543) (lf 15638143177) (lf 139104396091627)) (node (node (lf 5570256915) (lf 16107462768) (lf 5570256915) (lf 5570256915)) (lf 96768768655502) (lf 62127843434513) (lf 1900760)) (node (node (lf 50031738707979) (lf 119860592590926) (lf 50031738707979) (lf 50031738707979)) (lf 7852236853) (lf 53332287332377) (lf 3244331)) (node (lf 53328528777233) (lf 139100906021045) (lf 53332287299617) (lf 3162467)))) (node (node (node (node (lf 4764852231) (lf 3539313) (lf 4764852231) (lf 4764852231)) (lf 417827) (lf 1441187618913386528) (lf 827491)) (node (node (lf 81605370651179753903570950) (lf 119857237147676) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 102816082649227) (lf 1053962173263995018) (lf 132507057856721)) (node (node (lf 116560313360530) (lf 105565330604086) (lf 116560313360530) (lf 116560313360530)) (lf 132503030849705) (lf 8265082710607389065360) (lf 3260675)) (node (node (lf 51131384569883) (lf 131956025983066) (lf 51131384569883) (lf 51131384569883)) (lf 100617260679318) (lf 1810525) (lf 3350935))) (node (node (node (lf 9740205152083120300038) (lf 3383707) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1876141) (lf 1745097) (lf 1974505)) (node (node (lf 26940249612303) (lf 10603905054) (lf 26940249612303) (lf 26940249612303)) (lf 7315234829) (lf 14832771277) (lf 134706483716275)) (node (node (lf 100615985488007) (lf 119859250413626) (lf 100615985488007) (lf 100615985488007)) (lf 8855301943827363070096) (lf 7852433491) (lf 3490065)) (node (node (lf 1302559) (lf 133056611369066) (lf 1302559) (lf 1302559)) (lf 103916399583387) (lf 139103322218715) (lf 3162443))) (node (node (node (lf 11476770955) (lf 128652524994576) (lf 11476770955) (lf 11476770955)) (lf 12282290311) (lf 4899528713) (lf 130307900137643)) (node (node (lf 7674638247921714299016) (lf 12886237248) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1360113478899417126) (lf 13893197967) (lf 16980549813)) (node (node (lf 32437673631771) (lf 131954281152576) (lf 32437673631771) (lf 32437673631771)) (lf 6863008549520194945170) (lf 5973401671) (lf 3490079)) (node (lf 35736342749213) (lf 35738221977629) (lf 9298154428528259072156) (lf 3440987))) (node (node (node (lf 112711552868493) (lf 15033171992) (lf 112711552868493) (lf 112711552868493)) (lf 15637749897) (lf 1663051) (lf 139104127639725)) (node (node (lf 12013707411) (lf 16912769148) (lf 12013707411) (lf 12013707411)) (lf 62125695688749) (lf 53331750363153) (lf 1711436585663037532)) (node (node (lf 102815008792731) (lf 128656685744206) (lf 102815008792731) (lf 102815008792731)) (lf 12685058197) (lf 123159866671304) (lf 3457327)) (node (lf 53330676293657) (lf 106115557138589) (lf 1585320401054597152) (lf 3309929))))) (node (node (node (node (node (lf 1138823) (lf 3457387) (lf 1138823) (lf 1138823)) (lf 123708011454623) (lf 139100905971869) (lf 15101272273)) (node (node (lf 1171471) (lf 16241279000) (lf 1171471) (lf 1171471)) (lf 58827831877675) (lf 99740291179273090748661770) (lf 139104127393965)) (node (node (lf 12013756563) (lf 113261375242286) (lf 12013756563) (lf 12013756563)) (lf 62125695688721) (lf 132505178595529) (lf 139104664395965)) (node (node (lf 120409073885339) (lf 15033172054) (lf 120409073885339) (lf 120409073885339)) (lf 3825655859) (lf 1558296054712647754) (lf 3326259))) (node (node (node (lf 11208302727) (lf 3277175) (lf 11208302727) (lf 11208302727)) (lf 1859747) (lf 12953551008) (lf 1908965)) (node (node (lf 96216999387271) (lf 131951865233436) (lf 96216999387271) (lf 96216999387271)) (lf 8633859947400709554314) (lf 7315497035) (lf 132506990739632)) (node (node (lf 30238650343447) (lf 123157516910646) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607917) (lf 63228026216531) (lf 3482023)) (node (node (lf 88521223397525) (lf 128657893703776) (lf 88521223397525) (lf 88521223397525)) (lf 35737953443865) (lf 68725718605909) (lf 3506497))) (node (node (node (lf 1138699) (lf 95667175669776) (lf 1138699) (lf 1138699)) (lf 30239724199943) (lf 125358554317000) (lf 16175145161)) (node (node (lf 82209907429036952849072136) (lf 128653464518686) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906218155) (lf 15906480269) (lf 134156727763122)) (node (node (lf 48929945346069) (lf 131953878499386) (lf 48929945346069) (lf 48929945346069)) (lf 92487031301390908245950482) (lf 14564368595) (lf 3522841)) (node (lf 1288046537603203086) (lf 103366643761306) (lf 121510733389981) (lf 3408207))) (node (node (node (lf 11476885643) (lf 10603446296) (lf 11476885643) (lf 11476885643)) (lf 7046766631) (lf 14027399367) (lf 1062978719843958954)) (node (node (lf 1543675923) (lf 1335382) (lf 1543675923) (lf 1543675923)) (lf 97318524510351) (lf 62127843434573) (lf 712759)) (node (node (lf 50031738724379) (lf 14630469699) (lf 50031738724379) (lf 50031738724379)) (lf 4094074931) (lf 12617969311018801217558) (lf 3260709)) (node (lf 35736342749201) (lf 95509714816837451367415836) (lf 1794207) (lf 3318163)))) (node (node (node (node (lf 1335435) (lf 3342701) (lf 1335435) (lf 1335435)) (lf 123708011454609) (lf 9298010295745849426076) (lf 123709890896033)) (node (node (lf 25840603750411) (lf 95667980976156) (lf 25840603750411) (lf 25840603750411)) (lf 90068884532266470469812234) (lf 129206375243915) (lf 9298226494919463764140)) (node (node (lf 15944596496403) (lf 11677769774) (lf 15944596496403) (lf 15944596496403)) (lf 62126769446953) (lf 123709085556881) (lf 139104060407996)) (node (node (lf 120409073868947) (lf 16107044950) (lf 120409073868947) (lf 120409073868947)) (lf 3691405335) (lf 14832853203) (lf 3178809))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (lf 1384611) (lf 614467) (lf 15637995687)) (node (node (lf 96217938911371) (lf 10940039198) (lf 96217938911371) (lf 96217938911371)) (lf 3288703019) (lf 7315628109) (lf 1990771)) (node (node (lf 30238650327059) (lf 131953610063926) (lf 30238650327059) (lf 30238650327059)) (lf 132503030800529) (lf 133605361361107) (lf 3178761)) (node (node (lf 121508719730829) (lf 16107044965) (lf 121508719730829) (lf 121508719730829)) (lf 33539064487963) (lf 53332555767837) (lf 3195205))) (node (node (node (lf 1812062219) (lf 9664225296) (lf 1812062219) (lf 1812062219)) (lf 11745435815) (lf 12027628456416746422278) (lf 59930564976683)) (node (node (lf 97316510998665) (lf 11677319203) (lf 97316510998665) (lf 97316510998665)) (lf 12684992653) (lf 1504246261309063238) (lf 13724904574675183108148)) (node (node (lf 48932092911641) (lf 113262583201856) (lf 48932092911641) (lf 48932092911641)) (lf 102816485367955) (lf 14832836821) (lf 3391773)) (node (lf 10671579287) (lf 35738222026797) (lf 139103322218701) (lf 3162451))) (node (node (node (lf 42333143965709) (lf 12214255640) (lf 42333143965709) (lf 42333143965709)) (lf 3825541129) (lf 14564335817) (lf 62129722712141)) (node (node (lf 1812127763) (lf 15033720928) (lf 1812127763) (lf 1812127763)) (lf 96768768688294) (lf 44535523123217) (lf 1999080)) (node (node (lf 50029859659787) (lf 16241279043) (lf 50029859659787) (lf 50029859659787)) (lf 3825639445) (lf 53332287348809) (lf 3211559)) (node (lf 35736342732825) (lf 106115557187741) (lf 53332555800657) (lf 3490145)))) (node (node (node (node (lf 1006706695) (lf 3457393) (lf 1006706695) (lf 1006706695)) (lf 1008911880453062800) (lf 11806208974138999439392) (lf 16309379299)) (node (node (lf 43432789794823) (lf 10469531676) (lf 43432789794823) (lf 43432789794823)) (lf 102815948431499) (lf 1053962173398221003) (lf 1657386792527921200)) (node (node (lf 99516339626131) (lf 133052584837166) (lf 99516339626131) (lf 99516339626131)) (lf 132503030849709) (lf 132505178546321) (lf 3187075)) (node (node (lf 8043618172539944263818) (lf 14630559834) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 12282380454) (lf 14698569931) (lf 3506491))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (lf 1482921) (lf 696393) (lf 15168225446)) (node (node (lf 7600770206283894702214) (lf 105563719991326) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 3288702989) (lf 14832738507) (lf 7718330419)) (node (node (lf 47832447049751) (lf 12482797626) (lf 47832447049751) (lf 47832447049751)) (lf 8855234388183685070992) (lf 1744981) (lf 3244303)) (node (node (lf 8117414157133615939724) (lf 16912449637) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1414163272302936090) (lf 105181121531399715324264476) (lf 3342661))) (node (node (node (lf 5033517067) (lf 123154966773776) (lf 5033517067) (lf 5033517067)) (lf 100617059360903) (lf 113263121064070) (lf 1630361895557480490)) (node (node (lf 114910844690577) (lf 12482723875) (lf 114910844690577) (lf 114910844690577)) (lf 1433647) (lf 14027448523) (lf 139104664576213)) (node (node (lf 1269787) (lf 12885729344) (lf 1269787) (lf 1269787)) (lf 133603213631667) (lf 14832803989) (lf 3408159)) (node (lf 1318945) (lf 68723570860085) (lf 139103053652125) (lf 3539287))) (node (node (node (lf 95117487743115) (lf 13825064984) (lf 95117487743115) (lf 95117487743115)) (lf 11342766217) (lf 14564270217) (lf 132507057873101)) (node (node (lf 5570453523) (lf 16241279011) (lf 5570453523) (lf 5570453523)) (lf 96218677297294) (lf 62128917192781) (lf 16376463576)) (node (node (lf 85232590957988797898440714) (lf 123159127523406) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 12685058227) (lf 53332287234073) (lf 3375405)) (node (lf 53330676293661) (lf 103916399599773) (lf 1585320401323098192) (lf 3309923)))) (node (node (node (node (lf 2617434119) (lf 3277173) (lf 2617434119) (lf 2617434119)) (lf 811043) (lf 1441187618644951072) (lf 860261)) (node (node (lf 87420906365067) (lf 123155772080156) (lf 87420906365067) (lf 87420906365067)) (lf 129205167055019) (lf 1053962173398212746) (lf 132507057856689)) (node (node (lf 1237015) (lf 12214362166) (lf 1237015) (lf 1237015)) (lf 106114751783057) (lf 8855446076609772716176) (lf 3293443)) (node (node (lf 51131384569869) (lf 133055537627226) (lf 51131384569869) (lf 51131384569869)) (lf 35737953558581) (lf 53332555817045) (lf 3375425))) (node (node (node (lf 92918464454791) (lf 9663873040) (lf 92918464454791) (lf 92918464454791)) (lf 1876149) (lf 1876169) (lf 16175145161)) (node (node (lf 44532435656719) (lf 119857371365406) (lf 44532435656719) (lf 44532435656719)) (lf 90673421238059478307651596) (lf 15906513101) (lf 134706483585203)) (node (node (lf 86871553228934) (lf 123157785346106) (lf 86871553228934) (lf 86871553228934)) (lf 1466419) (lf 7852466261) (lf 3522833)) (node (node (lf 17044242358287) (lf 138554169589866) (lf 17044242358287) (lf 17044242358287)) (lf 102816351084699) (lf 123709890977949) (lf 3244363))) (node (node (node (lf 13624254603) (lf 131951059927056) (lf 13624254603) (lf 13624254603)) (lf 6715398561535624495238) (lf 5973352521) (lf 129207851638955)) (node (node (lf 7674638256168252850316) (lf 1335363) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1360113478899417102) (lf 13893165199) (lf 16443416757)) (node (node (lf 50029859676187) (lf 133053792796736) (lf 50029859676187) (lf 50029859676187)) (lf 8929043885775664726162) (lf 5973401623) (lf 3522847)) (node (lf 53328528793629) (lf 68723839311925) (lf 1843419) (lf 3473755))) (node (node (node (lf 112711552966797) (lf 827416) (lf 112711552966797) (lf 112711552966797)) (lf 1044931881915957384) (lf 50033081294923) (lf 130307900154029)) (node (node (lf 14161191059) (lf 100067235512366) (lf 14161191059) (lf 14161191059)) (lf 35737416622121) (lf 62128917192721) (lf 1711436585663037500)) (node (node (lf 102814874558611) (lf 131955220676686) (lf 102814874558611) (lf 102814874558611)) (lf 16443220149) (lf 1794139) (lf 3506479)) (node (lf 53330676293649) (lf 139101174472885) (lf 12986944727638820388896) (lf 3342697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x271e42b83071219 0x240a4e4c6210ce5 0x21324e5c3070622 0x272e4e58847060a) (w 0x111a4e6c4f1099d 0x22416f49cf88de 0x274e41e875493a3 0x275e0e089d58f3e)) (q (w 0x10724ecc83d0f3d 0x5c40e049db93aa 0x1ea639587a893bb 0x1d7420f87290f4d) (w 0x278630b863093bf 0x17f24f1c83d0ef1 0x274c3f449e583d6 0x27924f4c1c513cf))) (q (q (w 0x20f43c849eb93ce 0x1de24f6c7e90f23 0x12d44e749d993b2 0x27c641e881293df) (w 0x20324f9c72b0ebd 0x10e433987b1104a 0x1cf63f8873c8ce7 0xf1a4fac29f05ed)) (q (w 0x278c40949f78502 0x27ee182841e93f3 0x27f63be88190eb5 0xe624ffc3d1114d) (w 0x7ec2fe4a01823e 0x5c40e14a0389fe 0x281e14482de940b 0x215a504c8b1116a)))) (q (q (q (w 0x4a505c1eb03ce 0x1e0a506c22506b6 0xd1c3b08783905e 0xf4c20c4a0f845a) (w 0x284e01380429423 0x285617980650cc9 0x285e0f281270389 0x286616182c70e15)) (q (w 0x1a9250dc7910f3d 0x1df41704a1d8cea 0x28863ad8a1f8e4e 0x9643194a23838a) (w 0x289e36886c6944b 0x28a620e89d50389 0x28ae4b083ef1295 0x28ac20283fb1269))) (q (q (w 0x20d441b87ea9457 0x28be32386ec945b 0x20ca518c8e70025 0x1fc43f74a338e5a) (w 0x17ec51bc7a7146b 0x1f2251dc41d1473 0xcb421547c99032 0x1f2e3f887ca947b)) (q (w 0x1c943c54a3f8efe 0x1d5651987548e4b 0x1e823c5c9e70bf5 0x1f62519c835106e) (w 0x29063f487d9907a 0x1e4a521c7290f2d 0x291e3ab8a45906e 0x4a521ca430fc1))))) (q (q (q (q (w 0x1f6441948eb91d6 0x292e3f585fa9493 0x4a526c8fd0025 0x23bc00948dd91ba) (w 0x236646c801291df 0x8b43a088110ecd 0xb242074115822a 0x1eda3a0c4270856)) (q (w 0x293e3b584390e46 0x29462e785cb088d 0x100c38782cd0851 0x295612c82ee94a7) (w 0x1df252bca370839 0x287c3d2477d8e4e 0x1cb43bc82e0943f 0x65c00681948e5b))) (q (q (w 0x65e2808446832b 0x140622388f10025 0xed23bcc83d0f11 0x18ac3844789867e) (w 0x20b43e948f18c52 0x1f4641e87d08fa7 0x296634d872b1039 0x296e4a886e71239)) (q (w 0x297645986e71179 0x1e0246ac8d50025 0xc4c2144a5f8e56 0x298e373893294c3) (w 0x111a532c2590739 0x20dc41a45c58b8a 0x1ca6394875c906b 0x23023aec2790481)))) (q (q (q (w 0x90251dc8b71476 0x239c1204a678626 0x1eb421c48e79316 0x18a4315870a94d3) (w 0x26e447e824094d7 0x8b4391876a91fb 0x1dae03082f68e47 0x299a536c6d10de1)) (q (w 0xb041e14a678632 0x1d72537c3ed084a 0x1bc437a862b0daa 0x18ac362475d8442) (w 0xf0a539c62514e3 0x1fa253ac3c500ce 0xa7c3324a7793c6 0x29ee371895e94f3))) (q (q (w 0x1b8c4d54a7d92a2 0x1b9c4934a7f930e 0x1b12541c9871503 0x1a6c4424a858da2) (w 0x2a2630b8662950f 0x1f12545ca1f0839 0x2a3e3f48a8d907a 0x20dc3ed4a9189a6)) (q (w 0x2a5630b86ca9527 0x1bb254bc63d1385 0x1f243ad4a998da2 0x263a54ec4d31537) (w 0xc9c2144a9f8c7a 0x88411283969543 0x2a9654e81c49547 0x299c553c377072d)))))) (q (q (q (q (q (w 0x18d2533caa304b2 0x96417b4aa384b2 0xf4c1e888aa9553 0x22a41e889489557) (w 0x277e4ef81c4955b 0x1dae14e876b078d 0x4a557c8d10025 0xa7417948e391c6)) (q (w 0xfac1a483c29563 0x189c31586ee9567 0x11bc23a86ac956b 0x2ae63938816956f) (w 0x227c4d685ab1329 0xb0c16886649577 0x18a425f8690957b 0x10f4220851e957f))) (q (q (w 0x20f641e88008a3f 0xf6c560c289076d 0x2b16181841e9587 0x36250fca1f083d) (w 0x2002563c05d00c6 0x20f4419480193e2 0x1a3e314868e9593 0x1c52565c1fd10f1)) (q (w 0x143b08acd905e 0xa141458acf845a 0x2b4e1d1887895a3 0x2b5616f89d90839) (w 0x1c5638b87150009 0x1bfa38bc8351029 0xb041544ad78d9a 0x2b6e41b877a95b3)))) (q (q (q (w 0x286c1db4add8f26 0x2b7e1e589f69437 0x1e62283c507088d 0x19ac381472b8e56) (w 0x2b863c888328f33 0x2b8e03380690cd1 0x1472572c66b0cc5 0x2b9e35386ab08e2)) (q (w 0x2ba603180650cd1 0x1e923e2c9f10f89 0x1c22393c8170e4e 0x17042e248178cea) (w 0x171640c88068b83 0x27c616182c905e5 0xed2575c27505e5 0xa2432a4aed868a))) (q (q (w 0x2bc641b880295df 0x1a92579c66b0e1d 0x27e416f4af58c7e 0x200e56d880293f3) (w 0x1f3e3d6882f0f9d 0x12143d6882f0f79 0x1b6c38647bd8872 0x11b4235827e95b7)) (q (w 0x2be6356895c95ef 0x2bee48a830310bd 0x2bea57ec2d7060a 0x19b43814afb9396) (w 0x2c06336869895ff 0x22522ddc5bb088d 0xb242054b0387b6 0x2c1e2bd8446960b))))) (q (q (q (q (w 0x111a584c469088d 0x16e42dd4b0b8a92 0xcec11a83388b73 0x18e436686ec8673) (w 0x16ee31c86f48677 0xbda586c27b0de9 0x14140cb4b0f8542 0x141652c8780832f)) (q (w 0x1eb23c0c86b0025 0x21ae21c8005159a 0x29661a08343159d 0x111a117c22f0025) (w 0x184c36245138a26 0x2c461ab839c959b 0xf22589c6390ddd 0xfb41e34b1586ae))) (q (q (w 0x293e527822c962f 0x2c6621582c9084d 0x226a58dc5510e11 0x111a58ec98502ce) (w 0x115a020c2390082 0x295c2fc4b1f88d2 0x2c8e27f85fc9643 0xe62592c7f11035)) (q (w 0x15543614b2786ae 0x2cae2b885f89653 0x2cb647f80891091 0x2cbe25e84c501b9) (w 0x704598c9e70bf1 0x2cd609481c09667 0xe6259bc3570d95 0x20dc3ab4b398696)))) (q (q (q (w 0x2cf652381c29677 0x2cfe23884670c69 0x57459a8a47076d 0x2d0e16887089683) (w 0x1a9a5a2c3e50835 0x19b43284b47865a 0x2d2e31e86ac9693 0x1f6a5a6c55f0bf1)) (q (w 0x162c4ee87db9676 0x148c4354b3b82e2 0x15e458345298a52 0x144e2868512960f) (w 0x2d3e240815f0b15 0x201e40388190fbd 0x2d4624086570b0e 0x93c00982930481))) (q (q (w 0x1a142234b5384b6 0xf0a5aacab70d4e 0x17f25abc37b06fe 0x2d6e0e18b5993ce) (w 0x7025aec08b09e6 0x76c4324b5f82ba 0x8c0214b61907e 0x162a011c0e301be)) (q (w 0x2bac17b4b638b46 0x162452085f895d7 0x2d9e59a886c96cb 0x121c390879d0f85) (w 0x2c943f74b69800a 0x2c961ab86c48fdf 0x133a5b5c1e510d9 0x2dbe2fe8b6d951e))))))) (q (q (q (q (q (q (w 0x7025b8c3cb078d 0x13c434a4b7396b2 0x94c320863296eb 0x2de6195842a96ef) (w 0x1b0a5bdc405084d 0xfec4474b7d8da6 0x1ede3db843896ff 0xe5a5c0c61716f9)) (q (w 0x28cc3814b838d7a 0x2e1e04381c4970b 0x1bf25c4c4e30bf5 0x15c44364b8b945a) (w 0x2e3e1518a0c971b 0x2e461ae800d0549 0x2d125c9c9e70381 0x1e325cac7f30f52))) (q (q (w 0x2e542fc478d8f56 0x2e5e1ed83b4972b 0x2e6634a87ef0bed 0xf6c5cdc3c31201) (w 0xcb42124b9d8796 0x2e862b486f4973f 0x75c17c80df108d 0x2dca05ec087017a)) (q (w 0xc41cd4ba382e2 0x13c434c4ba58066 0x2ea62b485f8974f 0xcc1298b8f1721) (w 0x90432286310c66 0x1b0c365866906f6 0x111c25c867f0c2e 0x2e4648888d11702)))) (q (q (q (w 0x2e6a5d5ca410bf5 0x1eb25cdc3cb07a6 0x1eb621c87f5105e 0xe725d6c1050731) (w 0x1bd25d7c6370062 0x19fc1204bb18c8a 0x1bc42a586d5088e 0xa943344bb39762)) (q (w 0x14d425c867f001a 0x4145934bb5888e 0x2ed630b8535176a 0x23fc5da85471765) (w 0x18ca5d9c9090dce 0x1b125dac64504a6 0x9045dbc6d5069a 0x1b9c33f88ff176a))) (q (q (w 0x23442978909088e 0x2ecc30b8b911222 0x2e4646889111722 0x14d23d8c7b10871) (w 0x115a5d9c6c50216 0x18c45dcc6330066 0x18da5dec6391777 0x18f43764bbf88aa)) (q (w 0x2f0e36887089783 0x2f16140847d0cc9 0x211a5e3c1710771 0xd343634bc98416) (w 0x5c42c54bcb8daa 0x13d45e48610979b 0x1ed421c4bc989c6 0x2f3e28886aa8f6b))))) (q (q (q (q (w 0x1eac08f875f0389 0x2f4654785fa8ebf 0x13cc0f4808b09a2 0x57c5bf890097a7) (w 0x1f3c21c4b7f82e2 0x2a4654885fc8f9f 0x7a44818331108d 0x1fc43f04bd583d6)) (q (w 0x198403584988fc3 0x1c2448c4bd78cc6 0xf125ecc59d0b46 0x1c225edc17d07de) (w 0xb0c1524bdd94a2 0x1d5c5b34bdf8776 0x5c41dc8793106e 0x184414c81d71202))) (q (q (w 0x22c432286eb0482 0x242c2f189091776 0x123425b848b096a 0xa044888b7d088e) (w 0x1984361837b067e 0x2e4454486170d96 0x2b84380479391a2 0x240c1e983b316cf)) (q (w 0xb0414c84251202 0x244446886450482 0xdec19f86cd0502 0x1c3c48c85a31776) (w 0x1b2c0358bdf0d86 0x1e4c48688d11512 0x1234485848b096e 0x19844888b81088e)))) (q (q (q (w 0x1a923c9cb910c2e 0x22c0e148d18c7a 0x2f7e22484d29703 0xe5a5f0c3a3083d) (w 0x70a5f1c399005e 0x284a54ec08b153a 0x8941b04a1384ee 0x97e110825e86c3)) (q (w 0x1862370c62b0dc1 0x8941af4619844e 0xa9611182a486bf 0xa9a154c2230551) (w 0x8941ae42a78446 0xaae11182aa86bb 0x1a42346c6290d19 0x18a434446918c52))) (q (q (w 0x1a2e314868a8d13 0x2b6257dc41315f5 0x86c1464ad98446 0x12262178488851b) (w 0x1212243c42f090d 0x86c1474485885e 0x18ee30f863a851f 0xd1a367c6230d9d)) (q (w 0x10c42964347843a 0x86610c82488a5b 0x1852124c42d089d 0x2bc587421f843e) (w 0x185610e8a0e889f 0x2da2507c22316a5 0x86c5684b0f885e 0x14a6218852895a3)))))) (q (q (q (q (q (w 0x125a9c1e113b9 0x1c84002471f8e3e 0x1c6638c80048e43 0x1238dc71b0009) (w 0x1d8411640058e3a 0x1d863b1822c8e3b 0x8b23b1c7650459 0x1da411647658ece)) (q (w 0xafe3bb82be845b 0x10e23b3c7af0871 0x209c37444398f66 0x1dde41486e88ed3) (w 0x1d3a374c82b0dd1 0x20b43a2474f906e 0x1cee40c873a8e8b 0x1cfa3a8c7f10ea1))) (q (q (w 0x1eac3a3473f8f56 0x1d4e3d587528e8f 0x1db23d5c82f0fe9 0x20bc3b9476d905e) (w 0x1c6641887188ee7 0x1d9a3b0c8310ec1 0x209438d47679062 0x1d8e41287628e37)) (q (w 0x123d7c8250f61 0x20443b240059022 0x10e640884388ecb 0x1ce2399c7e70e65) (w 0x1f9c3dd47398fce 0x1ece3f387c08f63 0x1ed238fc7e70e3d 0x1e7439a47b58fce)))) (q (q (q (w 0x1e1e3ce87868e6b 0x4a390c79d0e41 0x8cc00942218442 0x89e11380128467) (w 0x4a111c2230025 0x8c40094225844a 0x1e7646f80128463 0x4a3ddc8af0025)) (q (w 0x23d400947c191f2 0x4e42280128fcf 0x902005c00b0481 0x44120400f801e) (w 0x1874219821e8023 0x9063128618843f 0x2d7230cc1d91681 0x9741ae47f183d2))) (q (q (w 0x9e41cc825e8feb 0x42c22b88118c6e 0x110429a8009020a 0x17842ef8bbb0932) (w 0x185c544866100d6 0x1f1a40ccb910f26 0x29141da48259526 0x20a60b38b96904f)) (q (w 0x20ae007800b0449 0x293a416c3d10835 0x19c153482f88be 0xf1416182a69063) (w 0x3408488378792 0x22be3ed81c2908b 0x237e1a3871f0f09 0x1d5a47ac2430735))))) (q (q (q (q (w 0x15245944827904e 0x1b142a586ca91f3 0x17445a7888e9653 0x22c42f089070b3a) (w 0x2d062ef890b0bc6 0x13545aeca9b0385 0x1ab4166868e96d3 0x1f6c2c64b978d4a)) (q (w 0x1c34168868c97cb 0x2fa60be83c497cf 0x162a5f5c3e30e45 0x16ac0b387031492) (w 0x1b4c5e04bed87b6 0xf4c393841c97df 0x111c36986f097e3 0x16ac5a74bf39222))) (q (q (w 0x24445838bf297eb 0x2e165c2841c97e7 0xa0447f83571739 0x240432a86e70e06) (w 0x1f645f685c51066 0x2d044478b9d8fbe 0x1204484859d0ba2 0x2d3a5a0c5e1120e)) (q (w 0x2d3e24085ab173a 0x2d2434a86131779 0x1f1c5468af11026 0x82c3084b9d8cda) (w 0x134404588470a1e 0x2d3c4478bc9173a 0x24245f9866d1682 0x241c24085e31162)))) (q (q (q (w 0x2d0640c89130bc2 0x23425cec1050a69 0x2ef64848b4f0cd6 0x24545e4c63d0de9) (w 0x184c5a44b419682 0x87c39087f897ef 0x2fee38b86fe97f3 0x6da403c8070b19)) (q (w 0x14a25fec3cb02ae 0x1a64048809709da 0x1f8440a81c70b1a 0x202c4048af113e6) (w 0x4429a86c297ff 0x184c5dd8bb50dd6 0x1b9c47f8bff1692 0xfbc1fe890102e2))) (q (q (w 0x10ac21382f90592 0x1284467890f1222 0x223c24086090afe 0x244c48a866d169e) (w 0x1784483886d0252 0x2d0440c8bf30882 0x2ffe2f188b11212 0x37c600c2f90839)) (q (w 0xf1442383cb00f6 0x7140ab80870116 0x4a43d489f3166a 0x1bac3624c0383c6) (w 0x202c5a486131776 0x241c48483571806 0x301613486149807 0x106c07b836b050e)))))))) (q (q (q (q (q (q (q (w 0xedc2c686ff083a 0x2a4c41a879f076a 0x27743ab89d3148a 0x300c480817107a6) (w 0x240c0f186e711fe 0x223c436812917fe 0x241c4588481169e 0x178c30386091212)) (q (w 0x243c48a866d0bc2 0x20644898bf30d5e 0x2cf41db42879682 0x440058aae967b) (w 0x14843634b4f801e 0x300e4f981c497ff 0x19440f0808b1016 0x19ac30988470252))) (q (q (w 0x1a945dd833110da 0x1204484863d1696 0x2fcc28685e1120e 0x244c14385e31162) (w 0x90c31a4c079032 0x10745fe8b349813 0x194440587a913e6 0x19ac263861303c6)) (q (w 0x1a945dd82f910da 0x301c481863d1696 0x22c42408bbd111e 0x18243008909120e) (w 0xa1c28685e10bc6 0x20644898bf31682 0x13d45ae84d0850f 0x57c59a4b418116)))) (q (q (q (w 0x194419f8acc96bb 0x1d5c5228af1076a 0x240444781d9166a 0x2b361e583f1080a) (w 0x107432282f90045 0x274c423879f0dde 0x240c0f18b351682 0x1204484886d159a)) (q (w 0x206448985e1120e 0xf2c25f84c70cd6 0x22c4368870d16fe 0x2f0c34089150bc6) (w 0xa1c48c8bf30b9e 0x2b3630486f09033 0xa1c48c86d11032 0xd6409d8398850f))) (q (q (w 0x2ef631683969033 0xcfc1cc4bf38dde 0x19ac17c8b8497fb 0x2e1631e86a50d5a) (w 0x301e1cb825d155d 0x242a605c25d0735 0x2fba143c2870bbe 0x20942c34c0d8af2)) (q (w 0x245c3718908981f 0x304e3ed85889823 0x1c0441486b50b11 0x1a543e284ce8d6b) (w 0x305e1fd870c982b 0x306633482c70d21 0x306e384866b0d29 0x280260ec02b0441))))) (q (q (q (q (w 0xb2419b4c1f867e 0x1a52610c42b084e 0x2d9c4144c238cda 0x1ace2d586b90d66) (w 0x7025b3c6db0de1 0x2f9c3844c2582ae 0x2eea613c6db17cf 0x59c35a4c298c7a)) (q (w 0x1c9c34d46b58b56 0x16ac2c44c2b883e 0xdfc3874c2d82be 0x6dc07d811c985f) (w 0x24445a74c318376 0x30ce0fb8b20969f 0x161a296c7cf0a59 0x175c22347cf8902))) (q (q (w 0x30de3878c358baa 0x1484330847d0b0d 0x2a2261cc7930c2e 0x153c58d4c3b8502) (w 0x30f60fe841a9637 0x162261fc66d0df9 0x9043184c418a42 0x11ac23386a49887)) (q (w 0x1aac23886a6988b 0x312619886ac988f 0x13c00e80f517f1 0x13442c585870ca2) (w 0x2a343ec883d099e 0x7624085f70fd2 0x19824fbc9f71201 0x12942674bf98c2e)))) (q (q (q (w 0x14bc3c94c4b8952 0x10a2626c911088e 0xcac5a74c4f8412 0x294c213842b07fe) (w 0x7dc0fa8903108e 0x12343304a5383ae 0x12ec06d4c518cee 0x315639187fe98a7)) (q (w 0x17e2626c48d1899 0x11f42684c57945a 0x1a4262dc08718b3 0x19a45c882c70876) (w 0x18da62ec61717f2 0xd64557825d08a6 0x11ac3194c5f8c2e 0x8d412f4c618c6e))) (q (q (w 0x31961f883c698c7 0x2f5a633c3d11865 0x31a630b8bf9096e 0x28723c5c78b0381) (w 0xf1a635c46f08ea 0x3429a4c6d8306 0x42c4224c6f8932 0x198414c8690908b)) (q (w 0xa641e34c718cd2 0x2e5a63ac3ed18e7 0x30b263bc43b0c7e 0xd5c1cb4c799526) (w 0x31f654d84d098f7 0x111a609cc130381 0x1bba63fc5c70b86 0x20d43808c818d9a)))))) (q (q (q (q (q (w 0x2e1427185fb0fd6 0x1d8c3ba828c970b 0x2e1631e8b849907 0x1f1626887c50d31) (w 0x18cc318803304bd 0x321e09e8c0a990b 0x1982644c5690de1 0x191c2234c8b8cee)) (q (w 0x323e3218630991b 0x32462d6856b0bed 0x324e31884691775 0x55c0f2812916e5) (w 0x15a42a3859b10da 0x153c25e89ce992b 0x325e32386f4939f 0x106a64cc6770d49))) (q (q (w 0xf4c20e4c9b87a6 0x327e31e8c92993b 0x306e31c86eb1835 0x1dc2650c6dd0ddd) (w 0xfe43874ca38e3e 0xfd43864ca58cfa 0xcec34a4ca78dba 0x20d43f68ab90dfa)) (q (w 0xd241e2433b8fd6 0xdfc3704ca987e6 0x32b6204870e9957 0x192437a4caf8cfa) (w 0x32ce52185889963 0x2d3a5f8cbf10d35 0x2c8265ac4070812 0xc458f4cb787a6)))) (q (q (q (w 0x32662898c989973 0x2a4c27887eb0bed 0x2e4431e8c39122a 0x11d42b485a31977) (w 0x242c2468bf8997b 0x2e442a38447197a 0x32f648884750f26 0x32f465fc6171925)) (q (w 0x17ea65ecc110996 0x1fac268869b017a 0x12ec25a87c91572 0x11f45eb87df1526) (w 0x31745c88c3909e2 0x185c31e8643122a 0x24642d1857f0996 0x138c35540bd8c72))) (q (q (w 0x330e36a86f09983 0xf0a05ec0bd1821 0x3212662c3570532 0x2f437a4cc79762) (w 0x317205ec919197a 0x1bd431e8643189a 0x246465e80bd1216 0x32ea05ecc11121a)) (q (w 0x15a423a8b9117b2 0x2f6636884cb197e 0x190c5c88c691785 0x132c2bf8bd90dda) (w 0x2f0a5ecc6d1121a 0x24445c88c4d8b82 0x11a423a89e098d3 0x32f632186ec9977))))) (q (q (q (q (w 0x2f644858c691976 0x2f660880bd0da2 0x2f66278866d1731 0x18e45ec863d1229) (w 0x168c2b4891318d3 0x13c4336801c997f 0xf4c5c2401d8b46 0x332e2378c769993)) (q (w 0x245437786d30afa 0x1abc4898569003a 0x304465f8905119e 0x7648680bd1232) (w 0x16943868cb5111d 0x15842c34cbf8b3a 0x2a343ec89cd199b 0x333e27885f70fd2))) (q (q (w 0x18f43228915197e 0x1b4448486ef19a3 0x24346088569003a 0x7605e89130902) (w 0x3052669c7ef0bf5 0x13c43368ccf0aba 0x120431c863d122a 0x303c4e64ccf8b46)) (q (w 0x333c37a4c0f8ab6 0x333e48989191212 0x334266ac66b0e15 0x1b443768909171a) (w 0x3044240801d199e 0x7605e8913121a 0x1fec36784370c75 0xad43b28761103e)))) (q (q (q (w 0x1c0c1368375086f 0x2ae441a86990dfa 0x2f642fb87ed0fd6 0x2f6635784f10cda) (w 0x2f62667c1270381 0x2e6c5904bd98ad2 0xc9c1608bd51206 0x94c5a78b5505f2)) (q (w 0x1af42f383971162 0x324c37786d30daa 0x243c4888bd9122a 0x23fc60884cb119e) (w 0x242448c8c690dce 0x244c2b4801d1216 0x2e625cdc90d017a 0x24545e184f10cd6))) (q (q (w 0x18e423a863d0b82 0x1b4437785691222 0x74485890d1736 0x32542be4b999822) (w 0x2d2423e85e71162 0x242448686c30c26 0x87a5cdc6eb08ea 0x2d2422587ad8f5a)) (q (w 0x15f25eac66d182a 0x20f45cd8bd98a8e 0x18e423a86951026 0x744858b990b3a) (w 0x19b448684f11822 0x15f25cdc0bd1226 0x126c2cd4c158876 0x4fc21d800d0302))))))) (q (q (q (q (q (q (w 0xe641cb825d0afa 0x179c64986bd192b 0x23fc26586ef0da6 0x16d444789090dce) (w 0x744858b990b3a 0x2e6c4868c11017a 0x1bbc35d8c9299a3 0x2e6c60884cb19a2)) (q (w 0x2e6e220857c8d77 0x179c64a4cd18876 0x23fc37786d30d7a 0x245431e8c930dce) (w 0x16d444789090d76 0x744858b990b3a 0x132c608890d017a 0x24546658bd91232))) (q (q (w 0x1aee05e89190d76 0x206c5298a350bf9 0x32d42788c1b111e 0x15a431e8645122a) (w 0x1aec368870d0dde 0x30444868b990b3a 0x294e5c68c688d77 0xe5c01886bd0c6d)) (q (w 0x2abc12e86f10736 0x16742cd81850302 0x16c44478bd508fa 0x24144878a530b6a) (w 0x204c41e8c110d5e 0x1a5440d8a351922 0x245427886390cda 0x61460341818c7a)))) (q (q (q (w 0x61408e81b8830b 0x1b3435f86ff0796 0x16d4447807f0de2 0x330c5298b4f0b3a) (w 0x14cc40a88350c8a 0x2444321852f088e 0x13c431c866d0d2a 0x30440c0863d122a)) (q (w 0x6061ab83c480ff 0x1fc37a41859202 0x246448486e711fe 0x242c35d8a6d1226) (w 0x243460880bd003a 0x1fe2788c22803b 0x2f636a83510d8d 0x1c2a35dc07901b1))) (q (q (w 0x1a045e149118d06 0x2ecc3614a53888e 0x743218286969f 0xfb42124b999822) (w 0x2f5623386309767 0xa1c2bd8b990de9 0x32f200ecc11003a 0xf6c35a42878da2)) (q (w 0x2e6633b84468d6b 0x111a02bc0570f79 0xb1c1524c078916 0x31a61318a4e9837) (w 0x111a648c67d0e15 0x1fbc34c4c27984e 0x322e2458c8a992b 0x1c8a65ac43d0bb5))))) (q (q (q (q (w 0x30e2187c30b061e 0xd9430a4b919722 0x1e4c62f86ca9873 0x124c48585870a42) (w 0x185c62e847d0922 0x111a3c9c6e711fe 0xbe434b4c5d8a62 0x317e37784250c72)) (q (w 0x1a5434c826d086d 0x2084367426d86ea 0xdd427b84378f6a 0x19b438186fd04da) (w 0x241448787931226 0x1abc00e8907119e 0x1fa43ec8919122a 0x1fac41a87ed1572))) (q (q (w 0xdd429f84369043 0x240a1bac7030dfa 0x1bac5a7453f970a 0x140e2818506997b) (w 0x19d46358b1b088d 0x335e10184288a0f 0xf225a3c641168d 0x1f6c0e34cd986b6)) (q (w 0x2c2e25b8b0a99b7 0x17e43f487d90f25 0x2e3400e89071212 0x27dc32947939212) (w 0x2d94309815702e2 0x208429b853d169e 0xf2c366826d09f6 0x2ae441a87030dfa)))) (q (q (q (w 0x1fa43f687eb107a 0x2424467890f0bf2 0x245433686af1216 0x1e4c4898b8d1232) (w 0x17942f488b11212 0x2e42136c01d120e 0x1fa43ec8bc91976 0x195a29bcb8d0bf2)) (q (w 0x2cdc1e486130502 0x24040ab858506ae 0x14842b189dd0382 0x1fa441e87f313e6) (w 0x14fa3c9c6e711fe 0xd5c1e283cb07de 0x55c0b8888f1202 0x23fc3c98b65185a))) (q (q (w 0x17e43f487d90dce 0x9b429b89131232 0x22c42f2890b1822 0x7448389090bd2) (w 0x15a45e44537921a 0x304413685370a7f 0x22c44868b6b121a 0x9b600e89070bd2)) (q (w 0x1b0c5a7854716cd 0x61229bc6d10c2e 0x23fc0ab8b7f02e2 0x17e43c986e716ca) (w 0x9b429b8c10830b 0x14de00e89070bca 0x14dc5c681851225 0x22c4484890d1822)))))) (q (q (q (q (q (w 0x241c2f2890b0bd2 0x22c45b5826d003a 0x243400e89070bd2 0x9b63f785fc830b) (w 0x27cc5c345378d2a 0x208612e8bbe8f27 0x223e12e84550c69 0x24642d185e51215)) (q (w 0x744838185121a 0x24062288c8e919f 0x1bba487c27504bd 0x1b4465f89138c8a) (w 0x24340c288cf1822 0x7448385e51216 0x233e3f7869a830b 0xf12485c4ff1646))) (q (q (w 0x290c1db490d941a 0x246609481c4922b 0x61400e85e1120d 0x61619f8396803b) (w 0x1bb24fbc6dd0de1 0x1c32521c709139e 0x22bc5fa4b6b8db2 0x111c26186a496ff)) (q (w 0x1c2437586a4970f 0xb343854b8d8d02 0x2efe17c84249723 0x1bbc608c5510dc1) (w 0x13fc64a8b22991f 0x32fe46785fc992b 0x162266ec4bb0105 0x18e434d4cdf82ce)))) (q (q (q (w 0xbc082822099c3 0x339612d82f499c7 0xf1a65bc5a3196d 0x3b408a4ce7853a) (w 0xadc0a6854106de 0x6940d1858904d2 0x1d4c3ec841b083a 0xf443f987e90f52)) (q (w 0x134c2ae85fc822b 0x2e562da8b94829b 0x33a61f285b51641 0x3272675c3d10839) (w 0x21ba51cc5a31472 0x185c3344ced83e2 0x33c61ed870299df 0xf22679c28105e5))) (q (q (w 0x1b8c4984cf58546 0x5a40b6872099ef 0x106c1b8870099f3 0xbfc38e4cfb87be) (w 0x286c64e4cfd85f6 0x5bc38f4cff87a6 0x1734223416f82d6 0x169463345cd8ba2)) (q (w 0xf341d2841a9a03 0xbec17f822c9a07 0x4400788d49a0b 0xba448748d59256) (w 0x2c46a42e98056 0x15442a386c291ab 0x341e13c82ee921f 0xbd2684c3fb078d))))) (q (q (q (q (w 0x4a44374d0b814e 0x343e19182f29a1b 0x243a688c29f078d 0x1a8c17a4d138c2e) (w 0xc5c17946a38c5a 0x345e2a385349a2b 0xbda68cc3770e19 0x2c1a68dc2f515b2)) (q (w 0xbd264cc5791932 0x28b437f4d1d8646 0x93c3194a2d8bfa 0x2e762a38b9c9a3f) (w 0x17e4690ca410b0d 0x34961a883c29a47 0x19a433184b90931 0x2a3e54784d09a4f))) (q (q (w 0x24ac46a4d298bf2 0x34ae676889091ab 0x109a696c35b0789 0x2b417a4d2f87fa) (w 0x10041fe88d49a63 0x6dc07d81ba9a67 0x9f423c80229a6b 0x185c60c4d3781c6)) (q (w 0x11d42234c1997f2 0xd4436a86c49a73 0x34f6102842a9a77 0xf0a69fc24f05dd) (w 0x50a6a0c3c7020e 0x57c0e14d43801a 0x351e0fa888a9a8b 0xf6c5618ae115fd)))) (q (q (q (w 0x352612182e095c3 0xb826a5c66b0d31 0xa244fc45058a0a 0x286c20e49f99602) (w 0xb241bb84109437 0x353e08182249a9b 0x1b2c361837b06b9 0x354e1588ace9aa3)) (q (w 0x24ea6aac2590735 0x355e1e583d3078a 0x3566111822105ed 0x18c431b827904bd) (w 0x35760fe887a9ab7 0x7ce1e881f30839 0xc0c4d4850b10ad 0x2b741d94d5f860a))) (q (q (w 0x19a460d86609ac3 0x200e40186549837 0x17fa6b1c4750c69 0x176a2ffcb010fde) (w 0x3596386870b0986 0x1a5a6b3c3071095 0x1bc431c86cd17f6 0x15a43764bfb8dea)) (q (w 0x2f826b5c6cd1ad3 0x276416e4be1860a 0x35b604682e093b3 0x1c638d873100e1) (w 0x1a42398c7071955 0x35841714cab85a2 0xac01686369adf 0x35ce1e58ad49ae3))))))))) (q (q (q (q (q (q (q (q (w 0x28c26bacab7088d 0x350a6bbc13d0276 0x90c0c24d43800e 0x35e616e83b3030b) (w 0xe6c1cb813d1a9d 0x35f612086369af7 0x18ca6bfc6c71355 0x15443774d818c7a)) (q (w 0xf5c1d94d83998e 0x11446b14d858682 0x3626343870e9b0f 0x68a5cccab71731) (w 0x1bba087c163021e 0xd7411f81639a72 0x199c1dd835c9a73 0x1c2438584b706ee))) (q (q (w 0x1b0c08581630cf6 0x2ad448786d10d8a 0x19a20b1c6d10de2 0x210a25cc6630972) (w 0x2142333c08d0136 0x362e33388bb0112 0x14da6c6c4f50d35 0x2a3c2fe453789e2)) (q (w 0x7a44264a8f89e2 0x22626c7c955116e 0x364649c88bb02ba 0x251c464815d114d) (w 0x36562da85f89b27 0x165c2ef8c151831 0x243c3618163169e 0x111c32586ee982b)))) (q (q (q (w 0x34ec14c86291056 0x165c69c86610cd2 0x243c60a8b4f18a2 0x305636286c30216) (w 0x2612628c6790cc5 0x264a69cc9250dce 0x1b9c4c34d9794c6 0x305660a86f09b33)) (q (w 0xf1a6cdc4f109a1 0x32ae25c86631956 0x36764a7809b116d 0x257a6cfc57110cd) (w 0x1f026d0c861063e 0x368e4da800f0016 0x369618c83130015 0x369e18c83131055))) (q (q (w 0x250c007800b11b1 0x162c41284d091b3 0x88c11082ee904b 0x30726d4c00f0016) (w 0x307617982ef00c2 0xf1a46cc01111b1 0x350460e4dab8316 0x36a60088da89b5b)) (q (w 0x36b61488dad078d 0x1eea6d7c8c51b52 0x44462800b001e 0x4446e4db1918a) (w 0x36ce4ac800b001e 0x1a3a6dac0b311b9 0x36de35386ad097e 0xf126dac0af1b69))))) (q (q (q (q (w 0x115a6dcc3c90586 0x185c31b4dbb98c2 0x36fe30b86329b7b 0x346a6e0c5490a69) (w 0x25fa6e1c2f7052a 0x22aa6e2c4f309fe 0x23ba6e3c5a30b4a 0x372649f818b0312)) (q (w 0x1ab26e5ccd30d35 0x2a342684dcd8a26 0x374633a86a69b9f 0x4a6e9c481099d) (w 0x4e05980ab015e 0x15a46eac4f30bf9 0x37660c683c69baf 0x371c44e85b51341))) (q (q (w 0x3776368870a9bb7 0x1a326efc08d1091 0x18e43194de18986 0x379614f8d269bc7) (w 0x2eea6f3c6cd17fd 0x37a6312843f0c4e 0x37ae21d843d0bb9 0x378a55dcddb1575)) (q (w 0x184c3294de38c26 0x34b408486c69bdb 0x37c633688c69bdf 0x37863858de10e19) (w 0x37ce177829f1b6d 0x33926fac5df0a69 0x9346854ce59ae2 0x93405382ec9bef)))) (q (q (q (w 0x2f0c46542ed8636 0x111a6fcc8bd0dc6 0x146a287c50f0a2a 0x145625f84710d3a) (w 0x1a76014802f05e9 0x353a6fdc2c71b61 0xe6c1cb8dfd8d3a 0x38062e085da9bff)) (q (w 0x155461a84bd14a2 0x8d411d8dae9c07 0x31426d7c2d1059a 0x367c45e4e05852a) (w 0x3826220851c9c0f 0xdfc5ab80670789 0xb341774e0b86f6 0x13c42fd4e0d858e))) (q (q (w 0xbd403182a89c1f 0xca41978db09c23 0x38561f884249c27 0x385e21e851318ed) (w 0x1ab434182751b61 0x1b8c4654e198d4a 0x387645e86d11c37 0x205e33a8c2f102d)) (q (w 0xb24617ce1d0e15 0x1c3a70ec683188e 0x1852701c70b1c06 0xdbc07683870d72) (w 0x106c0d183b504d2 0x1ea43a9872b16ca 0x17ec51d87f3022a 0x230c45685a502ce)))))) (q (q (q (q (q (w 0x3b645b88c103ee 0x22fa08ac63d0d4d 0x1c1c6fc40ed81da 0x3b21b7c8c51c06) (w 0xdbc3848bdd0b82 0x102420188b51116 0x138c70183cb07f2 0x3b634182ad118a)) (q (w 0x23421b7c1671965 0x3b670e868301da 0x28ee36e83f50e15 0x232a5eec1fd10cd) (w 0x1b745e04cb38dca 0x22ca6fcccb11b62 0x38643194e1d8dce 0x287437786d10482))) (q (q (w 0x7fc52b85fc9c33 0x2c6c1e585131182 0x138c2b488c51c06 0x1a8442188b708de) (w 0x386417c8e13065a 0x111c36d86ee8d43 0x231435086a70d02 0x37e46d88e1908de)) (q (w 0x1a8631e8ca10c7a 0x162a52bc481117d 0x145c2234df98902 0x3866203870c9c27) (w 0x1e1410c822b068d 0x6c079871f0ee2 0xb7416f83b3076e 0x10643cf89e30f22)))) (q (q (q (w 0x13c1db47858512 0x387e4f1879105be 0xa2420c87850f3e 0x387e1448e1e8f0b) (w 0x22fa710c2890ca5 0x7c44334e238b46 0x3460d4e259116 0x36c4129824f06ba)) (q (w 0x1b0c36586d5171e 0x179468b4e278c2e 0x94c70e4e298216 0x38a436286d51b62) (w 0x22f430b84b91c4e 0x111c2458bf90cfe 0x1b12715c8c51a26 0x18ca714c6c31c52))) (q (q (w 0x185c71486eb1c56 0x36c2714c45108aa 0x38b636a8e2b9762 0x185c22085e5169d) (w 0xd345da8db09c5f 0x124c7178c1902c6 0x1b145e0810b0f76 0x115430b8e291c5a)) (q (w 0x1eec2458c5c9c53 0x38a4163829b17f2 0x31762288455118a 0x124c22385310f75) (w 0x231462e86690972 0x317622884550c2e 0x36c4714c6450c65 0x122c5fc867f1c4e))))) (q (q (q (q (w 0x1b4c36a84470972 0x185c4628c5d0d86 0x6e262ec45108aa 0x6e44454e278796) (w 0x1a445f682d305a2 0x14d25f6c8cd0cd6 0x1234716c4570012 0x12543dd4e2f888e)) (q (w 0x372637cc6f0a66 0xb8c16e8d8b05f2 0x13d435688c89c63 0x374421866709a6) (w 0x19a41638e2a8ccf 0x11a42298c6f17f2 0x1b4c62e86170876 0x19146fd4e2b8daa))) (q (q (w 0x38bc5dd84b917f2 0x185c4628e2b088e 0x37ee36a86d318ba 0xcc1278b8f0549) (w 0x185c6d886450c66 0xcc1ac87ba9c57 0xd72719c633190a 0x2471ac0310736)) (q (w 0xa54719862f08ae 0x12e471582350532 0x1b4c62e88c5088e 0x38ae30b86cb0daa) (w 0x22f43dd83591c39 0x37ec3658e2b08a6 0xd3470e4dfb8c2e 0x126270ec6170d8a)))) (q (q (q (w 0x306c71785970882 0x38ae30b86c31b86 0x36c471583571829 0xcc5dd86451c3a) (w 0x22f43dd84531ae2 0x37ec36186c50216 0x114e62e8617118a 0x36c433e8a191511)) (q (w 0x58c362834d176a 0x115a6fdc6170da2 0x1b0c68b86ed0c86 0x19a424a800d000e) (w 0x317430b84530536 0x38ae32186f49c3b 0x3874369844708d2 0x2ed46d8829b0972))) (q (q (w 0x185c22988c5069a 0x331c6d78db09c3b 0x111c23486431762 0xd745c786630972) (w 0x185c46286d30daa 0x3874229800d000e 0x387630b8e1d182a 0x9dc3338a3f1c61)) (q (w 0x36c455f88b104ea 0xa0416382a100ba 0x31ba333c2431176 0x1c62e86690972) (w 0x387459486cb08a6 0x11243334abf8c2e 0x1ac5fc8ae918ba 0xa6c6d886450c66))))))) (q (q (q (q (q (q (w 0x1b546fd8453157e 0x199e30b8e1d0d8a 0x19dc2238ab71761 0x191431982750cce) (w 0x1ac14d8bf91b62 0x1b1459486d5157e 0x185c46284531c3a 0x356c5db8db088a7)) (q (w 0x9e400382a10536 0x114c4f086170c6e 0x42c12d87ba8ccf 0x34ec36186c5054a) (w 0xb1c6d88abf8daa 0x278430b863704f2 0x2afa62ec66708a6 0x114c30b86370476))) (q (q (w 0x244084abf8cce 0xa542a586bf0a6a 0x278413c8abf1b62 0x185c229863719c6) (w 0x1fd43dd48118cce 0x2042637c10b0feb 0x2ca43218447091a 0x199c4628c6f0d8a)) (q (w 0x36c414c8c5d17f2 0x185c31b8279157e 0x356a408c45313c2 0x18dc3fa800906b2) (w 0x31762ce870e8feb 0xa543fa88110d95 0x2afc6d882990cce 0x278430b863704f2)))) (q (q (q (w 0x36bc1ae466788a6 0x2fb2408c23b04b2 0xd5c45a87f500d2 0x14bc2a688bf14ba) (w 0x23e459486c31022 0x8ec32184470da6 0x18dc4f088c50d22 0x11f425c866308a6)) (q (w 0x37ec30b86670cd2 0x1fd622989e10c7a 0x1b4c408c643088d 0x2784462810b0d86) (w 0x185c33384b908a6 0x2ca440847f58fea 0x278433384b90fea 0x114e462861708a6))) (q (q (w 0x1c4a333c0690331 0xd82389cc350812 0x1fd61bd86bf0216 0x26fa55fcab91b19) (w 0x15c44b94bed8902 0xdec1cb4c6f90ee 0x269c2b888829b5f 0x221c2b889aa9bf7)) (q (w 0x38be00782209c3b 0x38c618984030849 0xd82719c06305dd 0x38de1cd83970206) (w 0x38e620083fd1b61 0xbd250ac2a11429 0x2f144634e339c66 0x13cc50482df09a2))))) (q (q (q (q (w 0x22c442188bb1b16 0xcb41938db09163 0x38ee22988ca9413 0x36dc37785511731) (w 0x4b44334b998dea 0x9ec13c82f4825b 0x38fe3248db69c7b 0xe62667c1d9199d)) (q (w 0x2ac2720c13b06aa 0x93c6d44ab1815e 0x15f43764e438c4a 0x10fc31584450c4e) (w 0xf1c14e8d4e887f 0x7fc4604e45878a 0x2352505ca0b1086 0x2352723c32d064e))) (q (q (w 0x2482724c3250656 0x1b341c14e4b8136 0xed4380810d067e 0x1d3c52288350346) (w 0x3434491410d87b6 0x393627885fc9a1b 0x131c03d840b0e1d 0x1cc62aa87309c9f)) (q (w 0x363a66ec05f19b9 0x444154a0b9416 0x2d760ec8b5c9057 0x10da296c4310a59) (w 0x7dc67444378c46 0x1c4e11e871299d3 0x2d526c7c2351c7d 0x1f47274b55847a)))) (q (q (q (w 0x504004814480fb 0x5161ad8dee8283 0x1f2359c3db0d65 0x250c46c407d898a) (w 0xf841d3871c898b 0x185c5dc43e18e2a 0x28d42fc48d993c2 0x37be1ff84249773)) (q (w 0x38fe4c184f310c5 0x393e42084f31131 0xbbc71982c70551 0x394e23c8a129ca3) (w 0x126259cc13b1671 0x2e6c28e4e55896a 0x110c3148bd68a3b 0x1a9a72cc6251caf))) (q (q (w 0xe6272dc6270c52 0xa41cd4e5d86ee 0x4ec1ac839c9cbf 0x194a6dacdb5073b) (w 0x2c6c2be4e618cda 0x39960f888949cc7 0x210a733c007027d 0x42734c8c1041e)) (q (w 0x1ac1524b399672 0xa92735c6630cc2 0x2a245fc806b0582 0x44e0898a4e9cdb) (w 0x18ea527c20316f5 0x156408e4c5598aa 0x39c61018d2e9cdf 0x39ce6bd82570441)))))) (q (q (q (q (q (w 0x25da73ac37f0ddd 0x1c3273bc85709ea 0x353c1cb4e798ba6 0x39f60fd88669cf7) (w 0x39fe377837b0731 0xe5a740c34d072d 0x3a161a68e8384b2 0x3a1e33184b90d21)) (q (w 0x3c744c0111ab1 0x369618983191b4a 0x32526ddcdbb0c6d 0x1b8c4c34e8b8cda) (w 0x3a3e240858c9d1b 0x2e5a748c4810cad 0x64a5cbc6a5098e 0x120463e4e938202))) (q (q (w 0x11e623c804298fb 0x2eca042c4c70109 0x4041e24e95864e 0x20c641883c49d2f) (w 0x3a661f5823b1566 0x1c3a74dc65b0d4d 0x94c63d4e9d8d06 0x3a8616383c29d3f)) (q (w 0x2c0078011044d 0xd244154ea38c4a 0x3a9e00882209d4b 0xc4c5d94ea9801e) (w 0x218427a89809d57 0x3abe3b2879a9d5b 0x162a6a5cd4b14f1 0x152c1c14eb188fa)))) (q (q (q (w 0xc64212454b8a9a 0xf1c03481929d67 0xcac6d840699a82 0x109c21583ed07d6) (w 0x22dc0eb81f51086 0x1c5c5804eb583ee 0xfdc752471795fe 0x3a9275bc3c9078e)) (q (w 0xf0a75cc3250656 0xbc1cc4ebb86ae 0xe6275ec35718f6 0xbc1288ebf9d4a) (w 0x3b0e18787b69d83 0x1bc2762ca790481 0x397a763c6db0a9e 0x11bc37a402b8056))) (q (q (w 0xd24370447188e2 0x1844f84e5f86ae 0x95c17b4ec98792 0x3b2676483c29d97) (w 0xe62766c2c91c65 0xd541e08ecf8202 0x3b4633586968783 0x198a769cae913e9)) (q (w 0x210a76ace87059a 0x94c7524ed7860e 0x36ea76cc3990736 0x94c6d84edb84a6) (w 0x1c0276ec3ed07d6 0x20cc6f3c5891bce 0x3b741cb4edf8fc2 0x3b8637188bc9dbb))))) (q (q (q (q (w 0x1924771cc8f0de9 0x19146478bb09dcb 0xfb41f58db1191f 0x3b7676e83f106ae) (w 0x1a9a773c3ef1c49 0x36c419683cb0f32 0x1fac41a83ed07d6 0x16d477384e30bf6)) (q (w 0x222c1f888cd1182 0xcb45a5863d07de 0x1e661f683eb1b62 0x232c773c453118d) (w 0x2ea65d486f49dd3 0x20e451a86451d6a 0x16d422988c715fe 0x23043cc88c91966))) (q (q (w 0x23341f7888b0796 0xfb41f58db107e2 0x20923cccedd1166 0xf12659c48102ce) (w 0x360c5844eb587ea 0x115a584c63d198e 0x4f43c04d838bc2 0x443c04edd8276)) (q (w 0x22040058881001e 0x3bb62b281c49dd7 0x35025a1cb430e19 0x2c1114d418522) (w 0x2c4714eef8022 0x3bc64bd8011001e 0x34a604684811a51 0x22721a5c34b072d)))) (q (q (q (w 0x70c5028ef382ba 0x3bde31e86ee9deb 0x200e1448803140d 0x88437283971c8d) (w 0x44007800b1b46 0x18ac36886dd1056 0x10941938b9f1dee 0x320631c8c809df3)) (q (w 0x20ac54286e51b45 0x100c55a80111d46 0x235277dcef907fe 0x2c1108efb072e) (w 0x2ad4007882b0022 0x3bee77c83ff0806 0x19243778705168d 0x1bba5a3cefb1df2))) (q (q (w 0x16946944ef98da2 0x24fc49e884b1272 0x2652694c9451126 0x3bca77dc9770902) (w 0x18f46424ef382e2 0x264437289229dfb 0x3c0604689809dff 0x3c0e09b812710f1)) (q (w 0x3c1648d82891259 0x3c008800b11dd 0x7d40f8883e9e0f 0x59c0b8888a9e13) (w 0x3c360af88929e17 0x21c445a81291275 0x34367818d0c9e1f 0x3c0e0f081e510ad)))))))) (q (q (q (q (q (q (q (w 0x3c4616f89fd1409 0x109a4d2c9a51e0d 0x446d14f0787fe 0xb7c51f84d09e27) (w 0x3c460448f10947f 0x3c564c086e312e5 0x17b449c84f31a51 0x7d6449884b03ea)) (q (w 0x27a2694c50b0d59 0x3c667078f178136 0x333a78dc09b09a9 0x8142144f1d82ba) (w 0x3c86182841c9e3f 0x1aa2791c1e310f9 0x78c20d4f258a16 0x14c1464f278746))) (q (q (w 0x1a42146c3b3076a 0xb7400e4f29898e 0x90c14082f905ca 0x382c74b82209e57) (w 0xe5c1cc802f06fe 0x1b544d54e0b86f6 0x288a796c9870dc6 0x2244ef4f2f8136)) (q (w 0x4dc4c34f318606 0x208a09bc5e71182 0xdac1a386cf0f0e 0x226c2e4870c86d7) (w 0x26423c3c993130a 0x3222799c6e50dce 0x1c042fc8f358d9a 0x18ac31386ec9e6f)))) (q (q (q (w 0x2bf44e5895c9e73 0x2bf63368e209397 0x39ca79dc3570d8d 0x35ea558cab11c82) (w 0x2ac6874e419c66 0x3cf619284289a1f 0x226a48ac9150b15 0xf4c1e889931cf2)) (q (w 0x3cfe12c8e0c9cf3 0x3d0616982cd01bd 0x138c05f80df10a5 0x16740db40bf83ae) (w 0x93612682f49e87 0x5c47a2c0890385 0x3c461448f109e8f 0x1ed27a4c0891179))) (q (q (w 0xf7c5f54f4b8b5a 0x208e187882297d7 0x32727a6c051051d 0xc6c4734f4f9596) (w 0xdc421b4f51862a 0x1bfc20d85b10b5a 0x1eda7a9c66d15fe 0x1b3a7aac5b10b5a)) (q (w 0x1bfc2d683711046 0x205451a88350bf6 0xb821b8c6951036 0x2612411c2dd1e9a) (w 0x3d2a7a6c7010b46 0x358416e4f4b8b62 0xc3e18787f89ac3 0x8627abc27118a9))))) (q (q (q (q (w 0x3d6616e82df0036 0x16b435884fb0f59 0x2bfc37f8b010b62 0x1e843d288351572) (w 0x118c2fe46b1883a 0x1ac234ac4fb0d2a 0x343445e46b18cda 0x3d6e04d88bc8f5b)) (q (w 0x1ef27aec24b11cd 0x168c2d885ad09e2 0x3b2614e8ec88f7b 0x2bfc58086950f79) (w 0x1e9c41a8ab9146a 0x19b420e87a10f4a 0x3d7e0bf8a308f7b 0x21e205fc087017d))) (q (q (w 0x1db47ac4f6183c6 0x15a44f24f638e3a 0x3d9e68681c49ecb 0x261a7b4c6171e65) (w 0x19ac61d4f6b9596 0x12be25786729877 0x17ea339c2a105e5 0x16d444d4f6d8b46)) (q (w 0x26140b888bc9edf 0x3dce04d81c29ee3 0x2d468d4f75917a 0x3de67b486c49eef) (w 0x1e7c7bdcf2710f1 0x3de44914f7d8f22 0x5b438a4f79931a 0x3e067be83b29eff)))) (q (q (q (w 0x3e0e491895107a6 0x3e064c883451f01 0x185c7c2c24f1c51 0x1b547c4c8e71f0f) (w 0x3de64c682951ef2 0x3de44c883451f05 0x3de614088bd1246 0x36da7c1c15d1135)) (q (w 0x263c54f8115058e 0x2f046658bd89f17 0x14643554f8d931e 0x20cc34a8f528a33) (w 0x20f43d48a351026 0x19b4329880b1012 0x17b40f58f8d1ea7 0x193414086f912ca))) (q (q (w 0x1c6c186349f1b 0x3e2c70b8ad905ca 0x360e4c5898f153e 0x202c70bc7a91ef5) (w 0x261c6c1866d0ca6 0x1b1436386131f1a 0x25441e986f91246 0x3de43268281117a)) (q (w 0x239a6c1c6af1276 0x3e2c7bdc31d062e 0xc3c5084f8b931e 0x36143298387043e) (w 0x1ea4395883d0766 0x19b437f883b1066 0x360c36686d51f16 0x1be449188e51312)))))) (q (q (q (q (q (w 0x1934140895107a6 0x3e04357893b1ef2 0x25441e989230502 0x2d8a187c8bd1276) (w 0x11f4248898502e2 0x111c65d8e2a9b07 0x262c7b484b91652 0xa326c2c98d1246)) (q (w 0x361477f428d8eea 0x3de62f289849b0b 0x3e060f58b850b46 0x16c42d685a300ad) (w 0x2bfc5a48f530d2a 0x132c7c0898f0cda 0x7ac357898912ca 0x13cc7b28bc080af))) (q (q (w 0xc8c37f88530d9a 0x18f446886ad0cd6 0x19ac7bd81149ea7 0x2f0436686d50dfe) (w 0x3d4c27189e50ad2 0x18e46b589e49ea7 0x19b403f84f10dfe 0x1b126b5cf53131e)) (q (w 0x263c309866d15ae 0x35ac4b98f8100ae 0x20f441a8ab9146a 0x1e7c3d087a50f4e) (w 0x15e4c381eb0836 0x1b3437f8e171075 0x22c4e98f669c2f 0x2844429879f03ce)))) (q (q (q (w 0x30346e682f90646 0x7027b2c98b0c7a 0x201c3284f679a1a 0x177c4c281710902) (w 0x1b1436386130a42 0x263c3368e170cda 0x15c2f089731eca 0x2b4c45e83d31246)) (q (w 0x3bfc6c289511246 0x263a02bc93b061e 0xc446c6430f970a 0x36160fc8878900f) (w 0x1e9c51a8e0f061d 0x2ca429a430f8836 0x2b2c1874e178d96 0x168c2f4897307a6))) (q (q (w 0x179c4c285e3130e 0x1d8c57f828c9dff 0xc2c1c3872b106a 0x383c51c87f30fd6) (w 0x26245c2898f09e2 0xe842d183d311ca 0x2b4c77f428d873e 0x24ec02b89511246)) (q (w 0x3bfe68689dc80af 0x14842c487e313e6 0x10da7b2c1710d96 0x128c7c0c53908be) (w 0x1c042fd85f90682 0x1fa41da8b630b12 0x274c5228a93106a 0x3b7a7c5c5a30eae))))) (q (q (q (q (w 0xe3c1da87970f22 0x1abc2d18f8b13ba 0x1b545894edf82e2 0x263c42988e71b1a) (w 0xc8418c831f0626 0x30342894f8d85f2 0x20d45498de69f1f 0x3e4620088e69bcf)) (q (w 0x226c7c9c20d0855 0x2ae47c68de70b56 0x17844b987570eb6 0x3b7c4c38eff02e2) (w 0xee276fc9651246 0x14b432783438686 0x3da429c8375131a 0x16242fc84a308be))) (q (q (w 0x168c5b185fb1eca 0x5c4357898912ca 0x3e342144f659246 0x261c2f0820d12e6) (w 0x20d45498a451eca 0x1fa43ad8ab90eae 0xf6c44d8eff13a6 0x22f44c28edf0796)) (q (w 0xedc0438cf29dbf 0x2ae47c64cf38386 0x22c43c8a170eb6 0x3bfe491831f10a6) (w 0x214c7b2c2090855 0x384469f4f8d8116 0x239c7c3824f1c23 0x3e5621283fd0802)))) (q (q (q (w 0x24ec0ae889b1dfe 0x151421b4f9780ae 0x68c38084ab08be 0x16d42fc87030bf6) (w 0xd047ca889b0957 0x291441a87e9076a 0x3d9c3ab89d30e9e 0x261c4b98f971dfe)) (q (w 0x248c4b285df0bca 0x15c76f86af117a 0x13403943419276 0x8b439a80390186) (w 0x13447a58f550b62 0x1fc427985770bf6 0x214c39d87c90fd2 0x82443c875b13a6))) (q (q (w 0x3bfc7c684290386 0x17944c389731f2e 0x23944c489650bbe 0xf641e5889b00ae) (w 0xd0449d83db07ae 0x22f402b893b1dbe 0x27cc3958cf28073 0x30e1fe8f90809b)) (q (w 0xe649180391e65 0x71a1a0c1e510f1 0x1fc61db8735948e 0x214c76fc1e110f1) (w 0x177c4c24f67863e 0x3d9c2154f8d82e2 0xe40eb8057117a 0x1b1c23a8bd88073))))))) (q (q (q (q (q (q (w 0x178c36a86f10dde 0xe418c831311ce 0x13fc7b64bd980ae 0x248c5ec8f329edb) (w 0x379c2798a4a97b3 0x17a44c28b1d12e6 0x226c1ed85b50bce 0x80c4c388531497)) (q (w 0xe42158207040a 0x3ccc02b8bd91276 0x75c21540399246 0xe602b803917b2) (w 0x15e4c68f691da9 0x2f6637c8d6b1ea6 0x2f665ec85e512e5 0x21c121828105e1))) (q (q (w 0x1e440e283930766 0x3c9c3cf89d30ef2 0x248c43c8d0d0746 0x248a3bcc3d305e3) (w 0x2ae43d0883517b2 0xa043d38a350f4a 0xed40b889850766 0xbe420e879f0f22)) (q (w 0x24ec01c833f07a6 0x2f642ef898697b3 0x1e441da8171130a 0xcfc17c841d0f3e) (w 0x1de449d83d30072 0xcfc49d887903c6 0x3ccc45e89510072 0x2b2c4a847799246)))) (q (q (q (w 0x248c146830e97b3 0x25ca146c5a307a6 0x2614146830f8bd2 0xa364a882d70bce) (w 0xa346b5c5e3130d 0x35ac5ec87791276 0x117c435428d8ef2 0x1242a280e70032)) (q (w 0x17e42fd8701095a 0x6940d181c30382 0x1d443948a351066 0x16d41da87970f22) (w 0x313a00cc3db02ba 0x3e2c4ee40e7863e 0x30c212477982e2 0x29141d982811a7e))) (q (q (w 0x3bfc0458a170eae 0x1de44c285e512e6 0x1abc68688791246 0x23941a080191136) (w 0xa3445e89651312 0x1de649d8039067e 0x2d2a5ecc31f1ec9 0x138c27f898f0642)) (q (w 0x5c42d1878a9ea7 0x25cc77f84249f17 0x3d4c7c589850bca 0x2f6442987790796) (w 0xd0400c889b1a1a 0x239449d8039067e 0x22f414689651312 0x7023bcc9231e66))))) (q (q (q (q (w 0xf2c5eccf8d104e 0x24ec1068d0d084e 0x22f41468039067e 0x2f6277fc779130e) (w 0x22f43bc89871a1a 0x24ec77f889b07b6 0x21e25ecc039067e 0x3e4c77fc89b03b2)) (q (w 0x1de44c38bd91ece 0x10aa3bcc28d117a 0x80c21380c30632 0x12aa5ecc779051a) (w 0x28d441981a30222 0x4463cb87910ea2 0x179c4c28b1d1052 0x259410389870b6a))) (q (q (w 0x1de41468039067e 0x1abc49d889b07b6 0x2632255cbd910f2 0x13cc4c28cb31512) (w 0x25cc2f388530b6a 0x17a404380ab130e 0xb0c16882f30bc6 0x109c1bb840f0626)) (q (w 0xe449d86f90956 0x2f6444d8779051a 0x21e2255c9231e66 0x2ac5ecc85303f6) (w 0x41c2f181d5130e 0x109c1bb835d0206 0xa343bc84ab03ae 0x102447340398072)))) (q (q (q (w 0x9ec77c428d880e 0x3172255c993051a 0x28d434c85fb0cd6 0x1de63d287a71572) (w 0x1b1a62ec6d10e19 0x13dc7614c419882 0x31065498c409967 0x2ffa761c58f0d8d)) (q (w 0x12ac62e4f538da2 0x27744c285c90957 0x264c20f879f13a6 0x3d9e49182f90746) (w 0x105c3cf89d3199d 0x3d9c44d83d102ba 0x248c1d188bd05f2 0x21c71e8ef8882f))) (q (q (w 0x106c3cf89d3038a 0xe44c983cb051a 0x31043ab4f6792a2 0x17244c2817113ba) (w 0x3d9c368870d0b3a 0x343401c89931276 0x248c4a888790746 0x3d9e7218e509883)) (q (w 0x3c9a620cc411179 0x57466789d30f3e 0x21e4620889b07a2 0x22f44a889231276) (w 0x3e2e2d28cde9883 0x26427c8c6dd11cd 0x24ec19f83451882 0x105c7994c419246)))))) (q (q (q (q (q (w 0x248c43c88bd1a1a 0x264a178c8bd05e2 0xbc41e5841798ba 0x24ec01c8c4112a2) (w 0x21aa178c9231e66 0x1c527c9c5390946 0x70c09781330092 0x3732024c15d16be)) (q (w 0x1447c946478c8e 0x17e42fd812f0266 0x70c1dc8bcd0b12 0x1e443ec8a350382) (w 0x5c43cf87a713a6 0xf3c29c8c688267 0x128c2c483930bf2 0x1fa47938d03083e))) (q (q (w 0x4cc3c58a930e4a 0x2cec3ab875913a6 0x11644c3817113ba 0x172461a85d3130a) (w 0x23944c5898912ca 0x3c72099c3a30b3a 0x226c1e8815d104e 0xbc443c8d0d0266)) (q (w 0x264c491893b1882 0x3d8445e89510072 0x264a099c951117a 0x10247b342f18956) (w 0x2f0c3868f69080e 0x264c49186d1150a 0xd144c882f10072 0xe4491893b067e)))) (q (q (q (w 0x3ccc01c82f0868b 0x34fc14642f19246 0xecc36882810e1a 0x3ccc01c89931276) (w 0x106c3cf879105e2 0x248c1a288790746 0x7f46b542f192a2 0x47c0ea434590f2)) (q (w 0x4cc1a282f08947 0xe420b42f192a2 0xbc41e589231e66 0xd162a981ba85e3) (w 0x248c79986d11ded 0xed220bc0391326 0x1ea4395841b070e 0x3cca255ce0f0fe6))) (q (q (w 0x105c4c7472598ba 0x261c2d281f70956 0x178c4b98985163a 0x226c1e885e90bce) (w 0x2544491893b05e2 0x190c77c42f18266 0x105e4c58c351e66 0x3e2c4c8833f1ea5)) (q (w 0x1e443ec8aed076a 0x12b415b882e8957 0x17e41d0839f0a82 0x10740d181a50bf6) (w 0x1e7c3a687e90836 0x2c741e881f70956 0x26144c384171136 0xbc42ce85e70bc6))))) (q (q (q (q (w 0x26244b289510266 0x264c491893b11ca 0x2d4c4c241338072 0xade2e488791a1a) (w 0x25ca178cb890d55 0x191477c439f89e2 0x100c4738f330743 0x264c491841787fe)) (q (w 0x248c39281330072 0x239a255c0391326 0xadc10847258806 0x17ec21387f313e6) (w 0x214c47384ff07fe 0x167418c831f0626 0x261c1a08b47131e 0x117c53442b7917a))) (q (q (w 0x17ec2a08049095a 0x28d40d181a50bf2 0x1260ae87510e52 0x1e5c57683a11321) (w 0x239c44d815d0092 0xf2c1ff8403080a 0x248c472898912ca 0x22f44c383410b3a)) (q (w 0xe44c981330956 0x24ec15b84251276 0xe44c984ab0266 0x239c32586f68093) (w 0x15ec1ff84030e0e 0x27da15bc98b14a2 0xd064c58a510af6 0x239c18986050851)))) (q (q (q (w 0x12415b8eb30682 0x12ac09980391326 0xd06589869a8093 0x109c1a081d719a5) (w 0x214c47384ff0dba 0x263c17c831f0626 0x105c2128eb3168e 0x81c2134341930e)) (q (w 0x16740248341056e 0xe44c981330956 0x1ac457e40399246 0x2342024c30507a6) (w 0x1bfc4f2866b09c6 0x3bdc37a86cd0ad2 0xeca099c98f153e 0xd0616e82b7871a))) (q (q (w 0x26347b48ed50502 0x28d409986930092 0x278c3c8883d106a 0x32743cf87a10f4e) (w 0x248c4c4896505f2 0x7ac4c983d31212 0x2d5220bc951117a 0x2e6437a84ab8aa2)) (q (w 0x263c54f81151dee 0x26c56a44ad9316 0x2a242f2828112e6 0x1bfc2d1866b130a) (w 0x3da460a86cd0e02 0x20f441a8049131a 0x32743cf87a11e66 0x7ac20b84ad060a)))))))))) (q (w 0x248c4c48965130e 0x264c4a883d31212 0x26c4b94049917a 0x15063668ef6882f) (w 0x144c468866b0dfe 0xf4c4c5898f181a 0xd63 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,788217355763310608),(12,20771215915279992755492794126762762269),(14,1425454),(17,62871522110316105037914252),(21,12282093703),(28,102266796630102),(32,954875282531164297),(36,623989486730099552887706927163),(38,1072109273213833035960054702106),(43,76171181870107618238447671),(52,65893947393870761792094364),(56,1541626551262151097847801211600902),(62,76472122120488911333630093),(63,111225787599529900205940815),(66,1067447680156934282),(94,133604757168309),(95,6493884465178030120975),(97,869298643206905942),(115,869298093920854161),(118,1139543208487010334),(134,8458230324886023307713366859161626),(135,703177750965524787600633831443),(136,428776553820251486266007011040434357223449),(137,136125575894832257351907518491613175422997),(138,16175169712),(150,711616573571579927),(153,7708187196958356039339604338769951),(155,1008926719497134103),(160,12215107735),(162,1099011912359174291),(166,871610736541905742518072639502),(177,1139544312159944886),(183,122407096840658888262115334),(192,1094478076094898330),(194,12281339943),(202,981886983952629915),(203,1026944424327389391),(249,11806208973588706598929),(250,38884340952089902338810253204984905775),(268,1324087979945549830),(271,23757471843),(272,91819019944070),(273,94018043199622),(274,98416089710726),(275,124804368777350),(278,14905419600110310195234),(279,92918531571846),(280,95117554827398),(281,99515601338502),(288,16242262243),(292,1468216364308684806),(294,792729753027199111),(303,819750800968704134),(310,1661881594719895584),(323,139104530137289),(326,1139514620849135702),(327,10994736881380184383498),(338,837765199746654346),(339,1053937981860438154),(340,1053944578930204810),(341,1053944579064422538),(347,11584825526706524995623),(351,124523344187269095199424524),(372,100067437764751),(374,788223404620783751),(376,106394364519677170971017248),(391,10671013966),(412,1080969475564880016),(413,106695673137442950270910544),(416,777517620784474748602292756522),(417,11584821020907001823251),(418,66498926925102680015872140),(419,11289920813158069854226),(421,100617462005907),(430,837769598330101906),(431,1089971177462849682),(432,1089973376486105234),(437,4317051569788667977746),(439,11621863147636018077725),(440,93546519248482892429810509810079527904467002176323616),(442,63140865383266934065693321275441217602),(462,1094475325906346131),(463,927803652155555921),(464,16980533417),(480,846779546565165203),(496,1115127105272613118710286232465629873531076614),(523,927788805392687119),(539,35365286459720864111280180),(540,14794739153262386675778),(543,1876192),(551,1058442130840871051),(553,133606434652190),(568,1712329),(572,128104380047494),(578,12175256455500821782538),(579,12175328513094859710474),(580,12175328519691929477130),(593,720663361889615895),(597,9039990091185789468845),(598,138550277177430),(599,2515288693821595332952751874785324),(604,129207784546474),(610,837768498281513018),(640,7822338331537795268742),(641,1085492868750647503),(642,34155991687194967395319822),(643,9335137998015148269772),(647,1026944424327389329),(649,1085492869623087313),(650,1067481219825541326),(652,1085497267669303441),(654,8265118741053809688720),(655,1080987070167130256),(660,2028466291749516060052333485178886),(662,282280555275775397087943393298),(667,34156139369260888915304480),(671,1974361),(672,1974389),(677,959382731724595378),(732,1026944424931451080),(733,1769577),(736,1139536064883155144),(738,3481963),(742,1026944424931295389),(767,2535581007247682056356713288040480),(778,282280554095039643588122443794),(780,26296350451642499535708185),(797,197919140020264),(803,8892357587952331202736),(819,8043694749126906568850),(825,1058442681200525451),(836,1135039063399416012),(837,1135039063399415980),(838,1080994218401956012),(839,1135037413930401964),(840,1135039063399170220),(842,111234162421339913628229664),(846,96768768532615),(848,1139543208419901470),(849,8892380107049778143374),(856,940907880402028442346840399931),(857,4612203982417885093917),(858,940939013525403965817992208413),(861,53199119357155448965939336),(871,1675403390463148084),(880,1135041812513849524),(884,224308023181366),(905,9335151509361906786461),(906,14351864145614343323654),(907,37783101309053563100954672),(908,14499438098204019736582),(909,14647012050793696149510),(910,14315123789751604543522),(911,14942159955973048975366),(912,15089733908562725388294),(913,15089887040847405711394),(914,9334921799941045420118),(915,3023169),(916,3514655),(917,3547451),(918,1860013037537509390),(920,134706416558269),(921,3318029),(922,1418650926796947470),(924,3318031),(925,3481873),(926,3514641),(927,3547409),(928,9298028310144358809756),(930,3449113),(931,3547417),(935,3416349),(937,3547421),(938,3121439),(942,133605159698599),(943,1950141653927059470),(944,14499591230488700059682),(945,14647165183078376472610),(946,14794739135668052885538),(947,14499591248083033849922),(948,219909976670262),(949,846779546028261515),(950,3186983),(953,3186987),(955,222108999925814),(956,794833976715789493584905240608),(958,3481903),(960,80273610948632),(961,3186995),(962,155186539079191546771280519075977541050402),(963,9002857852875968266268),(964,1414228693312036890),(965,29319845686869884500394006),(966,3547447),(968,3383611),(969,1950137255880548374),(972,8265010643666361106462),(974,80273610948675),(980,3547457),(981,3187043),(982,100066162032663),(983,14647165200672710262850),(984,3318087),(985,3318091),(986,14942313105852063088706),(987,15052993570294320398402),(989,711649014735487006),(990,1393950400318465135298120220238428231199621130),(992,1089951383434608754),(994,34156139261164601313984526),(996,3481935),(997,3514703),(999,12765628834750780817487),(1000,3383639),(1001,3449175),(1004,3383643),(1005,2842911),(1008,3514715),(1011,1080944184179867760),(1015,3023201),(1016,18136064199188363872485390),(1018,134704335896755),(1024,3023211),(1025,32644945066125572801159182),(1027,13577312602188029632529),(1032,128108407193804),(1035,1139543212648267957),(1036,133602944999571),(1040,124258706972807),(1041,747805852612901954708832616486),(1042,27808651518889292021841934),(1044,11585118278274758623261),(1045,1026919683100868776),(1046,11806208973589243494429),(1048,70729097265498520043225259),(1050,3416445),(1051,8633918497494601515146),(1054,3383659),(1058,1053958323832209555),(1077,2028448957264014187361744988487686),(1095,127557241856135),(1111,1562766664964194318),(1112,454667425350373421740721181635997675683870),(1127,1589832797848731696),(1128,16175169744),(1130,819754099772031030),(1132,1094503917638238408),(1134,864771402066083904),(1135,2312358119223893354409706884513798),(1137,927821796849270862),(1139,98967590600790),(1141,981864992377716826),(1143,1008886590141939808),(1144,16980418780),(1146,12282150951),(1148,133605831188693),(1150,1135006073687965820),(1152,15168299209),(1157,34155991763778151360233489),(1158,8965964399367460831366),(1159,133605831155925),(1160,1139544862318100653),(1161,1999017),(1162,27808651491857247890653210),(1164,10551929440923711381518),(1234,1008905284121591904),(1251,8264925050529462878257),(1252,13429788191944845393964),(1253,8855301942176215605295),(1254,12322934001327489499206),(1255,125359158403281),(1256,11142049619144025038865),(1257,3383583),(1258,2629919),(1259,1445673074652561430),(1260,1445681871819456550),(1261,1292568831210160160),(1262,10551947470165694996502),(1263,19647110820264355939139598),(1264,133606435258566),(1265,3383599),(1266,12986944725439260139551),(1267,2892063),(1268,1589788262728384526),(1269,10588867995857018429471),(1270,2892091),(1271,1026940026280878283),(1272,103915594293390),(1273,3547423),(1274,1058448728514674830),(1275,16980312245),(1276,309519165923712734181814820878),(1277,11806425149669892284448),(1278,2482463),(1279,8855139778499468304443),(1280,12282380311),(1281,12987016787981636935697),(1282,10551947470165694996494),(1283,11142315338119512449038),(1284,8892199937224012447774),(1285,1008911880251637793),(1286,1094477525801844870),(1287,8412526041763226640530),(1288,11806479192865622130736),(1289,13423141001),(1290,1062978716488294539),(1291,10551974489564368805902),(1292,139104596893867),(1293,19647258443765338347929626),(1294,1139543212648366288),(1295,19647110820272602746191886),(1296,1292559484488826894),(1297,14508844000472858901004302),(1298,127558516924591),(1299,139104530088114),(1300,19647258394216945615552526),(1301,851266649557827642),(1302,309520072655047510439846445088),(1303,134156593594569),(1304,80273610948694),(1305,3121473),(1306,3514721),(1307,2892097),(1308,309514329630138468605683433504),(1309,139104060137653),(1310,132504104542368),(1311,24181431311148993462222862),(1312,2892123),(1313,9335151509364054720721),(1314,3416379),(1315,2580767),(1316,3121499),(1317,40378911034588354848627414896681943057),(1318,1134987379708313724),(1319,139101174227101),(1320,1139536065151606984),(1321,76473524293737987429793992),(1322,100617126535338),(1323,8043492043707663343646),(1324,16616688732438838669006218255830958086),(1325,12886392896),(1326,12215107614),(1327,3547439),(1328,869298093920985248),(1329,138550679928919),(1330,100617260753046),(1331,8412584596255769239727),(1332,14315123807345938333762),(1333,16980418748),(1334,16980533464),(1335,106115422896301),(1336,133606032556210),(1337,16309330098),(1338,103366643826827),(1339,2892079),(1340,1062978718233223343),(1341,133053792575552),(1342,16241918016),(1343,16242180192),(1344,123157516910679),(1345,15033876576),(1346,139104530219186),(1347,13577884559340772655128),(1348,133606502391978),(1349,19647258394225192422604814),(1350,3383631),(1351,34155733468823776722681870),(1352,29319698112943135964528654),(1353,3416411),(1354,133606435078322),(1355,138554102481008),(1356,139104530268376),(1357,2744607),(1358,24181431293125797785845777),(1359,15637282902),(1360,1085473625686253728),(1361,127556637876399),(1362,24181431293125797785813006),(1363,103916131229862),(1364,100617059385486),(1365,1134992872366907451),(1366,8929061886975671803965),(1367,783706608773414958),(1368,842273747444818079),(1369,869297544702107818),(1370,229),(1371,132505715417264),(1372,3481969),(1373,1135030266030686301),(1374,129206173802669),(1375,15680241426590918377489),(1376,11585037196439035699226),(1377,94905289007684416478355482),(1378,11806208971939372072977),(1379,6494024117452704669832),(1380,3121515),(1381,53332085841953),(1382,16376406177),(1383,2028404384168011861222355525255174),(1384,2170465435547780508135207559380998),(1385,47283362537527),(1386,19647258394225192691040270),(1387,1711502556964683836),(1388,1053944579265749130),(1389,139102986608828),(1390,2580783),(1391,102814672461867),(1392,309519165923766777377276010522),(1393,129207784136843),(1394,129207784259693),(1395,72846488503903778604712080),(1396,129207784038539),(1397,96218677321870),(1399,13355929156954310008879),(1400,3416427),(1401,139102986403949),(1402,132506990543049),(1403,905332938320978086),(1404,8560226104488653357120),(1405,1080959577744744497),(1406,109412398870107956040917039),(1407,14020088508102268911676),(1408,13577366650333239574576),(1409,7084252354570109820987),(1410,7084401006900703273116),(1411,125359426838732),(1412,72846193365004698659504302),(1413,1026942225236975816),(1414,14496964777),(1415,262466865186225991416331452422),(1416,1094477526070509718),(1417,1998953),(1418,1094477526070542490),(1419,869297544030929050),(1420,12953428128),(1421,139104060383445),(1422,981870486445580315),(1423,119310837670022),(1424,29319845722916825407553568),(1425,12987016787981636993041),(1426,1099011914909311159),(1427,133603213631638),(1428,133605831123122),(1429,12986944727638752886809),(1430,6715398548333900587023),(1431,8154384215269987958920),(1432,1292586425544015904),(1433,29319845722898681519357974),(1434,10551929440923711389721),(1435,1094498968359362743),(1436,8412539550912639918227),(1437,27808651491856696322809878),(1438,18136064199188913963876366),(1439,14027399334),(1440,34155069322960886986653713),(1441,139104597278893),(1442,11806479192865420607517),(1443,16980517057),(1444,13356005721448725102666),(1445,16174940336),(1446,12986944727638752886807),(1447,1099011914909565140),(1448,32342381650910976496230442),(1450,8892375597952793968813),(1451,134702725243050),(1452,1292586425275514912),(1453,29319698112917294823981070),(1454,10551947485558790660121),(1455,10551803340134145040406),(1456,702640708921843736),(1457,12765709902292852490266),(1458,29319845736440270149648410),(1459,16980312277),(1460,23879015370781403396653070),(1461,1139544311153000629),(1462,1589814654229102662),(1463,29319698112943136233275424),(1464,102815746965565),(1465,29319698112917294823981078),(1466,13577312604388730871887),(1467,132506319249577),(1468,106114214789265),(1469,139101174235293),(1470,133605831123154),(1471,2535566147130843000300927109513230),(1472,10551893412126692425745),(1473,1103515514603757734),(1474,72842392754699580916334624),(1475,72846340947973834312122568),(1476,1585381974309830688),(1477,1589839395724034140),(1478,9335137989768072790221),(1479,8966176068551625236614),(1480,1139544858761240749),(1481,1589788262728417302),(1482,37782510927659966457446429),(1483,9298244509318241714317),(1484,76171219033845836348260524),(1485,123159866613960),(1486,119861331779735),(1487,132504104698025),(1488,1900633),(1489,240187873930747283524966146070),(1490,13356163207),(1491,13577312604388260962352),(1492,1585394618693550112),(1493,1562802403186180128),(1494,116010759110803),(1495,1017914133046411399),(1496,1769641),(1497,106115422879917),(1498,15168102569),(1499,133605830877365),(1500,1932097572630626336),(1501,127558517113032),(1502,128108339847346),(1503,12953550897),(1504,16376537304),(1505,139104530301148),(1506,129758143275051),(1507,11584965138294637936671),(1508,1974488),(1509,133604757135541),(1510,12765561280205473407007),(1511,1085497266327126161),(1512,1508759207657734176),(1513,3579082724901046706193),(1514,127558517137609),(1515,8707921672962785788108),(1516,79171347464225),(1517,869297544366383261),(1518,711622071800832030),(1519,1504311682318065678),(1520,96718234826095207838384153),(1521,12282380423),(1522,1292583126337929242),(1523,9335151511563212128460),(1524,846779546229530781),(1525,123617277192009961460531234),(1526,9298212923638247186507),(1527,133606837780693),(1528,309519165813032273038830600224),(1529,134155653800114),(1530,104576695564619044209549341),(1531,13356465095208189386826),(1532,133606502392010),(1533,7969556451925602828336),(1534,12282150963),(1535,134156727500883),(1536,1441249191900184608),(1537,1950076232918024206),(1538,2312442300053332916468614301057042),(1539,8670996651920655474888),(1540,15570878503),(1541,12282151047),(1542,133606837854421),(1543,2292152473388911681105456876044358),(1544,1135041812513890484),(1545,27808651527870649867649046),(1546,1099011915513610422),(1547,1139544860908806301),(1548,9298253519816232632522),(1549,8670987639222433071242),(1550,792729753094414482),(1551,12281339927),(1552,8855306445777454497936),(1553,13577366650333239771216),(1554,1288114707726852118),(1555,76473413581748347780825288),(1556,132506319438024),(1557,34155991687204313848217632),(1558,12765709898993713274909),(1559,1139540460714573854),(1560,66498742345067554189582476),(1561,29319845722916825407553565),(1562,1139536064882999453),(1563,9335115476166841434269),(1564,282280554205729115229634494482),(1565,133606434250795),(1566,11806353092076122865689),(1567,14020088509751939129436),(1569,133056612335814),(1570,132506990485703),(1571,132506990485680),(1572,1085495067505336465),(1573,1504253408134668358),(1574,9335147005764158841032),(1575,869298093987963025),(1576,1085496717980573866),(1577,62871706699349633019265160),(1578,31737992437986521172475938),(1579,1715924790516842528),(1580,1504313881341321230),(1581,1504313885569187919),(1582,139104530170044),(1583,13577902622674797863020),(1584,15168250022),(1585,819750801304248454),(1586,1139516821147566234),(1587,29319845722916825340444701),(1589,1139543212648243401),(1590,846779545692643467),(1591,113256207949902),(1592,76171182131347189529133243),(1593,1058449279075852442),(1594,1058452027854921882),(1595,1135039612953690313),(1596,15385147557460469604381),(1597,133603213631654),(1598,10588913033502559690766),(1599,1026942225773822109),(1600,958569),(1601,2150183021712667094620374800023562),(1602,1044959370579132584),(1603,12282224775),(1604,1998937),(1605,1085496717980852429),(1606,1085495618603483340),(1607,138554706919593),(1608,1139544861915447469),(1609,127558517203150),(1610,34156139337730741036646417),(1611,16175005897),(1612,8892389116999087431897),(1613,11806479192865622130720),(1614,11806479192865622065184),(1615,132506319528142),(1616,16980443317),(1617,10883876259756947619846),(1618,1139539913106481325),(1619,139102986395829),(1620,842273747780214938),(1621,76171182131347188388020378),(1622,1139540462862180509),(1623,1139539913106366621),(1624,16175005865),(1625,153824247165813226898073070772647151149090),(1626,8265136760399987286172),(1627,309514329630174497402702397472),(1628,119310837670039),(1629,133606435135689),(1630,8966167082795464859860),(1631,34155991763778153507848224),(1632,132506990280785),(1633,16309223605),(1634,8966176069101918019757),(1635,1044959372860899502),(1636,72842392754699580916326432),(1637,1135039612953764041),(1638,12765561280206345945159),(1639,10551785325185745502233),(1640,15034163405),(1642,139104597016685),(1643,869298093987979421),(1644,1094477525197996179),(1645,1562766114872803342),(1646,111611974123661),(1647,12765561280206010277917),(1648,1657452763560935472),(1649,116009685147786),(1650,124256626532487),(1651,846779546028163211),(1652,4612122915974116933661),(1653,11806208973588706623517),(1654,819708462119526429),(1655,133606435012778),(1656,14020088505352482938909),(1657,6369384770448288444354576615989274),(1658,1058448728715903115),(1659,133053121486902),(1660,123615100291544634567647238),(1661,114859759342597481028821024),(1662,117269494144196338226946082),(1663,37781330205425513064038426),(1664,29319808829428677921341469),(1665,11806208973589042167833),(1666,122105197422654854925770786),(1667,1049435481946013865),(1668,1139513521471725722),(1669,792729752825897095),(1670,12214067223),(1671,1085463728873529489),(1672,1058449279075868826),(1673,133606435135701),(1674,1085463729074946190),(1675,119861331779730),(1676,1139544860908757171),(1677,8633913992245169733770),(1678,1085463728604979342),(1679,127558516859049),(1680,1589821252104241226),(1681,29319845736440270149992480),(1682,1094478076094881962),(1683,8670987648019868237962),(1684,1085495067438088337),(1685,819740900598399009),(1686,1094478076094660755),(1687,106115020095645),(1688,932341891634348177),(1689,7121294492848293650486),(1690,8117414157133615882380),(1691,8597119583838905966732),(1692,14631223386),(1693,133605830910133),(1694,106114684543121),(1695,96768768688297),(1696,846779546028318867),(1697,12215050379),(1698,10551947455322220896270),(1699,5829873742162616893457),(1700,1360178899908419598),(1701,911194900759269116913597939760),(1702,9298023808193931911324),(1703,98416425255046),(1704,8966135548799832473746),(1705,16616688737389691836617105506075492358),(1706,12282355862),(1707,6567734513308464062525),(1708,788210208669253766),(1709,1017922379652120710),(1710,981838051121045537),(1711,67707557569739948162424879),(1712,18136064235226508149735462),(1713,119310502117542),(1714,76473561110659443088392348),(1715,6862837375892594237487),(1716,16376463449),(1717,10671095894),(1718,11142189231282564939793),(1719,18136064235225958058344462),(1720,15167774855),(1721,57124143269719434202447886),(1722,8892357583554284716208),(1723,824246153117778006),(1724,777517625322378296533493080106),(1725,100616455315594),(1726,133056612057254),(1727,9003020029747459407968),(1728,16175087782),(1729,7018295617251343201569222909452319),(1730,47283362340881),(1731,119310904795302),(1732,1139531665762648237),(1733,927828394320977935),(1734,13577312602188029493265),(1735,1135039612953428137),(1736,7600896314770914394139),(1737,8855274911783164182555),(1738,12987070831177165439005),(1739,16912924796),(1740,15033172023),(1741,12322934001327489499150),(1742,7600923336362504347663),(1743,711622073411887134),(1744,8929021365024385925136),(1745,8929034874177625145458),(1746,8412584591307564245134),(1747,68915892971992665942253714),(1748,8412526042313250930856),(1749,846779545692659851),(1750,846779546095444141),(1751,134702456807590),(1752,810742502202261534),(1753,864790096045736000),(1754,601696894284332867983982583872),(1755,9298244509318241452204),(1756,102816283992218),(1757,124258639724678),(1758,133606434980006),(1759,133606435258534),(1760,121510666330258),(1761,6862977020473640075402),(1762,1080977166776803345),(1763,1134992874514653275),(1764,8264857502583775559738),(1765,34155991763780352531103776),(1766,8892375604000980631728),(1767,1860030631871332366),(1768,1139543212648366256),(1769,12322906976431257542726),(1770,12986944725439192760337),(1771,12987485162342279544849),(1772,986391685037899935),(1773,1135026963334570077),(1774,139104530301116),(1775,6715263404610951700495),(1776,9335151511563211866284),(1777,11140931683),(1778,71032730812578761746538634),(1779,1032515441575152628765896966170),(1780,1876174),(1781,1135028616763613340),(1782,1630427866926506026),(1783,139101174407344),(1784,8633787863964255625246),(1785,623994626140594960057253593254),(1786,123709286932626),(1787,792729753027223687),(1788,12765628834750780792858),(1789,1053965465221275735),(1790,806241102067851402),(1791,824255500577456266),(1792,626466576915257210063367504028),(1793,9335115476167445512380),(1794,1085496717980590253),(1795,86867928883230),(1796,8265100726655300206736),(1797,134702725259445),(1798,130303873360038),(1799,12987016787981905813536),(1800,70729023428980979902259366),(1801,8892357580805304320145),(1802,139101174456496),(1803,1094498968896159890),(1804,1139544860908757149),(1805,133051510874142),(1806,1089994262777110615),(1807,124825538748690652589318155),(1808,13355929156955920621615),(1809,8043492053604476100638),(1810,711654509541335070),(1811,8117274542246028476477),(1812,15167987878),(1813,1769673),(1814,8043735295270669844679),(1815,68915413320611904489668742),(1816,139101174358189),(1817,96768768655499),(1818,60150922525369571753476231),(1819,1089973376687440038),(1820,7121294485151041167390),(1821,129203220398110),(1822,128104850071694),(1823,9298086833846011830353),(1824,824255500577456287),(1825,8375632554165831827623),(1826,6936818041062713122950),(1827,8892199938323725557814),(1828,7121262966551994310710),(1829,7600878243190485016591),(1830,12987016787981637378080),(1831,7600761199081552486428),(1832,8744810635517526139046),(1833,15637733513),(1834,981899631557959818),(1835,1058471821681836238),(1836,129207985979598),(1837,16175112368),(1838,103916131229846),(1839,9298262511619103187123),(1840,13356005721448725102634),(1841,1139540463130976456),(1842,7084252339176946802713),(1843,86871553228939),(1844,7121168378859754864656),(1845,8707921672960638042284),(1846,8966180598540001484974),(1847,134702255218834),(1848,106115020087453),(1849,824254949747736714),(1850,15570804917),(1851,8265069165717538734161),(1852,73752776878049562263527483),(1853,824250001408475270),(1854,711622069653323793),(1855,127555631227030),(1856,133602945179814),(1857,12282380463),(1858,133602945179823),(1859,9298240006267967209642),(1860,564555066033151200969620537478),(1861,309519165923789311318398599185),(1862,15033327712),(1863,12765628834200420999194),(1864,13355924648408021327914),(1865,8043492070650799120522),(1866,132504104689837),(1867,846779546229465235),(1868,70729281732942006387622062),(1869,8892389116999019921579),(1870,1139543211641372845),(1871,133603213631657),(1872,1067456478330634413),(1873,124806650757288),(1874,8412557571359201657000),(1875,68915413320611904489603206),(1876,8412526040113757872262),(1877,106115422871725),(1878,8929151952371149840465),(1879,11695686131284848214050),(1880,1558357077675171866),(1881,106115489980585),(1882,1139513522210095258),(1883,68915671624569631903293594),(1884,68915893003520062491336849),(1885,1094478076094898346),(1886,133603213631623),(1887,8412557571358731862166),(1888,8412557571358731853959),(1889,1099011914574028978),(1890,8929287105995609694383),(1891,16980353237),(1892,842270998598623371),(1893,824254950485901447),(1894,851276548451647627),(1895,100617260589203),(1896,1657454962584387632),(1897,8670987630975357599883),(1898,9298240006267967250602),(1899,5829819707764255350814),(1900,1026923531660001430),(1901,1017926777765699718),(1902,824246153117777944),(1903,47281214840849),(1904,10604142622),(1905,138554707345588),(1906,1135040163179036841),(1907,133601266843678),(1908,86869069873182),(1909,98967590600728),(1910,10551929462364255281166),(1911,8412526040113959207050),(1912,927840490828922958),(1913,981870484633411611),(1914,86446239585456102966550542),(1915,1999089),(1916,16980533480),(1917,8265123242997524987979),(1918,1085491767225467048),(1919,85767678599199),(1920,8929151935873978343439),(1921,1008885483583037465),(1922,8633913996085943459883),(1923,139101174407328),(1924,79171347030045),(1925,711654509138894875),(1926,6862891406993494630427),(1927,102265185058839),(1928,264946673646399610962649014289),(1929,8929251051358054056050),(1930,16242032718),(1931,13023757126250176700438),(1932,279803768724178316658479456278),(1933,12322780866295170981919),(1935,869298093987979409),(1936,11806425149670160719904),(1937,1008859097451470879),(1938,8892393620597305114769),(1939,11806208974138932191257),(1940,1135039063398908045),(1941,166038135464103),(1942,134705208270944),(1943,23878056036510077672480790),(1944,19647110815760756311769105),(1945,1982519),(1946,958553),(1947,114860939934220949031190560),(1948,1876184),(1949,1099011913835569335),(1950,869298093786661009),(1951,130304410247341),(1952,8744693534779314937998),(1953,6936696433977169379421),(1954,10551749296938616569873),(1955,86441553675605619815735313),(1956,711616023278788623),(1957,122408351372412926619615298),(1958,114855996206819640567578684),(1959,96718677692085208581890096),(1960,810745251450986582),(1962,123315045737123898500644930),(1963,31737992437989270488449058),(1964,91284746309640615218200616),(1965,711616025426518031),(1966,6752319075129434103894),(1967,6899789433930282745942),(1968,47283362340895),(1969,50180385215554181418736295569766285346),(1970,106114684526737),(1972,15772442679),(1973,123151074205729),(1974,106390084321065885076029457),(1975,702630267856855126),(1976,981871585957208091),(1977,10551893420373096783898),(1978,86444025660926280027340826),(1979,70729798237268071574225031),(1980,13892272214),(1981,1085466478122491990),(1982,11621836111743126265887),(1983,963137300016918435382201303046),(1984,289712426862532289682567872564),(1985,702608824829468699),(1986,15168037033),(1987,133606434791593),(1988,8966176064703066112086),(1989,12765583798204147130397),(1990,1013357199118032923),(1991,1094507215904841937),(1992,1139545407443238998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2049251,get4 s2049251 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2049251 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd04140828900ad 0x1e4441a86b10d26 0x1e7c3d08f3313c6 0xf4c4848923193a) (w 0x25447b082f91326 0xe449d8049117a 0x2a7c6068dcc80af 0x2b5a358c98b131e)) (q (w 0x1bde5448c150cd6 0xa04144898d1ed2 0x278c3c888350682 0xc1464e879f0f42) (w 0xf4c4918f330d62 0x22f44a880571ec2 0x24ec02489091326 0x30f443c40498072))) (q (q (w 0x27846458b0880af 0x30ec37f46b18c2e 0x278c3c888350682 0x3d3c1e9879f0f42) (w 0xc1425647079e66 0x1b34383875185f2 0x264c7998f69182a 0xd02383c9231212)) (q (w 0x3582413c9e30f22 0x1e7c50883870712 0xa243a883d3104e 0x24ec4c38707131a) (w 0x264c01c89091246 0x87c710470792a2 0x1bde30b86f6905f 0x12602485e30e0d)))) (q (q (q (w 0x1c1e3948a1710f1 0x313c4294a118f2e 0x153447c81b895af 0x1746a885e50a6a) (w 0x33bc60d800d00ce 0x25ca576c0390c2e 0x17cc23e8d8309a2 0xe3c33581c517f2)) (q (w 0x1f2c1d986ff0e02 0x291454988350e52 0x6da2f9c77b0efe 0x100403c8c7f0412) (w 0x239c4c2889b10a6 0x55c0b8815d060e 0x18cc3f88a9f0c8a 0xb8c121839118c2))) (q (q (w 0x3da44c585f305be 0x3429a8d508be7 0x111c24585e51836 0x17cc04d89731202) (w 0x305436686d50da6 0x242449d898b1ed2 0x248c02489930072 0x1c1e383877e8be7)) (q (w 0xb8c1c68a110765 0x2a7c6944a118e0e 0x1ecc2424b09931e 0x12942d187b38fee) (w 0x2bf432a8aff043e 0x1e543c885c51066 0xbf41808a590766 0x259417c8b090cda))))) (q (q (q (q (w 0x29664b988e51312 0x12c42d187b3043d 0xafc3818e210caa 0x315215fc8330ce2) (w 0x2c0434b836309f6 0xc944c788e70cda 0x23944c483310656 0x2bf46f186968963)) (q (w 0xafc2588b090cda 0x90c12287950b8a 0x25cc35782dd0682 0x3de215fc8271026) (w 0x1dec52283b702e2 0x25cc4298a59057e 0x23c04a809b0112 0x24242f9898d1422))) (q (q (w 0x12449d89930072 0x2b5a15fc9230d5e 0x90c3198a9f060e 0x1c1c16f82e305f2) (w 0x12401c89091246 0x2bb44808c068683 0x1b4c1a0809b12e6 0x24244c58f69182a)) (q (w 0x3dfa1a0c9230072 0x1cd41dc45f382d2 0xe34122871d0be6 0x71a338c2470722) (w 0x1a5a1c7c3af071e 0x1c1c17143af8cda 0x23944c489650ce2 0xf5c1ec89231212)))) (q (q (q (w 0xb7417c84228e0f 0x12c457e8b088847 0xee43ca8ab90b8a 0x1c743d585f3043e) (w 0x25941c6824505b6 0x25cc04a88e51312 0xb6e04488530136 0x12c64c783311611)) (q (w 0x1fe438f8cf90685 0x12c457e821f0fee 0x108c3bd8a4515e2 0x25cc429820905b6) (w 0x23c04a809b0112 0x226c1a0898d0e0e 0xf2c1ed83d907ae 0x248c4728965057e))) (q (q (w 0x24ec4c980391212 0x331a15fc6af0092 0x12e422386431976 0x26347b48c150da6) (w 0x262c15f82810512 0xe448489231276 0x17cc38e42bf930e 0x248c15f8f3285b7)) (q (w 0x1df417142bf917a 0xedc3f887950722 0x1ca41c783b88683 0xb8c3bd877f148a) (w 0xd041ec83d70ce2 0x26c2f089728683 0x23944c489650682 0xd0645e8f8d1246)))))) (q (q (q (q (q (w 0x2c1c2238643198d 0x3da460a86d30972 0xa244c689231316 0x264c48483410502) (w 0x3ccc49d8039057e 0xc40ea42bf9246 0x2c7422b802d0406 0x179c63086370bd2)) (q (w 0x109a1a0c1570c2e 0x263c215832d0186 0x261458e85a315fe 0x80c2f38b1c8687) (w 0x10ac17481d4871f 0x179c29a810505d3 0xd047b486cb1652 0x209a1ebc1571246))) (q (q (w 0xd0c215883305f2 0x248c1c7898d0bce 0xd7408182e88687 0x3da41eb8c1506f6) (w 0x12415f893b0682 0x109a174c1571246 0xa241a183418796 0x24ec1c782e9131a)) (q (w 0x12415f80391212 0x442174c993130e 0xcfc52541118b6a 0x21e41ed8111076a) (w 0x81410188531136 0x446357896503ae 0x3d321a1c5a30e01 0x3da460a85e70d9a)))) (q (q (q (w 0x2a7c37743d79246 0xf663808aff0d9a 0x168c211c5e71309 0x20cc1eb898d07b2) (w 0x2d8a1ebc3b70f22 0x20cc23e89850fb2 0x3da437b86690bce 0xf5c1408289131a)) (q (w 0x4441a089231212 0x264c01c893b05d2 0x1264c38049057e 0x3cca088c0870945) (w 0xafc2f189230092 0xc1408a898e8093 0x194c16e866b05f2 0x184c30b898d0512))) (q (q (w 0x209c3cf8418857f 0x151c340844685d3 0x263c5e08115156e 0xa2417482f9060a) (w 0x2a143638f69131a 0x1b444c5833f070e 0x248c7b4816285d3 0x2f045848c928683)) (q (w 0xc0c4c78a9f10a6 0xb7415f82f9060a 0xecc3ca877d0b8a 0xba41a0898d0512) (w 0x15a15fc6d11246 0xa241d987910f3e 0xba41a08389131a 0x2424491893b057e))))) (q (q (q (q (w 0x15e4c380490072 0x3cca174c6db0a05 0x58a02bc92300ae 0x15c4a841638c2e) (w 0x7f45dc880880af 0x15a44c688791c42 0x2d3c37686130c2e 0x175461a85c90c86)) (q (w 0x377462e866b0b3a 0xe1e4c3898b0da2 0xf4444d83cb1e66 0x248c49d895100ae) (w 0x15e02480391212 0x6fc45e838f03a9 0xe3e0438157023e 0x25ca1ebc3ff0e49))) (q (q (w 0xf6623e84911b36 0x17da251c91307ad 0x15a417185f9017e 0x20243768a5f146a) (w 0xb3416986431016 0x19ac34684471c42 0x37742ce84c30a92 0x1b1c30984a30e1a)) (q (w 0x1b445a3898b150a 0x377205fc98d0512 0x184c2518e210cd6 0x23e461344a38da2) (w 0x1c32258c43d0882 0xffc32185f38b82 0x42c5a7835d1df2 0x171425186c30962)))) (q (q (q (w 0x262c19f83b30f2a 0x263414486d1168e 0x242449d804902c6 0x1cac15b44b18072) (w 0x2a1405f84a31016 0x58c4c682890962 0x1244c380571246 0x3ccc49d80391212)) (q (w 0x23c38f42b79246 0x34f445e44b1812a 0xc04429822d0962 0xb7417c82fd060e) (w 0x23944c4896505c6 0xd72338cb47131e 0x1b0c11d86f78216 0x1c32383c68d150a))) (q (q (w 0x128c38346d78dae 0x377462e898d0986 0x242449d81630da2 0x2d1c15b83cb0072) (w 0x1eb2251c0570092 0xbe418388531e3e 0x18ea1c7c38f05be 0xaec34c869708c2)) (q (w 0xe3405f4707856a 0x19c2392cf33067e 0xe4c1ae836d01ca 0x1a3411d878d017e) (w 0xe3c6ee8c5d0986 0x1cac4c387250772 0x297c1a0898d0512 0x248c79984a31016))))))) (q (q (q (q (q (q (w 0xf2c0248b47131e 0xe44848057056e 0x58438f40bf9276 0x1d943cd83e902ca) (w 0x335c45e4161845a 0xf5444d878702e2 0x2fc123824502c2 0xab416687250772)) (q (w 0x202c144868d0e56 0x3174251898d0986 0x3ccc1a086d11bba 0x23944c48965168e) (w 0xe448489231276 0x104c4c380490df2 0x15e15b83cb00ae 0x363205fc6750d55))) (q (q (w 0x142435641619026 0x31742e9889a82cb 0xafa122c3cb07a2 0x91e1228923071a) (w 0x9141238f7d0769 0x22f44a889231f1a 0x2424491893b1e66 0x178c02b80490072)) (q (w 0x19141eb403980ae 0x3be458385cf18ba 0x15c024898b14da 0xe64918f330072) (w 0x379a024c9fd05bd 0x33e202bc5a302e2 0x91e0e081c5012e 0x15a15bc6171b75)))) (q (q (q (w 0x1e843c881710f12 0x129c7c040578f3e 0x17ec380870319f6 0x20ec5e685890bf2) (w 0xbe402687e30fe6 0x168c0b88057193a 0xf4c4b285e5130a 0x7ac357893b1326)) (q (w 0x18e46b4404d930e 0x1bfc5ba85fd0d9a 0x1e9c41a8ab9146a 0xafe27887a10f4a) (w 0x19ac42983230d55 0x1c0c4c784e309e6 0x1e8441a8e0f0bf6 0x316a1a0c7a7146a))) (q (q (w 0x1aac179866509c6 0xe3618b8679052a 0x239c4298dd71985 0x10da1c7c31d0646) (w 0x192437f88e706c6 0x13ac35586ad0cd6 0x239a1c9c96509c6 0x15a466186f50c92)) (q (w 0xe341c783930bfa 0x20d43cf8a8d0d5e 0x16c43d38a350f42 0xf621c6c3410b5a) (w 0xe4e1798665010e 0xe4c14a875d1bfd 0x10e43b443d5942a 0xf5417c869b08c6))))) (q (q (q (q (w 0xafc2fe866b0ad2 0x25941c6898f09e2 0x2a3435783851312 0x28d43d28ab90f3e) (w 0xd042d685b10f4e 0xe3e18b838e871b 0x91c67c812510f1 0x26244b284eb1eaa)) (q (w 0x49467c43d591ca 0x21e42bb8f55048e 0xe3c67983d50bfa 0x274c472898912ca) (w 0x1e9c51a879f0f22 0xafa123c93b0682 0x2634123898f0cda 0xf4c20d8247871a))) (q (q (w 0x7ac01c893b1326 0xe360268973130e 0x12b2123c2470071 0x327417c838f8d26) (w 0xf4c0268973048e 0x24ec4c381eb1326 0x285412c8dfe87ab 0x1bd431c83710cd6)) (q (w 0x23944c485fd0ad2 0xbe41c680390d5e 0x264c1e98247193a 0x263c278893b03d6) (w 0x1344b9898707aa 0x37fc14a8f5c87af 0x1bfa1c9ca150726 0x19ac5ba83e99902)))) (q (q (q (w 0x2a3455c88350726 0xf5c3f487ed0fd6 0x25cc1238c9d05f2 0x7ac4c983d3009a) (w 0x3a144c7893b130e 0x28b21c9c03907aa 0x1bd437785690d9a 0x263433683710c72)) (q (w 0xf544c784f10726 0x17ac1c68247193a 0x23944c4804d12e6 0x1abc49d899307a6) (w 0x1364c388bd03d6 0x1992123c5a31991 0x19521b8c2c1059a 0xa243368e1f0f7a))) (q (q (w 0xc1420e879f107a 0x1d4464e438d87a6 0xf4c2f2898500ae 0x22f40f5893b1326) (w 0x15e0268909130e 0x1c0429e80f706d5 0x2a4c41a83b50b12 0x5c45028757148a)) (q (w 0x1a1464640f78b46 0x384a1c9c6ab0d5a 0xf5e1c983d58a22 0x1ba2231c57d0de1) (w 0x70c170801f19f2 0x28a43cf89d313c6 0x23944b282f9083a 0x242402b89730136)))))) (q (q (q (q (q (w 0x1abc45e81eb009a 0xe144c3899307a6 0xe6a251c93b0072 0x47c4f184a79a92) (w 0x142620e8a290f3e 0x19921c7c4a3071d 0x2634546866b07b2 0x27e43cf82bf0502)) (q (w 0xc14278841d15aa 0x3dc4c2838f131e 0x242402b89730136 0xe1445e81eb009a) (w 0x24ec4c983d3130e 0xeca026c6af0072 0x91c4c240578512 0x24ec4c989870bce))) (q (q (w 0xca447340f7809a 0x2344298247865e 0x30e215fc2f915aa 0xe3e1db83b301e6) (w 0x3de4c38acb01ed 0x239a1a0c341061d 0x4c12582f30526 0x3a1440c8e411ce6)) (q (w 0xd0464e82f90622 0x3dc4c7893b07a6 0x1342f389850b46 0x128e4c989870072) (w 0xc1451c84f1061d 0x26142518909061f 0x264c4c3893b0bce 0x2b2c07b898f009a)))) (q (q (q (w 0x28d4099404d930e 0x10743d087a7106a 0xf4c4c382f901ef 0x452099c93b1326) (w 0xa0455444a38cf2 0x28a41d985ad810e 0x35541cb811f067e 0x10743cf879104b2)) (q (w 0xe449d899307a6 0xd2c34e8a308b63 0x9646aa8e371c66 0x242402685b105f2) (w 0xd0420e404d8072 0x26142d1893b07a6 0xd064c989870bce 0xd0417c82591c81))) (q (q (w 0x242401c804d117a 0xe5c7198dfc809b 0x16c612c83419aaa 0x12b445e813312a1) (w 0x3c427b8b0e8267 0x383c1da8095011e 0x28144ee8a39179a 0x1e444e985a302e2)) (q (w 0x1e9c51a879f0fb2 0x19c61e98305083a 0xf66248841707b1 0xf4c28485e5082d) (w 0x261401c893b1326 0x193409983050ce2 0x24ec4c9898711ca 0x4ce45e8951009a))))) (q (q (q (q (w 0x3de1e980f7130d 0x264c07b82f90959 0x4cc4c6838d1276 0x24ec4c48965117a) (w 0x25440268993130e 0x3324187898e81ef 0x261c2f389850b46 0x3dc49d8993009a)) (q (w 0x261c4a88acb12a2 0x3de2d683b6809b 0xed2099c171140a 0x274c3c889dd183e) (w 0xc3e0b8841d0f3e 0x380a20bcf5d1c6d 0x2a7c65044ad988e 0xe42d8898f1ef6))) (q (q (w 0x137424c4509809a 0x27c42c884b7142a 0x19946ee8bc30592 0x30d226ec67d052a) (w 0x29b477c8c5d08ea 0x3a1426e8f888b23 0x3b1c61a8e0089bb 0x190c385870d0cf6)) (q (w 0x38dc65086dd06ee 0x262c12c8e8309ba 0x242c42944dd8072 0x3be47a885690c72) (w 0x16b617c8e8514da 0x8ec36e83771bc1 0x16c41cb85ad1c6e 0x142434984dd04b2)))) (q (q (q (w 0x1344c380391212 0xedc5e2858a89bb 0x10743cf87910fb2 0x261458e889b07a2) (w 0x16744c585c1186a 0x16b62408a3e8a13 0x2cfc22b803f04fd 0x94c3568d290c6a)) (q (w 0x145c35646718c82 0x27bc332463f8c7e 0xf2c15f82810dea 0xafe4c5850312e6) (w 0x1b6c15f84711c05 0x19d450e8dd11486 0xafe31e8ca11316 0x1c8412086af0dd1))) (q (q (w 0x90c00d80f30c66 0x387c16e83b70766 0x2b543cf89e30f22 0x239a342c289083a) (w 0x45442986830ce2 0x259434282f90606 0x32841c2893b11ca 0x19c64c680390c7a)) (q (w 0x31145dd82e90e25 0x18c4473868311a2 0x226c1c38241176a 0xafc33883cb07a2) (w 0x24ec4c5863d1942 0x19ac5e142bf8072 0x18e459086970b3a 0x2ae45368ef90ad2)))))))) (q (q (q (q (q (q (q (w 0xba61e5841d0f4a 0x1f4264848b12e5 0x17f422384e309e2 0x15a458d873108d2) (w 0x94c5d886ef0c6a 0xce419a82370c8a 0x1e9c51a82d71316 0xc1417483cb083a)) (q (w 0x13426e82bf131e 0x1f601c8951130e 0x18d458d8af70af9 0x19c632282531762) (w 0x1b7432185090e11 0x1f433888e71942 0x137415f898f060a 0xe449d8951009a))) (q (q (w 0x1c14589869680fb 0x1e9455c807d0cd6 0x263c18283cb083a 0x254426e804d057e) (w 0x5742f388bc80fb 0x19c644d893b163a 0x26142f383d91179 0x19c41da86b91f16)) (q (w 0x1f42048abd1136 0x2a343ec82e91322 0xf2c20e879f0f22 0x263c18289871276) (w 0x13426e8951057e 0xba62b48bb080fb 0x1b742ce88e70bf2 0x15f21ecc70b0e1e)))) (q (q (q (w 0x239c36d82531b0e 0x18e465086ef0dea 0x25cc1ec866b0d2e 0x1de455c8a3509e2) (w 0xf664c387a50f4e 0x2ec4338c4690c69 0x1424473864304a6 0xe4385870f0dba)) (q (w 0x19c42be468d9276 0x1bd447386db04a6 0x2b6a338cca10dde 0x19c43218447186a) (w 0xf4444d868d0cf6 0x24ec4c583d9083a 0x2e8459043d98072 0x1992338c643060a))) (q (q (w 0xb7414083b11d62 0x1fa41218a5f0fb2 0x11a42fc86350fe6 0x17244c286f50ad2) (w 0x190c33883d11136 0x19f4387859d0a12 0x261c49d807d07b2 0x13415f898f060a)) (q (w 0x121203ec4dd12a2 0x19bc278889b02ce 0x1a5c34d828d0cae 0x1ddc31c86450d6e) (w 0x1c7c38d87bf0d0a 0xedc1d9801b01e6 0x20f470f8ab905ba 0x1e7c3d289e30f22))))) (q (q (q (q (w 0x25941e5841d15aa 0xc1401c838511ca 0xa3649d898d0512 0x1e7c4f187911af1) (w 0x26341448305083a 0x37821ecc0391276 0x2ed447385098dba 0xf4444d83870482)) (q (w 0xafc4c7828d07b2 0xf6649d89870072 0x27432b81710909 0x1ddc39b87bf0d6e) (w 0x13c427f871f0e36 0x1a6c00d80f30cde 0xb741db83b30d2e 0x1e4441e8e1f1572))) (q (q (w 0x1e7c3d2863913c6 0xc1420e8ad50d0a 0x11a42be44858512 0x18c437786f50db6) (w 0x19bc3218c368cdf 0x1a547ab466f9316 0x1e7c409841f0d2e 0x19c63bf89e3146a)) (q (w 0x19c416e82431c6d 0xe1c120866f0cd6 0x12141e883cd1136 0xa341ec823b055a) (w 0xc1403e898d0512 0x259426e82bf131e 0xe1449d88e51312 0x1344a889870072)))) (q (q (q (w 0x1f64a889871596 0x3274146c2f90b61 0x22f40998984857f 0xe449d85e30bbe) (w 0x178c2ef8f708267 0x274c3c88132870f 0xf4c03e82bf0f3e 0xe44a8893b1326)) (q (w 0xf6604d8a048267 0x18f4242cc990de9 0x25ca26ec07d1316 0x178c2f083871eea) (w 0xc1464e879f13a6 0x254449d84dd131e 0x4cc484899300fa 0x13762d58de68267))) (q (q (w 0x274c3c880f70385 0xafa07bc0391276 0xf4c01c80f70f3e 0x26c59e42bf9276) (w 0x25cc15f89090512 0x178c2f08387117a 0x24ec4c983d300fa 0x4ce099898d12a2)) (q (w 0x2bba146c28d0839 0x1e7c14642bf8902 0xe1c4a8803901ee 0x24ec03e85e3117a) (w 0x1bd436d8c8c81ef 0x262c3408b070de2 0x3cfc20b8038851b 0x226c36e85d30e1e)))))) (q (q (q (q (q (w 0xf2c1e882451cf2 0x254401c893b01ee 0x28ba07bc07d0266 0x105e3848a510c02) (w 0x105c36d851311a1 0x1b7471b44179316 0xf2c1228e790486 0x263c182841d05c2)) (q (w 0x1df44a88039082e 0x70c4e9879f0eb6 0x22f42f089730136 0x24ec03e83870bc6) (w 0x91607b89090266 0x19ec34b8b070b75 0xafc4c7898d060a 0x2ae4122866b051a))) (q (q (w 0x70c3ab875b15e2 0x25cc07b89090136 0x17841c388bd130a 0x24ec4c585e30bbe) (w 0x3de099807d12a2 0x714121811f0735 0x178c7b088bc8267 0x254407b807d048b)) (q (w 0x168c5988f4680fb 0xa365cc86a681ef 0x12cc02582bd00e1 0xedc3818121024a) (w 0x1cac41a8b5f034a 0x1fcc3f589f30ea6 0x30a025c15d07b6 0x1f4213842b0656)))) (q (q (q (w 0x30e04682de80e3 0x257c48b83031641 0xfcc1fb88d4870f 0x12ce56f82de882f) (w 0xd02337c9e90bf9 0xa74636467184ae 0xf2416184108d03 0x13dc21b4411878a)) (q (w 0x1c6c3a48176886f 0x7144fe82e28d0b 0x1a5616383c68d1b 0x20d479b46a785a2) (w 0x1ade4e987e90eae 0x2246c585e510a9 0x1ba632486ac8d73 0x2d942fc85631725))) (q (q (w 0x156c2af8c128e0b 0x34e42d1871b8e0a 0x134a392c157030e 0x1fa44f98a8d1dda) (w 0x157455247318fe6 0x1cc639885fd0abe 0x2baa39bceaf07cd 0x1740dc47498162)) (q (w 0x28a23bbc3c70ea3 0x185c25c477b8112 0x19fe33f86648f0f 0xa323c4c6e719ed) (w 0x25c342478d8c92 0x1b0460a40918122 0x179c44e46858d7e 0x371c2da86bf9116))))) (q (q (q (q (w 0xb4416481148d83 0x1ece5c289c08f57 0x1ef6050829d1551 0xbda33fc2990cfd) (w 0xc0c3bd4827816a 0x27be35e86328ef7 0x18f449749fd9dee 0x1e36196878c9423)) (q (w 0x371442884f110bd 0x2ecc1608b16942b 0x28e60af8b32945b 0x27f2525c3571c35) (w 0x191431a49fd8c7a 0x1b4c2a986f094b3 0x6e407e811d06be 0x1982552c23b058a))) (q (q (w 0xa9c66e8083098e 0x1af408e87770372 0xd6c1a883c70da6 0x6e421d80829597) (w 0x1bbc2a8811d0afa 0x2b5e14e8e3d0dea 0x20ac56b8acb1225 0xf1c55a835106b6)) (q (w 0x110437084629597 0x3f40dc80830876 0x2e6a1afc35f001a 0x1bc4377808308ea) (w 0xde41bd87770372 0xf1c5528acb06be 0x2ec43758c9286bf 0x1b9c49747778d7a)))) (q (q (q (w 0x18e432489cb1216 0x75c37886ef0ad2 0x1ddc3c44acb803a 0x20ac57585e91596) (w 0x1dde10a81cd156a 0x1ddc565c6e71091 0xd7c1f983f70776 0xd7e10a81c9039a)) (q (w 0x17f42d184f312e9 0x2b1452d47778bf2 0x743bb87f30f52 0x2b16373886e8eef) (w 0x2b2c3bb8ad78ae2 0x153c23a857c8eef 0x16b2565c6f10dde 0x24b418184f3011a))) (q (q (w 0x1b9c52d8d391242 0xa4471e882a8b5b 0x21241d1883e95b7 0x743bb85ad109a) (w 0x198437a8adb14c6 0x10ec26184b70afa 0xdec37085d90d7a 0xf1c1408acb0aaa)) (q (w 0x75c55a835f035a 0x7242f385e9039a 0x1c94459435f842a 0x26722d6c3c70dce) (w 0x24042be47259dee 0x1bd437785510d7a 0x1e241a8882b0c8a 0x75c2d683bf154a))))))) (q (q (q (q (q (q (w 0x1dde1af8201156a 0x142c324832f0d59 0x168c2b88b2095b7 0x34e4437892f060a) (w 0x20ac56d86e714b6 0x2ad41e583f307ee 0x11542704adf8bca 0x20ac14b82310152)) (q (w 0xa9c0518b2e95db 0x2bb411a827d04f6 0x12dc2be86610dea 0x1af421d84c3097a) (w 0xdec37085d906b6 0x1ddc2d68acb0aaa 0x75c00e8a6315be 0x179455a835f0402))) (q (q (w 0x16b618a82f28aab 0x283460847778522 0x38f412686f50dde 0x1ddc55a882b0636) (w 0x298e12d82f6849b 0x6e412080d119c9 0x8cc53183bf053e 0xde41bd834f1596)) (q (w 0x346340824d06a2 0xeec41587490499 0x2b43bb80d107e6 0xd3e55a835f0aaa) (w 0x1b8435e88111909 0x2a9456585c70b86 0x61c1e38ab5046a 0x1af464945558bd6)))) (q (q (q (w 0x1bd43778c110b87 0x20ac322834f0b8f 0xd7c100834f0aaa 0x392c4594555956a) (w 0x15541a887888e93 0x25f454789ba8aab 0x20ac32285c69023 0x2ad42aa83f307ee)) (q (w 0x2b2c0dc4555869e 0x36a22e3c37906f6 0x33414885c70c8a 0x2ad406883c70196) (w 0x32e10085eb030e 0xeec415831b1a0d 0x2ad406583f307ee 0x34405382248197))) (q (q (w 0x28417940d18d02 0x20ac176831b045e 0xd6c06883f70776 0x1bd4377837b1822) (w 0x2ad41a785550196 0x343409640cb86be 0x1ddc7c38da881a3 0xc1457f801d125a)) (q (w 0x1fac17c892f106a 0xf942fc8ce9170a 0x24cc44883510ae2 0x296c3c4892b10de) (w 0x73410b81d70dce 0x32c10985e71576 0x4b61948b4a8197 0x9361a487bd0499))))) (q (q (q (q (w 0x3bdc37a85511cbd 0x4fc6aa42ed8c7a 0x29e1aa824d014e 0xf8c1a7c3a70459) (w 0x12c46828b21083e 0x27cc41a8cfb038a 0x5ac3f987eb0f52 0x168c38281290bf2)) (q (w 0x17942f4899f1196 0x1b8c4d988f712de 0x13c417689c086bf 0x15561ab87e90bfa) (w 0x4a42e3c09b0389 0x23425983868e0b 0x267c43085a30606 0x232c2f381c90402))) (q (q (w 0x15544e989e30e0a 0x75c00e835f1302 0xd5c37189c514fa 0x29e053821486bf) (w 0xd7c05381cb1aa9 0xd5c3718e1d110e 0xc143d940a78196 0x27144548ce907ca)) (q (w 0x1b8c53e801d1c3a 0x7342f38abb049a 0x75c0538213042e 0xbd2053c0cb06ae) (w 0x368a065c31b0496 0x18f435841cd8dc6 0x9360078eee842f 0x64a1afc6d1169d)))) (q (q (q (w 0x19821c3c011001e 0x1a433244b3980e 0x17a42f282990cfa 0x149c513895e8aab) (w 0xfd44d246b18a42 0x9d4642478987f2 0x1ef639386968f67 0x298e194832f1055)) (q (w 0x1552552c3f91d41 0x169451c455587f2 0x2d0c2c983c69473 0xf0a56fc3f9058e) (w 0x164c1e248319062 0x3b0c5e14aed8e1e 0x26d47894aef8da2 0x2bf61fc8c7295ef))) (q (q (w 0xe4a34ac3f90d29 0x244416086db095a 0xe4e1fc8695078e 0x164c256c3f91d39) (w 0x1a561828ba68b27 0x3c488c221072d 0x176c4784b098016 0x383a221c443088a)) (q (w 0x383a3f7c6950fde 0x2672467c4f1119e 0x2152587c9c30b46 0x1fca589c8630b46) (w 0x388c466475f8ebe 0x229c1f289c29637 0x229c0af899c963b 0x383c51b89fa965f)))))) (q (q (q (q (q (w 0x20ac12683c89667 0x9341c383c8967b 0x16cc2d787b6870f 0x16ce2ce85fa8b5f) (w 0x1c6a59fc9f31a89 0x28045af4b5382e2 0x242a500c6b7067e 0x1b8c4544b758c72)) (q (w 0x3b607686a09727 0x1a861708add0769 0x25f256ec2531c6d 0x217205fc97f017e) (w 0xb641db4b998902 0xb663d38797083a 0x1b445368d171e75 0xf0c552824c9737))) (q (q (w 0x17bc67086f4974f 0x89c70b45ef8ad2 0x2f161ab8bb99d7a 0x3d7a603c297078d) (w 0x1e40db4c1f8306 0x1c0048192986f 0x1a9c14c86629873 0x3c7528eb49877)) (q (w 0xe1e4158386987b 0x238e0c8818f11c5 0x2cf2603c3f7180d 0x20aa59ec3f507f2) (w 0x240cc4c4186f6 0x1ec0d94c45800e 0x30de2048c36988f 0x175e20485d71b11)))) (q (q (q (w 0x2442584c82b1611 0x168c5a94911844a 0x121e02a8486989f 0x316e1c4838b1e5d) (w 0x1cb63cf83910e59 0x19f633e84091bb9 0x88a634c1570d4d 0x31b61e18a7517c6)) (q (w 0x6161d9818505c5 0x22fa639c6171db5 0x25d263fc5e50bd2 0x320663f88bb0bce) (w 0x1b8c63683571195 0x9741134c8b917a 0x2f3e33b8bce991b 0x20aa663c3510789))) (q (q (w 0x2f5c594867906a2 0x111c46c86170c82 0x2f3e5e78e5b0c7e 0x334e4be866d12fd) (w 0x21266bc3f311cd 0x1aac07180e100b2 0x102420384c480b3 0x2e4e5c9889a810b)) (q (w 0x3c00580110fcd 0x26fc2d1899a8fcf 0x103416781b299bb 0x198c1618e6a99c3) (w 0x1b0c37b86c499cb 0x33ce36a8ef68def 0x33de0b981750e3d 0x26427284eb0a51))))) (q (q (q (q (w 0x135426785870126 0x19d45218a1c9a0f 0xca44264a1d8c7a 0x290e27184f30d56) (w 0x1bba6b0c6d50ddd 0x77c44a4d798d7a 0x2f1e1448bc69b07 0x13c44ae86831485)) (q (w 0x36a6160824c9b47 0x77c6e2c15d0385 0x2cfe59f87e29ba3 0x375e240815f1681) (w 0x378e41580111c2d 0x231c452809b1ba1 0x3bd26e8c94512fa 0x22fc44e809b03be))) (q (q (w 0x217a6fec93d12ea 0x7a44204dff8d36 0xffc6f04e0183be 0x2e9c5764e038476) (w 0x3b5c4644a6b94d6 0x2e9e4158e1695db 0x1b12709c5e71bc5 0x37f2362c37706fe)) (q (w 0x18f46044dfd9a8a 0x24e4503897c9813 0x251c14489ba9c3f 0x218c4fc885e9c47) (w 0x384a720c84b10ba 0x2344fc4e139d46 0x392e4bb88571cee 0x2c2259fcb3f17e9)))) (q (q (q (w 0x8ec19b4b098022 0x16cc3874e79846e 0x1dfc1668a350b67 0x38046a388429d3b) (w 0x24e404d88b49a8f 0x3a8613a839a9c03 0x1d5c52282890309 0x35ba0c2c75b0efa)) (q (w 0x359c4a34d6f8512 0x3abe6c689469acf 0x3ac64bf830710a1 0x1df41e58bbf140d) (w 0x2d7a0c2c75b030a 0xc1c6c64bbf83be 0x37f66fe88929d87 0x3a8c6938e570499))) (q (q (w 0x3b5e1f684269caf 0x227a777c5b51c1d 0x3e0c49d4f1383b6 0x2abc79787ba9e3b) (w 0x29d408f824311c6 0xe641cb8be3078a 0x238e24a822e8f77 0x22d44458f0b15c1)) (q (w 0x23342f48c7f118e 0xfb479e4aaf8bd2 0x100c1ff8b0895c3 0x2d4c786871a9e6f) (w 0x3d3e71c84269e9b 0x280600c83db1401 0x26bc4b688a7128e 0x28027a8c9c311e6))))))))) (q (q (q (q (q (q (q (q (w 0x26844cb88e912ce 0x3da500c93d113a 0x2b2c38640f783d2 0x3d5e2038f538dba) (w 0x3d7644281fd12b9 0x3d7e0f581e510e5 0x31725eec1eb17b9 0x36ca7b0c6d11596)) (q (w 0x1c341688f67880e 0x6027b8c6d11786 0x2d4c0ab89351456 0xe847b8471b8e36) (w 0x1be453e871b0b3a 0x4a42b88a39112a 0x22dc4398f5f12a2 0x27a238dc5e512a6))) (q (q (w 0x27044308a030112 0x17ea501c5710dc6 0x2ae43f485fd0bde 0x13fc0e2875b13a6) (w 0x280c429898f0112 0xb8474e88e69407 0x90c129808909fe 0x4a41cd8853131e)) (q (w 0x17b47b08a03023e 0x1b8c4434a0385f2 0x280c74ec8791457 0x109c7ab8f610412) (w 0x10142f68b47084a 0x447518ba69407 0x3c00588ea974f 0x3d8446548eb8022)))) (q (q (q (w 0x280c7abc8bd0dc6 0x109a501c4050bda 0x10145018f7183ae 0x191477c8e369407) (w 0xfc41ff8f7d84a6 0x2c227c0cf371eff 0x84419583251ea6 0x17b47c08425084e)) (q (w 0x3e062f684431ea7 0x29d47c1ce930731 0x109c1088eb9078a 0x280c7c04f89884a) (w 0x3df479b4a038bca 0x3d5e7ab879907fe 0x38940f281df10c9 0x109419882109c4b))) (q (q (w 0x26c43f34f81884e 0x1c6e501871a8fcf 0x280e38284f116b1 0x26c278815d16b5) (w 0x2194442887710e2 0x3dce78e8f7296b7 0x1eea7c5c1850e09 0xbe475c83991d2e)) (q (w 0x10fc7a947bb884a 0x17b47ab4f538bda 0x82479e4f57918a 0x23ae4cc88ea9f1b) (w 0x3e34341832715cd 0x1c3a573c4050bae 0x4cc17041ab8356 0x16ca099ca5f13e6))))) (q (q (q (q (w 0x2b9c2d9c2cd142a 0xcda573c4050bda 0x1fcc57382d7168e 0x101421284270412) (w 0x28545d085fc95cf 0x1fcc573832d04f6 0x82417c8d8b0266 0x3d4c2028427084a)) (q (w 0x3d5c7a984051ee2 0x2b9e3828950880b 0x3d5e3f98f5393e6 0x17f47c6c57112a1) (w 0x3d5e6d18f571f27 0x2be627184f115f1 0x3d7c4398f57129d 0x3e5638d8405116e))) (q (q (w 0x17e42ce86dd0e19 0x3e662b489f69f2f 0x2b9c4e987e91f2e 0x3d7c439894f080e) (w 0x3e6e38d8405116e 0x2134197864115f1 0x17f427884f312ba 0xba445b8f5f129e)) (q (w 0x3e6c6d98f530fe6 0x3d7c439894f1f2a 0x3d4e38d8405116e 0x3d5e7af8f5710e5) (w 0x24d44ad815d1581 0xf2c1fa895d102e 0x17e47cb84f10b3a 0x1fa43ab8a450bfa)))) (q (q (q (w 0x3d4c44a8ae713a6 0x22dc4a788731ebe 0x2b067cc871b080a 0xcbc57c827d00b1) (w 0x13c4279895d109a 0x2b046d98f9309c6 0x3d5c57389d30fd2 0x21cc7af8f530426)) (q (w 0x1c6c20288b7129e 0xc9478f40598bda 0x72c17c84a6880b 0x100c38dc427084a) (w 0x732560c7f314be 0x7364738e130022 0x214c7b086e310c1 0x100c5608405011a))) (q (q (w 0x17b45278443039a 0x16cc21241cd8bce 0x17a42018405168e 0x13c45a387e68b67) (w 0x3bac47385710bfa 0x26020e6c1cd0b66 0x100c7b085b38dc6 0x17b40e68ef112e6)) (q (w 0x2d1c73c41cd8bd2 0xffc2128427040a 0x3a820e6c2d7039a 0x2b0621384250396) (w 0x2b0257cc20516f1 0x21020e6c1cd1efe 0x3c26784886503f6 0x3cda7a9c4030809)))))) (q (q (q (q (q (w 0x17b452784270886 0x110e0e681d70bce 0x110c5278af91e11 0x10247b341cd839a) (w 0xed419f86b08887 0x17b47b08a7c8d63 0x1f643588588949f 0x1fa42d281670e56)) (q (w 0x17f444a89350fe6 0xf2c6d1840907f2 0x2d945ff8a7c8d63 0x225449a85a502ce) (w 0x101c1fa837706fe 0x1ac64a886b11b66 0x1ac40f884431129 0x254c2f4894f149e))) (q (q (w 0x254443985710bce 0x3df2221c059039a 0x179c53e88191736 0x1640e68443046e) (w 0x33bc1638bf880b3 0x110e7a38852839b 0x1ac60e280891095 0x293e45a8e011bf9)) (q (w 0x2e6e44487051199 0x2ffe4b98f731179 0x2ffa6d1cf6f1325 0x1fcc4f98bff9ef2) (w 0x2cd26fecda30bf2 0x219279bc8771b22 0x16d43608f578e0a 0x16d44c14f619736)))) (q (q (q (w 0x2cd441f4f679132 0x7127a3c1711e8e 0x3c3c3584f6f8112 0x110c45e46b19e8e) (w 0x3a2c46444439276 0xb74121839713fa 0x232c22988c70512 0x22d442185710dc6)) (q (w 0x110c35888cd10ce 0xbe43f98a5f13e6 0x15a45e4898e93fb 0x214c07b8f6d1e8f) (w 0x3de49d88bd1326 0xc9c47e8617176d 0x1b8c4e18cdd138a 0x2c4c4a58b231e22))) (q (q (w 0xbe42fc85a31636 0x3db441f4cdd8afe 0x15c45e488851112 0x27f407b8cdd0ad2) (w 0x27f609988bc81ef 0x21ec4c286b91231 0xb842248c089233 0x13cc16684d3066e)) (q (w 0x4cc42188b11176 0x297c17c82d71b16 0x179448c8c7e9813 0x1fa44f98a8d1812) (w 0x13cc42949198fe6 0x17bc7a34c0992e6 0x302440e85fd0bf6 0x17be6c582f913fa))))) (q (q (q (q (w 0x13cc3718cf310c1 0x26041218e8093fb 0x21dc09486e31446 0x28541938b0913fa) (w 0x27f617c8ab50bfa 0x2f2431c8a15150d 0x27f42b485711742 0x27f617c8133103a)) (q (w 0x22ec543c5711ba9 0x17bc4fe88671086 0x82407b89191b16 0x17be212842703ae) (w 0x1b8c4cf86d50e49 0x2c8c4ce83271612 0x21ec42a89850ae2 0x24642f785e51332))) (q (q (w 0x109c0eb820901ee 0x16d445340f7884a 0x3d9c50185ef9386 0x28aa392c5f916b6) (w 0x1c942b485711986 0x23243608e0e9233 0x3baa4fec8cd1176 0x246639285711232)) (q (w 0x251c3f3810d114d 0x383c3ab89c31b26 0x24646d18bff12e6 0x2cac4c2491993fa) (w 0x24642f2887b1576 0x26c79b49198bda 0x232a515c9f30266 0x1b8c3358dd11cda)))) (q (q (q (w 0x15c427886990bfe 0x219c45d88c90d82 0xbe416b8a2b119a 0x2aec5004a2b93e6) (w 0x28ac2f28c7f1403 0x1fb44f98ab917fe 0x24662f689190fe6 0x260c1ed86b713b9)) (q (w 0x288c7978e011132 0x367a515cdc713fa 0x2cec45e4b2b9e9a 0x138423e8b2b1276) (w 0x90c317811f1456 0x2c241bd83970732 0x15a479c86f50de2 0x239a515cdc70bf2))) (q (q (w 0x264c44d8f1d021a 0x2cee6e38f4d1276 0x222c6d88f0b0219 0x1fac59d88cd116a) (w 0x35c48c8dc71456 0x3e041088325019a 0x10940eb82f901ee 0x2c3a066c5ed084e)) (q (w 0x28542f28b131646 0x325207bc5fd0bf2 0x210c46488b10cd6 0x297c16b8d8b0266) (w 0x4fc0188634821b 0xe6c1cb81031163 0x334212827504f6 0x3bc4279885a819b))))))) (q (q (q (q (q (q (w 0x17ac0c38ca91612 0x14fc2fe49198bda 0x17aa48cc3271232 0x246419b8a2d030e) (w 0x24662f682d70422 0x3d9c3dd84f11361 0x17b42fe85f91576 0x109419884270412)) (q (w 0x1eee3dd8f889363 0x8244d885691e72 0x3342f682d71232 0x31b248cc425084e) (w 0x26c67528ca902fe 0x82407b832711d6 0x21ec4c28f890ae2 0x109421385ed1332))) (q (q (w 0x26e44d888fc91d7 0x28ae29f85f89363 0x109419389b10b46 0x22242b889929363) (w 0x27cc0e08c8a961f 0x11f45878b630fc6 0x11541cd84e1023e 0x147c112825d0056)) (q (w 0x55c0c186f10dc2 0x28b42b4835506ae 0x39e419b80f714de 0x109421382111362) (w 0x33448c85e511d6 0x3e22370c5ed05ae 0x17943708209156a 0x3342f684271232)))) (q (q (q (w 0x28b46548b088dc3 0x4cc2f588c5030e 0x1eea475cd8b0422 0x4ca3ddc4270412) (w 0x1eec462897b0136 0x4ce21282f905ae 0x23aa3ddc57f0bd5 0x109417c84270266)) (q (w 0x82435c81c48267 0x21ec4c28f890252 0x17942138c7f1332 0xe645f1813e91d7) (w 0x2466654834902fe 0x216c4d8c1291edd 0x239c5848a091dd6 0x22441f4a09864e))) (q (q (w 0x22f259dc1c3166a 0x292a5adc8531e8a 0x28b40ab8b5b1676 0x2464504833714de) (w 0x24662f682d70422 0x22044518b5d1315 0x24641048f89118a 0x109409985e511d6)) (q (w 0x4ce4f985ed084e 0x26c43b812912e5 0x1fca475c1c30382 0x4ce06686e10266) (w 0x9d413d8c7b1dc5 0x4cc11b84250dc3 0x126a066cf71019a 0x404348859b1cd6))))) (q (q (q (q (w 0x2b2c2208547001a 0x190c2be85eb027e 0x1bc4377862d1dee 0xdfc553839917c6) (w 0x17e2099c23b06ee 0x1c9224dcc6f1ece 0x1c966fe85fd1982 0x24664328eef1109)) (q (w 0x15c44c78da31c1d 0x368a48ccb0f1232 0x138c2fd84d30aba 0x126c04d89190d56) (w 0x28062f68a009413 0x1aac5ff8f611711 0x126c3e6891913e6 0xbc2392c7251412))) (q (q (w 0x1c9446689fd0d82 0x21940ae887085e3 0x1c964758f370e0a 0x2a244648aff1ba1) (w 0x1b0437188cb0f56 0x20d45ff8725119a 0xbc43f987eb13e6 0xb4416484010796)) (q (w 0x1c82178c0cd0586 0x1edc047809501e2 0x15d45028019177e 0x258c49c88990d6e) (w 0x260c4bc887711c2 0x27f47a88e0f09ee 0x17ec271845f0d56 0x374200ccdc70bf2)))) (q (q (q (w 0x162c144847d157a 0x1f645278f0b076e 0x1fcc3f489f30e56 0xbc42bf8dc70032) (w 0x2c2420082c905a2 0x17b416b8ab50266 0x31fa00cc0cd0796 0x2322078c5e51402)) (q (w 0x2e4c0788a39155e 0x3bdc2b4862d1d0e 0x17b455d86f10dde 0x41415286c70bca) (w 0x2f8c08f813f001a 0xddc1bf8aa70732 0x33416b823b07fa 0x51c0d141338032))) (q (q (w 0x226c78e89dd028f 0x381c59588791276 0x1b34380883b0ea6 0x15a458786f10d6e) (w 0xbc606683cb0bf2 0x259449d804b1135 0x3d3443c899311ca 0x43c29e836a8097)) (q (w 0x1c0435a8cdf1052 0x233443388b51116 0x1cac3ec88350096 0x1fcc3f487eb0ea6) (w 0x10ac10880bb05e2 0x10041648abb01e2 0x17b41c28ab51612 0x642f280cd0796)))))) (q (q (q (q (q (w 0x2ad458440198266 0x641f583ed0097 0x7947754019819a 0x38941fe8e390802) (w 0x1ba200cc0cd0032 0xcac7b240f1865a 0x3dc27180f0821f 0x35bc40841338bfa)) (q (w 0x15f423e88e3156e 0x17ac2f6859b1e1e 0x15443fa8359035a 0x1bd43778ee30856) (w 0x9e41288275067e 0x47c1cd83990486 0x17b447581c502ae 0x362c1f782370796))) (q (q (w 0x2bb408642f1821e 0x27cc54682f10f1a 0x8d409987f30fd2 0x43c06683ef0472) (w 0x3164637410d8032 0x3b0c4ce42f18b36 0x1f24178897510aa 0x381a178ca151572)) (q (w 0x1fd4178875b038a 0xe5c0d681a9023e 0x9e4324842b0736 0x1bc437a863904f6) (w 0x3341f7810d0ad2 0x1eec00c810f1b16 0x27a407b410d8bda 0x26143c685710252)))) (q (q (q (w 0x8d463f86b910f6 0x110a07bc5e50472 0x168c35b41a98d62 0x274c3f48133161e) (w 0x1c5c7738e1a8267 0x1e3457688c909fe 0x6a446688431636 0x8d407b81330886)) (q (w 0x43c08685e50472 0x6406683cb07de 0x43611b86e081ef 0x13c427180f10bdd) (w 0x3c624d85f90bfa 0x4ce6d18f611ecd 0x6a64c98b9b1305 0x6b638086cd1225))) (q (q (w 0x27cc41a81330352 0xf2c07887f30fd6 0x3c6066801901ee 0x246404d875f0735) (w 0x2e8463782790c92 0x3dc207879901e2 0x17b400c8235046e 0x20d40d640f1819a)) (q (w 0x26142b885f90fd6 0x17b455d89a110f6 0x264c5ae88aa8267 0x27cc41a81ad1112) (w 0xba42fc87f30fd6 0x3c42f28abb0266 0x3dc20787990796 0x17b400c8235046e))))) (q (q (q (q (w 0x7a473e40cd819a 0x210c0f2883e81e3 0x389408780f181e2 0x2c2200cc019019a) (w 0x2ad42138e710802 0x3de00c80cd8406 0x4f437a8b1f0c69 0x10ac13a827b0736)) (q (w 0x17a410180f70267 0x150438040f78032 0x22744d083db0353 0x17e43f58835127a) (w 0x3bda0d6c5ed1576 0xe6458482e986f6 0x109c21281cb064e 0xf2c0d442f1956a))) (q (q (w 0x26fc67789c48353 0x37e4293828108fa 0x59c66f83b70b16 0x252c4c988ab1306) (w 0x6b417883cb0352 0x1fac39587d9106a 0x17a42fc87f30fd2 0x179c2f680f71576)) (q (w 0x109a0d4c53f0032 0x2c241cc83eb0396 0x2ad40d48e951d4a 0x23442a41a98032) (w 0x20a445241ad92ea 0xbc60fa8289137e 0x39b41b5c62d1dc5 0xb740d682f11daa)))) (q (q (q (w 0x90c795833f059a 0xe6c1cc8e79066e 0x1c6c0e5820505f2 0x179c16b8427084a) (w 0x345c5e544438bd2 0xb8224dc5e71986 0x267442a81ad060e 0x7d417883b2835b)) (q (w 0xcfc0d68a8903eb 0x8141cd83990486 0xb44161842b0396 0x206424d8b090592) (w 0xf2c55a85e90bce 0x233c669898285e3 0xb7476a8e230d2e 0x18b421582f91e56))) (q (q (w 0x90c37781cb0c72 0x2aec553837f1cba 0x17a42f385ed01ee 0xcfc0fa453d8032) (w 0x72c1028399035a 0x90c316842b19ca 0x38dc77182c905a2 0xf2c178853d1612)) (q (w 0x297c3958ab90886 0xb5c2fc87f30fda 0x6a42f680f71576 0x642f38ab50bd2) (w 0x23450a8dfe835b 0x109438d820505f2 0x20d438083cb084e 0x1fb43f58a5f1572)))))))) (q (q (q (q (q (q (w 0x18e448c86cd0fe6 0x2e846378b0f0de2 0x3dc55d81ad0ad2 0x17a40d485e70bda) (w 0x28b476c41ad8032 0x2c220fac1cb0392 0xcda178c3eb07da 0x10940e48205145a)) (q (w 0x2ad40d682f1084e 0x6a60d4801905ae 0x8e408681f50855 0x8dc11a8ac1081e) (w 0x3de00c80f70352 0x126c5c981f11d39 0x10ac164840f1672 0x75c55a80cd084e))) (q (q (w 0x2262066c01901ee 0x22220d4c87703e2 0x2c4c0fd887b0b46 0x2ad41788426835b) (w 0x4cc07b81d7019a 0x642f480f703ae 0x3365538e368033 0x13c44ae8cf314f9)) (q (w 0x2b9c4e987e90bfa 0x22dc7af8873129e 0x2cd207bc0590032 0x1340b885a31662) (w 0x258407b85e512a6 0x22dc7af893510e6 0x3e342f680590032 0x3de02c801910e6)))) (q (q (q (w 0x138c099c2cd1695 0x280c4ae87311486 0x1794026894f1b3a 0x17b445b8f5f10e6) (w 0x27cc59a895083eb 0x5c42d185f90fe6 0x21cc4b081f512a6 0x3e3445b8f5f126a)) (q (w 0x3dc6d941f590e6 0x3de02c801903ea 0x256453e8b390935 0x6407b81f59b66) (w 0x7344ad42f180b2 0x341a221c47d0902 0x1f6422185870ac2 0x17e453e87e9151a))) (q (q (w 0x126e2d1895711b6 0x138c278812d12b9 0x1f6466684ce825b 0x4b42fb87e9151a) (w 0x7ec4268a7d0886 0x168c2b882f10936 0x17a44a9804d129e 0x21cc4b080f70bce)) (q (w 0x1362f680590032 0x254c44a81871951 0x1c1207bc5a30b6a 0x25444a785711662) (w 0x22dc7af88730bca 0x27cc6128ca8825b 0x17e451c87f3112a 0x254c4a885710252))))) (q (q (q (q (w 0x21cc4b080f7025a 0x16400c88b71ebe 0x29c16281b681ef 0x61c4a883c5078e) (w 0x16d44a9889507ee 0x25842f6859d0b46 0x14f60ab8b3485e3 0xd5c4f983f7078a)) (q (w 0x28e453d87f3112a 0x254c2b881290bf2 0x70c3ed8df88a83 0x4b42a089508b37) (w 0x3d7c07b8db305e2 0x16400c8873116e 0x5f465440f7809a 0x6dc2ab811c825b))) (q (q (w 0xd5405382f18362 0xfdc1e383c5058a 0x29e11d85ed02fa 0x254c2f4849b129d) (w 0x21cc2b889610bce 0x6407b895103ea 0x29c44a81f100b2 0x13407b895103ea)) (q (w 0x13602c801910e6 0x94c5da8b831225 0x6402680a794fa 0x1b7c2be401980b2) (w 0x16655a882a809b 0x2c6207bc1e51e9d 0x27cc38241f58412 0x150620980188937)))) (q (q (q (w 0x2b722abc82b1509 0xfb466245ef846e 0x1ad637189c08d63 0x2682038c20900e1) (w 0x38ba35bc94b02e2 0x7d4104842707fa 0x1b060fa889a8d73 0x1a32370c253072d)) (q (w 0x13cc43047178136 0x13c4337471b9302 0xd2474c466f8136 0x1cc611b8ee48e4b) (w 0x1d7e3f484f31b9d 0x1eee007800b1d4d 0x26c700817112e9 0x37823fac1c50382))) (q (q (w 0x100c64848119722 0x238e77088ca91b7 0x21da475cf0b0769 0xb3419b491989e2) (w 0x224c0af893c92af 0x27f6200842693d3 0x280673c837f0849 0x21e2501c4ff1601)) (q (w 0xc1c4854a098dc6 0x2d7c4ee889c9487 0x94c13d86329497 0x38fc2da8e4e949f) (w 0x22142b8898e94f7 0x2abe6fd898c950b 0x2b0643885711275 0x2b7643285711135)))))) (q (q (q (q (w 0xdbc4144ae78b6a 0x244412e8d7a86df 0x1a2425f8f409223 0x119443546898d16) (w 0x37c239804288cb 0x1004550447381b2 0x2c4e78088609543 0x3ca213ec27d08f1)) (q (w 0xb5c4e5447985a6 0x4de2ef81369397 0x301a068c38501a1 0xfec0424b198306) (w 0x1c6038807c810b 0x1cc258dc1031d2d 0x187c62a4731968e 0x12be31084ae8c3f))) (q (q (w 0x1dea1c9c23d0725 0x79c798477b83ce 0x2cc60ed8dd69657 0xf5a383c2290e0d) (w 0x2d1c3c643d7847a 0xa3672d828c8f1b 0x3df259cc6170d85 0xca41eb4b3b846e)) (q (w 0x77e0ef8a3887af 0x1e3251cc1f71729 0x13cc268478d8472 0x2e2621e8e089707) (w 0x88a35ac6b5131d 0x9325c8c13d0276 0x7ec4384b95858e 0x1b6c2be4b9b9096)))) (q (w 0x39e42124bbf8dea 0x11ea603c3ff17ff 0x16f45a74c098892 0x31b60948b5e98ab) (w 0x645c3db0c31 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,788217355763310608),(12,100611824025647),(14,1425454),(17,62871522110316105037914252),(21,12282093703),(28,12483739734),(32,954875282531164297),(36,1292559484488859662),(37,100617394946216),(38,1103505068572344501),(43,11585037196439035723823),(44,98968060395688),(52,65893947393870761792094364),(56,102265118662742),(62,12886425686),(63,111225787599529900205940815),(66,1139514620849135674),(72,14955417426364607916704153666395979791),(83,105565398573120),(94,133604757168309),(95,76472232863998246252265550),(97,11142189231282564972561),(101,824254950418817166),(102,1089975026156232870),(104,86867257516055),(115,869298093920854161),(118,139104395444254),(120,86871083065377),(123,477895635952250359182753275929),(134,1135009922716934313),(135,106114214764689),(136,720663361888641039),(137,136125575894832257351907518491613175422997),(138,16175169712),(150,842273747780231325),(153,132507057651885),(155,120402966142999),(160,12215107735),(162,1099011912359174291),(163,5760432135305116150217077826986007),(166,871610736541905742518072639502),(176,15200626080674470035473),(177,139104530292918),(178,1085495068646301872),(183,122407096840658888262115334),(192,1094478076094898330),(194,86747548824779654812786702),(202,981886983952629915),(203,1026944424327389391),(212,927827291655487521),(213,9335115454173991379099),(214,9298140877039728304161),(230,133606435012781),(239,3579078226246335963158),(249,11806208973588706598929),(250,106114483200145),(267,73451135930703521017938094),(268,1324087979945549830),(271,23757471843),(272,91819019944070),(273,94018043199622),(274,98416089710726),(275,124804368777350),(278,14905419600110310195234),(279,92918531571846),(280,95117554827398),(281,99515601338502),(288,16242262243),(290,123700830019617),(291,1085466478122246230),(292,1468216364308684806),(294,1026919682631098536),(303,819750800968704134),(310,1661881594719895584),(318,15637487750),(323,139104530137289),(326,1135039612819210412),(327,10994736881380184383498),(338,837765199746654346),(339,1053937981860438154),(340,1053944578930204810),(341,1053944579064422538),(347,1094503915893080198),(351,109411771653779054783848495),(364,1059696320886729280101571313679),(365,16616688732437931716369072554770653190),(372,16174719155),(374,1135039609799368883),(376,56826155070416369027793036),(391,453113559839192391425502478367),(412,1080969475564880016),(413,106695673137442950270910544),(416,100617126535334),(417,14020088509750865256508),(418,66498926925102680015872140),(419,11289920813158069854226),(421,100617462005907),(423,1000285777286411091199117246489),(430,837769598330101906),(431,1139544311555899604),(432,1089973376486105234),(437,1135040162239512743),(439,37782326473739374294351901),(440,129206173704365),(442,63140865383266934065693321275441217602),(451,564566551271195428713596698780),(454,20771479611373918284407259527203119136),(455,52174511276858908223245567086349860904),(457,1139543209426657434),(462,1094475325906346131),(463,927803652155555921),(464,16980533417),(471,13577366650333239771184),(480,846779546565165203),(490,1085492868750647441),(491,132505379643537),(492,86441553765684210439553055),(496,1115127105272613118710286232465629873531076614),(500,1711436585126142012),(514,869298093786652817),(520,76169411027718040785748122),(523,6973711533059362496566),(529,10671046742),(539,2373324208111935957114982991675444),(540,14794739153262386675778),(543,1876192),(545,73449327870485795447595072),(551,1058442130840871051),(553,133606434652190),(561,134155452711112),(562,17448145893634284624544776541947633670),(568,1712329),(569,53198934889708114599313542),(572,138554573168781),(578,1085496718383677665),(579,12175328513094859710491),(580,12175328519691929477130),(589,130869430062562644857184281),(593,132506923172013),(595,11142657661718971670542),(597,9039990091185789468845),(598,1139543211641364653),(599,307042076882487431396084695084),(600,122406174417886809864421391),(601,71335294353922738880110792),(604,129207784546474),(610,837768498281513018),(622,1032515441575152628214060523546),(640,7822338331537795268742),(641,1085492868750647503),(642,34155991687194967395319822),(643,9335137998015148269772),(644,9335133493863080435884),(647,1026944424327389329),(649,1085492869623087313),(650,1067481219825541326),(652,1085497267669303441),(654,8265118741053809688720),(655,1080987070167130256),(660,2028466291749516060052333485178886),(662,282280555275775397087943393298),(667,34156139369260888915304480),(670,10552235715935009497113),(671,1974361),(672,106115153797167),(677,959382731724595378),(682,9335110961021469434012),(683,76473524235190090077667496),(712,1139544311689871517),(713,9335137989216303423643),(717,264946977058585738679398121486),(726,788225053955334286),(727,123314123386407213708361757),(728,12282364079),(729,133054732099662),(732,1026944424931451080),(733,1769577),(736,1139536064883155144),(737,9039999098385044455603),(738,3481963),(739,10551893420373096783894),(742,1026944424931295389),(747,139101979648157),(759,133053390708905),(761,9335151504965135564988),(767,2535581007247682056356713288040480),(778,282280554095039643588122443794),(780,26296350451642499535708185),(783,3874140543242431954978),(797,197919140020264),(799,132504641470609),(803,8892357587952331202736),(819,8043694749126906568850),(823,279803768576604364068803043350),(824,100617126535303),(825,1058442681200525451),(830,1139544312159510685),(831,1058458625931436205),(832,846779546028187787),(834,1094503916228755635),(836,76171182140358783877128334),(837,1135039063399415980),(838,14206428078128464511811598),(839,1135037413930401964),(840,1135039063399170220),(842,111225344855148633803726895),(846,96768768532615),(848,148570638214975554762364370958),(849,8892380107049778143374),(851,130304678666394),(856,8966176071850697089197),(857,4612203982417885093917),(858,16242311280),(859,9298140900131283918875),(860,564558994783788007437322297478),(861,53199119357155448965939336),(863,85767947010076),(864,869289845569798172),(866,133605830926517),(871,1675403390463148084),(875,1139544311153205436),(880,12282380457),(884,132505111232681),(891,9003105606937009897652),(898,86441406191725022686732313),(899,1657522582549143597),(905,9335151509361906786461),(906,14351864145614343323654),(907,23878019120503932116525078),(908,14499438098204019736582),(909,8929151952371149709393),(910,14315123789751604543522),(911,14942159955973048975366),(912,15089733908562725388294),(913,15089887040847405711394),(914,8633945524040772264110),(915,3023169),(916,3514655),(917,3547451),(918,11843057419692470886414),(920,133057081778345),(921,3318029),(922,1418650926796947470),(923,2515266397298923014271456770277404),(924,3318031),(925,3481873),(926,3514641),(927,3547409),(928,9298028310144358809756),(930,3449113),(931,3547417),(932,7600878300365559554063),(935,3416349),(936,66497856824778177679360139),(937,3547421),(938,3121439),(942,133605159698599),(943,13023838208638473871374),(944,14499591230488700059682),(945,14647165183078376472610),(946,14794739135668052885538),(947,14499591248083033849922),(948,219909976670262),(949,846779546028261515),(950,3186983),(953,3186987),(955,842269349196734606),(956,794833976715789493584905240608),(957,2398346971400487747601),(958,3481903),(960,80273610948632),(961,3186995),(962,155186539079191546771280519075977541050402),(963,133606435037354),(964,9335061411529963667552),(965,29319845686869884500394006),(966,132504104566953),(968,3383611),(969,1950137255880548374),(972,8265010643666361106462),(974,80273610948675),(980,3547457),(981,16174784685),(982,100066162032663),(983,14647165200672710262850),(984,3318087),(985,8560307163784455504039),(986,14942313105852063088706),(987,15052993570294320398402),(989,1026919682631073959),(990,1445717610041507888),(992,1089951383434608754),(994,34156139261164601313984526),(996,3481935),(997,3514703),(999,12765628834750780817487),(1000,3383639),(1001,3449175),(1004,3383643),(1005,2842911),(1008,3514715),(1011,1080962878159519856),(1015,279807093454708262015361998880),(1016,18136064199188363872485390),(1018,5801308950768048777592174132060182),(1024,3023211),(1025,32644945066125572801159182),(1027,13577312602188029632529),(1032,9335151511563211866289),(1035,1139543212648267957),(1036,133602944999571),(1040,124258706972807),(1041,747805852612901954708832616486),(1042,27808651518889292021841934),(1043,932341341542989959),(1044,11585118278274758623261),(1045,1026919683100868776),(1046,11806208973589243494429),(1047,109420847483397865002721327),(1048,8633923006042299809964),(1050,3416445),(1051,8633918497494601515146),(1054,3383659),(1058,1053958323832209555),(1077,2028448957264014187361744988487686),(1095,127557241856135),(1111,1562766664964194318),(1112,1044926383619498130),(1127,34155991763780352463994912),(1128,16175169744),(1130,819754099772031030),(1132,1094503917638238408),(1133,1139544861915488429),(1134,864771402066083904),(1135,2312358119223893354409706884513798),(1137,16241639454),(1139,98967590600790),(1141,94906506713487256108621874),(1143,1008886590141939808),(1144,16980418780),(1146,12282150951),(1148,133605831188693),(1150,1135006073687965820),(1152,15168299209),(1157,34155991763778151360233489),(1158,8965964399367460831366),(1159,133605831155925),(1160,100615985447050),(1161,1999017),(1162,27808651491857247890653210),(1164,927803652155514904),(1195,8855504605810728960144),(1234,1008905284121591904),(1240,86441406047601588206510097),(1251,8264925050529462878257),(1252,13429788191944845393964),(1253,1080969473349263407),(1254,12322934001327489499206),(1255,125359158403281),(1256,11142049619144025038865),(1257,3383583),(1258,2629919),(1259,1445673074652561430),(1260,1445681871819456550),(1261,1292568831210160160),(1262,10551947470165694996502),(1263,19647110820264355939139598),(1264,133606435258566),(1265,3383599),(1266,12986944725439260139551),(1267,2892063),(1268,8043618171433854951451),(1269,10588867995857018429471),(1270,2892091),(1271,1103515514939269286),(1272,103915594293390),(1273,3547423),(1274,1058448728514674830),(1275,16980312245),(1276,309519165923712734181814820878),(1277,11806425149669892284448),(1278,106114483224733),(1279,8855139778499468304443),(1280,9039985566143269421200),(1281,111225787599529899735777297),(1282,10551947470165694996494),(1283,11142315338119512449038),(1284,942104),(1285,1008911880251637793),(1286,1094477525801844870),(1287,8412526041763226640530),(1288,128105319366710),(1289,13423141001),(1290,1080977169931051089),(1291,10551974489564368805902),(1292,139104596893867),(1293,19647258443765338347929626),(1294,1139544862318485732),(1295,19647110820272602746191886),(1296,1292559484488826894),(1297,14508844000472858901004302),(1298,127558516924591),(1299,139104530088114),(1300,19647258394216945615552526),(1301,1585399566495875104),(1302,106115422855322),(1303,134156593594569),(1304,80273610948694),(1305,3121473),(1306,3514721),(1307,2892097),(1308,4612122915974116999197),(1309,139104060137653),(1310,132504104542368),(1311,24181431311148993462222862),(1312,2892123),(1313,34155991763778151293124625),(1314,3416379),(1315,2580767),(1316,3121499),(1317,86446239585456102966550550),(1318,1134987379708313724),(1319,124257096310953),(1320,1139536065151606984),(1321,76473524293737987429793992),(1322,100617126535338),(1323,8043492043707663343646),(1324,13288939686),(1325,12886392896),(1326,12215107614),(1327,3547439),(1328,869298093920985248),(1329,8892357563211104788625),(1330,100617260753046),(1331,8412584596255769239727),(1332,14315123807345938333762),(1333,76472638611309126447677608),(1334,16980533464),(1335,106115422896301),(1336,133606032556210),(1337,16309330098),(1338,103366643826827),(1339,2892079),(1340,1062978718233223343),(1341,76169927396920719559073873),(1342,16241918016),(1343,16242180192),(1344,123157516910679),(1345,15033876576),(1346,131948912320601),(1347,106389051186294267465375761),(1348,133606502391978),(1349,19647258394225192422604814),(1350,3383631),(1351,34155733468823776722681870),(1352,29319698112943135964528654),(1353,3416411),(1354,133606435078322),(1355,138554102481008),(1356,139104530268376),(1357,2744607),(1358,24181431293125797785845777),(1359,15637282902),(1360,1085473624679514269),(1361,127556637876399),(1362,1139541010403442861),(1363,103916131229862),(1364,100617059385486),(1365,1134992872366907451),(1366,8929061886975671803965),(1367,128657893703769),(1368,842273747444818079),(1369,869297544702107818),(1370,229),(1371,132505715417264),(1372,3481969),(1373,1135030266030686301),(1374,129206173802669),(1375,15680241426590918377489),(1376,102261091672122),(1377,94905289007684416478355482),(1378,12214525976),(1379,6494024117452704669832),(1380,3121515),(1381,16376398045),(1382,16376406177),(1383,2028404384168011861222355525255174),(1384,2170465435547780508135207559380998),(1385,47283362537527),(1386,19647258394225192691040270),(1387,100062068416599),(1388,1053944579265749130),(1389,132505044066449),(1390,85768417255452),(1391,9335151509912937783469),(1392,869297544030847121),(1393,129207784136843),(1394,129207784259693),(1395,702630267856855129),(1396,129207784038539),(1397,96218677321870),(1398,8855148803289835233310),(1399,1139544312226996402),(1400,3416427),(1401,139102986403949),(1402,132506990543049),(1403,1089970077414260850),(1404,106114214781073),(1405,1080959577744744497),(1406,1139539910891774106),(1407,14020088508102268911676),(1408,13577366650333239574576),(1409,7084252354570109820987),(1410,7084401006900703273116),(1411,125359426838732),(1412,1026921332435419304),(1413,1026942225236975816),(1414,14496964777),(1415,138546787393625),(1416,1094477526070509718),(1417,8929151952371149299727),(1418,1094477526070542490),(1419,869297544030929050),(1420,102815948316811),(1421,103366643605651),(1422,9298239962829606625341),(1423,119310837670022),(1424,29319845722916825407553568),(1425,12987016787981636993041),(1426,1099011914909311159),(1427,133603213631638),(1428,133605831123122),(1429,2398328957001978265617),(1430,6715398548333900587023),(1431,8855419025868774957083),(1432,34156102417216046910119953),(1433,279803768724178326555694850080),(1434,10551929440923711389721),(1435,1094498968359362743),(1436,134156727967954),(1437,139100704661673),(1438,9335079425928473149594),(1439,309517351944682983435171766286),(1440,34155069322960886986653713),(1441,139104597278893),(1442,11806479192865420607517),(1443,16980517057),(1444,13356005721448725102666),(1445,16174940336),(1446,12986944727638752886807),(1447,1099011914909565140),(1448,32342381650910976496230442),(1449,29319845736439718850330655),(1450,8892375597952793968813),(1451,134702725243050),(1452,1292586425275514912),(1453,86444025922138906705526810),(1454,10551947485558790660121),(1455,10551803340134145040406),(1456,702640708921843736),(1457,12765709902292852490266),(1458,29319845736440270149648410),(1459,16980312277),(1460,23879015370781403396653070),(1461,1139544311153000629),(1462,1589814654229102662),(1463,29319698112943136233275424),(1464,102815746965565),(1465,29319698112917294823981078),(1466,70424098393610353373347857),(1467,132506319249577),(1468,106114214789265),(1469,139101174235293),(1470,133605831123154),(1471,2535566147130843000300927109513230),(1472,10551893412126692425745),(1473,12322861933837510909966),(1474,72842392754699580916334624),(1475,72846340947973834312122568),(1476,1008923428546789520),(1477,1589839395724034140),(1478,9335137989768072790221),(1479,8966176068551625236614),(1480,824252750724522122),(1481,16241623068),(1482,1067478468093370536),(1483,9298244509318241714317),(1484,8633724794875492786192),(1485,837748702038147105),(1486,119861331779735),(1487,132504104698025),(1488,1900633),(1489,240187873930747283524966146070),(1490,13356163207),(1491,8966144560396730990760),(1492,1585394618693550112),(1493,1562802403186180128),(1494,116010759110803),(1495,1017914133046411399),(1496,1769641),(1497,106115422879917),(1498,15168102569),(1499,133605830877365),(1500,73450287164278607306702986),(1501,127558517113032),(1502,128108339847346),(1503,1139545411470229704),(1504,16376537304),(1505,139104530301148),(1506,8966099507358228168842),(1507,94904624852840169098043423),(1508,1974488),(1509,133604757135541),(1510,12765561280205473407007),(1511,601711705544278207633254908049),(1512,1508759207657734176),(1513,3579082724901046706193),(1514,127558517137609),(1515,8707921672962785788108),(1516,79171347464225),(1517,869297544366383261),(1518,86867928686625),(1519,1504311682318065678),(1520,96718234826095207838384153),(1521,12282380423),(1522,1292583126337929242),(1523,9335151511563212128460),(1524,846779546229530781),(1525,123617277192009961460531234),(1526,9298212923638247186507),(1527,133606837780693),(1528,309519165813032273038830600224),(1529,134155653800114),(1530,104576695564619044209549341),(1531,13356465095208189386826),(1532,133606502392010),(1533,7969556451925602828336),(1534,12282150963),(1535,8855306453474908422288),(1536,1441249191900184608),(1537,1950076232918024206),(1538,2312442300053332916468614301057042),(1539,9335133471322622247056),(1540,8560262142083443261511),(1541,12282151047),(1542,133606837854421),(1543,2292152473388911681105456876044358),(1544,1135041812513890484),(1545,27808651527870649867649046),(1546,1099011915513610422),(1547,1139544860908806301),(1548,9298253519816232632522),(1549,8670987639222433071242),(1550,792729753094414482),(1551,842259452384034902),(1552,8855306445777454497936),(1553,13577366650333239771216),(1554,1288114707726852118),(1555,76473413581748347780825288),(1556,132506319438024),(1557,34155991687204313848217632),(1558,12765709898993713274909),(1559,1139540460714573854),(1560,66498742345067554189582476),(1561,29319845722916825407553565),(1562,1139536064882999453),(1563,76472675437228434505547921),(1564,981871590655615111),(1565,1058470169796780186),(1566,626466575550026989830371754123),(1567,14020088509751939129436),(1568,1103507265045233832),(1569,133056612335814),(1570,981886983952621703),(1571,66498483964537087903039633),(1572,1085495067505336465),(1573,1504253408134668358),(1574,9335147005764158841032),(1575,37782510941182860168790047),(1576,1085496717980573866),(1577,62871706699349633019265160),(1578,76473561196232234927628500),(1579,1715924790516842528),(1580,1504313881341321230),(1581,23878388113937700028153887),(1582,139104530170044),(1583,13577902622674797863020),(1584,15168250022),(1585,819750801304248454),(1586,1139516821147566234),(1587,29319845722916825340444701),(1588,130304678666267),(1589,1139543212648243401),(1590,86441406101644783734988825),(1591,113256207949902),(1592,76171182131347189529133243),(1593,8966176078997254119558),(1594,1058452027854921882),(1595,1135039612953690313),(1596,15385147557460469604381),(1597,133603213631654),(1598,10588913033502559690766),(1599,13892272158),(1600,6040436766),(1601,2150183021712667094620374800023562),(1602,1044959370579132584),(1603,12282224775),(1604,1998937),(1605,37782141862161457011204121),(1606,1022417731935420554),(1607,138554706919593),(1609,127558517203150),(1610,34156139337730741036646417),(1611,16175005897),(1612,8892389116999087431897),(1613,11806479192865622130720),(1614,11806479192865622065184),(1615,132506319528142),(1616,16980443317),(1617,10883876259756947619846),(1618,1139539913106481325),(1619,139102986395829),(1620,842273747780214938),(1621,76171182131347188388020378),(1622,1139540462862180509),(1623,1139539913106366621),(1624,16175005865),(1625,153824247165813226898073070772647151149090),(1626,8265136760399987286172),(1627,309514329630174497402702397472),(1628,119310837670039),(1629,133606435135689),(1630,8966167082795464859860),(1631,34155991763778153507848224),(1633,16309223605),(1634,8966176069101918019757),(1635,1094478076094881946),(1636,72842392754699580916326432),(1637,1135039612953764041),(1639,10551785325185745502233),(1640,15034163405),(1641,8855491110951476633678),(1642,139104597016685),(1643,6973711527561804357718),(1644,1094477525197996179),(1645,1562766114872803342),(1647,12765561280206010277917),(1648,41875144472763757057525538908229812372),(1649,116009685147786),(1650,8707921672960839467182),(1651,846779546028163211),(1652,4612122915974116933661),(1653,11806208973588706623517),(1654,819708462119526429),(1655,133606435012778),(1656,14020088505352482938909),(1657,16309428405),(1658,1058448728715903115),(1659,122407096840672632358789126),(1660,123615100291544634567647238),(1661,114859759342597481028821024),(1662,117269494144196338226946082),(1663,37781330205425513064038426),(1664,29319808829428677921341469),(1665,11806208973589042167833),(1666,122105197422654854925770786),(1668,1139513521471725722),(1669,792729752825897095),(1670,12214067223),(1671,1085463728873529489),(1672,1058449279075868826),(1673,133606435135701),(1674,1085463729074946190),(1675,119861331779730),(1676,1139544860908757171),(1677,8633913992245169733770),(1678,1085463728604979342),(1679,127558516859049),(1680,1589821252104241226),(1681,29319845736440270149992480),(1682,1094478076094881962),(1683,8670987648019868237962),(1684,1085495067438088337),(1685,819740900598399009),(1686,1094478076094660755),(1687,106115020095645),(1688,932341891634348177),(1689,7121294492848293650486),(1690,8117414157133615882380),(1691,8597119583838905966732),(1692,14631223386),(1693,133605830910133),(1694,106114684543121),(1695,96768768688297),(1696,846779546028318867),(1697,12215050379),(1698,10551947455322220896270),(1699,711654512695975969),(1700,1360178899908419598),(1701,911194900759269116913597939760),(1702,9298023808193931911324),(1703,98416425255046),(1704,8966135548799832473746),(1705,16616688737389691836617105506075492358),(1706,12282355862),(1707,6567734513308464062525),(1708,788210208669253766),(1709,1017922379652120710),(1710,981838051121045537),(1711,67707557569739948162424879),(1712,16309354677),(1713,119310502117542),(1714,76473561110659443088392348),(1715,8855274904080005603375),(1716,16376463449),(1717,10671095894),(1718,11142189231282564939793),(1719,32340979549720044529565710),(1720,15167774855),(1721,57124143269719434202447886),(1722,8892357583554284716208),(1723,824246153117778006),(1724,133606233890995),(1725,100616455315594),(1726,133056612057254),(1727,9003020029747459407968),(1728,16175087782),(1729,7084252339176946802719),(1730,47283362340881),(1731,119310904795302),(1732,1139531665762648237),(1733,927828394320977935),(1734,13577312602188029493265),(1735,1135039612953428137),(1736,7600896314770914394139),(1737,8855274911783164182555),(1738,12987070831177165439005),(1739,16912924796),(1740,15033172023),(1741,12322934001327489499150),(1742,7600923336362504347663),(1744,8929021365024385925136),(1745,1134992874514653270),(1746,8412584591307564245134),(1747,68915892971992665942253714),(1748,1026919682966642856),(1749,846779545692659851),(1750,846779546095444141),(1751,134702456807590),(1752,810742502202261534),(1753,864790096045736000),(1754,601696894284332867983982583872),(1755,9298244509318241452204),(1756,102816283992218),(1757,124258639724678),(1758,133606434980006),(1759,133606435258534),(1760,121510666330258),(1761,6862977020473640075402),(1762,10551803340134145040398),(1764,8264857502583775559738),(1765,34155991763780352531103776),(1766,8892375604000980631728),(1769,12322906976431257542726),(1772,986391685037899935),(1773,1135026963334570077),(1774,139104530301116),(1775,6715263404610951700495),(1776,9335151511563211866284),(1777,73450656274819708553101480),(1778,71032730812578761746538634),(1779,1032515441575152628765896966170),(1780,1876174),(1781,1135028616763613340),(1782,1630427866926506026),(1783,139101174407344),(1784,8633787863964255625246),(1785,623994626140594960057253593254),(1786,123709286932626),(1787,792729753027223687),(1788,12765628834750780792858),(1789,1053965465221275735),(1792,7600896314764337471503),(1793,9335151511563211907253),(1794,1085496717980590253),(1797,134702725259445),(1798,130303873360038),(1799,12987016787981905813536),(1800,70729023428980979902259366),(1801,8966144539505473159327),(1802,139101174456496),(1803,1094498968896159890),(1804,1139544860908757149),(1806,1089994262777110615),(1807,747786513489713412628992614414),(1808,13355929156955920621615),(1809,8855491099955487432747),(1810,86871888371745),(1811,8117274542246028476477),(1812,15167987878),(1813,1769673),(1814,8043735295270669844679),(1816,139101174358189),(1817,96768768655499),(1818,60150922525369571753476231),(1819,1089973376687440038),(1821,129203220398110),(1822,128104850071694),(1824,41875550224941885146564326238527291406),(1825,8375632554165831827623),(1826,6936818041062713122950),(1827,8892199938323725557814),(1828,7121262966551994310710),(1829,37222562414920511100912505753277169711),(1830,12987016787981637378080),(1831,7600761199081552486428),(1832,8744810635517526139046),(1833,15637733513),(1834,981899631557959818),(1835,71032435610616092207415434),(1836,129207985979598),(1837,16175112368),(1838,103916131229846),(1839,9298262511619103187123),(1840,13356005721448725102634),(1841,1139540463130976456),(1842,7084252339176946802713),(1843,86871553228939),(1844,7121168378859754864656),(1847,134702255218834),(1848,106115020087453),(1849,824254949747736714),(1850,15570804917),(1851,8265069165717538734161),(1852,1080963428250927248),(1853,824250001408475270),(1855,127555631227030),(1856,133602945179814),(1857,12282380463),(1858,133602945179823),(1859,9298240006267967209642),(1860,564555066033151200969620537478),(1861,309519165923789311318398599185),(1862,15033327712),(1863,12765628834200420999194),(1864,13355924648408021327914),(1865,8043492070650799120522),(1866,132504104689837),(1869,8892389116999019921579),(1870,1982488),(1871,133603213631657),(1872,100617193595030),(1873,124806650757288),(1874,8412557571359201657000),(1876,8412526040113757872262),(1877,106115422871725),(1878,8929151952371149840465),(1879,911196411325873973292039536657),(1880,8855364976073895190575),(1881,106115489980585),(1882,1139513522210095258),(1883,68915671624569631903293594),(1884,68915893003520062491336849),(1885,1094478076094898346),(1886,133603213631623),(1887,8412557571358731862166),(1888,8412557571358731853959),(1890,8929287105995609694383),(1891,16980353237),(1892,842270998598623371),(1893,824254950485901447),(1894,851276548451647627),(1895,100617260589203),(1896,1657454962584387632),(1897,8670987630975357599883),(1898,9298240006267967250602),(1899,106115422855328),(1900,1026923531660001430),(1901,1017926777765699718),(1902,824246153117777944),(1903,47281214840849),(1904,10604142622),(1905,138554707345588),(1908,86869069873182),(1909,98967590600728),(1910,10551929462364255281166),(1912,927840490828922958),(1913,981870484633411611),(1914,86446239585456102966550542),(1915,1999089),(1916,16980533480),(1917,8265123242997524987979),(1918,1085491767225467048),(1919,85767678599199),(1921,1008885483583037465),(1922,8633913996085943459883),(1923,139101174407328),(1924,85771571437601),(1925,711654509138894875),(1926,6862891406993494630427),(1927,102265185058839),(1928,264946673646399610962649014289),(1929,8264843959342521901073),(1930,16242032718),(1931,13023757126250176700438),(1932,279803768724178316658479456278),(1933,12322780866295170981919),(1935,869298093987979409),(1936,11806425149670160719904),(1937,1008859097451470879),(1938,8892393620597305114769),(1939,11806208974138932191257),(1942,134705208270944),(1943,23878056036510077672480790),(1945,1982519),(1946,958553),(1947,5801279234161443803739097009487903),(1948,1876184),(1949,1099011913835569335),(1950,869298093786661009),(1951,130304410247341),(1953,6936696433977169379421),(1955,7516921942),(1956,711616023278788623),(1957,122408351372412926619615298),(1961,1139516820207952017),(1962,123315045737123898500644930),(1963,708148853788291766816807837724),(1964,91284746309640615218200616),(1965,711616025426518031),(1966,1080969471202172961),(1967,105559626096671),(1969,50180385215554181418736295569766285346),(1972,15772442679),(1973,123151074205729),(1974,106390084321065885076029457),(1975,10551749296938616537105),(1976,12953550881),(1978,86444025660926280027340826),(1979,70729798237268071574225031),(1981,1085466478122491990),(1985,65893209479055873278173322),(1986,15168037033),(1987,133606434791593),(1989,262728395523801326780344127930417987919886),(1991,1094507215904841937),(1992,1139545407443238998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2049251 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa24711830710b9 0x10161f684049923 0x219a660c1e11081 0x7644534b6196c2) (w 0xfac57b4ccd9192 0x7645af4cdd87da 0x2d840ec8cc09a0f 0xfac0868b089983)) (q (w 0x3b8a086c2c9156a 0x3bda6cfc23704f6 0xb447434dc786fe 0x441108dba9b9f) (w 0x3746751800b001e 0x18ac2228c5511e1 0x31561aa8224888b 0x229a6eac103027d))) (q (q (w 0x375e44288c918da 0x33c26fec5b10039 0x3c4c4604dff906a 0x251a6a3cd4710ae) (w 0x17e26ebc98f1bae 0x10045304e078b46 0x3336666888494c3 0x217a704c1d9113d)) (q (w 0x83c4648d931702 0xed270dc1d7040e 0x22a2717c3db02ba 0x269a71cc88703b2) (w 0x16c271fc93f1c96 0x1acc63c4e4b8632 0x862359c1c30eae 0x1d8430a876f0006)))) (q (q (q (w 0x18847104003843a 0xd9c13180030c3a 0x2f1c1db82e3056a 0x2bc43be8289140e) (w 0x5c43ab875b148a 0x222c0f68842843b 0x22ea0f6ccc116c2 0x3bcc45f42639e6e)) (q (w 0x83470d461d9e16 0x26c10e83d88c43 0x2f1e2018f3c96c3 0xf0a0f4c1e91645) (w 0x31e6752839705ca 0x16c41aa83491b4d 0x19ca660c259072e 0xb1423946738142))) (q (q (w 0x2f7445b4e1b85e6 0x7ec4264e6b9ebe 0x24d40fe88709cdb 0x168c62b83429cfb) (w 0x3a5e2788dd298af 0x3a661e383f91879 0x30f674c82971879 0xf241e282811ae5)) (q (w 0xf141aa82229ae7 0x276420e4e99878e 0x39b6736887293b3 0x222a6c1cd83116d) (w 0x360e6c181f703d6 0x253a753c3fb1d31 0x3b0e4ad89531d1e 0x3b961ac85330d95))))) (q (q (q (q (w 0x3a62773c2150369 0x42c5d64ce799ce 0x34661bd8d188217 0xf441db436186c2) (w 0x41c08486ca9ddf 0x7fc0fe883e9e03 0x3c762a384469e27 0x2ff63cb8bfd0769)) (q (w 0x1bd2794c1e310ed 0x1a2c2644f2b8c96 0x24e42d58cf09e63 0x334e66989751132) (w 0x22ec44c8e2f1271 0x3d0641e86509e7b 0x201a068c0d10f59 0x201c49747ad9572))) (q (q (w 0x363a7a2c9211092 0x3bf431e863304ea 0x3d3e15182229e9b 0x125a7a8c3d31229) (w 0xa2451f4497896e 0x5c42c44a3f8902 0x3d964ee87db1ec3 0x3c443e8f031181)) (q (w 0x21cc0ec88b681e3 0x78c4324f67912a 0x59c1ed89149ee7 0x254a7bec4811ef3) (w 0x29042fb4d5d9aba 0x3c9c09389d69483 0x10ec21e85d8824f 0x1d7e3af85fa93af)))) (q (q (q (w 0x2f02793c4f3011a 0x7e442b4f7f8daa 0x20fa789cf1310fa 0x29246fc4f8183c6) (w 0x37c44644a4995fe 0x3e26586842a9be3 0x231a7b9c1dd1ee5 0x19b415f47cf8f9e)) (q (w 0x3e4e2408b489f1b 0xf664ca83d91181 0x255444f81dd1181 0x3d843e74d839b06) (w 0x255479188c08f9f 0x96468e4e6b9cd6 0x32d621d8cb49e47 0x3d8645d84f11191))) (q (q (w 0x255220cc3050831 0x2d42736cf131cda 0x5c466d4b518512 0x27fc4ae47cf8f9e) (w 0x336e2788f5c93ff 0x3dcc43381ef1115 0x76443b4f679ece 0x57c6674f739132)) (q (w 0x226461688ba999f 0x28ce5198f209f2b 0x26ec4648b2f16fd 0xd44148882a96ff) (w 0x2436340890c9f2f 0x3e5e1e38f970789 0x20da685c25b1a15 0x1e41534f99941a)))))) (q (q (q (q (q (w 0x88a7cdc2f100ea 0x3aec0c0806702fe 0x39f673e893e9f3b 0x3e7e3ef85c51f25) (w 0x29627d0c17f044d 0x88c1e14fa3849e 0x1a044868a0d02fe 0x3e860c18fa0921b)) (q (w 0x23344638f931191 0x28ce5198afe9f4b 0x2cca7d3cb19001d 0x14127d4c1fd0746) (w 0x21344e584f5011a 0x27cc4054fab92ba 0x295e52b88c69f5b 0x3aea2abcea30aad))) (q (q (w 0xe627d7c18100ce 0x92c1cd4fb1973a 0xa417b4ebf9d7e 0x3ece1aa8395044a) (w 0x1daa765c0291d95 0xbcc00e476b9d9a 0x3ed6043808d1d9b 0x22ca529c8f114a5)) (q (w 0x162068cd0d01a2 0x3ec43644fb7869a 0x3de62d58f788d93 0x3ec65a786d51bc5) (w 0x2a827dcc6e71241 0x322c49c4fbb841a 0x260c44c88bb10ee 0x25d42938f949917)))) (q (q (q (w 0x3c327cac9731306 0x214a786c1c113ba 0x22c0e24f499e92 0x3efe14f8cee9f7b) (w 0x3f0614f80690cd1 0x1a6c34c82bb0c3d 0x27ec39689de9f87 0x26c1828c5b060a)) (q (w 0x10740ce81c08e5b 0x20741c587a913e6 0x13c434d88cf1856 0x3f161f287009857) (w 0x28a27e3c29105a9 0x1eda7e4c08b0622 0x267a2bbc5750aee 0x3f362d18fcb8bce))) (q (q (w 0x327a53bca770bf9 0x2f2464c82410bc2 0x326a7e7c63d136a 0x3f4e5028fd193aa) (w 0x37f27eac2f91bf9 0x245a6fec2f9060e 0x16c466e80cd1a92 0x33767998931084a)) (q (w 0x352620e8f211fa9 0x193c2b385230911 0x18ec3db86970ada 0x134c26a84ed09ce) (w 0x1db410c8001089a 0x1c8c38e87c30ffe 0x1df43e482df0562 0x9941b687d31572))))) (q (q (q (q (w 0x28a44ef87590eb6 0x26c09487051e5e 0x26cc4438489860a 0x270479988f712de) (w 0x232c2f089811f9e 0x78c443476d9322 0x1db6465876d0f87 0x3ef23ffc3a70e45)) (q (w 0x36bc3784fd7823e 0x5c467f89c49fb3 0x177c32d899f0e16 0xc456c82810c6e) (w 0x4fc4a480071d96 0xe5c17c834906f6 0xd2c5538d550b62 0x1db400e82591196))) (q (q (w 0x115a67fcf331262 0x3e8c2bd8d550062 0x3b146dd4fdb9762 0x2aa47658fb300ca) (w 0xe5c71b82c1059a 0x2bdc12c8d550b62 0x3ccc4988cff1fb6 0x1f0c3b6801d0bc2)) (q (w 0x2afc3ad476d9196 0x78437781c50c72 0xbe46d0837b0116 0x16c471b8397023e) (w 0x26d466082591aaa 0x1f0e799893112be 0x1bbc4f1863902c1 0x37f473c8a0119ba)))) (q (q (q (w 0x3ccc49889c10176 0x38e47974161846e 0xbe41218e5d023e 0x109c2158d2f154e) (w 0x26c0b08861041e 0x257c44387c3122e 0x27043b68f331262 0x232c2f089811f9e)) (q (w 0x10ac1648af682c3 0x2afe1078b79084e 0x90c4f98fd70735 0x26c6c68505103a) (w 0x1bd4304842699bb 0x37f40f08cdd0c72 0x58455f88611d5a 0x17844c087c3122e))) (q (q (w 0x257c4438fcf1382 0x232c79989310eda 0x33fc1f880cc99ff 0x26440948f2f0486) (w 0x78466e86391dc6 0x2afc4308ead1bfa 0x221c3e1891702c2 0x3ccc498876d12be)) (q (w 0x26044658fcf1382 0x2c4c17041618bc2 0x24c41218259122e 0x178c0b0476d9e66) (w 0x1f0e12189d882c3 0x5740f989d50385 0x1504182895e93ab 0x5844d58f331262))))))) (q (q (q (q (q (q (w 0x14e42ad852c957f 0x14e67ec8e368a5b 0x134a67fc1611c39 0x142c5a54e398136) (w 0x3b1667f89909d5b 0x3f1e1fb80791f8d 0x14e612c8cc10a71 0xdec0eb8b750ddd)) (q (w 0x36845338e37084e 0x16c4660839705f2 0x150400e89b504b2 0x24c44af81611356) (w 0x14e25bac5691e66 0x26ac2a0801d136a 0x3ccc498895f02c2 0xc842d8453996ea))) (q (q (w 0x150400e85391382 0x26ac799893112be 0x16c4498453982c2 0x35544984b759e66) (w 0x17a46dd4cc19e66 0x1f0412c844f0482 0x24c4660813b027a 0x1c09f8cc19e66)) (q (w 0x138c5d14da1801a 0x17942708949133e 0xb04120865f1d4a 0x11547658fa30c6e) (w 0x9641cb8d4f0056 0x26d46d0899119fe 0x7ac5ba8f331262 0x26ac29c8cc11196)))) (q (q (q (w 0x27125d1c11f02c2 0x13c42ce8bf10e22 0x2a9c1bd8949119e 0x2c75289c10cb6) (w 0xb0431c863d0482 0x3b2c5518fa30c6e 0x9641cb8d4f0062 0xbe47998931136a)) (q (w 0x330446581eb16ea 0x26040b089ab0a72 0x1c6c4f547119746 0x2aa404380a1038a) (w 0x9646dd82410542 0x3ccc498899119fe 0x26ac29c88cb03d6 0x2e8c388800702c2))) (q (q (w 0x24c46aa8cc1023e 0x2c455447119e66 0x2dd6090872093d7 0x7125d1c1871d6d) (w 0x36bc77b40498092 0xcd4660cf331262 0x1c4429c841315ee 0xc47a743358582)) (q (w 0xd5452786350482 0x8dc13d8e37072e 0xcd67998931066a 0x24c403180291cf5) (w 0x2e5408a40299e66 0x134c4c04da1936a 0x1aa4792844909c6 0x1904120865b0c6a))))) (q (q (q (q (w 0x24c46608da116ee 0x21844e083351e66 0x1f2416f8303157e 0x14e40e2875b0efa) (w 0xa0408f8711122e 0x1c006813e8d53 0x36860188e7a9983 0x39ee65f86390c6a)) (q (w 0x138431b865f0481 0x3ccc4988da11d4b 0x270455f8e7a9b43 0x33046d084e30a16) (w 0x21844c0899119fe 0xa435480890136 0x26ac79989311196 0xa6388891702c2))) (q (q (w 0xa8c2f781cb08e5 0x17a45898dbb0482 0x4f419a8711122e 0xa45c8805d00c6) (w 0xb7a031cf331262 0x270455f84f114ee 0x36ec120865b022a 0x245c0b089ab1302)) (q (w 0x18c2f482810e22 0xa409e89911c3a 0x5847998931066a 0x18fc0268b948053) (w 0x270408a8ef71792 0xbe41818abf10c2 0x245c29c8161136a 0x32845ca404d8e22)))) (q (q (q (w 0x27044e2863d11a2 0x17e427184f11f9a 0xb743bf8a350bfa 0x94c2f48981009a) (w 0x26ac4da89911c3a 0xa04388891702c2 0x3ccc49880290486 0xb1458d82a480c7)) (q (w 0x4fc00680f90372 0x55c0ce859d1152 0x1ca451a81c10bf2 0xb744ec877f0796) (w 0xbc29c81611356 0x90c465899119fe 0x47c38889170052 0x94c02680630502))) (q (q (w 0xa679989310052 0x26ac017c1fd110d 0x3d8a026c53902c2 0x18e1b683a70576) (w 0x1072014c04d0051 0x1ea452f841f00c6 0x13c42f4898080c7 0xcd60b089ab0bfa)) (q (w 0x3d6404e87390ee1 0xb7c64a86950036 0xe9c52f806305ba 0x2ab2031c7a9083e) (w 0x2761e585391b56 0x10d401d80730191 0xee52184ff0c3e 0x6dc0d883811595)))))) (q (q (q (q (q (w 0x80403a80c985e2 0x66c0bd803b10c2 0xac41168733013a 0xdb41d383cb00c6) (w 0x1cfc55c841f083a 0xcd43f987ed0f52 0x26ac47b89b3157e 0x13438889170a72)) (q (w 0x1f0402388870052 0x264470e813b027a 0x3ccc49888cb02c2 0xfec59d8af68077) (w 0x3f340d989c506fa 0xf2c3d58b210b3a 0x5ec10080750192 0x3ccc49885391356))) (q (q (w 0x11e0b089911c3a 0x27459085a51f95 0x13429c89ab1152 0x4ec09e87c10052) (w 0x232c0b089911c3a 0xcca014cf331262 0x2bd431a82cd04a6 0x15f455b846f08d2)) (q (w 0x11c77b8bc90aa2 0x1c4429c84130052 0x4ec09e87c1009a 0xec4e0863d02c2) (w 0xa679989311196 0x90433a86790519 0x218428b850b1776 0xbe418181150d5a)))) (q (q (q (w 0xec4e0863d0052 0xa638889170a72 0x138c4c08f170bf9 0x5844d586ad1a52) (w 0x13408f8711122e 0x13844c0403b8052 0x90c5118f2f010e 0x31dc31886350cb2)) (q (w 0xf54468857d08d2 0x328477b8bc90dbe 0xbe4194832f15ee 0x5844da863d0076) (w 0x13408f8711122e 0xee014899119fe 0x116c25880f50acd 0x9c415d8fc3045a))) (q (q (w 0x11e1b68cbf0d32 0x12c412485250acd 0x18e04a87b10f6a 0x8b404ec3a7110d) (w 0x18e03187fd0e0e 0xdb402384fb09ee 0x107c20e81c1038a 0x1ea44f987d11572)) (q (w 0x26cc3f987e90fda 0x2afc29c88f712de 0x1340148cff0cde 0x26ac3888917023e) (w 0x3d4435404782c2 0x5ac4cf40f58a76 0x9243dc85e50e32 0x9264c088f712de))))) (q (q (q (q (w 0x5ac19ac5e5133d 0x149613282dc88b7 0x1c1c1f3822d0762 0x12c43cd87fb1eaa) (w 0x116c00287190e42 0x107c20e836d033a 0x1f543d48a5f1572 0x3d412485670fae)) (q (w 0x7040e28095011e 0x14e447b896f1366 0x47c3378981157e 0x13ec2fc8711122e) (w 0x33fc02385fd09ee 0x5844d5804d0052 0x25bc4d9806281eb 0x13ec08f866f11ee))) (q (q (w 0x33fc02385fd09ee 0x1f4c0b089ab0052 0xdb43ad8ab90eb2 0x274c3cf841d083e) (w 0x1c4448b8abf01ea 0xf9a031c539009a 0x3d2c2d789c90512 0x1c8c3cd880d0d2e)) (q (w 0x1d943b1861f045a 0x288c02482650562 0x107c20e836d00c6 0x1d6c4e98ab90f3e) (w 0x17e427d84f701ea 0x25bc4d980470bfa 0x14e40b089ab11ee 0xa467f804d023e)))) (q (q (q (w 0x27043888917157e 0x15f201dc9910076 0x18d42a8871b08a2 0x18f45e48ef70bfa) (w 0x5844d5899119fe 0x7144e987e90486 0x13418180891446 0x14e4014803b10c2)) (q (w 0x11e3888917023e 0x5844d58ec51645 0x2240e289d30fd2 0x1c4448b803b10c2) (w 0xa6014804d023e 0xa601480471381 0x14c00f82651aa5 0x70c17082df01de))) (q (q (w 0xdb44f98a5f038a 0x1c5409889908077 0x23dc4b789b30e3a 0x13647a82dc808f) (w 0x245c79989310562 0x107a031c0290e22 0x3d629c87a9013a 0x1c745b9845b0e29)) (q (w 0x260403180f5008e 0xec04a809b011e 0x26cc20f841d06da 0x245c29c88f712de) (w 0x1fcc52f87a90e22 0x6760b089ab0bfa 0xc0c43082f91d59 0x92629c8711122e)))))))) (q (q (q (q (q (q (q (w 0xdcc0aa845d0079 0x1d0c09c83a50836 0x1c54002872f19fa 0x3bc776802100aa) (w 0x171c71c84d10386 0xbfc12489810136 0x1d1c546819d0606 0x1fcc3f487a913e6)) (q (w 0x23dc4b789b30bfa 0x14e40b089ab1e66 0x2d2a010c711122e 0xf601084e305f2) (w 0x1fe42d7882f0e6d 0x1be40b089ab0e46 0x107401d880b06da 0x1c4448b8539083e))) (q (q (w 0x4e64d9896f11ee 0x25220cec09d0a71 0x67409c83cf1db2 0x24c44da841f083a) (w 0x26c01485391e66 0x5da09cc711122e 0x1d2c3db85af0b3e 0x7c02980050e42)) (q (w 0xb8416f8a0701de 0x274c4f185c70386 0x1a0c4de81390f3e 0x23dc4b789b30cea) (w 0x245c04d81611356 0x1c82002c66b0e22 0xb7c077801f00a6 0x278c2e381c305c2)))) (q (q (q (w 0x2faa00fc09b13a6 0x1e7c20f841d013a 0x144e28f55003e 0x14e447b896f1366) (w 0x13942758711122e 0x5844d580211302 0x8427188d1007a 0x1ea401d841e800b)) (q (w 0x142fc8b210fe6 0x26cc4c0809b007a 0x5844d588f712de 0x1638889170a72) (w 0x8b40e0816f0669 0x25404780f5008e 0x107c1b6803b00c6 0x297c4f982491642))) (q (q (w 0x26cc2fc87f30f52 0x5844d588f712de 0x1438889170a72 0x9045da8af6803f) (w 0x18f433a86831942 0x168c19a403d91a2 0x24c401e8047938a 0x138c0b089ab1e66)) (q (w 0x232c00f80050042 0x4cc46840059d8a 0x297c3b6839a803f 0x26ac38d85fd0fe6) (w 0x3ccc498802902c2 0x245c43083031d8a 0x128a010c5390e22 0x18d41298af70652))))) (q (q (q (q (w 0x24c464f8b1f0482 0x2bda029c63d1e66 0x14c56d8d290652 0x154477b40538c7a) (w 0x304477b40ef8a06 0x14c01080ef007a 0x2f2431e8e7f190e 0x3ccc49889b5000a)) (q (w 0x32744e440058052 0x2efc38540218512 0xeac411866d138a 0x1c4448b8abf02c2) (w 0x844a488f50cd6 0x116421a8773101e 0x3d8c7e1871d0e46 0xdb413883cb0576))) (q (q (w 0x2ae420f841d0d32 0x1fcc3f687a914be 0x26cc65f85fd0c72 0x26ac799893111ee) (w 0x2afc014853902c2 0x1c4448b80051382 0x148c3278d22807b 0x1dcc3db88230b3e)) (q (w 0x27416e871d0e46 0x26ac47b896f1366 0x270455f853902c2 0xeac3888917000a) (w 0x24c4014839b0486 0x9c430f40539e66 0x267c0298697013b 0xdb403185e51322)))) (q (q (q (w 0x1c4448b8abf11ee 0x13c44c084f709f6 0x27040b089ab007a 0x60c61e4053800a) (w 0x168c2d289c51152 0x9742f287c1133e 0x26ac4da839b0782 0x3ccc498802902c2)) (q (w 0x4ac2a1886a80c7 0x221c0a981550246 0xb8416e80511322 0x25bc4d9827304ce) (w 0x13dc27d8abf11ee 0x17e43d18745007a 0x27044fd87a7146a 0x14e43888917000a))) (q (q (w 0xcd207ac1611356 0x18ec3fd87670b3e 0x25bc4d980f50247 0x13c44c084f709f6) (w 0x1e9c51a85f9007a 0x245c00289c113f6 0x5844d585390e22 0x1bec38789c481eb)) (q (w 0x4ae2ce83cb0cd6 0x17e409580f50d2d 0x14c4fd87a7146a 0x1c4448b8abf0a72) (w 0x144e081611356 0xb74140806280a7 0x3b641cd82350486 0x14c40d8a350bf2)))))) (q (q (q (q (q (w 0x245c55f8029136a 0xf427889810e22 0x144e081611356 0x14e79989310796) (w 0x3b6413882ad0c3d 0x107c095836d0d2e 0x28d43cf88130bf2 0x26d4029877f13c6)) (q (w 0x14e4799893111ee 0x1c4448b8abf0052 0x5844d5803d09f6 0x1a5a029c0051382) (w 0x1e7c20f809d15e6 0x2afc29c88f713c6 0x1c4448b80051382 0x2bdc1bd870c80c7))) (q (q (w 0x3ccc49885ef0732 0xa2402640f58052 0x24c407a8caf137a 0x245c55f80291e66) (w 0x13ec03189490e22 0x27040b089ab007a 0xf3c55683cb000a 0x25241e989c5079a)) (q (w 0x1362ce853900a6 0x2ec2031c5251ec5 0x2bdc22382531b0e 0x1c3c36e86db0cf6) (w 0xa244de8caf0e1a 0x1ea452f841f00c6 0x26d42ce804d103a 0x3ccc49888f71366)))) (q (q (q (w 0x26043888917157e 0x5844d5803d09e2 0x2ab41e580051382 0xf4c4e283cd079e) (w 0x13629c80531292 0x203444383a70ec5 0x27403186970042 0x1ea452f8ab9083e)) (q (w 0x1342fc87f30fda 0x14c4a483cf079a 0x14e479988f71366 0x13ec3888917157e) (w 0x5844d5803d09ee 0x267a010c0051382 0x12bc332859f0922 0x19ac4de896f0df2))) (q (q (w 0x267c2488664809b 0x19ac02689c5196e 0x2afc29c81611356 0x26f414080051382) (w 0x13638889170512 0x22a46508caf15ed 0x267c65b8d01138a 0x18e430f82610bca)) (q (w 0xa244de804d0d2e 0x245c55f853911ee 0x13c44c084fb0e22 0x27040b089ab007a) (w 0x237a029c59d000a 0x2b5402780f30036 0x14c1db83b313b2 0x2c8479988f712de))))) (q (q (q (q (w 0x1e4455f81611356 0x3c843d28ab90f3e 0x245c00289c10a72 0x6c65140538e22) (w 0x2b547ac804f01e6 0x6e1db83b313b2 0x6c02681230d2d 0x25bc4d980530456)) (q (w 0x13dc27d8f3311ee 0x2c8401e84f11302 0x278c55f81611356 0x1e9455c879f0f22) (w 0x144e085391e42 0x6a026c711122e 0x25bc02682290506 0x278c55f8f3311ee))) (q (q (w 0x14e4790879f0f22 0x1c4448b80051382 0xa447a89d88037 0x144e08539157e) (w 0x3ccc4988711122e 0x22a40ab8d088053 0x232c4cf8b5d166a 0x17a42f28991110e)) (q (w 0x25240148281008e 0x2c843cf89d30036 0x13c44c080211e42 0x14e40b089ab007a) (w 0x245c00289c1157e 0x1072002cec50e22 0x6e3d4841f0076 0x4840a880e90381)))) (q (q (q (w 0xa652f84a68043 0x26ac29c802f0009 0x2bc68a402f82c2 0xf60c58cf48077) (w 0x11e03a817b0365 0x1c8a026c29f15d5 0x26c5b4404f855e 0x2be2788a9080a7)) (q (w 0x2742074c3e51e41 0xb9475240f3860e 0x6c40e40f585ce 0x18047958a508247) (w 0x4ce2d185868257 0x4e641380b10449 0x5561aa81010791 0x16320bbc3550732))) (q (q (w 0x3b2c09f41839526 0x8967cf8bf4833b 0x1d7a114c3cb15fd 0x96431b422b89e6) (w 0x99e00c89548493 0x178c6f286811f81 0x2eba139c5e10bbe 0x149c6bf428384ba)) (q (w 0x192437742b18a42 0xb2416780e28577 0x1f465388e6866b 0xf060f188888763) (w 0x3a221e4c4b70931 0x23021e6c00f0016 0xf9e42b89a71e22 0x317221ac0d10381))))))) (q (q (q (q (q (q (w 0x144c352445b87f6 0x12463418cac88bb 0x128e0b88be51409 0x129e5258f0d1279) (w 0x49a257c3171b59 0x92c1a0412783c6 0x13965ea8bba8683 0x1a62291c20f0855)) (q (w 0x93c00745258622 0x19476989f10d8a 0x185c6778d2704e6 0x9ce14f85df0bc2) (w 0x10a2293c5e11e29 0x1b4420188db1022 0x14ee62e89828a73 0x241a2a1c2950b59))) (q (q (w 0x43c2158d8b0632 0x16b62f185e1041a 0x148a2f7cda505e9 0x3be4207463b8656) (w 0x362c4838eb31c7a 0x18ec2f180870b5a 0x103a2d6c5e11de2 0x10ac304820d14da)) (q (w 0x38a231fc3191d66 0x387c51182430c2e 0x4a459a875b0efa 0x18fc00e8eb103c2) (w 0x3bc431d88510b5a 0x22ec49c817112e6 0x177c2f089750bc6 0x1d5466945ad8a4e)))) (q (q (q (w 0x185c4c18f731e6e 0x109c5a783ff07fa 0x1b546618acd0af2 0x178445d89730bbe) (w 0x14e231fc5270bc6 0x27f229cc6d1159a 0xeb46f34649841a 0x5c45228f3d067e)) (q (w 0x22642d588bb1272 0x3dcc3ab8f36875b 0x260c3248c8b075a 0x25d431f85ad0a72) (w 0x17842f188bb12e6 0x178443b85270bbe 0x274c3cf8d48875b 0x78c0938b351242))) (q (q (w 0x260c1e98877024f 0x5c44b9897f0da2 0x25d42f188bb1272 0xeb44a785270bbe) (w 0xf4c29d45398bc2 0x180443b81270796 0x25cc4bf85390de2 0x178c45d893902e2)) (q (w 0x253c29385df12ea 0x2cd2093c5e1075a 0x4047cc43ad83c6 0x3a0c1cc8cc1027e) (w 0x3ee446c86bd1d7a 0x15ec64986e31302 0x17844b986f50dde 0x31ea080c1270bc6))))) (q (q (q (q (w 0x40437389210c5a 0x149e2f08973024e 0x14e62ef85791979 0x248459b810b1be9) (w 0x14e437886d30dce 0x49c2f089730a4e 0xfe46c441018202 0x25cc08085b28a4f)) (q (w 0x1ea46a441018bc2 0xd5c7678bc48a73 0x16b62b181c08a77 0x26122d9c20f15c1) (w 0x294231fc99f0dc6 0x193e11e86011c56 0x1c3c11e8687184d 0x1b1a32dc3f90cb3))) (q (q (w 0x109233dc37f06ee 0xfac7558eb318f2 0x8346974687847e 0x1a9604d81c68d2b) (w 0x1aa643281291f79 0x2632073c3ef01cd 0x11f42408ab91a96 0x79c0e18b410eb6)) (q (w 0x1b7e27a895100fa 0x15fc2658f691bc9 0x1c1e491807d0316 0x1074062819f0b15) (w 0x1f1c3d4873f1526 0x263424084d10f9a 0x263c27a81570e0e 0x5f444d89511b0a)))) (q (q (q (w 0x14ac232419f80fa 0x3634036806f0b52 0x314063858b0b1a 0x2a3439f8a931026) (w 0x120426887cd0f8e 0x2c444fa8991131a 0x2cc0cf8d7704ae 0x62c44d8a31002a)) (q (w 0x26246c2817d0312 0x254403e896511ca 0x1b64c784f502ae 0x263c03686df1179) (w 0xb7c00e8d1102ae 0x9bc38e8773051e 0x31c1e5836d0572 0x1cfc20e841f018a))) (q (q (w 0x23944c487a914be 0x13d434983ab12a2 0x12044c6848300fa 0x1cc07489c880db) (w 0x8b43b18733101a 0x1be15e841f06da 0x1ce16f82810cc9 0x1cf4138806f0189)) (q (w 0x278c3cf841d083e 0x29e448480730efe 0x20746c686990cd6 0x2544472898900da) (w 0x11fc23e807d09ea 0x3614240898d0906 0x32e437a406d92a2 0x142c355406f8736)))))) (q (q (q (q (q (w 0x226c0f8887880e7 0x3bfc45e8d6b00e2 0xfac213407180e2 0x67e0eb8071018b) (w 0x2b840cf8b7911cd 0x311a038c1d700e2 0x9144a8419f8ba2 0x1c44a88f6b00e2)) (q (w 0x1c45ec898680e3 0x178c76f88bc848b 0x1c6122807110a6 0x335a122c48117a5) (w 0x3504518426f87ee 0x1b9c49642718142 0x27bc37742b9931a 0x2a2a23fc27508cb))) (q (q (w 0x3d24181877b0722 0x39d44738adb10a6 0x263c03883cb0f56 0x8ca241c8bd153e) (w 0xb72285c0bd0212 0x1ea452f841f0712 0xe461c88a1e8713 0x19b44c983f91bb9)) (q (w 0x118430f452b8cd6 0x316c1c889de8b53 0x331c12343918136 0x1a4c31e8d290906) (w 0x398415c42479e66 0xf1c6ee82991b2e 0x1192241c3f70d4e 0x11961a888e70c8a)))) (q (q (q (w 0x365c7038f350685 0x1c401c83cb07f6 0x120c121846487f7 0xf1c1e2828105ba) (w 0x87c123898f07f6 0x55c0b7889b0fee 0x20d451a81c1199e 0x2544e989e3107a)) (q (w 0x214c3cf87a10f4e 0xe8c595841f13be 0x179443c80d11a72 0xe444b985e1130e) (w 0x1c44b288e5037a 0xe44918f330dca 0x1de42d18d96848f 0x25cc5f084f11c1e))) (q (q (w 0x248c03885e910f2 0xb764c38247117a 0x2f3c7cd4391931e 0x234429820114c6) (w 0x107c3cf89e305be 0x17a443c89730746 0xb5c4c5857f0722 0xd446968247117a)) (q (w 0xa041c487f3078a 0x248c01c8f33078e 0x91c45e842300e2 0xe4612388bd0bc6) (w 0xb74211cf470bf1 0x261c2f38d390b4a 0x1fcc1c8889b0bc6 0x1c41e382810712))))) (q (q (q (q (w 0x91c45e80391246 0x1694707842285bb 0x34e44b983fb1136 0x22f44c385e70bd2) (w 0x28d43d08835048e 0x1c41e5841d0f4e 0xe2612388bd0bc6 0xe4612385e31179)) (q (w 0x2a7c3d38a351751 0x25cc1d18fa9083e 0x261c2d285e910f2 0x63444d8d390722) (w 0x22f41c482dd02fa 0x248c0388039048e 0x1f643f48a2a831b 0x263423e8fbe848f))) (q (q (w 0x239a16ecdf90b16 0x185c7c38c3b1a76 0x184c7a087e88713 0x138c272866b0bf6) (w 0x2f47bd8b4b022a 0x1c424085870a42 0x26321c8c63d12e6 0xe440ab84238712)) (q (w 0x25cc038824705ba 0x264c22d889a848f 0xe462ce85a30b4a 0x1bd437785c30789) (w 0x107416e83cb02ae 0x1fa431c87a90fb2 0x263c70788cf0fe6 0x34e44b98391048e)))) (q (q (q (w 0x7403885e70bd2 0x248c7998039031a 0xa7422a8222848f 0x3e5c1e38d2d1f46) (w 0x365c2b48ce885bb 0x307c77c86f51136 0x747d1864508aa 0x248c7998039031a)) (q (w 0x17ec2b4833a88b7 0x377427f8c951b2e 0x14ac18a82cd10a6 0xa446a082b9183a) (w 0x2f422d88e7039a 0x16242c5852108fa 0x7416e815700e2 0x262c4918f33031a))) (q (q (w 0xe2c0e0433b8072 0x1f8c3d489f3083e 0xe416e81570676 0x248c799898b00e2) (w 0x91c45e818d003a 0x704097852c8677 0x13ec27b815f0b12 0x28d41fd85fb1136)) (q (w 0x1e9c4e987d9106a 0x1074590879f0f42 0x15fc2f5833b0796 0x248c37280711312) (w 0x4be4c38247117a 0x324c0ab86bd1aad 0x1bd437781c11b2e 0x107c20e838b1df2))))))))) (q (q (q (q (q (q (q (q (w 0x1fcc31c87a913e6 0x17944b98e0f119e 0x3ccc038812f130a 0x261c12388bd1246) (w 0xf1423f828c825f 0xf2c77c84af1f2e 0x3dec5a5433b883a 0x17ec2b484e31efe)) (q (w 0x30921fdc0710bf2 0x27cc20f833b0716 0x2a7c1fd87f30f52 0x1c401c812f131e) (w 0x744918f331316 0x261c12388bd031a 0x61c77c8da2825f 0x10d219dc63d0676))) (q (q (w 0xec21fdc8bd00e2 0x10d625686d10576 0x3dec18e83f31f2d 0x1a9c6db445b9316) (w 0x10d46d1845b022a 0x274c1fd81570712 0x1c431e833b0f3e 0x167412384131316)) (q (w 0x261c0978391130a 0x3ccc01c818d003a 0x2e844f2433b9246 0x108a1c4c81b146a) (w 0x365c6d18b01030e 0x167434c866b1786 0x26142f2897309e2 0x248c79980390722)))) (q (q (q (w 0x226c0c38f9687f7 0x191420e8c2b0796 0x20741c487a90c72 0xcec4c784f107f6) (w 0xe444c285e512e6 0x261c12388bd025e 0x63400e898b00e2 0x4be4918f330072)) (q (w 0xf2c0e081571f2d 0x27cc20f841d0716 0x28ec47342478f52 0x19ac336852b1326) (w 0x91c40e86970677 0x1c431c8645153e 0x1bf2123cf331316 0x1ed43668d970b4e))) (q (q (w 0x324c3fb86f11532 0x13b42738613043e 0x262419d86990ca2 0x25cc24086e512ca) (w 0x91c2ef8d390bc2 0x22f44c582730572 0x74799812f0bc6 0x202c01c8923031a)) (q (w 0x51468b43899076 0x1b547bf8e750717 0x30346e68f7b017a 0x3be44c943fb9316) (w 0xe247c286131692 0x17844b984811016 0x91c1fd898f1a72 0x22f44c582730572))))) (q (q (q (q (w 0x7409785df0bc6 0xe44918f33031a 0x107c3d287a91572 0x4be491807115a6) (w 0x11a426f802d08ad 0x93c7d18bb10bde 0x6364c58eab11ce 0x26142e38d95026d)) (q (w 0x20e411289f3146a 0xfbc37f889b1076 0x184c35e88310796 0x193403889731926) (w 0x19b43668569003a 0x168c5c58e06826f 0x17842f289871a72 0x1e344c7866d026e))) (q (q (w 0xe46b0818d00e2 0x365c5d88569046a 0x1b344918f331df2 0x9b434c41378dde) (w 0x4dc4a8424789e2 0xcec123426d825e 0x31a45b9424780e2 0xc9c271811501a2)) (q (w 0x6f401c8071003e 0xe24123898e8713 0x17944b985df130e 0x254401c89231e66) (w 0x3e4a123c569025e 0x263c2e38d971f5a 0x180400f80d118ba 0x1c426585eb0c0e)))) (q (q (q (w 0x34e40de89231e66 0x32540fa885287f7 0x263c0ef833b1136 0x17844c3838901a2) (w 0x321430983fb12e6 0xfb40de801d00e2 0x239c1238d390ad2 0x25446b0818d04da)) (q (w 0xe44918f33025e 0x2bc419d8652848f 0x70408a8757131e 0x55c14082c71b52) (w 0x184c35e8db90786 0x91c37680d1190a 0x6f413688e707da 0x35840c6898b00e2))) (q (q (w 0x248c799812f12a2 0x2be447342478072 0xe447938853080a 0x34e44c389730902) (w 0x1c42f385e30bd2 0x248c799818d003a 0x37644c2426d8072 0xb7c26882810902)) (q (w 0x91c13688bc8713 0x25444918f331ac2 0x2341c44247825e 0x3e5c0e484268713) (w 0xe464c58389003a 0xfee1f583ed11cd 0xe444298205084d 0x166468b439187f6)))))) (q (q (q (q (q (w 0x3e5c05e8cc30212 0x108e1fd898b031a 0x151c1e281a70235 0x330c1c18427108a) (w 0x46e05e86d506a2 0x214c5ad84f50711 0x10147ba41a780e2 0x22f20d3c071034e)) (q (w 0x195404d84cd0722 0x55c1e3828105be 0x239c00e833b034e 0x19341fd84230236) (w 0x333c3608f48834f 0x17a445e8879142e 0x17842f289871a72 0x46c47381a712e6))) (q (q (w 0x20f41fd8423003a 0x204c52f89f3151a 0x2a7c19d8697103a 0x193412386390c8a) (w 0x254401c89231e66 0x1e1c223411b825e 0x321447386430532 0x254469d818d1316)) (q (w 0x30543698039025e 0x3ccc08d898d0c2e 0x17842be412f9246 0x2ec46498cbb034f) (w 0x3054369812f0c8a 0x3ccc08d898d0c2e 0x69c649411b9246 0x30545d884690da6)))) (q (q (q (w 0x248c799861713c2 0x1cb44a8412f8c8a 0x25cc45e842b131e 0x17842f186091b9a) (w 0x69e322898b00e2 0x109409b826d0f31 0x2adc4c7830512a2 0xbe401c81a70afa)) (q (w 0x2ec415c8645046e 0x248c08d801d025e 0x4bc36986ee825f 0x4be32289231e66) (w 0x202c45e80d11805 0x19b442986530156 0x365c6c7898f0622 0x137c0168b1f1532))) (q (q (w 0x184c14082f5010e 0x390c7d189510572 0x6347c38f851a7e 0x8dc11a8645025e) (w 0xe44918f3300e2 0x8ca097c11b05f2 0xd4473a814514ea 0x29244b941378daa)) (q (w 0xae469c80ad0b56 0x2a246cb8157031e 0x28c4506889b0822 0xf2c1fb82d107f2) (w 0xa443bb82710142 0x214c685813711ce 0x254408d82f90622 0x248c799812f0846))))) (q (q (q (q (w 0x1eac25741378072 0x3dfc2a38d74831b 0x12fc0c688e7017a 0x69e4c581151696) (w 0x365c69c82251135 0x14cc4b988bd07e6 0x2b40558f971d6a 0xbbc17a850b0446)) (q (w 0x3da431682b91c66 0x2f41a88d3b0c26 0x214c68581371316 0x25440d3898f0622) (w 0x248c799812f0846 0x89608d82f90072 0x28c45068f010821 0x2841fb83f90c5a))) (q (q (w 0xa443bb827105de 0x214c685822511ce 0x69c4c78311026e 0x248c799842312a2) (w 0x4bc08d82f90072 0x25cc6d18f188143 0xe417c8bb2826f 0x7408d830512a2)) (q (w 0x35e41e141a78142 0x3bf408a87ab172a 0x239c0d3898f153e 0xe44918f331316) (w 0x284097811b05f2 0x2a7c73a8830834f 0x1092112c3510476 0x894182895107f6)))) (q (q (q (w 0x740d38d3b1ed2 0x46c17c812f0142 0xe649180391e66 0x9ec0438bdf0c69) (w 0x2861278d3f05ee 0x46e08085e31eb5 0x280a097c23b0a11 0x172c32341a78622)) (q (w 0x30445e4422594a2 0x3d1448e42479dee 0x9c6371803884db 0xb841718c911acd) (w 0xe0e2b885fc8677 0x5c15a8373159d 0x107c010815104d6 0x349a00bc1c502a6))) (q (q (w 0x15ec71541518c2e 0x9ae0ee882c82a7 0x3eca00bc0170835 0xad61ca82f700c2) (w 0x263a1b9c25918f5 0x5c44a343898dc6 0x4342154391933a 0x291c717410d884e)) (q (w 0x38bc0ae873487f7 0x124c15086688847 0x116e25a8c52886b 0x1fca232c54d0371) (w 0xa8c6d5447f8036 0x12be0448a228907 0x2e02266c1e71edd 0x3f22273c31113b6))))))) (q (q (q (q (q (q (w 0xc5c41544ed83ce 0x9045278da8862f 0xd5c4fa86711d96 0x315401583950692) (w 0x6ac1084509956a 0x28b470a8c2112ae 0x358a0d5c3f9168e 0x38ac62a8031072a)) (q (w 0x3294256865a8a17 0x14ac52c882a8a57 0xc41ca834914a2 0xd5c647452d956a) (w 0xe24002458b8692 0x238a002c81d0d2e 0x272c00289f30b8e 0x1994335847901ba))) (q (q (w 0x182c72f84410932 0x18e408f81d7159a 0xa6412381011dc6 0xac012858b0016) (w 0x142c29685df156a 0x4f400e83570692 0x162f0850918aa 0x238c37180710389)) (q (w 0x3634429438982c2 0x2ae40b086e3153e 0x272c6c583890eb6 0xb4c33241618c72) (w 0x1407080d91caa 0xa64123810102c2 0xac012858b0016 0x142c2968ee3003a)))) (q (q (q (w 0x17842ef83490a12 0x47c62a813d156a 0x82c22d400586ae 0xdc4164849900d2) (w 0x91c0808161000a 0x742c5800b0532 0x94015813d023e 0x3b8c2ef85e1156a)) (q (w 0x3154284850b0a5a 0x20aa002c34906ae 0x8340c98a2d0c8a 0x4f41aa8005021a) (w 0x14b477185df156a 0xd241ab8c550a16 0x229c5bf899c800b 0xd5c0028d7c80d3))) (q (q (w 0x1662a8031072a 0x3c47358eb90855 0x30d40c9416183ae 0x64e6528afd0b82) (w 0x264c0e089e71c0d 0x1b8c0174389917a 0x2bea1c4c3890a5b 0xf2c1678b2101b2)) (q (w 0xf1c6ed8d4d0426 0x641c481571d6e 0x661ab8a7f0a82 0x3adc56e815f11c5) (w 0x704471438982ae 0x162a2d3c9d30b17 0x11f45b187e313e6 0x1fa42fd84e309c2))))) (q (q (q (q (w 0x2c3c2d183890b4e 0x17ac31f801914fe 0x94015811f06ae 0x7455a81610062) (w 0x4dc54f4019827a 0x29fc01788e30dc6 0x64c00c85e51746 0x3a8c31e8299003a)) (q (w 0x18dc31a86450482 0x1424285800502c2 0xd241aa8357156a 0xc409e8395023e) (w 0x15c441f400598aa 0x4de1828b008033 0x29f20b0c6e312a1 0x2a1431c869b060a))) (q (q (w 0x1620c9c5fd1742 0x2ecc70a8389991e 0x149a284c34906ae 0x9046c0450b8b9e) (w 0x2f22293c39506ae 0x19d4332848f0a0e 0x2ad400285270546 0x91e1a48357048e)) (q (w 0x28ca247ca851351 0x25444c9889b07ca 0x14b4283ca9f131a 0x154423b857c8a4f) (w 0x9fe37a86ef04fe 0x15f45658441184d 0x1c6dd44778dd6 0x1c4283458b8482)))) (q (q (q (w 0xe541ab858a8a0f 0x18d22c5c5e9000a 0xe7c0c9406f80de 0x1e9c55c8a350bd2) (w 0x1c44c38f210f4a 0xe7e0fe89188327 0x742f1852d0325 0x1ad453e84830796)) (q (w 0x31d463283888327 0x162c151844f0326 0x91c1ca834906ae 0x120c9c0050316) (w 0x161aa81931cce 0x64e4e1830512c1 0x3c6a123c57916cd 0x26a21c4c5c71536))) (q (q (w 0x149a2c5ca151cee 0x36c06c84d706e2 0x1dc6c18abb0426 0x1794322882b1f4e) (w 0x7400385e104fa 0x263418283ae81b3 0x32aa13ec993131e 0x3621d7c2a315c6)) (q (w 0x142206cc3570692 0x178421f80d91d72 0x84413c8fa681b3 0x149a26bc10d0736) (w 0x18b47d383af1576 0x3c42f2839b04f2 0x178421f84d7003a 0x26147a48d4489af)))))) (q (q (q (q (q (w 0x142629688e31726 0xd5c26b80a301b1 0x11ca051c0050692 0x3b8a06cc00700ee) (w 0x28e1a483570146 0xbb4051829d13d5 0xa7612c876a8147 0x1414e8ab51d7d)) (q (w 0x135e002839a853b 0x14293cab51db1 0x9f439380e88b4f 0x18e45c98a9f1326) (w 0x7429689510a5a 0xd241ab8ee31ece 0x1dfc394850881d3 0x64400e8d8b05c2))) (q (q (w 0x2c5c0eb82f91d72 0xebc074810d1766 0xd5c1218ee30c5a 0xa5c11e80a30692) (w 0xbb414e85a71632 0x263a051c0050736 0x264c4c687ab1466 0x11ca074c3cb0a5a)) (q (w 0x1c0eb8f13013e 0x30ec1b5839a84fb 0x74133827d01d2 0x2aec1678d4d1562) (w 0x8d414b8b19078e 0x178c0c580050692 0x3a61ab80a30bce 0x3a213ec0051db1)))) (q (q (q (w 0x10fc13e8297162e 0x28e051818b0bc6 0x23ba074c1c91459 0xe6c00e825d0a82) (w 0x3aac1aa80050146 0x2ecc75c81aa8393 0x6ae755823d046a 0x7240d580e9084d)) (q (w 0x4a44c340e987da 0x3a607485a68357 0x726343824b1611 0x1c941518b1b0465) (w 0x7245848ab307d6 0x2f8c12981c9956a 0x3a41cb8a6f0732 0x1b0c2c78b4e81d3))) (q (q (w 0x20a4454423391f2 0x31ba14bc33f069a 0x3d8214ec48f09e2 0x16c2167c4e30d56) (w 0x17944bb42ed8626 0xd264ee8fbd132a 0x392c4d28e8514fd 0x299c21343af85da)) (q (w 0x168c12245098856 0x24e4757884a848b 0x1fb43958ab90772 0x28540ab85fd0fe6) (w 0x147c04180f50372 0x190c2b4857d0882 0x2a8c31c86f11596 0x33040ce80310502))))) (q (q (q (q (w 0xebc17680e9027e 0xbe41a5823f14ce 0xde41bd833f0642 0x72c1088e83069a) (w 0x16c418f81d71aaa 0x20e11f850904b2 0x20c176843f1611 0x15f437a40839c96)) (q (w 0x1a4413c843b0882 0x4fc081878d072e 0x10ec55b869081eb 0x1bbc77186d30afa) (w 0x3d41cd82790dea 0x35ba07acab51612 0x24fc42b88c10112 0x1af46728541134e))) (q (q (w 0x90c13c86ef1dc6 0x741cc839b067e 0x6761e580e90106 0x67409f81030dc1) (w 0x2ad4584810f01ea 0x1094074840f0406 0x944322827e81eb 0x3d655a8b0901ea)) (q (w 0xe5c37786bd149d 0x67613a827b1b3e 0x3d655a8b0901ea 0x2c2407a819d0855) (w 0x291c47540f5956a 0x227c460899518da 0x8fe49f887d130e 0x3a45848b3b01e9)))) (q (q (q (w 0x6ac4ee40f5956a 0x215c4e380c28357 0x25dc7c689ad1ea6 0x10aa061c2890bd2) (w 0x215c0eb8251864a 0x30c46080f30356 0x227a061c28910fa 0x3cc30c885703ea)) (q (w 0x26542f388c1130e 0x1df42e287290186 0xa2402b87950f2e 0x1f2462c405790fa) (w 0xd24212875b06e2 0x215c73b80f10802 0x24fc11a8c210422 0x17944bb809b1352))) (q (q (w 0x261c09480e9003a 0x20c43e85e71182 0x100c21189ac8187 0xc940fa8425113e) (w 0x261c04d81290186 0x179c2f288c112ee 0x24fc041887d003a 0x94407840f381d2)) (q (w 0x1e5c39481ab03ae 0x21f40de8171076a 0x9461928d3c8423 0xe6c0b382430d41) (w 0x80c0e5808d113e 0x9446108857138e 0x84446085e912ee 0x15c4d380f3132a)))))))) (q (q (q (q (q (w 0x744d4893f046a 0x176a02bc0e90106 0x236c38784b70db6 0xf6c4d389ad06e2) (w 0x39dc44f808d147e 0x17a4101899512ee 0xb3417c83cb0bce 0x317a079c32510ae)) (q (w 0x38dc4d686bd0df6 0x1674121870f072e 0x2ae43be8bcd05c2 0x1d5c3ad847d1526) (w 0xf9c0d583710cc6 0xb3417c81d710fa 0x3cc46080890582 0x7449f89a9084e))) (q (q (w 0xc9442b80e90106 0x6ae07a83cb084a 0x25dc4c38f8b134d 0x6ac4ca85e50186) (w 0x215c07988c10112 0x109c21281d7064a 0x24fc07a801d0796 0x26a4041887d01d2)) (q (w 0x271c07884ae8187 0xdaa079c1bd10ae 0x2b0c4d38ce51512 0x2d7c4d68757148a) (w 0x100c16182d102ba 0x10ac212889f03ae 0x74079832503ea 0x20c4d480e9127e)))) (q (q (q (w 0xe6408f83970486 0x3d40618057067e 0x9440e58c208357 0xcfc1cc81ab1182) (w 0x8d404180c300ae 0x1eac212405781ea 0x150407a8057064e 0x3bda02bc083003a)) (q (w 0x742a080571e5a 0x16b461640c38106 0x3d63ec89d302be 0x1c0c07a84531be1) (w 0x14b43cf87a1106a 0x19c7c141ab8b56 0x72e0c08ebb06ae 0x32741e582039126))) (q (q (w 0x84645383051e42 0x80e1e583d30405 0x3bdc5e484ab0519 0x18f4101841d05f2) (w 0x1f0a101c6f90422 0x2a9c1b182811a0a 0x104458a84b10796 0x55c0b583570302)) (q (w 0x274c59a84a7038a 0x222c09482030f3e 0x225444688971142 0x1b9c7b3889110ca) (w 0x80e37c857f0a5a 0x2304335857908b9 0x2e143818bc10c7a 0x3f141f286cd0356))))) (q (q (q (w 0x3d441a88b7118a 0x6ae2d5879f0f42 0x3bdc5e484ab1b6d 0x114c6a488c90c7a) (w 0x107417c852d14ba 0x23cc6a488d28423 0x1b3c77b881f0eca 0xaf42a286230d9a)) (q (w 0x68c7e28cfb0e06 0x3d43a68833034a 0x1b8c373821102be 0x107413485ab0df2) (w 0x24d2108cb4507ca 0xa0423e8b251ef2 0x9465448bf90c2e 0x256c3368ef712b9))) (q (w 0x1c0433586cd04a2 0x24d2128c5ab0e06 0x9441e583db0396 0x247445b80f51066) (w 0x1b9c0cd81ab0422 0x7ac57f0a5a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,282280554095039643588122443815),(2,102816619585687),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,788217355763310608),(11,239478555724302879372056982676053456799775627191435274),(12,648571678628700176),(13,71946493676246668789299004826024402958),(14,1425454),(15,16174940333),(16,708186330525489717430808944659),(17,62871522110316105037914252),(20,15975704609030874193934),(21,12282093703),(23,1982578),(28,1491030),(29,8892118868581959327883),(30,1058448728715944075),(32,954875282531164297),(35,66496823753066854013345931),(36,14508844018487257410486286),(37,100617394946216),(38,1058448728514699406),(39,123616354638624696568184866),(41,23879015370789649801011226),(43,123158255820980),(44,98968060395688),(49,50180385222982426264936842372453842978),(52,39881586497184346132241155702384754702),(54,3894502445856234809379096686108686),(55,127557174747302),(56,704545),(57,1085497266461343889),(62,12886425686),(63,111225787599529900205940815),(65,123158255820975),(66,1139514620849135674),(72,14955417426364607916704153666395979791),(78,3874140545991747928098),(80,12323213264642600730703),(81,1135009922716950667),(83,105565398573120),(87,34155733468823776454246414),(94,133604757168309),(95,76472232863998246252265550),(97,132506185113783),(98,106115422920864),(100,67706782594853210952974476),(101,824254950418817166),(102,1089975026156232870),(104,12215107607),(108,53199119393185895252344971),(115,869297544165040273),(116,123158255853751),(118,139104395444254),(119,1085492869086191823),(120,123155906691105),(121,4543690597877144389958563132596246),(122,58034269075629479643316253),(123,477895635952250359182753275929),(128,16107970638),(133,14161469587),(134,1135013221520302240),(135,106114214764689),(136,720663361888641039),(137,136125575894832257351907518491613175422997),(138,16175169712),(141,1080987611398791183),(145,61312669709967341806068548343781646350),(147,131956496351310),(149,1139536065151606953),(150,842273747780231325),(151,1139542662825083061),(153,12765709902292852555850),(155,111225787599529898595065903),(156,62568515887658852229988495),(160,12215107735),(162,1099011912359174291),(163,5760432135305116150217077826986007),(166,871610736541905742518072639502),(168,8966176085595867398282),(169,1843401),(170,842273747041968275),(176,12885844032),(177,139104530292918),(178,1085495068646301872),(183,122407096840658888262115334),(187,102816619511955),(192,1094478076094898330),(193,1878051077896093722),(194,86747548824779654812786702),(198,132503701938349),(201,9298239982621621100591),(202,981886983952629915),(203,1026944424327389391),(206,138550747472041),(207,68009641239055374371422353),(211,111225787599529899735916561),(212,927827291655487521),(214,9298140877039728304161),(228,477901379198506812508768231558),(230,133606435012781),(239,3579078226246335963158),(244,12987016787981636984849),(246,86871888756769),(249,11806208973588706598929),(250,106114483200145),(257,475416733411407954398083932188),(267,73451135930703521017938094),(268,1324087979945549830),(270,5821333838919109726230351664373774),(271,23757471843),(272,91819019944070),(273,94018043199622),(274,9335137994166656278704),(275,124804368777350),(276,14020376745075893166172),(277,29319845682389374684241934),(278,14905419600110310195234),(279,92918531571846),(280,95117554827398),(281,134156727894237),(287,4543799549295983086585911603249184),(288,16242262243),(290,37782879903088132489469969),(291,16980386005),(292,124258102993071),(294,1026919682631098536),(303,819750800968704134),(305,708163969013848120573620240416),(307,1008911881928704047),(309,11806208973589243486237),(310,911196412064140109638250856502),(311,851283145185796182),(312,1491059),(313,8966176091094700744879),(318,1026923531660058796),(321,124257096319111),(323,139104530137289),(326,1135039612819210412),(327,10994736881380184383498),(331,6369129756311500936870677155897403),(334,8855446074953323716689),(338,837765199746654346),(339,1053937981860438154),(340,1053944578930204810),(341,1053944579064422538),(344,73752739939530917873901651),(346,56524034381555443589931159),(347,1094503915893080198),(348,15704965226),(349,16376537257),(351,109411771653779054783848495),(359,71334224208541891988955166),(364,1059696320886729280101571313679),(365,16616688732437931716369072554770653190),(366,73450656189234823428432026),(372,16174719155),(376,56826155070416369027793036),(391,453113559839192391425502478367),(395,72846193157825370428661928),(410,7674696810111240904840),(412,1080969475564880016),(413,747788327911460538984306098190),(416,100617126535337),(417,14020088509750865256508),(418,66498926925102680015872140),(419,11289920813158069854226),(423,1000285777286411091199117246489),(430,837769598330101906),(431,1139544311555899604),(432,9335142493365619548306),(439,37782326473739374294351901),(440,129206173704365),(441,133603213631663),(442,63140865383266934065693321275441217602),(449,12986944724889504055321),(451,564566551271195428713596698780),(452,23879015370789649801011222),(453,73753441096016232439054523),(454,20771479611373918284407259527203119136),(455,52174511276858908223245567086349860904),(456,8855419042361449373723),(457,1139543209426657434),(462,1094475325906346131),(463,7600567518457978429473),(464,16980533417),(470,10551929459065653248025),(472,9335043398779714994262),(480,1134975280180633631),(484,995415378242396298),(486,8412526041763293757582),(490,1085492868750647441),(491,132505379643537),(492,5801323809674264364125649811922976),(496,1115127105272613118710286232465629873531076614),(500,1711436585126142012),(509,10588994080701652656157),(514,869297544030838929),(520,76169411027718040785748122),(523,6973711533059362496566),(524,11806425149670160793647),(529,37781108803954885181751310),(538,1058470171138973835),(539,2373324208111935957114982991675444),(540,14794739153262386675778),(543,1876192),(545,73449327870485795447595072),(546,1139544311757291745),(551,1058442130840871051),(553,133606434652190),(557,7564079388915934544008),(561,134155452711112),(562,66498779342142890883367052),(568,1712329),(569,53198934889708114599313542),(571,626470204061704987418046439624),(572,138554573168781),(575,58654213718397510060260934223220957198),(577,1058449279075737739),(578,1085496718383677665),(579,12175328513094859710491),(580,1260128231120705510829534254738980593509589017),(583,131956428636249),(584,1139543211641249949),(587,1053963823470985419),(589,130869430062562644857184281),(593,27506087995559712257204238),(595,86446239720617418101612566),(598,1139543211641364653),(599,14508844000472858901004305),(600,122406174417886809864421391),(601,71335294353922738880110792),(604,129207784546474),(610,837768498281513018),(614,10551830369978246414353),(619,102816619585702),(622,1032515441575152628214060523546),(626,127558517137614),(627,279798327561780294207553093649),(630,34155069282443883503075345),(640,7822338331537795268742),(641,1085492868750647503),(642,34155991687194967395319822),(643,623992510557326629601066795055),(645,1139534414541709485),(647,1026944424327389329),(649,1085492869623087313),(650,1067481219825541326),(652,1085497267669303441),(654,8265118741053809688720),(657,123708011577489),(658,13577312604387119996945),(659,102816619528342),(660,2028466291749516060052333485178886),(661,1139531665427095725),(662,1982551),(667,34156139369260888915304480),(668,15975704588691050037280),(669,8966099507358228242570),(670,10552235715935009497113),(671,1974361),(672,106115153797167),(673,1058442131310518414),(677,959382731724595378),(682,9335110961021469434012),(683,9335147001362890719400),(699,123314123386405014953541657),(709,1080987069696835665),(712,1139544311689871517),(713,9335137989216303423643),(717,264946977058585738679398121486),(724,3874181075639078289442),(727,123314123386407213708361757),(728,12282364079),(729,1013416031581216913),(732,1026944424931451080),(733,1769577),(738,3481963),(742,1026944424931295389),(747,139101979648157),(761,9335151504965135564988),(767,2535581007247682056356713288040480),(778,282280554095039643588122443794),(780,26296350451642499535708185),(782,981871590654828571),(784,708174246322318525155548987471),(797,123708011520145),(804,123708011552925),(807,139103322218669),(812,76473413581743948392005805),(819,8043694749126906568850),(823,279803768576604364068803043350),(825,1058442681200550027),(829,133604757184693),(830,1139544312159510685),(831,1058458625931436205),(832,846779546028187787),(834,1094503916228755635),(836,76171182140358783877128334),(837,1135039063399415980),(838,14206428078128464511811598),(839,1135037413930401964),(842,123708011618461),(846,96768768532615),(849,8892380107049778143374),(850,10551893420373029634070),(851,130304678666394),(852,708148853788291758570403495953),(856,8966176071850697089197),(857,2535585954170733696622377113436174),(859,9298140900131283918875),(860,564558994783788007437322297478),(861,53199119357155448965939336),(863,85767947010076),(866,133605830926517),(868,73753441132045579616444594),(875,1139544311153205436),(884,132505111232681),(891,9003105606937009897652),(898,86441406191725022686732313),(905,9335151509361906786461),(906,14351864145614343323654),(907,23878019120503932116525078),(908,14499438098204019736582),(910,14315123789751604543522),(911,14942159955973048975366),(913,15089887040847405711394),(916,3514655),(917,3547451),(920,133057081778345),(925,3481873),(928,9298028310144358809756),(931,3547417),(932,7600878300365559554063),(935,3416349),(936,66497856824778177679360139),(937,3547421),(942,133605159698599),(944,14499591230488700059682),(945,14647165183078376472610),(948,219909976670262),(955,842269349196734606),(957,2398346971400487747601),(958,3481903),(960,80273610948632),(961,3186995),(962,155186539079191546771280519075977541050402),(963,133606435037354),(964,9335061411529963667552),(965,29319845686869884500394006),(968,3383611),(969,1950137255880548374),(974,80273610948675),(980,3547457),(981,16174784685),(982,15680241426590918516753),(983,14647165200672710262850),(985,8560307163784455504039),(986,14942313105852063088706),(987,15052993570294320398402),(989,1026919682631073959),(990,1445717610041507888),(994,34156139261164601313984526),(996,3481935),(997,3514703),(999,38883123725234639562891388470669000718),(1000,3383639),(1001,3449175),(1004,3383643),(1005,2842911),(1008,3514715),(1011,1080962878159519856),(1015,279807093454708262015361998880),(1016,18136064199188363872485390),(1018,5801308950768048777592174132060182),(1023,1012665177679264893948108488729),(1024,3023211),(1025,32644945066125572801159182),(1027,13577312602188029632529),(1032,9335151511563211866289),(1035,1139543212648267957),(1036,133602944999571),(1040,124258706972807),(1042,27808651518889292021841934),(1043,932341341542989959),(1045,1026919683100868776),(1046,11806208973589243494429),(1048,8633923006042299809964),(1050,3416445),(1051,8633918497494601515146),(1054,3383659),(1095,127557241856135),(1111,1562766664964194318),(1112,1044926383619498130),(1128,16175169744),(1130,819754099772031030),(1132,1094503917638238408),(1134,864771402066083904),(1137,16241639454),(1139,98967590600790),(1141,94906506713487256108621874),(1143,1008886590141939808),(1144,16980418780),(1148,133605831188693),(1150,1135006073687965820),(1152,15168299209),(1157,34155991763778151360233489),(1158,8965964399368870273158),(1159,133605831155925),(1160,100615985447050),(1161,1999017),(1162,27808651491857247890653210),(1195,8855504605810728960144),(1234,1008905284121591904),(1240,86441406047601588206510097),(1251,8264925050529462878257),(1253,1080969473349263407),(1254,12322934001327489499206),(1255,125359158403281),(1257,3383583),(1258,160950038533970314825782403086),(1259,1135030266232520905),(1260,19647258394225192691089440),(1261,1292568831210160160),(1262,10551947470165694996502),(1264,133606435258566),(1265,3383599),(1266,12986944725439260139551),(1268,8043618171433854951451),(1269,932345739925078155),(1270,2892091),(1272,103915594293390),(1273,3547423),(1274,1058448728514674830),(1275,16980312245),(1276,309519165923712734181814820878),(1277,11806425149669892284448),(1279,8855301932278463569979),(1280,9039985566143269421200),(1283,11142315338119512449038),(1284,942104),(1285,1008911880251637793),(1286,1094477525801844870),(1287,8412526041763226640530),(1288,128105319366710),(1289,13423141001),(1290,1080977169931051089),(1292,139104596893867),(1293,19647258443765338347929626),(1294,1139544862318485732),(1296,1292559484488826894),(1297,14508844000472858901004302),(1298,127558516924591),(1299,139104530088114),(1300,19647258394216945615552526),(1302,106115422855322),(1303,134156593594569),(1304,80273610948694),(1306,3514721),(1307,2892097),(1308,4612122915974116999197),(1310,132504104542368),(1312,1562802403186245712),(1314,3416379),(1316,309519165923766794971609792538),(1318,1134987379708313724),(1319,124257096310953),(1320,1139536065151606984),(1321,9335147008512400982216),(1322,100617126535338),(1323,8634058098081557733406),(1325,12886392896),(1326,12215107614),(1327,3547439),(1328,869290946961080477),(1330,100617260753046),(1332,14315123807345938333762),(1333,76472638611309126447677608),(1334,16980533464),(1335,106115422896301),(1336,133606032556210),(1337,16309330098),(1341,76169927396920719559073873),(1342,16241918016),(1343,16242180192),(1344,123157516910679),(1345,15033876576),(1347,106389051186294267465375761),(1348,133606502391978),(1350,3383631),(1351,34155733468823776722681870),(1353,3416411),(1354,133606435078322),(1355,138554102481008),(1356,139104530268376),(1358,24181431293125797785845777),(1360,1085473624679514269),(1361,127556637876399),(1362,1139541010403442861),(1363,103916131229862),(1364,100617059385486),(1365,1134992872366907451),(1366,8929061886975671803965),(1367,128657893703769),(1370,229),(1371,132505715417264),(1372,3481969),(1373,1135030266030686301),(1374,129206173802669),(1376,102261091672122),(1378,12214525976),(1379,6494024117452704669832),(1380,3121515),(1381,16376398045),(1382,16376406177),(1384,2170465435547780508135207559380998),(1387,100062068416599),(1388,1053944579265749130),(1389,132505044066449),(1390,85768417255452),(1391,9335151509912937783469),(1393,129207784136843),(1394,129207784259693),(1395,702630267856855129),(1396,129207784038539),(1398,8855148803289835233310),(1399,1139544312226996402),(1400,3416427),(1402,132506990543049),(1404,106114214781073),(1405,1080959577744744497),(1406,1139539910891774106),(1407,14020088508102268911676),(1408,13577366650333239574576),(1409,7084252354570109820987),(1410,7084401006900703273116),(1411,125359426838732),(1413,1026942225236975816),(1414,14496964777),(1415,138546787393625),(1416,1094477526070509718),(1418,1094477526070542490),(1421,103366643605651),(1422,9298239962829606625341),(1423,119310837670022),(1424,29319845722916825407553568),(1426,1099011914909311159),(1427,133603213631638),(1428,133605831123122),(1430,6715398548333900587023),(1431,8855419025868774957083),(1432,34156102417216046910119953),(1433,279803768724178326555694850080),(1434,10551929440923711389721),(1435,1094498968359362743),(1436,134156727967954),(1437,139100704661673),(1438,9335079425928473149594),(1439,309517351944682983435171766286),(1441,139104597278893),(1443,16980517057),(1444,13356005721448725102666),(1445,16174940336),(1446,12986944727638752886807),(1447,1099011914909565140),(1448,264948790484262719457119920175),(1449,29319845736439718850330655),(1450,8892375597952793968813),(1451,134702725243050),(1452,1292586425275514912),(1454,10551947485558790660121),(1455,10551803340134145040406),(1456,2312459641490674747247342876098591),(1458,29319845736440270149648410),(1460,23879015370781403396653070),(1461,1139544311153000629),(1462,1589814654229102662),(1463,29319698112943136233275424),(1464,102815746965565),(1465,29319698112917294823981078),(1466,1012654900665982928595003195398),(1467,132506319249577),(1468,106114214789265),(1469,139101174235293),(1470,133605831123154),(1473,12322861933837510909966),(1474,72842392754699580916334624),(1475,72846340947973834312122568),(1476,1008923428546789520),(1478,9335137989768072790221),(1479,8966176068551625236614),(1481,16241623068),(1482,1067478468093370536),(1483,9298244509318241714317),(1484,8633724794875492786192),(1485,837748702038147105),(1486,119861331779735),(1487,132504104698025),(1490,13356163207),(1491,8966144560396730990760),(1493,1562802403186180128),(1494,116010759110803),(1496,1769641),(1497,106115422879917),(1498,15168102569),(1499,133605830877365),(1500,73450287164278607306702986),(1501,127558517113032),(1502,128108339847346),(1505,139104530301148),(1507,1139516820207960209),(1508,1974488),(1509,133604757135541),(1512,1508759207657734176),(1515,8707921672962785788108),(1517,869297544366383261),(1518,86867928686625),(1521,12282380423),(1522,1292583126337929242),(1523,9335151511563212128460),(1524,846779546229530781),(1526,9298212923638247186507),(1527,133606837780693),(1528,309519165813032273038830600224),(1529,134155653800114),(1530,104576695564619044209549341),(1531,13356465095208189386826),(1532,133606502392010),(1533,7969556451925602828336),(1534,15791237168294584082458),(1535,8855306453474908422288),(1536,1441249191900184608),(1538,2312442300053332916468614301057042),(1539,9335133471322622247056),(1540,8560262142083443261511),(1541,12282151047),(1542,133606837854421),(1543,2292152473388911681105456876044358),(1544,1135041812513890484),(1545,27808651527870649867649046),(1546,1099011915513610422),(1547,1139544860908806301),(1548,9298253519816232632522),(1549,8670987639222433071242),(1551,842259452384034902),(1552,8855306445777454497936),(1553,13577366650333239771216),(1556,132506319438024),(1559,1139540460714573854),(1560,66498742345067554189582476),(1561,29319845722916825407553565),(1562,1139536064882999453),(1563,76472675437228434505547921),(1564,981871590655615111),(1566,76472970648196653763477643),(1567,14020088509751939129436),(1568,1103507265045233832),(1569,133056612335814),(1570,981886983952621703),(1572,1085495067505336465),(1573,1504253408134668358),(1574,9335147005764158841032),(1575,37782510941182860168790047),(1576,1085496717980573866),(1578,842273747645841542),(1579,37783211944481459865616416),(1582,139104530170044),(1583,13577902622674797863020),(1584,15168250022),(1585,819750801304248454),(1587,29319845722916825340444701),(1589,1139543212648243401),(1590,86441406101644783734988825),(1591,113256207949902),(1592,76171182131347189529133243),(1593,8966176078997254119558),(1597,133603213631654),(1598,10588913033502559690766),(1599,13892272158),(1600,6040436766),(1601,2150183021712667094620374800023562),(1602,1044959370579132584),(1604,1998937),(1606,1022417731935420554),(1611,16175005897),(1612,8892389116999087431897),(1613,11806479192865622130720),(1614,11806479192865622065184),(1615,132506319528142),(1616,16980443317),(1619,139102986395829),(1620,842273747780214938),(1624,16175005865),(1625,153824247165813226898073070772647151149090),(1626,1008927827197239452),(1628,119310837670039),(1629,133606435135689),(1631,34155991763778153507848224),(1632,10604437643),(1633,16309223605),(1634,8966176069101918019757),(1636,72842392754699580916326432),(1637,1135039612953764041),(1638,1080950782457413665),(1640,15034163405),(1642,139104597016685),(1644,1094477525197996179),(1645,8855301899840790323233),(1646,30408382573380872833985644574714093585),(1647,12765561280206010277917),(1648,41875144472763757057525538908229812372),(1649,116009685147786),(1650,8707921672960839467182),(1651,6936818045462168944774),(1652,4612122915974116933661),(1653,11806208973588706623517),(1654,819708462119526429),(1656,14020088505352482938909),(1657,16309428405),(1659,122407096840672632358789126),(1660,123615100291544634567647238),(1661,114859759342597481028821024),(1665,11806208973589042167833),(1667,10551803339584254976022),(1669,96768768483463),(1670,12214067223),(1671,1085463728873529489),(1672,1058449279075868826),(1673,133606435135701),(1675,119861331779730),(1676,139102986346675),(1677,8633913992245169733770),(1678,1085463728604979342),(1679,127558516859049),(1680,1589821252104241226),(1681,29319845736440270149992480),(1682,1094478076094881962),(1683,8670987648019868237962),(1685,819740900598399009),(1687,106115020095645),(1688,932341891634348177),(1689,7121294492848293650486),(1690,8117414157133615882380),(1691,8597119583838905966732),(1692,14631223386),(1693,133605830910133),(1694,106114684543121),(1697,12215050379),(1698,10551947455322220896270),(1699,1008893188419747873),(1700,11806740428032691372064),(1703,98416425255046),(1704,8966135548799832473746),(1706,12282355862),(1708,788210208669253766),(1709,1017922379652120710),(1710,981890278393331745),(1711,67707557569739948162424879),(1712,16309354677),(1713,119310502117542),(1714,76473561110659443088392348),(1715,8855274904080005603375),(1716,16376463449),(1718,11142189231282564939793),(1720,15167774855),(1721,463043377573595008880301309966),(1723,824246153117778006),(1724,133606233890995),(1725,100616455315594),(1728,16175087782),(1733,927828394320977935),(1734,13577312602188029493265),(1736,7600896314770914394139),(1737,8855274911783164182555),(1738,12987070831177165439005),(1739,16912924796),(1740,15033172023),(1741,12322934001327489499150),(1742,7600923336362504347663),(1747,68915892971992665942253714),(1748,1026919682966642856),(1750,846779546095444141),(1751,134702456807590),(1752,810742502202261534),(1753,864790096045736000),(1754,601696894284332867983982583872),(1755,9298244509318241452204),(1756,102816283992218),(1757,124258639724678),(1758,133606434980006),(1759,133606435258534),(1760,121510666330258),(1761,6862977020473640075402),(1762,10551803340134145040398),(1763,16174784693),(1764,8264857502583775559738),(1765,34155991763780352531103776),(1766,8892375604000980631728),(1767,76171182140359338062487722),(1768,1026933976819138728),(1769,12322906976431257542726),(1770,98416895123590),(1771,86447051377357769155674144),(1774,139104530301116),(1775,6715263404610951700495),(1776,9335151511563211866284),(1777,73450656274819708553101480),(1779,1032515441575152628765896966170),(1780,1876174),(1781,1135028616763613340),(1782,1630427866926506026),(1783,139101174407344),(1784,8855491084563197567006),(1785,623994626140594960057253593254),(1786,123709286932626),(1787,792729753027223687),(1788,12765628834750780792858),(1789,1053965465221275735),(1790,100612897644561),(1791,15385147566806989758493),(1792,7600896314764337471503),(1793,9335151511563211907253),(1794,1085496717980590253),(1795,12987070831177367224352),(1796,8264843959342521901081),(1797,134702725259445),(1798,130303873360038),(1799,12987016787981905813536),(1800,70729023428980979902259366),(1801,8966144539505473159327),(1802,139101174456496),(1803,1094498968896159890),(1804,1139544860908757149),(1805,435807790716392139002450395270),(1808,13355929156955920621615),(1809,8855491099955487432747),(1810,86871888371745),(1811,8117274542246028476477),(1813,1769673),(1814,8043735295270669844679),(1815,11585118260681968443421),(1816,139101174358189),(1818,60150922525369571753476231),(1819,1089973376687440038),(1821,129203220398110),(1822,128104850071694),(1823,38884462646547523806025379523173154863),(1824,41875550224941885146564326238527291406),(1825,8375632554165831827623),(1826,6936818041062713122950),(1827,8892199938323725557814),(1828,7121262966551994310710),(1829,106115154436265),(1830,12987016787981637378080),(1831,7600761199081552486428),(1832,8744810635517526139046),(1833,15637733513),(1834,981899631557959818),(1835,71032435610616092207415434),(1836,129207985979598),(1837,16175112368),(1838,103916131229846),(1839,9298262511619103187123),(1840,13356005721448725102634),(1841,1139540463130976456),(1842,7084252339176946802713),(1844,7121168378859754864656),(1845,123158188507169),(1846,123158188392481),(1847,134702255218834),(1848,106115020087453),(1849,824254949747736714),(1850,15570804917),(1851,8265069165717538734161),(1852,1080963428250927248),(1854,1008911882129981473),(1855,127555631227030),(1856,133602945179814),(1857,12282380463),(1858,133602945179823),(1859,9298240006267967209642),(1861,309519165923789311318398599185),(1862,15033327712),(1863,12765628834200420999194),(1864,13355924648408021327914),(1865,8043492070650799120522),(1866,132504104689837),(1867,100949475383920686996774982),(1868,6936818045460759527558),(1869,8892389116999019921579),(1870,1982488),(1871,133603213631657),(1872,100617193595030),(1873,124806650757288),(1875,76471457997153916479946886),(1876,8412526040113757872262),(1877,106115422871725),(1882,1139513522210095258),(1885,1094478076094898346),(1886,133603213631623),(1888,8412557571358731853959),(1889,856725237389638869256136818714),(1891,16980353237),(1892,842270998598623371),(1893,824254950485975175),(1894,96768432914478),(1896,1657454962584387632),(1898,9298240006267967250602),(1899,106115422855328),(1900,1026923531660001430),(1901,1017926777765699718),(1902,824246153117777944),(1904,10604142622),(1905,138554707345588),(1906,1094498968963309715),(1907,4543804502870635771214118203326608),(1908,86869069873182),(1909,98967590600728),(1910,10551929462364255281166),(1911,11584848044703789326362),(1912,927840490828922958),(1913,981870484633411611),(1914,86446239585456102966550542),(1915,1999089),(1916,16980533480),(1917,8265123242997524987979),(1920,133605830647955),(1921,1008885483583037465),(1922,8633913996085943459883),(1923,139101174407328),(1924,85771571437601),(1925,711654509138894875),(1927,102265185058839),(1928,264946673646399610962649014289),(1929,123154966519841),(1933,12322780866295170981919),(1934,1026940026213728456),(1935,869298093987979409),(1936,11806425149670160719904),(1937,1085468127255470222),(1940,927784408554151967),(1942,134705208270944),(1943,23878056036510077672480790),(1944,5111761502069355881076333819035788),(1947,5801279234161443803739097009487903),(1948,1876184),(1949,1099011913835569335),(1951,130304410247341),(1953,6936696433977169379421),(1958,9298244509317838848174),(1960,309512818472836928721450778650),(1961,1139516820207952017),(1962,123315045737123898500644930),(1963,708148853788291766816807837724),(1966,1080969471202172961),(1967,105559626096671),(1968,8855364983771751915550),(1969,50180385215554181418736295569766285346),(1970,27808651527885493341773846),(1971,105563720744993),(1972,15772442679),(1974,106390084321065885076029457),(1976,12953550881),(1979,70729798237268071574225031),(1982,309517351981630540618521722909),(1983,133606837780661),(1984,648554082684100624),(1986,15168037033),(1987,133606434791593),(1988,118760209195168),(1990,896306371543924372040243961903),(1991,1094507215904841937),(1992,1139545407443238998),(1993,109412398870107956041179215),(1994,856730677555827116400691798094),(1995,73450656103665879947215002),(1996,73450877460084016599351430),(1998,8965964399369407144070),(2000,1022419930287661190),(2001,13288988841),(2002,7342856270845887489854323978526750),(2003,8412557569709195894923),(2005,594269252609454745176567570470),(2007,1094478076094898315),(2008,73450656274819710700585128),(2010,792726998207307791),(2011,1094475326778867880),(2012,113261912186958),(2013,1085491218207842461),(2014,10551893412126692392977),(2019,71333523232276441975726225),(2024,10588994084000791724064),(2025,309512515282083774287235506190),(2026,12281323566),(2028,118759538204838),(2029,1013423178138378409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2049251 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21344a7824512a9 0x25641ea85030a26 0x3cec5a989348337 0x2fbc4aa85470b46) (w 0x23440cd8c0d0da6 0x66e335866d12ba 0x14c42a486670371 0x185c59c8b4f0a9a)) (q (w 0x6e44808b0a8357 0x128c08480ff1b3a 0x25642bf85210a6a 0x16320e5c47d116e) (w 0x8463f081c10ac6 0xcfc1dc87970e52 0x6ac36981cb0d96 0xb0c00e893502e2))) (q (q (w 0x72e14a8299058a 0x11f45da8bb71bc6 0x2a245fc86170502 0x14b4335819b12b6) (w 0x247407a88950afe 0x66e45b89590dce 0x11f445b82810395 0x2ed44ac8de3039a)) (q (w 0x1b9c48e8617176e 0x720e5c52d0afe 0x28944a7844900a6 0x111c321890113c2) (w 0x6ac49a86d302e2 0x12e416982d1198a 0x73423e81cb0cc6 0x185c5da8bb71bc6)))) (q (q (q (w 0x1b9c48e857f0a5a 0x842029c8b712b2 0x1954405880913e6 0x8462f0894e8397) (w 0x91637386e316c2 0xa040e584810421 0x1b9c48e895b1552 0x23741ac83968397)) (q (w 0x96429680b50162 0x1352108c6e7123a 0x253c76184810ac2 0x1d6c54987c90422) (w 0x72c04381c30eae 0x313c4aa82451206 0x72e4ad857f02e2 0x5fc1408ded1c2d))) (q (q (w 0x14b41ab81811d76 0x20c41f98db28423 0x27cc29e8872848b 0xfdc0c082111016) (w 0xd5c1b98e9f048a 0x14c4ad81cb126a 0x225448e88b70336 0x3d42bf852d0dce)) (q (w 0x3ebc0bf8bb880a7 0xd5c2bf83f70302 0x3b24749419b8a5a 0x80c00e41cb94ca) (w 0x15fc0cd84110396 0xd5c11d80f50df2 0x133400e419b8a5a 0x1fcc0ab89f31f2e))))) (q (q (q (q (w 0x168c7b684ff0f16 0x17ec181847e8397 0x634271801d165a 0x2ec0e5892f003e) (w 0x234c48f823d046a 0x3bda0c6c5a31252 0x121a0e5c3d70da6 0x161c2c4866d0f7e)) (q (w 0x15ac2ad83750f5e 0x17e470784f709f6 0x1f8c3f9883b0bf6 0x1b9c494891f0dc6) (w 0xe9c43742038b46 0x3c84258836d045a 0x5ac7cb801d13f6 0x27cc0e081c502ae))) (q (q (w 0x72c49782030f52 0x8d4296818d1092 0x247c45982ad047a 0x22441fb892911a6) (w 0x66c493805301ea 0xbfc00d416b8dce 0x3e5c67d871d003a 0x6fc3d488350e2a)) (q (w 0x1fcc3f5805502ae 0x158c5a68d2316ca 0x5ac098855f026a 0x14b402989270b46) (w 0x22cc156823d046a 0xfdc49488d3123e 0x3d4373819b1122 0x8f47c7801e80ab)))) (q (q (q (w 0x5ae27a84d2826b 0x11f424081cd0571 0x3434459418d8a5a 0x1ddc42441cb8dce) (w 0x21c04d808b003a 0x8442f089208423 0x1a5c230809c8423 0x4147866d026e)) (q (w 0x1d8c3b787750432 0x288c1ef82650ec2 0xc144fd8f210092 0x274c3cf875b1572) (w 0x6345fb4001838a 0x5444908d71125a 0x1a0412d85e105ee 0x400e8291121a))) (q (q (w 0x8440e2875715e2 0x15409a892f0396 0x234c448892907ee 0x1b9c156819b1166) (w 0x14b402980f50afe 0x34ec7c28de280ab 0x1f2c77684d4831b 0x3e4c405880913e6)) (q (w 0x2484139892d0902 0x1b9c495852d0bc2 0x20d411482dc8337 0x55c05787eb1242) (w 0x70c776855f169a 0x168c10189f3038a 0x24ac296819b124e 0xe2c7bf40af8dce)))))) (q (q (q (q (q (w 0x235420b86d5017a 0x24bc5088db7063a 0x184c30b892d015e 0x1be42bf852d031a) (w 0x159a057c6e71256 0x194437e858101a2 0x249c28688d10cd6 0x332c2248e07088e)) (q (w 0x18d436686d30ad2 0x2e9c13a8ef71792 0x1fcc405883b19e6 0x36dc17c801b0fae) (w 0x22cc37c857f0c7a 0x24a449588d3123e 0x14b430b892d0c26 0x3434000419b8dce))) (q (q (w 0x6c4058e61050a 0x24b40cd892f060a 0x22cc29686130c2e 0x1b9c49488d3123e) (w 0x41f18a288337 0x234c459830501a2 0x23620e5c6e71252 0x3d345d88cbb042e)) (q (w 0x2e9c32281cb125e 0x2bc00e819b1a76 0x22cc29686f90afe 0x2482057c6e71256) (w 0x74596809b15b6 0x93c18e8df28337 0x24320cdc6450336 0x1ea422a841d0796)))) (q (q (q (w 0x3984045880b1242 0xbe418d82811092 0x184c17a82f7125a 0x634127804d1f46) (w 0x24bc043892b0a5a 0x13637386f90336 0x2b440b781310381 0xf7c1f18f63045a)) (q (w 0x1ea452f89f3083a 0x80c08089268263 0x14b46df892d0262 0xc1449488d3123e) (w 0x3820b7c6e7125e 0x4dc49384e30416 0x247c098881d0406 0xc14373892911a6))) (q (q (w 0x11e42618e26831b 0x27640bf80ff088e 0x88c3658b290966 0x2e3c48082810546) (w 0x63415c86171d0e 0x90c13a825504ee 0x254182892102de 0x13400e8b2d0136)) (q (w 0x984322819b125e 0x24ac29686f90afe 0x16a2026c0870dce 0x194c09b8697050a) (w 0x1b9c098880b103a 0x14d2098c3050cda 0xd4405e81450a96 0x13446a84170daa))))) (q (q (q (q (w 0x1b9c4598891015e 0x385a026c52d0afe 0x2be1ab8b37175a 0x14b20a2c3730a59) (w 0x3bdc453416f8c2e 0x93418283f306fe 0xf2c121825313b2 0x3304588417f8502)) (q (w 0x7441b8b1502fe 0x5fe29683571062 0x39745e58b9d0de5 0x94c3168ba716ae) (w 0x20c40bf83bd18f6 0x14b41ab814502de 0x13429680af0c4a 0x14c07a857f00aa))) (q (q (w 0x18b46b08ea2809b 0xd64458405584a6 0x2e9c1cd8645072e 0x51602a89431d02) (w 0x5be37383971235 0x14b40bfc6bd0de1 0x2aa43c9881c831b 0x16c417c82c10d2e)) (q (w 0x28d4703893e8337 0x1a5c700881b0bc2 0x66c00e83050002 0x22d4373891b0c72) (w 0x15a4156894111ae 0x14b41ac811f1162 0x3bdc4a386e71236 0x251c336818d0736)))) (q (q (q (w 0x246c0b786bd1dee 0x14b430b89450dce 0x5c028865282df 0x27cc3a3883d038a) (w 0x17e43f987e90f52 0x24dc46b85a31582 0x14a028c8711282 0x1b9c48d814502de)) (q (w 0x5be296857f009a 0x4c2093c4cb024d 0x21c402883a5074e 0x19b44a0893711ae) (w 0x404a8127127e 0x744a088d70dce 0x184c45a8f0f0d26 0x1462968617128a))) (q (q (w 0x38047c9801b1015 0x24dc46b88b51272 0x184c02883051282 0x742968617128a) (w 0x1fcc6c5801a80a3 0x27941ea850305f2 0x24fc369856916aa 0x4d477b8bc909c6)) (q (w 0x740288947003e 0xab40b782590c5a 0x14c2bf852d028a 0x235c45a86e71236) (w 0x1344a18941126e 0x330c00f84c480a3 0x2ddc31e8c9f09ca 0x140c0778bee8263))))))) (q (q (q (q (q (q (w 0x4c467984c5003e 0x2512077c94316ee 0x2ae42ff869915ca 0x2d92098c5f90fda) (w 0x13ec2948567037e 0x23c140813109ee 0x1f4420f8063012a 0xf7c3d48a5f0036)) (q (w 0x17e459087f30fd2 0x250449b88d70b46 0x7418286310892 0x246c0778947144a) (w 0x24fc560852d0dce 0x246c07788b5024e 0x353a031c52d0dce 0x35541cb82c113d6))) (q (q (w 0x96431b84550b62 0x131204ac6e71236 0x2ed42968095176e 0x330a04ac6e71236) (w 0x4c61a686d50d92 0x22d449c848910e1 0x5164a0893711ae 0x18c5da82ad0989)) (q (w 0x251c512801d028a 0x1b9c48d813101de 0x1a5a031c52d0afe 0x22d41828e010246) (w 0x48e4a0893711ae 0x1bf42b5856f086d 0x24fc2d18e070bf6 0x20d46a483df024e)))) (q (q (q (w 0x206c40a87a9146a 0x246c3718697103a 0x251c18289370dce 0x111c36981aa824f) (w 0x198c24582c50586 0x19ac3368945039a 0x25400e41459286 0x3bc4a38145024e)) (q (w 0x191426286430c72 0x1b9c48d813100c6 0x370a04ac52d0afe 0x9646dd80071ae2) (w 0x3c6c23e81cc824f 0x19b43e68565128a 0x3804091801b0002 0x24e4093801d060a))) (q (q (w 0x191426282ad012a 0x251c09880630c72 0x24dc4a0805101de 0x246c44988b511ae) (w 0x15fc29686e7009a 0xa32000c05301ea 0x16c44978a111df2 0xab418582fb003a)) (q (w 0x1b4c1ea404d85f2 0x21644d78ef71696 0x16c400e877b060a 0x13430a861b1252) (w 0x1e0c3c783a9082a 0x1b9c29686e3068e 0xd9413482f90252 0x2adc289857c80a3))))) (q (q (q (q (w 0x3bdc5e48b4b0aa2 0xfc408640539cb6 0x81c4e34063884e 0x3aa204ac42b1a7a) (w 0x3be5bc842b0592 0xc942138fb70199 0xe5c69e82050656 0x3341648fb6821b)) (q (w 0xe5c5bc84270856 0x48e3688810819b 0x288a0a2c3fb16bd 0x212c45a80891e1e) (w 0x21944d8889a82df 0x2dea0c6c88b1082 0x3c1c02c419b841a 0x1661078b79178e))) (q (q (w 0x109a0b7cd6702dd 0x6ae55a8f0701de 0x6fe20183250849 0xe6c19f811f0289) (w 0x2a9c21341cb872e 0x1ca46e2818c8407 0x3bc20c6c2e10efe 0x109c2158dc7064e)) (q (w 0xdfc5664211947a 0x84210bc42b084a 0x84606185e10c16 0x75c79b8dff0ead) (w 0x1aac33582d10852 0x22ec4c185ab0422 0x177c4ba89390bc6 0x17847dd889912e6)))) (q (q (q (w 0x89438742118186 0x25ec10884030d06 0x2fa108c0c30bc2 0x3cdc6c5840f030a) (w 0x740eb860b041a 0x392c5cf8a3d0c76 0x1a4c10b82111de2 0x25cc49c85e31176)) (q (w 0x205a05fc0c30bc2 0x6160618f070c0a 0x16ac4c082971bcd 0x6144c18f9507b6) (w 0x1d5c4be8a451526 0x22640ed8dc51e22 0x21447788d8b0d2a 0xc9c198832d003a))) (q (q (w 0x5c405f82f90642 0x177c45d893912ea 0x2fe06185e30bc2 0x5147b2833f0561) (w 0x265444f8abb03b2 0x2ffa0c2c9ad0252 0x76e1fe8d2f0412 0xffc6b28ec70e19)) (q (w 0x23044c381db030a 0x21f479685e90bca 0x742a0893f12ee 0x2fc080808300ae) (w 0xe5a0c2c0e9017f 0x4040c2421189ae 0x1d7430480e8830b 0x61474a821100c6)))))) (q (q (q (q (q (w 0x1cc40e44217817e 0x9f47608399042e 0x2fc55a82111d2a 0x17a450540bf830a) (w 0x72679488ba830b 0x88a10bcea314e1 0x2e52112cebb1636 0x85c12642298c52)) (q (w 0x8f671089ba842f 0x31b2122c29918a1 0xa4c01d425183b2 0x11e10080468077) (w 0x8920cfc20b033d 0x189422242259f5e 0x9862d58f7c84ab 0x33206cc23501b1))) (q (q (w 0x33346eb40cd80c6 0x9f60de87f484cb 0x320a095c2390255 0x7744ea421b8436) (w 0x8e61df82b483bb 0x386a04ac2f90129 0x7b40c6427f846a 0x6ae0d580cc831b)) (q (w 0x1f3a13fc31504fd 0x276c0e14285837a 0xa32044c0890606 0xfd4751428d8c7a) (w 0x130c6ee428f87f2 0x190c14784470e1a 0x227a147c6d10c8a 0x200c45a416782ce)))) (q (q (q (w 0x2da42b08182852f 0xffc5b541838eae 0x395c72c800e8547 0x161c0ab8f428563) (w 0x2cec02542b58b1a 0x2cba169cf07057b 0x22c0eb81c30bbe 0x232405f820f10be)) (q (w 0x255c6ee42dd840e 0x38c40df8e37084a 0x84411d82350806 0x74296811a837f) (w 0x80c3168bb704b2 0x10ac164804b1cea 0x178c47142ed884e 0x14b443c893b1a0e))) (q (q (w 0xbb4170877f0e52 0x743168bb71726 0x9641bb8399023e 0x1a5410182431cea) (w 0xbe421382c90096 0x10ac0ce80630856 0x14b40858a94833b 0x388c1cc898f027e)) (q (w 0x7471783b7067e 0x1d5c12e8259148a 0x23246c983db0396 0x229c4a386211386) (w 0x83410381d7017e 0x114c2964203833a 0x2fea176c207117a 0x37f41768df10c12))))) (q (q (q (q (w 0x81c44588cd07b6 0xbb6101819d041a 0x14b45c981cb1325 0x3f6c2d883131f6e) (w 0x2fc26582591d06 0x18e4121806e8617 0x741838cdd031a 0x132c176808b0616)) (q (w 0x834107820703ae 0x2fc10184f5033a 0x18e430486f485db 0x13d40eb801d19ba) (w 0x81c45a82031bfa 0x24ea101c0bf033a 0x16c41898fb70a5a 0xbb41018e831c96))) (q (q (w 0x33040a8852c8407 0xa041cc85df10a6 0x38bc1db833b067e 0x1d5c3ad8a450efa) (w 0x96400e8d8b1b8a 0x5741ed81cb0486 0x210442588631cd2 0x17b405f84cb0406)) (q (w 0x834107820703ae 0x1ac429641cb833a 0x2b344298e0b0096 0x83c0e5821104a6) (w 0x177c42a4203833a 0x218c05f885d167e 0x39a44238d8b0406 0x17b405f84cb1082)))) (q (q (q (w 0x834107820703ae 0x72c1088259033a 0x397c537804a8407 0x1bbc37a85511402) (w 0xbb6108825904a6 0x1ca44098d8d05b9 0x834170877f13c6 0xbb431c82030486)) (q (w 0x84412c801d1b16 0x674103820f0396 0x12a0cec0bf0996 0x80e5d9842507d6) (w 0x94c10182f90339 0x1c3a0cec1cb0422 0x96410789570c0a 0x84403183f104ea))) (q (q (w 0x255c6174063833a 0x10840b78d8b031a 0x132c0eb8207041e 0x67459d82f90336) (w 0x5be05f8063003a 0x9740b781ab1841 0x6740318b3b0486 0x6fc02c833682df)) (q (w 0x18c59d816f072e 0x1b745664059833a 0x16471882d30096 0x1660ce80631676) (w 0x37bc70a84030579 0x1660ce8059084a 0x18e42b89c71ad9 0x317a041c0590105)))))))) (q (q (q (q (q (q (q (w 0xf643ad8ab919aa 0x190c0eb82050be6 0x328478383ff180e 0x26a405f8ab50dba) (w 0x20c00e8541127e 0x5be02c805700b2 0x5bc074c05901d1 0x227c0ed805682df)) (q (w 0x47c460809b0846 0xe6c6bd833f127e 0x26b405f83970422 0x5bc02c801d0a82) (w 0x15041ac8a7e831b 0x3ba0cdc059003a 0x764213889f07fa 0x15a077cab503ae))) (q (q (w 0x227c717861506c6 0x80c5228209127e 0xc043ab86af0856 0x71453f82f905fa) (w 0x26c07980ef1e5e 0x47c09d887d1182 0x23bc072819b0732 0x634121825304ba)) (q (w 0x15044d489a3135a 0x16405f8385003a 0x227a041c08302de 0x47c1048e69028a) (w 0xe6c066810d067e 0x75c49f80bb072e 0x15a066c211019a 0x15044d680cd1cf2)))) (q (q (q (w 0x33602c816f003a 0x3342128aa700ad 0x113c09f40cd80b2 0x3f6465c86370482) (w 0x392c1898da71f6e 0xe5c1cd80cd0b62 0x1c55a80bf0996 0x3042066c083001a)) (q (w 0x1bd42248a0113c2 0x1f2c31c84d30dde 0x18c046877f0a0a 0x271c42b8e771c7e) (w 0x26a405f82430996 0x96400e8541135a 0x18e02c816f019a 0x230202bc05900ad))) (q (q (w 0x47c0eb82051e5e 0x15c1bf8e7f084e 0x150412180bf0dde 0x1640668259003a) (w 0x26c5108dc480af 0x3be0eb82051182 0x742a08bb714fd 0x1d0402c80cd04b2)) (q (w 0x2fc02b862d01de 0x1ae444f893f0486 0x34003825300c6 0x742a08ab50106) (w 0x1640b780cd04b2 0xcfc660839880af 0x37143ab8a451c5e 0x10ac46081d70136))))) (q (q (q (q (w 0x2fc02b82f9012a 0x227c49f89ad1352 0x1c12980630d72 0x150455a8083001a) (w 0x5bc0668259003a 0x30c02bc0e900b2 0x18e3d5828c80b3 0x2f246798cb91885)) (q (w 0x2fc26583990c7a 0x15c193832d0096 0x16455a863d090a 0xcb402582e900ae) (w 0x109202cc057064e 0x15c5a3805900c6 0x1662b88b6e80af 0x15c458785a310f5))) (q (q (w 0x21f2031c5fd0bf6 0x20aa041ce251c12 0x190468f40959a32 0x162205fce050562) (w 0x3b5417940c3915e 0x2b8c1e340cd95d2 0x16c0dd40e99a4e 0x6d202dc199032a)) (q (w 0x2d844a540ef99c2 0x260c46689bf1342 0x4360b88e8e81e7 0x19820b7c29502a1) (w 0x70a0c6c4c70976 0x6620cacef513d2 0x334693419b95c6 0x346c14982f6819b)))) (q (q (q (w 0x26fc24084a2833b 0x260c46689a11296 0x196032849e8357 0x2de004800d016d) (w 0x7a0ddcbed1341 0x7d407841bf89c6 0x31741688bc28397 0x13446cd8e7683b7)) (q (w 0x8161448e908407 0x81e20d814b0381 0x210a107c3150ce5 0x37da146c8c90622) (w 0x9ec6bc42bd8636 0x92e1258341072e 0x246a169c11f164d 0x22cc492892d16c2))) (q (q (w 0x168c4c142dd9242 0x8d47218e1085c3 0x215a176c31905d3 0x252a179cf031f7a) (w 0xc1e555889307ca 0x6d2185c6d91c31 0xb844ba405b80b6 0xc4e4f984a685c3)) (q (w 0xbda18bc31d062d 0x8a433441398272 0x273c5c343198cc2 0x15c01c43218a9e) (w 0x336c2fb407d80fa 0x2c1c37a43258bf2 0x185c5d88318864f 0xcde18e86e8865b)))))) (q (q (q (q (q (w 0xcee36a8bb71829 0x41c51343418632 0x3c7436341078212 0x14021a3c6d91a32) (w 0x2c75180111652 0xd1e1a3800f1056 0x17e42fe84eb1ea9 0x2bb46c585048693)) (q (w 0x2314271850f032e 0x3d9c07a41979192 0x173445f88cd1116 0x15c0a985b914a2) (w 0x54e46288bd14ba 0x24b21a5c7db16b9 0x24bc44888491662 0xd96296803886c7))) (q (q (w 0x5ac31c80371811 0x1cec3e48807018e 0xde18884f51572 0x24f40af8f0b1125) (w 0x15c52e40c79de6 0xdb6296807c86d7 0xdd6296864f11cd 0x26c6a28f571135)) (q (w 0x4ae095837486ef 0x9545288601050d 0x18044fb412b8256 0x26cc30a412b8256) (w 0x4fc67180e5144e 0x330419f8be3072e 0x2ff420e88eb055e 0x291439483d10c32)))) (q (q (q (w 0x2cd44e9879f0eae 0x18b4553425580fa 0x317477c835f0816 0x177c4a4828783b6) (w 0x22a2157c2470256 0x4ac1578255050e 0xe941d18f67018e 0x178c2ef8247074e)) (q (w 0xbe469b826c848f 0x18e420e8b8d098e 0xf443038609160e 0x246c5e18a6d1df2) (w 0x23c42f089311122 0x2ae42f18f670256 0x9564e9879f0eb6 0x2ff42058b9d1795))) (q (q (w 0xf440ed8c5d14da 0xabc123889d133e 0x1ca409583a304aa 0x177c063807d166a) (w 0x2ab2123c5e31ece 0x91c20d83cb18ba 0x2cd44e9879f0256 0x3d9c2ef80c700fa)) (q (w 0x91e03e86e30bc6 0x2a9a12ac6e300f9 0x9b62ab86c500aa 0x296c0538c5d03b6) (w 0x23c4123825512be 0x2cec13640a78256 0x21bc123cc5d03b6 0x14b403e88f10dce))))) (q (q (q (q (w 0x29e03e812b014e 0x956043809b1d99 0x2972136c3d11a91 0x23c405388e3048e) (w 0xb72053c5e30256 0x185c176801d0dce 0x178c2ef807d0bc2 0x2e9c02b86f70d5e)) (q (w 0x23c42ef86d11686 0x91e09580a70546 0x75c215832b03d9 0x2d0c5d385e3048e) (w 0xa8c47885df0da2 0x3ee2053c12b014e 0x14b20f6c07d0bc2 0xe6a053c07d014e))) (q (q (w 0xe845d3424784a6 0x29c1858c5d0812 0x177c09588f106da 0xa1e0f384e6814f) (w 0x25412680850785 0x2161d588f1070e 0x4ac0538ca71762 0x34e204ac5e30bbe)) (q (w 0x93652e86e706c6 0x177c1af828f1df1 0xa3e053812b11e2 0xe4151c2530421) (w 0x15e414780a70a5a 0x178c6538085012a 0x216053812b0bbe 0x2561e186bd01d1)))) (q (q (q (w 0x212074c4f50a49 0xa3e09580a70a56 0x142c1478b071c55 0x4ac47880a7010a) (w 0x14b4108807c810b 0x7260e4894e8257 0xacc07583691809 0x6940d1841b083a)) (q (w 0x2102075c7530f52 0xf4c1e888630b22 0xf2c02b884d10b6 0x20fc0f180008347) (w 0x5f442a884310a6 0x218c1f28841030e 0x60475d82291bba 0x21340d1884b1d3e))) (q (q (w 0x2d2a0d1c3cb00ae 0x24fa08ac115097e 0x227c460895503ba 0x7760f38088834b) (w 0x21ca114c5d50dad 0xa3e432887d03ee 0x3492157c1ef113d 0x32ec22342b387d6)) (q (w 0xdf40db42dd9a26 0xbb60068075023a 0x2d42f082670039 0x115412e8057006a) (w 0x1a7417c890a86c7 0x99c4aa801d0ae2 0x18f44ae86390bc2 0xd8c02b8873111e))))))) (q (q (q (q (q (q (w 0x190c439804503c2 0x15c426888f0c8a 0x741b98d1a808b 0x11405485e104ce) (w 0x11546de85e9116e 0x23744a88a7d04ba 0x2b2c1b0404580ae 0x39aa054c211072e)) (q (w 0x16321b0c0570bd2 0x974108436382e2 0x370c21f800a86d3 0x2d412b800706d2) (w 0xc1c590823e86db 0x9ec44743759576 0x2d412b82f506da 0x35c06981b086db))) (q (q (w 0x138432f882081a7 0x209c02b833d01a6 0x2a9c11b80b505ea 0x95c1cb8379174a) (w 0x34745658ee681af 0x2a9c6e1805701ae 0x31141cb837906f6 0x2d412b8d1b0bca)) (q (w 0x1c004836d1ce6 0x51443340d786d2 0x2c3c56e85711582 0x35c1838375047e) (w 0xbd417c807d008a 0x47c0048e7306c2 0x17941cb833f0736 0x2d4003825706d2)))) (q (q (q (w 0xe5c1a6837b0152 0x2a612b800906da 0x11c43788559088d 0xe441d6888481af) (w 0x18f444741459192 0x1af42208462847f 0x13842f28be3093a 0x36f431c8cbf09c6)) (q (w 0x115444788210c86 0x24022830504ba 0x17b4054801d000e 0xb641e58c5c84af) (w 0x2d4c394821d0b3a 0x26a400e81451cd6 0x11402b83850152 0x251c37180070012))) (q (q (w 0x97422a8dbd1376 0x6f44ce807d0a5a 0x178411f83690722 0x26a47358c4e8153) (w 0x6f405489c30bc2 0xda44a3807d00ae 0x2322054c23f133a 0x95c11f80a90bd2)) (q (w 0x17942f083610ad2 0x2fc44d640a98056 0x2a449f89a91abe 0x110424e84e109c6) (w 0xd842be801d08ee 0x190c2f08f770056 0xda444786270c72 0x2411f85e5008a))))) (q (q (q (q (w 0x115412e8dbd000e 0x9740bf8396808b 0x1f429680451042 0x1adc59a404586d2) (w 0x231a054c889119a 0xc1465f4145852e 0x876371889a82ff 0x224211fc6790cc9)) (q (w 0x28dc72642578dce 0x373c331429793f6 0xd8625f8bf885b3 0xdb63dd8ea31b01) (w 0x346a11ec83d0479 0x348a059c2270166 0xd3470b43758ae2 0xb6e68182da86fb))) (q (q (w 0xe1e00f863d09c9 0x13921c5cb750aed 0x59631e8b4b02ca 0x2a8c12c8d3108ad) (w 0x15c53e43919a16 0x36cc1668a888747 0xd342d8827b1b52 0x96402b89591b7e)) (q (w 0x15c48183a31d06 0xeb60f08fbc8753 0x2c446e83591d05 0xe8c02b8903016a) (w 0xebe02b8db4816b 0x3a0c2d8834d062d 0xe8c4818959062f 0x200461143bd80ae)))) (q (q (q (w 0x177c4a943c39cc2 0x3ef40b88a0b07b3 0x2843e689f3038e 0x25744a784f5116e) (w 0xb9c6aa811f077a 0xebc63d89350b62 0x213405a82590746 0xf62050c0571206)) (q (w 0x258433687c50886 0x29e4ae895b014e 0x5ac0f4855d12a1 0x1d6c4e987c90fd2) (w 0x29c4aa8a0b1f7a 0xd3408f80a11b66 0x3a0c6aa8c7b1bfa 0x22dc1de895d09ea))) (q (q (w 0x96405a894f075e 0x21341d183a91206 0x32e437940a180ae 0x15a474540a78996) (w 0x61477c86f312c2 0x40402b884d12aa 0x3a0c35e80a7129e 0x293c750827b1546)) (q (w 0xea44ad895d067a 0xbe455482c10746 0x240c12c80a105ea 0x33cc6d940a780ae) (w 0x2aa416080a7063a 0xe8c12c80a105ea 0xcf2050c0571206 0x29e02b8db319e6)))))) (q (q (q (q (q (w 0xe8c053824b149d 0x21c17a8aa90582 0x15c48182590142 0xc6c7428db28143) (w 0xe8c02b8903062a 0x15c48185b10142 0xd9c18080028143 0x1df41dc8a0705c6)) (q (w 0x1fc43ab875b148a 0x1c62001c289038e 0xc3b7816d02d2 0x1a3418082fd0432) (w 0x842001c2890092 0x19ac15f40a784b2 0x14543518bd6816b 0x61474d8bba830b))) (q (q (w 0xaa41f98e44830b 0x3bac0bc81d5030a 0x179c685824f0f02 0x2b1c35d85110bd2) (w 0x2ac68e85171426 0x75c1478d0f0646 0x3c4c43e8bdd0826 0x1ab472980e0830b)) (q (w 0x75c1918d1d030a 0x21f45ee8f130156 0x71e09d8ac4830b 0x7a63c0817903aa) (w 0x38406f802700ea 0x104c0eb828f05ea 0x2f7478980ab10f2 0x101c4eb421990fa)))) (q (q (q (w 0x5e408b81b10366 0x7545548d42822f 0x284c08b878102f6 0x2ac2f380cf004e) (w 0xb9418a831b1dd6 0x104c0f4828e804f 0x2f74055887903ae 0x1d412d8f1310fa)) (q (w 0x75c147802701b6 0x2f7478980ab0826 0x2b12013c21910fa 0x21f45ee88791ce6) (w 0xba067c009000e 0x2b1443c40db9b7a 0x5ec0bc8222822f 0x2a9c02e80c88367))) (q (q (w 0x75408b8edd0276 0x9c17b80cf0366 0x86418a831b1dd6 0x2ac0eb8413051e) (w 0x9e43e8bdd1e26 0xe0425e8de10bb1 0x2a9c06981b70232 0x96403a85e7089e)) (q (w 0x1d406584731dd6 0x104c14787810286 0x75c13f8027030a 0x2f740e78f130156) (w 0x71c43c40c990fa 0x32643e8bdd0192 0x7540bd81790f01 0x104c14781d70192))))) (q (q (q (q (w 0x21f45ee8f130156 0x146c1b0802e8193 0xd443784670dca 0xbd468d80d51ce6) (w 0x1c72a80090156 0x5f412d85e90bce 0x104c0eb828f03aa 0x2f740c28f130156)) (q (w 0x9e064802710fa 0x9c01ac13d1589 0x21f45ee88790192 0x2f7401a8878804f) (w 0x1b9c43c403590fa 0x3241cd886e8193 0x9745624035806a 0x220a01ac879006a))) (q (q (w 0x326140828902a2 0x3240438ed501b1 0xe7c48a88250502 0x222444285a307a6) (w 0x384c23e867d070e 0x2bc5db83411cfa 0xa3c440861718e6 0x21dc6ae81d71e26)) (q (w 0x14b4013886d0bd2 0x179c01a86e710de 0x21f45ee88790826 0x32e2d18f508193) (w 0xf2c2e280b50e15 0x12046fc89150fbe 0xc2c70940b58512 0x2cec05a859d03b6)))) (q (q (q (w 0xa2406588890da2 0x21b414788811cfa 0x1b9c437852d004e 0x324441848110f2) (w 0x179c6ae85e910ee 0x2d6209887d17ba 0x3a7c0968fa71f31 0x21bc06480b502fa)) (q (w 0xa3c440852d0dce 0x2f7401a802710f2 0x384a05ac41310fa 0x4b41ab8e9f1b72) (w 0x55c43c8881158a 0x2f7443c828f0a5a 0x32605a841310fa 0x32e2cf85a114d1))) (q (q (w 0xc92067c47d0681 0x161c3ec87e90c7a 0x27846ad8edb019e 0x21dc5a888830c2e) (w 0x32c2b0844910da 0x33dc38a87f7043e 0x21d4434844b089a 0x5cc43b887910fe)) (q (w 0x17da065c6af02ea 0xcbc70940cf96da 0x21bc5e5801f1696 0x138c1cf88850dce) (w 0x14842c28583019e 0x104c2f38d5d1102 0x2f742f4887710f2 0x13540888566819f))))))))) (q (q (q (q (q (q (q (q (w 0x1f7c3ee87c90fa6 0xe546a140d38b0e 0x3404f8e1703aa 0x220c15b86171836) (w 0x35643b847d0902 0x1b9c7098b3b10dd 0x168c4448c370616 0x32c06780d30b3a)) (q (w 0x35443b88791102 0x104c6ae81571d3a 0x75c5ee85e70bd2 0x2a4c2ad85868197) (w 0x157426740cf8f8e 0x32c2fa85f1019e 0x32473e8e9d01aa 0x3c4c14780b502ae))) (q (q (w 0x21dc43c8d5d03ae 0x179c01a80270bd2 0x9e209887d17ba 0xbb201ac2ed008d) (w 0x11e0bd80470aa6 0x43c0fa8d2f1dd5 0x21240458920816b 0x32e02b83648193)) (q (w 0x32c70a82cd1bb9 0x58c6f040cf87e2 0x33c1f880570da2 0x3c12065c0cb168e) (w 0x3102067c0390dce 0x18245d840d38c56 0x1b2c01740d58856 0x446091802e81b3)))) (q (q (q (w 0x18ca08bc3ff025d 0x289c01741198f66 0x24847248dde8247 0x3364017412f80ae) (w 0x7c7bf836c827b 0x254c07a89608287 0x5464a885df010a 0x296c0bcc2670141)) (q (w 0x22547b38151030b 0x226407a897282a3 0x214a0d9c98312ea 0x22c4c7801d1e46) (w 0x166c52480870136 0xf942d58039131a 0x36a20e3c15f01ea 0x96455482f51d02))) (q (q (w 0x21c04d801d1fb6 0x60c6a241d58bc2 0x365c0dd899303aa 0x177c0af81c71372) (w 0x14c034415f810a 0xf9420e8d4905f2 0x65416981c480d3 0x754034879f13a6)) (q (w 0x57c4cc8d391342 0x177c04281b302a2 0x2da2034cf670bc2 0x18740ea84a30ac2) (w 0x1b9c00084811122 0x226c44e88ab114a 0x3d9c0d980691146 0x1a604285df0bc2))))) (q (q (q (q (w 0x22f445f80f51199 0x3d9c034815f9116 0x57a034c0850bbe 0x57e04285df1ece) (w 0x229a0c1c1d50385 0x5940c9899d01ea 0xbe42d8801d1e42 0x60c4e9879f083a)) (q (w 0x178472c8f670366 0x2140a8830700fa 0x1a430b80af018e 0x332034c15f0bbe) (w 0x19045d340c7852a 0x33630b8d3b048a 0x365c69c80f51121 0x21403480390dce))) (q (q (w 0x1c2034cf670bbe 0x1c207ac357158a 0x109a0a8c35704ae 0x7c40eb815107de) (w 0x9c43940f581ea 0x5440fe818482a3 0x3d62f680f502bf 0x17b471280e701e1)) (q (w 0x3c2418f842a81cf 0x57c0eb80e717b6 0x57a073c0f50bda 0x2be470941658bda) (w 0x3c24202883107d6 0x20c20c1ca7317b6 0x60c71283ef0396 0x17b407a80e702ca)))) (q (q (q (w 0x43c07b80b481cf 0x17b40eb8e2501e2 0x34e41a18d96816b 0x17dc36687eb106a) (w 0x6b42c583cb0dde 0x43c2b4842704f6 0x75c51e8f890856 0x27e2078c0570bda)) (q (w 0xae46cb892f025e 0x10a417c80570dce 0x2a842008b9b0b16 0x39c40788e1303ea) (w 0x179c0eb843f00e2 0x742f680b50bd2 0x98448d40f581ce 0x34e46cb80cf1122))) (q (q (w 0x3d40d486e70572 0x15c05a85e90bce 0x57c073801d00e2 0x3c470940e78bda) (w 0x10fc0eb8e7114c2 0x2d42f385e90bda 0x3c43738d2a81e3 0x39c038816500ae)) (q (w 0x33c1e1892e81cf 0xe437382b91b2e 0x3d635e8bbc81e3 0xb540db829b0331) (w 0x10a403440f79a6a 0x19fc1b88abd01ee 0x178c25f84b50982 0x3de30586030bbe)))))) (q (q (q (q (q (w 0x178c1fb83ed00d1 0x178414c8095025f 0x22c63e40958bbe 0x5c4143415f875a) (w 0x17846e8416587a6 0x65602b82708307 0x720ccc6071791 0x184c316819d01e2)) (q (w 0x1b2c6dc80b701ee 0x3fc28780d70732 0x47407c80fd01f6 0x138c2f180850bc2) (w 0x177c5d381990c72 0x1bd432286d51e72 0x2de30386f10da6 0x143c00081651091))) (q (q (w 0x1b9c437892f03c6 0x29746cb8d3914b6 0x7740cb40d78072 0x90c1e58e411f56) (w 0x16c0cd8d8b1396 0x3114780850f1b76 0x49c077801d02ae 0x192406b80f5015e)) (q (w 0x138c2f180850bc2 0x40431c860b0c06 0x3ce42ef8ba70332 0x1b4c37a86450daa) (w 0x16e05b86070de2 0x16c0348ed70e81 0x177c2f186d5174e 0x1bc479c860b010a)))) (q (q (q (w 0x16e30386f50c8a 0x7408d83050a09 0x15c121825914fa 0x1f401c898f0422) (w 0x18e4271805b0a5a 0x16e0cc86070dea 0x2de16582c91861 0x219a06bcf811085)) (q (w 0x35e06b81f903ce 0x3c603e80af0071 0x3d60b883d30769 0xba07bc3d3076d) (w 0x185c19d40f99512 0x46e1a6802e81f7 0xba08ec351005d 0x1b54017416586a6))) (q (q (w 0x666361802e832f 0xba0d4c6c7005d 0x283401741ad8c2e 0x6de35782408367) (w 0xba0e3c6bd005d 0x14bc01741dd8da2 0x7c6298802e83d3 0xba0fcc533005d)) (q (w 0x1b4c017421986ae 0x9061ad802e843f 0xba122c359005d 0x2c44017424b9786) (w 0x9865e5802e84b7 0xba133cbef005d 0x2784017428f981a 0xade40c802e852b))))) (q (q (q (q (w 0xba15fc8f9005d 0x2fe401742cb9652 0xb4e5a7802e859b 0xba171ccc3005d) (w 0x344c01742e7921e 0xc0660a802e85fb 0xba18ecc19005d 0x3af4017433d91b2)) (q (w 0xd36592802e8687 0xba1a8cebb005d 0x3774017435398f6 0xd6677c802e86af) (w 0xba05ec0bd005d 0x3134017435b9aa2 0xd96662802e86c3 0xba1b3cc5d005d))) (q (q (w 0x1644017437194da 0xe7e5db802e8703 0xba1d1ce17005d 0x58c01743a99bce) (w 0xeb67c3802e82c7 0xba1d7caef005d 0x384c01741cd839a 0xede772802e876b)) (q (w 0xba1dccf01005d 0x3ebc01743bd921a 0xf667ce802e8787 0xba1efcf97005d) (w 0x3e6401743e38d0a 0xfae74f802e87cf 0xba1f6cba7005d 0x3ec4017435f86be)))) (q (q (q (w 0xfc654c802e87df 0xba1faca53005d 0x14ec01743fb9a76 0x9ce139802e87ff) (w 0xba1b9c373005d 0x1e1c01744019ac2 0x6060c0802e880b 0xba204c67b005d)) (q (w 0x154017440b99e6 0x8ce119802e80ab 0xba207c6af1dc5 0x13740174135826a) (w 0x85e10b802e882b 0xba20bcb27005d 0x1340174225844a 0x4c6098802e809b))) (q (q (w 0x4aa210cb7d005d 0x76c017412b8d5e 0x41e083802e83b7 0xba0b7c16f005d) (w 0xcb401744238aae 0xc2e185802e865b 0xba19dc33b005d 0xd1c01741a38346)) (q (w 0xd061a0802e868f 0xba114c229005d 0xdf401742b38566 0xb7616e802e86fb) (w 0xba057c0af005d 0xc5c017439d873a 0xe861d0802e862f 0xba0a1c143005d))))))) (q (q (q (q (q (q (w 0x33401741d583aa 0x1a6034802e819b 0xba073c0e7005d 0x254017412f825e) (w 0x3c6078802e812b 0x1842017c0fb005d 0x27fc4a340fb80b6 0x4ee09d839a8853)) (q (w 0x10ae12c8e8d0739 0x1bfa21bc0670ea1 0x14dc493443f9066 0x32ca221c9211422) (w 0x7f4013444589f6 0x113e6d989a5004f 0x2482229c4f116dd 0x1156496892f1d2e))) (q (q (w 0x24740878d331e3d 0x43e0f281fd1166 0x1c1422ec57116b1 0x22cc0ec886e88c3) (w 0x2244676892683b3 0x76644881d90bc6 0x2472084c1091be9 0x178c45981e30a46)) (q (w 0x178c459446390de 0x392448e81e308cf 0x119a231c86f08c6 0x21bc231884903c2) (w 0x184471585cc88c7 0x2124724810e88cf 0x249c0fe891d03f6 0x43e0ec886f08c6)))) (q (q (q (w 0x22ca0fdc5210331 0x7f40f2891d1ce2 0x43c43781d9124e 0xff47b844638bc6) (w 0x118c45981e3123a 0x43e0ec810f10de 0x24ac02d820b08cd 0x1ea464e800083b3)) (q (w 0x184c4968f931016 0x23541f7892f005e 0xc6c18a8323123a 0x43c49582f9063e) (w 0x3e8a18fc9250072 0x8c68583ef963e 0x2c1c2bc807b063e 0x82c49581d90af6))) (q (q (w 0x1784490805b0bc6 0x76604289330bbe 0x1ba419e80651e61 0x8c69b80df046a) (w 0x15ec583860100f6 0x16c2f080850416 0x16c10584670bbe 0x2d8400040659256)) (q (w 0x65c0d68e49125a 0x173432186ed0232 0x16c087892b0c22 0x178403289211166) (w 0x21449981d911fe 0x82c2f185df124a 0xacc72441198072 0x24b40678b610002))))) (q (q (q (q (w 0x3440248281080a 0x19417c8119160e 0x24ac0ec88ff0e92 0x24842f188b3021e) (w 0x177c49280390bc2 0xe437180851266 0xf2c06884ec80cb 0x2492067c5d306ce)) (q (w 0xf4c14381710bbe 0x24ca08cc5e31166 0x178c4598119019e 0x33e032884904e2) (w 0xcf447f80031259 0x234c49486451f46 0x109a001c10f123e 0x112422680031a66))) (q (q (w 0x3ef43ad87c902d6 0x3ec2bd803901a2 0x8344248271021e 0x19406480cf123a) (w 0xe49085e31166 0xe406185611539 0x16742df892502e2 0x248406484f50006)) (q (w 0x22cc087892f0bc2 0x194424891b0bc6 0x4543cf8c008007 0x3ef449989d307a6) (w 0x15e406885cd07ea 0x43c495857b160e 0x248445980651092 0x24745e485e304e2)))) (q (q (q (w 0x391a061c0031236 0xa3c31e8dcd0802 0xc138892b0186 0x19141a040038bc2) (w 0x112423e8295035a 0x1f24496816b09a2 0x22c27a875b02be 0x24bc06881011f7a)) (q (w 0x21242f188b3021e 0x9c42ef892500ca 0x31472340c390de 0x16c49980011696) (w 0xe41d5810f010a 0x177c49285e3018b 0x2f22061c0c30006 0x305a067c0c30c12))) (q (q (w 0x3ee138800303ba 0x249407d80011265 0xc1d5810f0bbe 0x30c2f18039041a) (w 0x1834307803681f7 0x3ef407d875b0b9a 0x178449080c901a2 0x83448e80cf125e)) (q (w 0x24ac03288490186 0xde2f188b3021e 0x2302032c1671329 0x358a041c0831c4a) (w 0x1b8c03840c388d2 0x33e0fe82ae8193 0x5440678e6512a9 0x3ee07f80d8819f)))))) (q (q (q (q (q (w 0x46679083050f79 0xd840ee8c6b145d 0x19b41f4415f8cea 0x20d43f68ab900fe) (w 0xc8c5a5407f8fd6 0x76671e83cc82cf 0x3bc44d285370fcd 0x18e432285690cd6)) (q (w 0x1bbc37887091686 0x395411f420d9596 0x1eac0db84830532 0x17a42f3801f070e) (w 0x36ec15081b6847f 0x45422342879ab2 0x6600c8856822b 0x2f244c785bb100d))) (q (q (w 0x1fb455c897310a6 0x25cc2d284f30bf6 0x226c4c2898710a6 0x179c13881790dc6) (w 0x178c0ca8e6d0bd2 0x1f3403682028533 0x145e48029131e 0x242404683031ae6)) (q (w 0x214c4b9817d0b62 0x17a42f3898500fa 0x6540bc82991cda 0xa613886e30bc6) (w 0x80e2718b4b0b15 0x2adc5a58b890229 0x2340368b82822b 0x24244c2885312e6)))) (q (q (q (w 0x1fa454686e3131e 0x15a473685e70bfa 0x4542d88afb0406 0x5e42f48de90052) (w 0x3a342f1819504e2 0x9d409540298bc6 0xe403e823f0666 0xa40ca82d70672)) (q (w 0x96409540298dc6 0x1b8c014801d0072 0x15a45e4829c8053 0x5f461b83b080db) (w 0x168c10e89930402 0x23603e859d0b4a 0x3b641ca803d1aed 0x9c42f48de90256))) (q (q (w 0x141c73a403d80fa 0x234418812d1d6a 0x94c1ca87bb039e 0x6540958ed9007a) (w 0x9c401485e91bd2 0x261c2f3898505ae 0x398a01ec07d0bc6 0x27437a840f08b2)) (q (w 0x372c1d2866b0c72 0xc1459984f10fde 0xab411f808d131e 0x25cc01e823b046a) (w 0x26144c3807100fa 0xa4138817911ca 0x179c2f485e3032a 0x2361948052807b))))) (q (q (q (q (w 0xa1a01ec6e30079 0x17a409d8e73000e 0x2ac138825905ee 0xf450440298052) (w 0x325a014c029003a 0x1d0201ecc29193e 0x258208ac42706fe 0x4fa096c3071606)) (q (w 0x17ea082c105008a 0x5c45f2413b9a42 0x265449f823f93ba 0x4b41838934850f) (w 0x4160828140825b 0x506492823f1235 0x21ca082c5e90209 0x2c3c43a887f071a))) (q (q (w 0x123c2b88aaf1582 0xa762ca8dc08533 0x283a150cab5088d 0x2ad428942af956a) (w 0xbde55a8b068567 0x3a008cab50021 0x2ad4005400f956a 0xc0e55a89ce8017)) (q (w 0x30d2183cab51931 0x2ad4281431f956a 0xce655a8dcc8667 0xe021a0cab51d81) (w 0x2ad459e4361956a 0xe5655a83b48703 0x30f21d8cab51439 0x2ad41ef43b5956a)))) (q (q (q (w 0xf7e55a8fa6879b 0xf521f4cab50b99 0x2ad41f643d5956a 0x9ce55a827287db) (w 0x1eea1facab51b51 0x2ad421143fd956a 0xc8655a8320880b 0xd1a193cab5064d)) (q (w 0x2ad416e4347956a 0xdb655a836c85bb 0x60a066cab50199 0x2ad40ea4183956a) (w 0xc5e55a831683ab 0x57a0a1cab50285 0x2ad40ec415f956a 0x108e02b8a8283b3))) (q (q (w 0x72223c3151f8d 0x33c72883d10232 0x19ac49f805712aa 0xafc3168a81113e) (w 0x44418f82a1130e 0x18e431e86431352 0xd9c1ab84c306b2 0x4661a082108223)) (q (w 0xd8a18fc6e712c9 0x4ca1a0c431085e 0x2f42099c431085e 0x225c4e684f103ee) (w 0x16742de85c912d2 0x258a0fbc42f085a 0x7dc12543638bca 0x2d2432889710cd6)))))))) (q (q (q (q (q (q (w 0x247c02b894d0866 0x27343e38af1063e 0x10b421785df12d2 0xa840f4842083ef) (w 0x12543ce825d18c2 0x2ed41cf8319091a 0x7dc4b581ad076e 0x25b418f891f06c6)) (q (w 0x21d4094838883ef 0x258c217842d120a 0x7dc4b283170bca 0x25342f388b903d6) (w 0x25a418f891f00ae 0x168c5d541f78bbe 0x138c4b48e6d0266 0xdb40a1813507ae))) (q (q (w 0x99c1f88cb112e2 0x247c02b863d0816 0x92e0fb8967063e 0x4ee218842f0275) (w 0x44005800f0f39 0x25c444b830b0922 0x4ec2ce85a30b4a 0xf544b4884f03fe)) (q (w 0x247c02b894d0566 0x138c0fb8967063e 0xbf45bb867711a2 0xc7c48f81ad05ba) (w 0x20f421f400b8496 0x24141e98e210d9a 0xfac19b89371dee 0x234400f866b06da)))) (q (q (q (w 0x15c4a684330816 0x25ac4b8831f123e 0x168c520400b8016 0xa3c15940118266) (w 0x2c271801112d2 0x15a40fb896712e2 0x18f41ac400b8496 0xb9c169400b8016)) (q (w 0x13c401380588023 0x2534217842d12d2 0x25b418f891f00ae 0x22e202cc8750016) (w 0x25a40ea813b8bc6 0x20243e589cd09aa 0x10b40d6896b1692 0xc7c48f8433085e))) (q (q (w 0x1620ffc00b12da 0x25940ff8971010a 0x7dc18f891f015e 0x48c082839883ff) (w 0xc7c48f89630432 0xdd443a424b83fe 0x7ac12589710b46 0x4042f489691172)) (q (w 0x10bc4b281ff12c6 0x259c02b894d0862 0xc7c48f800b03ee 0xfb426d8dc283ff) (w 0x9241cf8319086a 0x92e12c81ad075a 0xace0ff84df1a35 0x2c45548293001d))))) (q (q (q (q (w 0x9245da81310566 0xc7c48f825903ee 0x159c0ec8d68801f 0x1f4c08f811b038e) (w 0x195c4028d551d06 0x2c455482810526 0x10c4219842f085a 0x213a058c31f123e)) (q (w 0x2b445c84a303ce 0x1e7468d839d010e 0x92c4b5800f0162 0x2534218842f04b2) (w 0x24dc0fb896700ae 0xc7c48f804503fe 0x17a445c400f92ca 0x195c40487e10682))) (q (q (w 0x24dc219842f0512 0x2b60fb896703fe 0x1e7415082450595 0x2ed418c84930916) (w 0x25ac0d6839f1202 0x1140078905015a 0x3e4b1831f123e 0x2aa44b8828101ed)) (q (w 0x5c402b894d010a 0x27344b487e30e56 0x3c6c482800b12da 0x259c1a087df0f92) (w 0x3c0ff893703ee 0xc7c48f842f085a 0x3c02c8964815b 0x16605688b90bc6)))) (q (q (q (w 0x1f1c54983410275 0x3c02c808709aa 0x7dc4b3842f085a 0xdc2056c1ff126e) (w 0x25c401384530ad2 0x2a4c05689690266 0x16404384d50f8e 0x259c005896d001e)) (q (w 0x2534217842d03ee 0x2e18f891f00ae 0x2e00586e312c9 0xdec069809506b9) (w 0x9e40d683010746 0x36c12e8009052a 0xd6c1f183a2801f 0xbc1584059835a))) (q (q (w 0x9cc02c800d02de 0x9e40d68d5b0bc2 0x16600780db052a 0x9141dc80fb0371) (w 0x1974111818d19ca 0x306c69384990792 0xa7423240ad815e 0x39bc0dc40b19bea)) (q (w 0x3dc32183e881ef 0x314416c80b10332 0xc641fe805f00d6 0x2b40068ae306fa) (w 0x178c2f0808500d2 0x3c14a8279035a 0x36c02c825900ae 0xb2c1228220801f)))))) (q (q (w 0x6b425c832680b3 0x6b425c82a108d6 0x6e4034405f801e 0x11e402b85e30336) (w 0x7c41f1854d069a 0x108410f837105b2 0x12e416e80f9051e 0x6b402f82bf0596)) (w 0x114424582a080bf 0xdfc161840c80d7 0x163 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,1013412182954844214),(2,102816619585687),(5,67),(7,1058469622121545842),(8,1099002568523849842),(9,788217355763310608),(11,239478555724302879372056982676053456799775627191435274),(12,1008885487341592592),(13,71946493676246668789299004826024402958),(14,1425454),(15,16174940333),(16,708186330525489717430808944659),(17,62871522110316105037914252),(19,123151812403233),(20,1302643),(21,12282093703),(23,15772065906),(26,544757696257681158551681245323),(27,123707273224246),(28,1491030),(29,1085463729074856075),(30,16175087822),(32,954875282531164297),(34,13893034119),(35,66498926686395956645208203),(36,14508844018487257410486286),(37,100617394946216),(38,513446095272419373),(39,123616354638624696568184866),(40,26296239735153108550098962),(41,1974448),(42,1022417732271136882),(43,1581239),(44,68312167945452498931728498),(45,1843409),(47,1058469622121316466),(49,106394770266938567907999776),(50,8265123215508995792923),(52,1013415479879106674),(53,1058462474557808839),(54,1008919572738941009),(55,127557174747302),(56,704545),(57,1085497266461343889),(62,1523798),(63,106692315775975040330883132),(65,123155906789409),(66,2072801),(68,19647258389713345988214801),(70,16174653585),(72,14955417426364607916704153666395979791),(74,9039963065737721258098),(78,3874140545991747928098),(80,12281446446),(81,1135009922716950667),(83,12550856879),(84,708177872841491411418101768224),(86,39050656740556452604493141366824550514),(87,1017933375104016498),(88,9298262500624121151659),(89,579424551788798115483334361226),(90,106113476075553),(91,66498742309037108775616669),(94,115461271756914),(95,72846451619429427644367023),(97,14564270246),(98,596755107912808642063543001142),(99,623994324019996184319509258413),(100,942113),(101,16980123835),(102,8892389117548171845746),(103,123158188490785),(104,12215107607),(105,134702188298408),(106,123708011577513),(107,86871082803233),(108,124258908258418),(109,129205905178738),(115,1135035756609019937),(116,13577312604387052888081),(117,4828266520858411948027147656697672910753734682),(118,139104395444254),(119,5111711971772808855189187672096916),(120,124259444605014),(121,343043510197258061073494111458073199894560),(122,94905288935630121780789279),(123,606657117106701645274896547980),(124,129758144053362),(128,16107970638),(130,14161666199),(131,139098623991922),(132,123709286932635),(133,14161469587),(134,104576031409769848825667615),(135,12214255649),(136,76473192175761474477506656),(137,136125575894832257351907518491613175422997),(138,9298262501173675425948),(139,1139542662825124021),(140,102816619528327),(141,100617462112370),(142,102816485367922),(145,139102315233394),(147,8338856165106819391661),(149,12282282099),(150,1135012671697158205),(151,1013413832557961330),(154,132506252058738),(155,111225787599529898595065903),(156,7637758287067730985106),(158,842266599142613106),(160,4422025862299828705672540457263126),(161,1085486271412109426),(162,4746544408705659745456456798027790),(163,5760432135305116150217077826986007),(166,871610736541905742518072639502),(168,123158187483160),(169,123709890478110),(170,842273747041968275),(175,1139543212648259698),(176,12885844032),(177,139103992987762),(178,99517816004722),(179,132505111224465),(181,12322933991431280402446),(187,102816619511955),(188,123158188712000),(191,279805884528870633537433624608),(192,846779546565034098),(193,123707139129512),(194,15033958464),(201,9298239982621621100591),(202,1581171),(203,16443154546),(204,134155586912370),(206,8633913992245639692430),(207,8301958157414907936913),(209,6752319058083110690832),(210,4543735176413940246811616043212814),(211,111225787599529899735916561),(212,134154512908402),(213,41875428490876228158385511650449162254),(214,15772442738),(217,842271545871089778),(219,15705333875),(221,9298212975317508284491),(223,16174653521),(227,134705409581170),(228,927847086958428193),(229,8265010634868321919009),(230,129206173671538),(234,8301859054578571665423),(237,139102986281074),(238,16980549746),(239,3579078226246335963158),(244,120410819158130),(246,123707541864526),(249,11806208973588706598929),(250,106114483200145),(252,120410684416114),(253,134155586125907),(257,1008919578040991825),(258,109411734719758510718410799),(259,6491079201772003606569015998365721),(262,76473561182720335258484768),(263,1058442131310518411),(264,12550856870),(267,6641629601838587510898),(268,102816619585650),(269,262473513392659557448776220682),(270,10469924892),(271,16443416690),(274,6936818045460558168178),(275,124804368777350),(276,1139527816330846322),(277,29319845682389374684241934),(278,14905419600110310195234),(279,92918531571846),(280,95117554827398),(281,134155587002482),(284,6899906540717217112215),(286,1022611016632481673851699683375),(287,27506087995559712257204246),(288,102816350888050),(291,12282306710),(294,4868357726707958955210626092949583),(296,10551929455767118389273),(298,792726998207422479),(299,100066027823132),(301,842273746773524594),(303,819750800968704134),(304,115461003321458),(305,708163969013848120573620240416),(306,10552618576337618305136),(307,132505648406642),(309,11806208973589243486237),(310,96720817586443807652839453),(311,851283145185796182),(312,1491059),(318,708167596529302768272017711126),(319,6457139636504540332166),(321,124257096319111),(322,4746311655727807407251948566659086),(323,4543799549293695357042302686322710),(326,8855148803290908991518),(331,279803768576604373966018437152),(332,343044507442818021074661415265560676392992),(336,14228750536),(337,12550856873),(338,837765199746654346),(339,1053937981860438154),(340,1053944578930204810),(341,1053944579064422538),(343,810744151671103634),(346,856711332602670283501880361034),(347,100615985455218),(348,15704965226),(349,16376537257),(350,96218610016391),(351,124259646742642),(358,129758144315506),(359,71334224208541891988955166),(361,1099002568523808882),(365,29231147873723330936595397665455919958160799113222),(366,129207180558450),(368,9298140911124588765262),(369,14496997490),(372,70730536107033769406750889),(374,544757696257672149702823518347),(376,56826155070416369027793036),(377,708169407630230618701450911766),(379,15101272268),(385,14832836817),(387,1085496718383653081),(389,1139531664151781490),(391,453113559839192391425502478367),(393,130874263591455040272064534),(398,9298240006266491060338),(400,1085495068377948360),(402,106394327427987208902737999),(403,15571099852),(406,1058464673245331570),(409,132505379938511),(410,7674696810111240904840),(412,1085495068646342832),(413,129207784349810),(414,1058473469606953074),(417,102816619225202),(418,66498926925102680015872140),(419,626464158805286995980201558130),(420,8276094665860160089353458796740640),(421,12802450262551355957273),(423,1000285777286411091199117246489),(424,846779546565165170),(425,102816619479154),(427,139104060145778),(428,16980443250),(429,8338874179505261527154),(431,1139534965170143346),(432,139100838666354),(434,8670816494190054449266),(435,139102986403954),(436,12550856839),(437,12953305118),(438,132503232151720),(439,37782326473739374294351901),(440,16980312178),(441,102816619552882),(443,86443951896467983325986847),(448,1139514622124294298),(449,12986944724889504055321),(451,132506319437997),(453,136129065463146919049809389030130734678022),(454,20771479611373918284407259527203119136),(455,52174511276858908223245567086349860904),(456,8560190070743832584337),(457,1139543209426657434),(458,810742502202269810),(463,124257096343666),(464,16979927154),(465,1017933374499733618),(468,1032495794575179479632694444058),(470,129204361699442),(471,1139540462795112562),(472,139104597450987),(474,9334894775043940892811),(476,124255217016946),(478,6936818041062914310258),(480,1134975280180633631),(481,846779546564911218),(486,6936818041063652671602),(491,132505379643537),(492,6936818045460960821362),(495,842272097640358027),(496,1115127105272613118710286232465629873531076614),(499,70729060313450380912541810),(500,123709890822301),(502,981883686357368946),(503,977394380582494342),(504,139103791939698),(506,98967926169768),(509,124257364779122),(511,8043622689883399733362),(512,15570739314),(514,1139509673315336306),(516,115461405974642),(517,16174719090),(519,138554035830899),(520,76169411027718040785748122),(522,1032495794575179479080858001434),(523,102816619348082),(524,11806425149670160793647),(528,124259109847154),(529,15033966688),(532,8855301948774091194429),(533,8264965599971626868832),(539,8117414163180929843339),(540,14794739153262386675778),(545,4726356097054833870585037398130720),(546,18777373921608059924054163248659177506),(547,8707705472140105195665),(551,8265006135117924859937),(553,34155733468823776722993184),(554,6774919089568276229852973167591478),(557,7564079388915934544008),(558,10588867995307262345241),(560,240186664709775253519741476889),(568,1712329),(583,131956428636249),(587,1053963823470985419),(589,130869430062562644857184281),(598,1139543211641364653),(599,14508844000472858901004305),(600,122406174417886809864421391),(652,1085497267669303441),(654,8265118741053809688720),(659,102816619528342),(668,15975704588691050037280),(671,1974361),(673,1058442131310518414),(682,9335110961021469434012),(709,1080987069696835665),(713,9335137989216303423643),(727,123314123386407213708361757),(728,12282364079),(729,1013416031581216913),(747,139101979648157),(780,26296350451642499535708185),(812,76473413581743948392005805),(823,279803768576604364068803043350),(836,76171182140358783877128334),(837,1135039063399415980),(839,1135037413930401964),(850,10551893420373029634070),(851,130304678666394),(852,708148853788291758570403495953),(857,2535585954170733696622377113436174),(859,9298140900131283918875),(863,85767947010076),(898,86441406191725022686732313),(905,9335151509361906786461),(906,14351864145614343323654),(907,23878019120503932116525078),(911,14942159955973048975366),(913,15089887040847405711394),(916,3514655),(917,3547451),(931,3547417),(935,3416349),(948,219909976670262),(960,80273610948632),(962,155186539079191546771280519075977541050402),(964,9335061411529963667552),(965,29319845686869884500394006),(968,3383611),(980,3547457),(981,16174784685),(982,15680241426590918516753),(983,14647165200672710262850),(986,14942313105852063088706),(987,15052993570294320398402),(996,3481935),(1004,3383643),(1023,1012665177679264893948108488729),(1032,9335151511563211866289),(1035,1139543212648267957),(1046,11806208973589243494429),(1050,3416445),(1051,8633918497494601515146),(1054,3383659),(1128,16175169744),(1130,819754099772031030),(1139,98967590600790),(1150,1135006073687965820),(1152,15168299209),(1160,100615985447050),(1161,1999017),(1234,1008905284121591904),(1257,3383583),(1259,1135030266232520905),(1262,10551947470165694996502),(1265,3383599),(1266,12986944725439260139551),(1270,2892091),(1272,103915594293390),(1273,3547423),(1274,1058448728514674830),(1277,11806425149669892284448),(1279,8855301932278463569979),(1284,942104),(1288,128105319366710),(1290,1080977169931051089),(1292,139104596893867),(1293,19647258443765338347929626),(1297,14508844000472858901004302),(1300,19647258394216945615552526),(1302,106115422855322),(1304,80273610948694),(1306,3514721),(1308,4612122915974116999197),(1310,132504104542368),(1314,3416379),(1316,309519165923766794971609792538),(1318,1134987379708313724),(1322,100617126535338),(1323,8634058098081557733406),(1325,12886392896),(1326,12215107614),(1332,14315123807345938333762),(1333,76472638611309126447677608),(1341,76169927396920719559073873),(1344,123157516910679),(1345,15033876576),(1347,106389051186294267465375761),(1350,3383631),(1351,34155733468823776722681870),(1353,3416411),(1355,138554102481008),(1361,127556637876399),(1362,1139541010403442861),(1363,103916131229862),(1367,128657893703769),(1371,132505715417264),(1372,3481969),(1373,1135030266030686301),(1376,102261091672122),(1378,12214525976),(1380,3121515),(1381,16376398045),(1382,16376406177),(1387,100062068416599),(1388,1053944579265749130),(1390,85768417255452),(1391,9335151509912937783469),(1395,702630267856855129),(1400,3416427),(1402,132506990543049),(1405,1080959577744744497),(1406,1139539910891774106),(1407,14020088508102268911676),(1408,13577366650333239574576),(1410,7084401006900703273116),(1414,14496964777),(1415,138546787393625),(1422,9298239962829606625341),(1423,119310837670022),(1424,29319845722916825407553568),(1430,6715398548333900587023),(1434,10551929440923711389721),(1437,139100704661673),(1443,16980517057),(1445,16174940336),(1448,264948790484262719457119920175),(1449,29319845736439718850330655),(1455,10551803340134145040406),(1456,2312459641490674747247342876098591),(1460,23879015370781403396653070),(1463,29319698112943136233275424),(1464,102815746965565),(1465,29319698112917294823981078),(1474,72842392754699580916334624),(1476,1008923428546789520),(1483,9298244509318241714317),(1484,8633724794875492786192),(1496,1769641),(1498,15168102569),(1508,1974488),(1515,8707921672962785788108),(1521,12282380423),(1523,9335151511563212128460),(1524,846779546229530781),(1529,134155653800114),(1530,104576695564619044209549341),(1534,15791237168294584082458),(1536,1441249191900184608),(1541,12282151047),(1543,2292152473388911681105456876044358),(1545,27808651527870649867649046),(1549,8670987639222433071242),(1551,842259452384034902),(1560,66498742345067554189582476),(1561,29319845722916825407553565),(1564,981871590655615111),(1567,14020088509751939129436),(1570,981886983952621703),(1572,1085495067505336465),(1573,1504253408134668358),(1575,37782510941182860168790047),(1578,842273747645841542),(1579,37783211944481459865616416),(1584,15168250022),(1585,819750801304248454),(1587,29319845722916825340444701),(1591,113256207949902),(1592,76171182131347189529133243),(1599,13892272158),(1600,6040436766),(1602,1044959370579132584),(1604,1998937),(1606,1022417731935420554),(1613,11806479192865622130720),(1614,11806479192865622065184),(1616,16980443317),(1619,139102986395829),(1620,842273747780214938),(1626,1008927827197239452),(1631,34155991763778153507848224),(1636,72842392754699580916326432),(1637,1135039612953764041),(1640,15034163405),(1647,12765561280206010277917),(1650,8707921672960839467182),(1651,6936818045462168944774),(1652,4612122915974116933661),(1653,11806208973588706623517),(1656,14020088505352482938909),(1660,123615100291544634567647238),(1665,11806208973589042167833),(1672,1058449279075868826),(1675,119861331779730),(1678,1085463728604979342),(1681,29319845736440270149992480),(1692,14631223386),(1699,1008893188419747873),(1700,11806740428032691372064),(1706,12282355862),(1709,1017922379652120710),(1710,981890278393331745),(1720,15167774855),(1733,927828394320977935),(1736,7600896314770914394139),(1738,12987070831177165439005),(1739,16912924796),(1740,15033172023),(1742,7600923336362504347663),(1750,846779546095444141),(1751,134702456807590),(1752,810742502202261534),(1756,102816283992218),(1757,124258639724678),(1761,6862977020473640075402),(1762,10551803340134145040398),(1764,8264857502583775559738),(1765,34155991763780352531103776),(1769,12322906976431257542726),(1770,98416895123590),(1781,1135028616763613340),(1784,8855491084563197567006),(1789,1053965465221275735),(1793,9335151511563211907253),(1795,12987070831177367224352),(1797,134702725259445),(1798,130303873360038),(1809,8855491099955487432747),(1813,1769673),(1814,8043735295270669844679),(1818,60150922525369571753476231),(1821,129203220398110),(1822,128104850071694),(1830,12987016787981637378080),(1831,7600761199081552486428),(1845,123158188507169),(1846,123158188392481),(1850,15570804917),(1852,1080963428250927248),(1854,1008911882129981473),(1857,12282380463),(1862,15033327712),(1868,6936818045460759527558),(1875,76471457997153916479946886),(1877,106115422871725),(1893,824254950485975175),(1896,1657454962584387632),(1904,10604142622),(1908,86869069873182),(1909,98967590600728),(1911,11584848044703789326362),(1915,1999089),(1917,8265123242997524987979),(1927,102265185058839),(1936,11806425149670160719904),(1943,23878056036510077672480790),(1951,130304410247341),(1961,1139516820207952017),(1962,123315045737123898500644930),(1966,1080969471202172961),(1967,105559626096671),(1968,8855364983771751915550),(1970,27808651527885493341773846),(1971,105563720744993),(1972,15772442679),(1986,15168037033),(1988,118760209195168),(1990,896306371543924372040243961903),(1992,1139545407443238998),(1993,109412398870107956041179215),(2000,1022419930287661190),(2002,7342856270845887489854323978526750),(2010,792726998207307791),(2014,10551893412126692392977),(2024,10588994084000791724064),(2025,309512515282083774287235506190),(2026,12281323566),(2028,118759538204838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2049251 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38b40cc86eb0679 0x38d207dc00f035a 0x25406c80090066 0xfb41698e2d08ae) (w 0x3c0d6833b1762 0x2f5c21d809581f6 0xb3400781ad00d6 0x11042f08bd680d7)) (q (w 0x306a035c1ad00d6 0xcc34f80cd05ea 0x115c19e80071ae2 0xc742f0843d001e) (w 0x1ac32e80850882 0x254066c1ad00be 0x2bc00682a4812b 0xb940698c850746))) (q (q (w 0xc7419c82d304ea 0x6b421d8c6108d6 0xb1c32e8085001e 0x3e066805f00d6) (w 0x3e00785e10129 0xaac15380af18c5 0x97c58f8bb080bf 0x1814178406b9ab6)) (q (w 0x2bc058806901ee 0xabc2f1806b00ae 0x19c02e83a306f6 0x17841698007001a) (w 0x2bc12c82aa801b 0x19e1f4806880bb 0x190c1508a2d0992 0x8d416382c5190a)))) (q (q (q (w 0x17402d85e3054e 0x93c1e6406b801e 0xd6c1df83bb00d6 0x178424f83a30a6a) (w 0x1ae007800d00ba 0xfec1208db9042d 0x109403440958772 0x178c15084c907d2)) (q (w 0x6c42ee40b180b6 0x6e412640cd8c0a 0x178c07f80cd819a 0x3f406640d38202) (w 0x11b406e80d301b2 0x2c421d86430c62 0xb144f888d10202 0xbac04a82a9058e))) (q (q (w 0xee402f824f05ca 0x16c02e806b0012 0x1784006849f0bc6 0xa82006c0f1001e) (w 0x454034405d9c56 0x17e11986050bc6 0x17c08586e70005 0x246dd800d027a)) (q (w 0x178415f85350212 0x172001c5df01e2 0x364120805f0ba2 0x17e30082bf0006) (w 0xfd41628c610161 0x177c1e386a7001a 0x30e2006c183025e 0x1ae6308dbb07d2))))) (q (q (q (q (w 0x178c1f4842700d1 0xcc0d940958c0a 0x37ac32183df0c62 0x178c2ef806b012a) (w 0xdec0c1812f0bc2 0x343008bb10466 0xdec2f0849706b6 0x18045d8823301b2)) (q (w 0x177c00782bf0006 0x38ac033400380be 0x178c300800300ae 0x36322840e8007) (w 0x5c444a8f670d65 0x2dc2019c935116e 0xe5c1cd841d0472 0xbe40e189d30f3e))) (q (q (w 0xa7c4fa82ef010e 0x17e12c82d70142 0x94c48981c7072d 0x22fa033cd39176a) (w 0x35740f189950bc6 0x43a035c95310f6 0x1c402b80958dce 0x21340f088b68163)) (q (w 0x252066c0d710e6 0x1ec618840d0422 0x2c34300857905ee 0x75c11a823704ea) (w 0x178c066808500e2 0xb403a80b881a7 0x192c23d80e101c6 0x87c2e883e90082)))) (q (q (q (w 0x16c2f186f10c22 0xbb40cf402d8bc2 0x37c01f80b900c2 0x15e417b807b01c6) (w 0x334069802d0c02 0x178c02d85e100d2 0x43a016c0b103ae 0xf9c20b8c711ed2)) (q (w 0x17a424c81d701de 0x3f41cc8094807f 0x1c411b85d9007e 0x8bc0e881d3019e) (w 0x10407080a5013e 0x39b423781d719a2 0xb4735857d156e 0x15f423a83590162))) (q (q (w 0x1544489403f805a 0x15f201fcbb1007e 0x1bd4377821f0186 0xb401f827504f6) (w 0x11c410f857c805b 0xbd413b80e10dde 0x39b418d80ab1c7a 0xfba01fc1d71cd6)) (q (w 0x178c2f080cd057a 0xfe01680b1007e 0xeb47c283bd05d1 0xaf402080e3035e) (w 0x184458680cd0ba2 0x75c2f1805b00d2 0x106378821f046e 0x39b40558e3d0de9)))))) (q (q (q (q (q (w 0xb401f80411cd6 0x94c037402d8162 0x1b9c01b403f8c8a 0x1a401f80390083) (w 0x18606a85e30bc2 0x8d419580410101 0x1bc020806880df 0x2c7c003849f0992)) (q (w 0xfc31a83270072 0x16c04282350d16 0x180413a85e30bc2 0x106030827b0dea) (w 0xd4c01c86e70189 0x2e5c0348c31081a 0x18042bc8041147a 0x9d413d86f50c12))) (q (q (w 0x19c11a823700c2 0x3c2f1805b010a 0x365c70389268083 0x2bd2030c0390dce) (w 0x30fc2be892f08de 0x1a3c49686cd043e 0x20d432282dd0dde 0x24cc2d18e070fd6)) (q (w 0x33442b48235124e 0xb403380390dce 0xe5a016c3a10082 0x91c2f480451baa) (w 0x2ec4016803f04a6 0x19e0f7882c805b 0x2c04c80930e29 0x6b411e87e880df)))) (q (q (q (w 0x19ac1af83250c26 0xd9c1ab82290b3a 0xf4c4ff89c30dc6 0xf2c2bf8413131e) (w 0x270c0be800080eb 0xa9c1638357163a 0x6040578351035a 0x1b8c373892f0786)) (q (w 0xf2c2bf898f0826 0x123c16b8075128e 0x17b44d484131eba 0x2fc063839480eb) (w 0x17a40b181ad005e 0x2a0a03dc5e7005a 0x20601c8ad70bc6 0xfb2049c4a10541))) (q (q (w 0x2661ec83f307ee 0x26bc1c789ed1c0d 0x747908e230532 0xbe4134804d0b62) (w 0x15c1c28c9b193a 0x27e1e983ab0bda 0x18c6f885e900d9 0x20d451a87030bf2)) (q (w 0x332404f87a10f4e 0x168c2bf83d316a6 0x15c2f6818501ce 0x17e40368062813f) (w 0x1be404f40638bda 0x3bdc4a340a580fa 0x1c043668d49014a 0x15c0bc80270b46))))) (q (q (q (q (w 0x20d43f987a90bda 0x7c4a340a58fd6 0x374c22983ed09c6 0x161c290856104c2) (w 0x17a401689390902 0xf4c4a28ac10002 0x168c2bf807d014a 0x17b402b8179004e)) (q (w 0x2963f487d9151a 0xf2c1e183ff0301 0x36e402a40ab8afe 0xea40ab835300ab) (w 0x29410c80af0156 0x2962d1857f0fd6 0x1da443c85750871 0x2055c00b1312))) (q (q (w 0xe1437c80ab013e 0x13dc03685e908be 0xb42718143091e 0x17ec2fc85690afe) (w 0x15c0bc8027014a 0xea2013c5a30bda 0xd946dc83cb02ae 0x1f340a6409f8432)) (q (w 0x2ae35486be814b 0x22c7de8dc51e1d 0xa3417c80528163 0xdac45b40b983e6) (w 0x17f43f987a90172 0x22d443384f30ae2 0x98c05580b11182 0x351c03e85e50afe)))) (q (q (q (w 0x219a055c5e70bbe 0x2c64608c81150e 0x26a205cc0571501 0x69417c831100a6) (w 0x22c1c180b912aa 0x44c0d040bf80fa 0x340c0608309061a 0x1d5c3a783d103e6)) (q (w 0x30600589d30f3e 0x57406080b912a9 0x13a447689a3127e 0x1f405f84f309de) (w 0x29205cc9d30fd2 0x22c05c887d09e6 0x274c3f480b113e6 0x177c03e8d470156))) (q (q (w 0x253a045c57f0bce 0x13f44c180c1168e 0xe0c50a8d9509f2 0x25e447089391b22) (w 0x22c4bb8c6f10ee 0x179c6a3807d0bca 0x2ac4e987e90bbe 0x393c1c188648117)) (q (w 0x274c3f4808b113e 0x351c03e85e50156 0x80a045c5df0bce 0x2d1c42683d11802) (w 0x1e7c3f485f914f6 0x9445b989d30b16 0x210c420815d0252 0x215c00c883f1096))))))) (q (q (q (q (q (q (w 0x179c2f28d470116 0xdb200cc07d0bbe 0x2d2c31e832f1942 0xe9c027408b803e) (w 0x9ac6818619083a 0x4b420e8960809f 0x2a5c5a58c4905f2 0x10a402740a58116)) (q (w 0x16bc497805702f2 0x177c05288f3135e 0x13ac27884e30032 0x1fa46ca85f90f3e) (w 0x2c03e86e713a6 0x3d8407688cc809f 0x252a052c5e70bca 0x29402789470116))) (q (q (w 0x644e987e91b2a 0x72027c4f109c6 0x1f445a870502ce 0xcc461988b68117) (w 0x33c433582cf05f2 0x36541ed87eb106a 0x22c12880a50b6a 0x179c2f2804f04ca)) (q (w 0x13c4271801900fa 0x22940af812c809f 0x1241448a290dc6 0xc8c44a801d0136) (w 0x4a45a582f90662 0x13c35f8893114e 0x138c00c807d0afe 0x205c441404f89e2)))) (q (q (q (w 0x286c14488890b3a 0x3bac1e88ce918ce 0xcbc1948873003a 0x29617c83310646) (w 0x219c442815d1696 0x13c4027887110ca 0x13e00c85e709c6 0x15c1408eef10e5)) (q (w 0x371405280d104aa 0x2194433815d16be 0x29600c85e710e2 0xbe41988ceb116d) (w 0x27cc3d4825100a6 0x246a055c5fd0fe6 0x18f419183910dce 0x22c2308517003a))) (q (q (w 0x6403e85e7116a 0x1fcc4f9872b014a 0x95a045c04f0bfa 0x740438d1d04b2) (w 0x1afc0948461038a 0x15fc052808b0156 0x27cc00c807d0bce 0x13c2fe87f30e56)) (q (w 0x25c38f834e8117 0x5b46818017079e 0x2846a481c502d2 0x22440948b7308c2) (w 0x1afc4508893111a 0x27cc3d4807d0afe 0x2c2fe87f30e8e 0x15c1368178814b))))) (q (q (q (q (w 0x2c61288a5d0157 0x25c00b83dd07c1 0x5e46a4815902b6 0x246c5b981c500ae) (w 0x250445a88d71e1e 0x1ea42ef80a50162 0x179c03e86e70e8e 0x2c2fe87f313e6)) (q (w 0x2194055886e814b 0x99437380a510e2 0x1fcc3d489f30116 0x177c2f3804f0bfa) (w 0x9e4108404f80fa 0x28c62a408b8dea 0x106c134838e8147 0x2963d4872b083a))) (q (q (w 0x1ed2055c00b0f5d 0x2c53440b18016 0x2fe00587b68173 0x33e2060c00b0e29) (w 0x2c3c240c58016 0x34e0058f54818f 0x12c206ac00b0719 0x2c04840d78016)) (q (w 0x6e005801a8123 0x111200bc00b002d 0x2c1a440dd8016 0x38600582da81bf) (w 0x1f2005c00b0715 0x9bc03e40e3983e 0x1a62f1806881cf 0x45a076c05702f1)))) (q (q (q (w 0x8ec05b40ef968e 0x3de0f28460816f 0x233203dc02900f5 0x2264b088630112) (w 0x7c1b686e30815 0x138c27889c3007e 0x13207dc07d1306 0x3841e7841d0dc6)) (q (w 0x71400b8097074e 0x5b43d489f30e8e 0x3ec4f28b730fe6 0xe144448b0f0252) (w 0x1f44c188fb136e 0x15c4b081eb0756 0x23f47058ef6802f 0x138c4e1803f003e))) (q (q (w 0x29c00e80f70cde 0x2c3c00b81291296 0x365c02b8f5f1112 0x260c2f388cd1326) (w 0x5e2ef89ad0bca 0x1360dd86b716d1 0xb8c130810b1a2d 0x15c1e0896081c3)) (q (w 0x1cc28c85ea81ef 0x6443cf841d0326 0x5540e08a4d13a6 0x2241a18399023e) (w 0xb44164841102ae 0x86411d83f70586 0x740de805712c2 0x1a42f540738796)))))) (q (q (q (q (q (w 0xfcc0d48105002e 0xe6412988fd06fe 0x1cc10c805706a6 0x8941cc4073837a) (w 0xdcc03982190686 0xe640e7805480e7 0x5c057821906a6 0x73c646825a80ab)) (q (w 0x2332044c18b0312 0x1ce039805580aa 0x15603980f700a9 0x83c03b868905a9) (w 0xee149803b062a 0x1e4105833505e1 0x18041bc81b480e7 0x36bc7ec8acd17c6))) (q (q (w 0x178c2ef8c45154e 0x295c6f8814480ef 0x68c3d68e2281ef 0x9f451480490eb6) (w 0x3cc0808afb01ee 0x18d400781350c72 0xc40398d8b019a 0x241c2811f004a)) (q (w 0x31142f0805b010a 0x1b8c03485e30bbe 0x7411d805700fa 0xe6c01580071b86) (w 0x1c03b8182800f 0x1b8c034802d04ba 0x1e03e85df00ae 0x367403b803300d1)))) (q (q (q (w 0x97401f80a10306 0x254c2f0808512c2 0x178c02b80070bbe 0x1b8c007895a8013) (w 0x1a943ab8af11f1a 0x2400f80a112ba 0x254c43981710252 0x258449a894f116e)) (q (w 0x21402b807d000e 0x178402d85e30bbe 0x2612e812a800f 0x7ea003c369000d) (w 0xb241e340258d9a 0xfe4582402b8582 0x2864389870b14aa 0xc612c8e0d00ae))) (q (q (w 0x34019c2a31675 0x5940cb81a8801b 0x2bfc5648f8c8093 0x1de0d68c8480e7) (w 0x135201ac17b0069 0xae2079c16b1732 0x25c06240f780ae 0x1f470586f0812f)) (q (w 0x1b8c0ee40c58072 0x322443e8b0f10f2 0x2d605a815081f7 0x219c62780570001) (w 0x21ec43c8ac510f2 0x303a07ec0fb10fa 0x9c196848f08fa 0xb8c439855d1992))))) (q (q (q (q (w 0x168c43c856900ae 0x282407d887d10f6 0x20407e85e910ee 0x9743c040ff81fa) (w 0x6240e7818b04b6 0xb8c10c83ed1b72 0x3f4504802d0ad2 0x20443e80ff1582)) (q (w 0x15c562408181fa 0x21e4040815101fb 0x2d605a887c8103 0x33243f98539091d) (w 0x70207fc3d30bf6 0x1e7c4e981c5012e 0x34c29f848f1a92 0x21fc2af806d01fe))) (q (q (w 0x21e443e856f10d2 0x2d443385e510ee 0x21cc1e980810bce 0x2b1443880fb00ae) (w 0x2b9c3c5409790f2 0x3bac6dc8157030e 0x21e42af8bb100da 0x219c2f280fb10fa)) (q (w 0xb8c04085e7016a 0x25c50482190ad2 0xe2036c879158a 0x1552040c07d014e) (w 0x25e03e8afd01c6 0x21c109845b09c1 0x288c27185d710a6 0x18bc6e582a1095e)))) (q (q (q (w 0x84431c86db0486 0x7418286f50de2 0x15c4a8807d0102 0xf7c75340a78072) (w 0x10c0538ee0816b 0x239c04b81b71202 0xa42f58045018a 0x23c16f40438072)) (q (w 0x17ec27b800b0516 0x1e7c3d389e3146a 0x10c092814b13f6 0xc14770898911ca) (w 0x15c4a88081003a 0x25c5578bc9091e 0xa42f58039008a 0x15c42b480c511ce))) (q (q (w 0x167432c400b80da 0x25c0db89010016 0xa42f580451792 0x239c03e83f90072) (w 0x15a40368571018a 0xe407180b48017 0x2c587404380fa 0x1d3c0a381c08017)) (q (w 0x35243cf87a113a6 0x2b741f28b85091e 0x28c6dc815701c6 0xa42f58ee1008a) (w 0xe402b895100fa 0x15c44c285a30df2 0x314473800b00da 0x2e03685710ad2)))))))) (q (q (q (q (q (q (q (w 0xed2047c5930725 0x1460540978322 0x29ac1aa80971462 0x2c06288e707f2) (w 0x1f458785690116 0x1603685710072 0x36e40c781910461 0x2d61b480a78146)) (q (w 0x239c00580050df2 0x1f42b480c50116 0x3a3403685710072 0x1d5c10340058192) (w 0x2b741f284150f42 0x17ac45e80450132 0x55c02b895100e2 0x22c17188e71b72))) (q (q (w 0x2c3c03e80390432 0x15c44c2856906e2 0x36e4057808900da 0x86404582e311ce) (w 0x1b42b8807d0072 0xd0c053400b8ad2 0x239c1b8800b0113 0xe403e82e30116)) (q (w 0x1403685690ae2 0x1c8c1d38c9a8017 0x340c1b880bf135a 0x304c143879f094a) (w 0x27740b8855b13a6 0x268c47685690252 0x24fc4ca856d0ae6 0xc45a8801c814f)))) (q (q (q (w 0x156c0d686431bf6 0xfc4171800b130e 0x8cc309859d0ad2 0xc600281db03ba) (w 0x17a44bb893f132a 0x269415680a71182 0x2554016856905c6 0x1b4002898700ae)) (q (w 0x3ac05240d38016 0x2aec66f836f0fc6 0x26544d1889f00ca 0x2c2032c9ad07a6) (w 0x8b4321821f0126 0xe9c1d286f50de2 0x3bec0e68aae8127 0x80413f40b188fa))) (q (q (w 0x1bc2c58015003a 0x21c05c81430182 0x312c0ba817309c6 0x161c2c684cf09aa) (w 0x1e7c54687d90162 0x156c03280931936 0x15cc4d188ed0aba 0xe1449f89950ada)) (q (w 0x29c46085e912ee 0x15a417189a5055a 0x261c02b8955005a 0x34c4d6806d000a) (w 0x2c4c38a810016 0x1e245528356802b 0x73c12e825a80cb 0x261c000806f9b92))))) (q (q (q (q (w 0x36e402b83ab132a 0xb8c4d28065135a 0xb400a82190ad2 0x261c540800b000a) (w 0x9640ce40158016 0x21c00e854300cb 0x274c0e2870505e6 0xdc400b8c9b0f3e)) (q (w 0x25544d282ad0126 0x142b4805705c6 0x15b42b989a311da 0x230409485e512ee) (w 0x261c03680150bce 0x249c5d8800b127e 0x29e00585691b32 0xdc44d280891501))) (q (q (w 0x29c171800b130e 0x562b48015000a 0x29c00a808b1501 0x5600589870ad2) (w 0x49c2a1803b0165 0x10ac009825913e2 0x3392009c0bb0bd2 0x1e7c3ec82b505a2)) (q (w 0x6b41c389a90832 0x99c1eb403b803a 0x37ec0638305091e 0xf4c009801d0076) (w 0x156c01889ad0162 0x53c0eb898711da 0x25541c2893f00da 0x113c0678e6d00f2)))) (q (q (q (w 0x15a41718995005a 0x39ac2f48977000a 0x254005801500ae 0xc60058015130e) (w 0x33c227817d1b71 0x15c17182191cd6 0x15a40168031012a 0x540058987000a)) (q (w 0x3e240e589a48063 0x179c735808305c6 0x2c00a81d70062 0x16da002c569000a) (w 0x1f941d38c9b00ce 0x2fc0558d030e46 0x3d944e984a50f3e 0x2e094823f13ba))) (q (q (w 0x17c4e983770039 0x29246a4898d0f3e 0x16ac03e801f131e 0x15c4a8889b07ca) (w 0x566dc815701c6 0x264c04580a311ce 0x3144c28973117a 0x21402d856900fa)) (q (w 0x1c2ef85e10bc6 0x32413886e3000a 0x1c04c80688063 0xe403e80570077) (w 0x3d94000405f8bbe 0x3c2ae855b009a 0x17c2f1808503aa 0x167402b85df0082)))))) (q (q (q (q (q (w 0x26ea033c0050062 0x1f24000810d01e6 0x1d5c3ad804d1526 0x3c0e2855d0ab6) (w 0x16c2b481d50286 0x10402f85e3010a 0x184410580570bbe 0x1a402d856900ce)) (q (w 0x19e018800500ae 0x24e44a7855b0015 0x17b4033897911c2 0x4a42b685730bc2) (w 0xfb4156805700be 0xc4020856905c6 0x712005c0050bbe 0x254c0ea80931fa2))) (q (q (w 0x265c4d08975127a 0xfb4156800b11d2 0x2142b4805705c6 0x4a42b685730bc2) (w 0xc42ef804100be 0x12040a0400b800a 0x3c373855b0572 0x34e42ef804100be)) (q (w 0x17c094800b03da 0x1401885df0082 0x82c07488428017 0x54c3d286111572) (w 0x24c4648df11936 0x230c02d8143001e 0x1a42f088bb115a 0x178c4668057116e)))) (q (q (q (w 0xb8c1f682ad010a 0x178c45a85df0082 0x178c2b4800b14ba 0x10402f856d0ae6) (w 0x2e00280310bbe 0x1a41f68fa11b71 0x1c1718219015e 0x1b62ef804100ae)) (q (w 0xb8c12685b307d9 0x248401b8143001e 0x16c3738d970002 0x17c2f085e3010a) (w 0x1b41d585df0082 0x1b42ef8d390107 0xc400285690016 0x157c033886e8017))) (q (q (w 0x177c43d88790dce 0x2c43b85e310ce 0x21ec04180050bc2 0x142ef85690016) (w 0x754142400b8062 0x24d42ef855b001e 0x178c02b81c900d6 0x18442ce80710bc2)) (q (w 0x5242b4805b03ae 0x78c01880050bbe 0x2c03880950016 0x2c0eb861102a6) (w 0x142f1856900b6 0x19c036809480cf 0x1400580710062 0xa1443840678ad2))))) (q (q (q (q (w 0x43c036800f03aa 0xc4373855b0abe 0x75c308859d00e2 0x21ec2b4805b0016) (w 0x21dc2f188670bbe 0x1600285e100ce 0x2e3f9849b0039 0x1fa4681872301bd)) (q (w 0x274c17d82ff0f3e 0x4a404d87051452 0x10f4169403187a6 0x179c2f481ad067a) (w 0x74309820480cf 0x3442036caa30c62 0x20e0ab801d0702 0xc3a045c66f0039))) (q (q (w 0x24e1e98b611faa 0x26e31e83070de9 0x90c00e83051e5d 0x29e4c782111d06) (w 0xe400380a30136 0x29a04dc07d010a 0x28c04d81b7007a 0x132c2f58085000e)) (q (w 0x26e03e8039037a 0x3407383df1d31 0x77c10e80e31952 0x25cc2f08045130e) (w 0xe4002857f0136 0xec2006c6e300fa 0xfc03e808f1f22 0x2dca047c0390bca)))) (q (q (q (w 0x263c278866f0106 0xfc03e8005011e 0x261c2f289730072 0x179401e40838bbe) (w 0x241c08ce6807b 0x19bc5b9801d02ae 0x6dc01e898f09e2 0xfc03e80050106)) (q (w 0x261c2f289730072 0x1b8c00689850bbe 0x3bdc705840e807b 0x18f4371807d0072) (w 0x964045898e8107 0xe400282110106 0x261c01e86e300fa 0x26142f285df12e6))) (q (q (w 0xc82006c6e3001a 0x239c02184ad196a 0x1f45e4863d1942 0xf601c8033010a) (w 0x20e03e85270071 0x6c4fd80d7069d 0x2c843f983dd0f52 0x742d283050bf2)) (q (w 0x10c040898f1136 0x26142f58045007a 0x262447281bd000a 0xe401982ad0476) (w 0x315200dc085130e 0x6c04b8a6b0012 0x1f401c803307f2 0x47c041823b0242))))))) (q (q (q (q (q (q (w 0x52004c6e3001a 0x25cc02d80070146 0x1f401c81bd0bd6 0xe6200ac9851326) (w 0x1f401c80450146 0x6c05a80148037 0x3408f80830012 0x1b8c0b0803900fa)) (q (w 0x329c36e8aca8013 0x26444d400d8bbe 0x261c2f581df008a 0x144c2802d00be) (w 0x5603e8039037a 0x2b7c20b8119027d 0x77409183af03f2 0x6e01c807d0432))) (q (q (w 0xa041b987170039 0xe64121813f02ee 0x8640de81190422 0x17944b9803900fa) (w 0x5400d8089002a 0x5601c807d037a 0x1f400a811f082d 0x76a00ac0090072)) (q (w 0xce0ee801b9596 0x1364150805901b5 0x734480848b0926 0x2fa01ec045035a) (w 0x37427d841f0ffe 0x167c681801f1386 0x2d4c3cf84e30952 0x1adc4a589d316e6)))) (q (q (q (w 0x9c47d89b70152 0xab409481bd000a 0x3bdc10f83328087 0x37547414059803e) (w 0x267406a801d1aaa 0x26844cb804500b2 0x6f4021893d1336 0x35244d4403d807a)) (q (w 0xf4c4e9879f00b2 0x265449f89ad13ba 0x3841f68033007a 0x4a40de81850bd6) (w 0xf6004802d002a 0x10e01680e10305 0x6f40d585610099 0x2ff4072813e809b))) (q (q (w 0x3d464e83d300a2 0x6f40008fd302e2 0x1e7c3ab8a450e52 0x14609481c513a6) (w 0x24f44ce83d31a91 0x7144e9879f00a2 0x3e344ae40518252 0x254c4ad80a1126a)) (q (w 0x1d5c578804d00a2 0x4d408081d5038a 0x1784003800f0086 0x4a4004803d010a) (w 0x41c68b4007802a 0x265201ec3710246 0x15455d80010bf2 0x2cd44e987e9007a))))) (q (q (q (q (w 0xfb404c8db902ae 0x142f580e1008a 0xeac0168015037a 0xec00480070432) (w 0x1e004802d000e 0x33442c78475068d 0x101417182611942 0x179401f403b8bbe)) (q (w 0x10c00d803a8087 0x2fca01dc5df03ba 0x12c0cb839f0236 0xb74210805c8087) (w 0x6b40e6848d0b2e 0x2e2418180b6808b 0x14c5e48019042a 0x177c2f2808d003e))) (q (q (w 0x23cc4d780308033 0x12e094866f128e 0x40c09f82c11d95 0x1366aa85b11d06) (w 0x24e44bf80d512f9 0x13400e804b12f2 0x17940de80050032 0x24e446b80908097)) (q (w 0x1d1c64d81c50042 0x2dcc3f987a913e6 0x8651c81290706 0x5400480450095) (w 0x6f400c404b802e 0x21c032801c809b 0x274c0e2870500a3 0x1344d48d490f3e)))) (q (q (q (w 0x25dc49f804507a6 0x5409480090096 0x10c00b85df0bca 0x177c0c285e5007e) (w 0x12e00380090076 0x1362f2803f0085 0x64406c8343044d 0x1346dc818f0b32)) (q (w 0x24003804b0432 0x12e5a9891a800f 0x2026c40706c1 0xfb2029c1bd189e) (w 0x365c0ee804d0036 0x249c0ef889100a6 0xb43738925000a 0x17601b8068809b))) (q (q (w 0xc2c5f382bb11a9 0x2484002804f0b92 0x17e0b181dd0bca 0x17c00683a111a9) (w 0x1341b88cd1124e 0x1b9c003805d0252 0x77400d8009002a 0x54373800700ba)) (q (w 0x1fc726400d8012 0xf4c0028ef7125e 0x24844938a5b1236 0x13400680170bca) (w 0x5409486e700ba 0x2401782b9032e 0x190c73a401b800e 0x16640f482a1078a)))))) (q (q (q (q (q (w 0xb8c05e811d19a2 0x1b9c02e804d0036 0x2400a8129000e 0x24bc127808a8037) (w 0x15f416e8ccb0186 0x1bbc37a821f19a2 0x17e3228927000a 0x86a032c6e70252)) (q (w 0x2940b683a7074a 0x1fcc03f8b730042 0xc44978e4d09e2 0x1448d801907a6) (w 0x249c49488d3037a 0x19446a82ad0afe 0x1794490800d002e 0x296c02e8129009a))) (q (q (w 0x54373801b0012 0x11c428e4019800e 0x8600f808d1792 0xa440e2802b04a9) (w 0x2dcc00e89f302ae 0x3934278866f0fe6 0x235400c8021125e 0x2484006801b00ca)) (q (w 0x174493804d0bca 0x2400286e7000e 0x3b82003c0150252 0x2972004c0070052) (w 0x49c00e400d81c2 0x3e9400acf8d0c26 0xf4c6a4879f107a 0x22f452e80010756)))) (q (q (q (w 0x232446688bb116e 0x2140068db1026a 0x38ec77488bf0bd6 0x66004802d000e) (w 0x36e4013803d1325 0x261c0218219035a 0xe403e898501e2 0x33441a3401b805a)) (q (w 0xd641b88acb0c86 0x1152015c1970476 0x348c54685611dee 0x365c03085a30fd2) (w 0x249c49084810056 0x65c00286e70572 0x6c016802b805e 0x2400c85e301c2))) (q (q (w 0xc600480e11a72 0x32fc22583a50139 0x64c2788453052e 0x315a01ec8fb1386) (w 0x66422986cd00ea 0x168c69185210ac2 0xe1c23e801d007a 0x6b40e680af024e)) (q (w 0x1361568009000a 0x1fa4224883d00d9 0x7c271838316de 0x2a3a00fc0050c7a) (w 0x7c4e1803d00a2 0x1544df81bb1296 0x14019804d004e 0xc41ca82ad0036))))) (q (q (q (q (w 0x178c0c28009005a 0x94380401f8032 0x3b445eb40258b0e 0xb4c03384410c72) (w 0xcfc141403d835a 0xa0414d83b3015a 0x1b3437f866b01f2 0x2ae40128abb007a)) (q (w 0x1e943c887d9106a 0xc146a4879f0f42 0x24fc00e89a907a6 0x2bc093838708fa) (w 0x178c4d681ad039a 0x20f400a8f92807b 0x24fc1e98d490f3e 0x8640378db8802b))) (q (q (w 0x844d480150756 0xcc4d6803d134e 0xb40188395003e 0x642f181850012) (w 0x24e41e98024802b 0x27c3ec883508fa 0x1fa43f581ad039a 0xb844c18063004e)) (q (w 0x6c00a89770066 0x240168031072a 0x5600c85e3030a 0x5fa00fc1dd0419) (w 0x1ec00e80770c72 0x15846914025800a 0xae422a8481007b 0x7c6cb85a3004a)))) (q (q (q (w 0x393427887e9151a 0x249c4908021125e 0x143738185002a 0xc41ca85e30036) (w 0x5600c8009005a 0x1afc49e821917d1 0x35241e583e507a6 0x267472687f30f52)) (q (w 0x1401989a10042 0x34e42f189951902 0xc41ca801512a6 0x24003802d0032) (w 0x662ef8020802b 0x1afc45a8f3f088d 0xf941e98843003a 0x2ae46a481a7026e))) (q (q (w 0xe0c3f987ed0f52 0x233400c8f611192 0x15fc01f80430076 0x22f477485df1182) (w 0x179c45b8a5d0bce 0x560048007002a 0x230401380331199 0x341f68a5d1c76)) (q (w 0x179463f85e1005a 0x1c00a85e90012 0x252004c0c9000f 0x3601680710086) (w 0x15ec2bc80b70045 0xfa200ac0790c22 0x3400a86011c56 0x39ac7b380cd00b6))))))))) (q (q (q (q (q (q (w 0x24016800703ae 0x99c2a783448033 0x6e03c83d70f56 0x275c15f84b70541) (w 0x244410f8034803f 0x2442011c2b70de2 0x8e15b8023008e 0xcc0d681cd003e)) (q (w 0x39b4067802d0086 0x7200fc5e303ae 0x39f400983d300e6 0x25dc0768e6d03ae) (w 0x4e2f189ad0bd2 0x3a0c0be83df106d 0x167401140278432 0x7c4d380270026))) (q (q (w 0x7f4019801b1352 0x75c07680e10086 0x33c736802d00d6 0x6404a80070bc6) (w 0x2600380710012 0x242ef85e71cd5 0xc4c52e4007800e 0x2655d85f90fe6)) (q (w 0x39e409c843715b1 0x109c21180090412 0x102402481a9084a 0x15f42a38553017a) (w 0x18f43168acb01de 0x100401780110c86 0x17ac37182e3032e 0x1402b803901a2)))) (q (q (q (w 0x34e4373804a8013 0x100c2ce811114ba 0xe4065816303b6 0x77c448401180ae) (w 0x4e01c8a5d0dce 0x3aac4f98b2d0389 0x18462787f31236 0xe452e86e71b2e)) (q (w 0x7d4009401980ae 0x4469c80570032 0x1b8c016800907da 0x1c02b803901a2) (w 0x15c01c8a81000a 0x6540034009800e 0x58c701820c8023 0x1c02b8b4703ba))) (q (q (w 0x19b422140138bca 0xbc31c8a1101ee 0x365200cc0570802 0x13c4488eab0016) (w 0x15c4908039000a 0x3ef2005c5e5000e 0x17a00dc4f308ba 0x7d4005401f80ae)) (q (w 0x6c424801f11aa 0x297437389210032 0x15c0688039000a 0x4c00b85e5000e) (w 0xe454080090022 0x8aa004c00700ae 0x167440884811f6a 0x286420180f71092))))) (q (q (q (q (w 0x7740b18f5303b6 0x15c4908029168e 0xf4229400b8bd2 0x7341c3847d125e) (w 0x1b9c4908005035a 0x6fc6e940138072 0x1204691856108aa 0x1fa4546801301ee)) (q (w 0x2c6cb80610b46 0xac493892111aa 0xe40028d390dce 0xa401685e900ae) (w 0x2600480070bce 0x2484448834b17e9 0x1b9c6cb82b9006e 0x3c01c8a5d1a72))) (q (q (w 0x15c2f185e1010a 0x242ef8011000e 0x1c02b8039012a 0x3baa004ca09000f) (w 0x2b12005c00700b2 0x17ac005801181c2 0x24016800710f2 0x21e4070802a8017)) (q (w 0x24016887b02a2 0xcc4444013800e 0x4c0108394802f 0x24016800b0bd2) (w 0x2400888788017 0x240194011800e 0x6402988888033 0x21ec0a8887d10f2)))) (q (q (q (w 0x219c0088eeb000e 0x460038009005a 0x2bc44483d310e1 0x940d680331a92) (w 0x4c1ca84f110e6 0x1fcc3d48009005a 0x442f488771c9a 0x21f4005888502a2)) (q (w 0x5a00cc005000e 0x374c2b08d230b46 0x2a3400c88830902 0x13c472683950fd2) (w 0x442f488770026 0x21e4002800b110a 0x1c43d815110fa 0x10a005c009005a))) (q (q (w 0x2c2f2803f0042 0x36b443840118012 0xf2c1e982f9003a 0x2ae46a48b01026e) (w 0x39343f987ed0f52 0x2224008888509e2 0x10c02288830076 0x21cc43e8005007e)) (q (w 0x179443b800902a2 0x21e456280070016 0x1c43c80fd000e 0x4049886e800b) (w 0x222443d88790dce 0x21dc2f18867010a 0x177c00788830bc2 0x1c4398009000a)))))) (q (q (w 0x1b344198c3e8003 0x190c7c986ed107a 0xc1f488850c26 0x5409a859d0c02) (w 0x40eb80cd001a 0x178c02d800f1106 0x21dc042888910f6 0x2402080690bc2)) (q (w 0x3f400285df000e 0x710f2 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h59 h76 h92 h95 h97 h107 h115 h119 h124 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2049251 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3801,(R u1 Z8 1),(R u1 Z8 1)⟩,Z805,Z1540,(R u111 Z2462 111)⟩,⟨⟨(R Z294 u66 66),(R Z3933 u76 76),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1023,Z1866,Z2793⟩,⟨⟨(R u65 Z443 65),Z4018,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1189,Z2039,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z651,Z4111,Z651,Z651⟩,(R u82 Z1334 82),Z2281,Z3543⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3848,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 (R u65 Z859 65) 82),Z1646,(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z329,Z3953,Z329,Z329⟩,Z1065,Z1905,Z2901⟩,⟨⟨Z513,Z4038,Z513,Z513⟩,Z1217,Z2064,Z3327⟩,⟨⟨Z692,Z4132,Z692,Z692⟩,Z1399,Z2331,Z3615⟩⟩,⟨⟨⟨Z186,Z3896,Z186,Z186⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1739 98),(R u115 Z2680 115)⟩,⟨⟨Z369,Z3972,Z369,Z369⟩,(R u82 Z1103 82),(R u98 Z1944 98),Z2958⟩,⟨⟨(R (R Z561 u76 76) u107 107),Z4057,(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,Z1236,(R u34 Z2132 34),Z3417⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4162,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,(R Z1494 u95 95),Z2361,Z3668⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3915,(R u65 Z231 65),(R u65 Z231 65)⟩,Z970,(R u34 Z1811 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z404,Z3993,Z404,Z404⟩,(R (R Z1154 u31 31) u55 55),(R Z2007 u119 119),Z3016⟩,⟨⟨Z624,Z4078,Z624,Z624⟩,Z1286,(R u59 Z2184 59),Z3488⟩,⟨Z782,Z1514,(R u127 (R u111 Z2416 111) 127),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3808,(R u65 Z25 65),(R u65 Z25 65)⟩,Z817,Z1546,(R u111 Z2468 111)⟩,⟨⟨Z308,(R Z3939 u76 76),Z308,Z308⟩,Z1038,Z1877,Z2800⟩,⟨⟨(R u65 Z450 65),(R Z4023 u107 107),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1196,Z2045,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z656,(R Z4116 u107 107),Z656,Z656⟩,(R u59 Z1350 59),(R (R Z2299 u47 47) u61 61),Z3572⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3856,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z890 18),(R (R Z1656 u95 95) u128 128),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z333,Z3958,Z333,Z333⟩,Z1074,(R u34 Z1916 34),(R Z2908 u119 119)⟩,⟨⟨Z519,Z4042,Z519,Z519⟩,Z1224,Z2077,Z3337⟩,⟨⟨Z700,Z4137,Z700,Z700⟩,(R Z1416 u60 60),Z2336,Z3619⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3901,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z941 u51 51),Z1746,(R u124 Z2691 124)⟩,⟨⟨Z379,Z3977,Z379,Z379⟩,(R u82 Z1113 82),Z1955,(R Z2962 u123 123)⟩,⟨⟨Z572,Z4062,Z572,Z572⟩,Z1262,(R u98 Z2148 98),Z3445⟩,⟨(R u111 Z754 111),(R (R Z1499 u95 95) u125 125),Z2365,Z3684⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3920 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z981 18),(R u98 Z1827 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u1 Z411 1),Z3997,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1161,Z2015,(R (R u59 (R Z3042 u51 51) 59) u60 60)⟩,⟨⟨Z630,Z4085,Z630,Z630⟩,(R u18 Z1296 18),Z2223,Z3495⟩,⟨Z786,Z1526,(R u127 (R u111 Z2428 111) 127),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z825 u76 76),Z1552,(R Z2487 u128 128)⟩,⟨⟨Z315,Z3944,Z315,Z315⟩,Z1051,Z1892,Z2805⟩,⟨⟨Z471,Z4027,Z471,Z471⟩,Z1202,Z2053,(R Z3228 u125 125)⟩,⟨⟨Z664,(R Z4121 u107 107),Z664,Z664⟩,(R u59 Z1361 59),(R u111 Z2304 111),Z3589⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z902 82),(R u34 (R u1 Z1668 1) 34),(R (R (R u115 Z2641 115) u119 119) u123 123)⟩,⟨⟨Z342,Z3963,Z342,Z342⟩,(R u18 Z1081 18),(R u34 Z1923 34),(R u59 Z2914 59)⟩,⟨⟨Z525,Z4047,Z525,Z525⟩,Z1228,Z2100,Z3375⟩,⟨⟨Z718,Z4146,Z718,Z718⟩,Z1455,Z2343,Z3635⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3906,(R u1 Z206 1),(R u1 Z206 1)⟩,Z951,(R u115 Z1778 115),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z393,Z3982,Z393,Z393⟩,(R u82 Z1120 82),(R (R Z1982 u47 47) u55 55),(R u124 Z2992 124)⟩,⟨⟨Z588,(R Z4068 u107 107),Z588,Z588⟩,Z1268,(R u98 Z2157 98),Z3456⟩,⟨(R u111 Z765 111),Z1503,Z2370,Z3716⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z3924 u76 76),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z985 18),(R u98 Z1837 98),Z2762⟩,⟨⟨(R u1 Z420 1),Z4004,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1178 u119 119),Z2019,(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128)⟩,⟨⟨Z634,Z4101,Z634,Z634⟩,(R u18 Z1303 18),Z2230,Z3505⟩,⟨Z790,Z1530,Z2448,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3830,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 (R u1 Z833 1) 18),(R (R Z1628 u31 31) u64 64),(R Z2539 u97 97)⟩,⟨⟨Z319,Z3949,Z319,Z319⟩,Z1058,(R Z1900 u97 97),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z504,Z4033,Z504,Z504⟩,Z1213,Z2057,Z3319⟩,⟨⟨Z670,Z4126,Z670,Z670⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u111 Z2315 111),Z3596⟩⟩,⟨⟨⟨Z158,Z3878,Z158,Z158⟩,(R u82 Z909 82),(R u34 (R Z1729 u2 2) 34),Z2647⟩,⟨⟨Z352,Z3967,Z352,Z352⟩,(R u18 Z1093 18),(R u98 Z1937 98),(R u59 Z2928 59)⟩,⟨⟨Z536,Z4053,Z536,Z536⟩,Z1232,(R u34 Z2119 34),Z3388⟩,⟨⟨Z722,Z4152,Z722,Z722⟩,(R (R Z1473 u31 31) u61 61),Z2356,Z3644⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3910,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u115 Z961 115),Z1799,Z2732⟩,⟨⟨Z400,Z3986,Z400,Z400⟩,Z1132,(R u111 Z1995 111),Z2998⟩,⟨⟨Z619,Z4072,Z619,Z619⟩,Z1277,(R u98 Z2163 98),Z3463⟩,⟨Z778,Z1509,Z2376,Z3733⟩⟩,⟨⟨⟨Z287,(R (R Z3929 u76 76) u107 107),Z287,Z287⟩,(R u82 Z1000 82),(R u98 Z1841 98),Z2783⟩,⟨⟨(R u65 Z434 65),Z4012,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1182,Z2026,Z3177⟩,⟨⟨Z645,Z4106,Z645,Z645⟩,(R u82 Z1322 82),(R u124 Z2261 124),Z3536⟩,⟨Z794,Z1535,(R (R Z2458 u47 47) u64 64),Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3803,(R u1 Z9 1),(R u1 Z9 1)⟩,Z806,Z1541,(R u111 Z2463 111)⟩,⟨⟨(R Z296 u66 66),(R Z3935 u76 76),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1025,Z1867,Z2794⟩,⟨⟨(R u65 Z446 65),Z4019,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1190,Z2040,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z652,Z4113,Z652,Z652⟩,(R Z1337 u92 92),Z2283,Z3553⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3849,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 (R u65 Z862 65) 82),(R (R Z1653 u92 92) u95 95),(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z330,Z3954,Z330,Z330⟩,Z1069,(R u34 Z1906 34),Z2904⟩,⟨⟨Z516,(R Z4039 u107 107),Z516,Z516⟩,Z1218,Z2065,Z3328⟩,⟨⟨Z694,Z4133,Z694,Z694⟩,Z1400,Z2332,Z3616⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3897,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z917,(R u98 Z1740 98),(R u124 (R u115 Z2681 115) 124)⟩,⟨⟨Z375,Z3973,Z375,Z375⟩,(R u82 Z1107 82),(R u98 Z1948 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z4058,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,Z1247,(R u34 Z2135 34),Z3427⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4164,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,(R (R Z1495 u95 95) u125 125),Z2362,Z3670⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3917,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z971 18),(R u34 Z1813 34),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z405,Z3994,Z405,Z405⟩,(R (R Z1155 u31 31) u55 55),Z2011,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z625,Z4079,Z625,Z625⟩,Z1288,(R u59 Z2186 59),Z3489⟩,⟨Z783,Z1515,(R u127 (R u111 Z2418 111) 127),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3809,(R u65 Z26 65),(R u65 Z26 65)⟩,Z818,Z1547,(R u111 Z2470 111)⟩,⟨⟨Z309,Z3940,Z309,Z309⟩,Z1039,Z1881,Z2801⟩,⟨⟨(R u65 Z452 65),Z4024,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1197,Z2047,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z658,(R Z4117 u107 107),Z658,Z658⟩,(R u59 Z1351 59),(R (R Z2300 u47 47) u61 61),Z3575⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3857,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z891 18),(R (R (R Z1657 u92 92) u95 95) u128 128),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z334,Z3960,Z334,Z334⟩,Z1075,(R u34 Z1917 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z521,Z4043,Z521,Z521⟩,Z1225,Z2083,Z3339⟩,⟨⟨Z701,Z4138,Z701,Z701⟩,Z1447,Z2339,Z3620⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3902,(R u1 Z200 1),(R u1 Z200 1)⟩,Z948,Z1751,(R u124 Z2693 124)⟩,⟨⟨Z381,Z3978,Z381,Z381⟩,(R u82 Z1114 82),Z1958,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z575,Z4064,Z575,Z575⟩,Z1264,(R u98 Z2151 98),Z3446⟩,⟨(R u111 Z757 111),Z1500,Z2367,Z3686⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3921 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z982 18),(R u98 Z1828 98),Z2753⟩,⟨⟨(R u1 Z414 1),Z3998,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1167,Z2016,(R u124 Z3111 124)⟩,⟨⟨Z631,Z4093,Z631,Z631⟩,(R u18 Z1297 18),Z2224,Z3496⟩,⟨Z787,Z1527,(R u111 (R Z2430 u107 107) 111),Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3826,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z826 u76 76),Z1606,Z2488⟩,⟨⟨Z316,Z3945,Z316,Z316⟩,Z1052,Z1894,Z2859⟩,⟨⟨Z472,Z4029,Z472,Z472⟩,Z1210,Z2054,(R Z3229 u128 128)⟩,⟨⟨Z666,(R Z4123 u107 107),Z666,Z666⟩,(R Z1362 u31 31),(R u111 Z2306 111),Z3591⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z903 82),(R u34 (R u1 Z1669 1) 34),(R (R (R u115 Z2642 115) u119 119) u123 123)⟩,⟨⟨Z343,Z3964,Z343,Z343⟩,(R u18 Z1082 18),(R u34 Z1924 34),(R u59 Z2915 59)⟩,⟨⟨Z529,Z4049,Z529,Z529⟩,Z1229,Z2109,Z3378⟩,⟨⟨Z719,Z4147,Z719,Z719⟩,(R (R Z1469 u31 31) u61 61),Z2344,Z3637⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3907 u107 107),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u115 Z952 115),(R u115 Z1782 115),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z395,Z3983,Z395,Z395⟩,(R u82 Z1121 82),(R (R Z1983 u47 47) u55 55),(R u124 Z2994 124)⟩,⟨⟨Z590,Z4069,Z590,Z590⟩,Z1271,(R u98 Z2158 98),Z3458⟩,⟨(R u111 Z768 111),Z1504,Z2371,Z3719⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z3925 u76 76),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z986 18),(R u98 Z1838 98),Z2778⟩,⟨⟨(R u1 Z423 1),Z4009,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1179 u95 95) u119 119),Z2020,(R u124 (R (R Z3121 u92 92) u123 123) 124)⟩,⟨⟨Z637,(R Z4103 u107 107),Z637,Z637⟩,(R u18 Z1305 18),Z2232,Z3517⟩,⟨Z791,Z1532,Z2450,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3831,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 (R u1 Z836 1) 18),(R (R Z1629 u31 31) u64 64),Z2541⟩,⟨⟨Z320,(R Z3950 u107 107),Z320,Z320⟩,Z1059,(R Z1901 u97 97),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z4034,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,Z1214,Z2058,Z3321⟩,⟨⟨Z671,Z4128,Z671,Z671⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2327 u125 125),Z3602⟩⟩,⟨⟨⟨Z159,Z3879,Z159,Z159⟩,(R u82 Z910 82),(R u98 Z1735 98),(R (R Z2671 u51 51) u60 60)⟩,⟨⟨Z353,Z3969,Z353,Z353⟩,(R u18 Z1094 18),(R u98 Z1938 98),Z2946⟩,⟨⟨Z550,(R Z4054 u107 107),Z550,Z550⟩,Z1233,(R u34 Z2122 34),Z3395⟩,⟨⟨Z723,Z4158,Z723,Z723⟩,Z1478,Z2357,Z3649⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3911,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u115 Z962 115),(R u34 Z1802 34),Z2733⟩,⟨⟨Z401,Z3987,Z401,Z401⟩,Z1135,Z1997,(R u124 Z3003 124)⟩,⟨⟨Z620,Z4074,Z620,Z620⟩,Z1280,(R u59 Z2173 59),Z3464⟩,⟨Z779,Z1510,Z2377,Z3735⟩⟩,⟨⟨⟨Z288,(R Z3930 u76 76),Z288,Z288⟩,(R u82 Z1009 82),Z1850,Z2787⟩,⟨⟨(R u65 Z437 65),Z4015,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1184,Z2028,Z3197⟩,⟨⟨Z646,Z4107,Z646,Z646⟩,(R u82 Z1323 82),(R u124 Z2266 124),Z3538⟩,⟨Z795,Z1536,(R (R Z2459 u47 47) u64 64),Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3805,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z811,Z1542,(R u111 Z2465 111)⟩,⟨⟨(R Z298 u66 66),(R Z3936 u76 76),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1027,Z1874,Z2795⟩,⟨⟨(R u65 Z447 65),Z4020,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1191,Z2042,Z3221⟩,⟨⟨Z653,(R Z4114 u107 107),Z653,Z653⟩,Z1341,Z2294,Z3560⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 (R u65 Z864 65) 82),(R (R (R Z1654 u92 92) u95 95) u128 128),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z331,Z3956,Z331,Z331⟩,Z1070,(R u34 Z1910 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z517,Z4040,Z517,Z517⟩,Z1222,Z2068,Z3333⟩,⟨⟨Z695,Z4134,Z695,Z695⟩,Z1406,Z2333,Z3617⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z3899,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z922,(R u98 Z1742 98),(R u124 (R u115 Z2682 115) 124)⟩,⟨⟨Z377,Z3974,Z377,Z377⟩,(R u82 Z1108 82),(R u98 Z1949 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R (R Z563 u76 76) u107 107),Z4060,(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,Z1248,(R u34 Z2137 34),Z3434⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4166,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,(R (R Z1496 u95 95) u125 125),Z2363,Z3680⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3918 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z972 18),(R u34 Z1815 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z406,(R Z3995 u107 107),Z406,Z406⟩,Z1156,Z2013,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z626,(R Z4081 u107 107),Z626,Z626⟩,(R u18 Z1290 18),(R u59 Z2190 59),Z3491⟩,⟨Z784,Z1516,(R u127 (R u111 Z2422 111) 127),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3813,(R u65 Z28 65),(R u65 Z28 65)⟩,Z819,Z1548,Z2474⟩,⟨⟨Z310,Z3941,Z310,Z310⟩,Z1046,Z1886,Z2802⟩,⟨⟨Z459,Z4025,Z459,Z459⟩,Z1199,Z2051,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z660,(R Z4119 u107 107),Z660,Z660⟩,(R u59 Z1356 59),(R (R Z2302 u47 47) u61 61),Z3579⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1663 1) 34),(R u115 Z2624 115)⟩,⟨⟨Z336,Z3961,Z336,Z336⟩,Z1076,(R u34 Z1918 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z522,Z4045,Z522,Z522⟩,Z1226,Z2088,Z3341⟩,⟨⟨Z713,Z4140,Z713,Z713⟩,Z1452,Z2341,Z3632⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3903,(R u1 Z201 1),(R u1 Z201 1)⟩,Z949,Z1764,Z2700⟩,⟨⟨Z387,Z3980,Z387,Z387⟩,(R u82 Z1115 82),Z1962,Z2965⟩,⟨⟨Z581,Z4065,Z581,Z581⟩,Z1265,(R u98 Z2152 98),Z3451⟩,⟨(R u111 Z759 111),Z1501,Z2368,Z3688⟩⟩,⟨⟨⟨Z249,(R Z3922 u76 76),Z249,Z249⟩,(R u18 Z983 18),(R u98 Z1829 98),Z2755⟩,⟨⟨(R u1 Z415 1),Z3999,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1176 u95 95),Z2017,(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨⟨Z632,Z4095,Z632,Z632⟩,(R u18 Z1299 18),Z2227,Z3498⟩,⟨Z788,Z1528,Z2435,Z3761⟩⟩⟩,⟨⟨⟨⟨Z88,Z3827,Z88,Z88⟩,(R Z828 u76 76),Z1617,(R Z2512 u51 51)⟩,⟨⟨Z317,Z3946,Z317,Z317⟩,Z1053,Z1898,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R Z483 u2 2),Z4030,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1211,Z2055,Z3317⟩,⟨⟨Z667,Z4124,Z667,Z667⟩,Z1381,Z2307,Z3594⟩⟩,⟨⟨⟨Z139,Z3874,Z139,Z139⟩,(R u82 Z906 82),(R u34 Z1719 34),(R (R (R u115 Z2645 115) u119 119) u123 123)⟩,⟨⟨Z345,Z3965,Z345,Z345⟩,(R u18 Z1087 18),(R u98 Z1932 98),Z2922⟩,⟨⟨Z530,Z4050,Z530,Z530⟩,Z1230,(R (R Z2112 u97 97) u107 107),Z3380⟩,⟨⟨Z720,Z4148,Z720,Z720⟩,(R (R Z1470 u31 31) u61 61),Z2345,Z3639⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3908,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u115 Z953 115),(R u115 Z1791 115),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z398,Z3984,Z398,Z398⟩,Z1126,(R (R Z1984 u47 47) u55 55),(R u124 Z2995 124)⟩,⟨⟨Z591,Z4070,Z591,Z591⟩,Z1273,(R u98 Z2160 98),Z3460⟩,⟨(R Z771 u95 95),Z1506,Z2374,Z3721⟩⟩,⟨⟨⟨Z275,(R Z3926 u76 76),Z275,Z275⟩,(R u82 Z997 82),(R u98 Z1839 98),Z2781⟩,⟨⟨(R u1 Z424 1),Z4010,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1180 u95 95) u119 119),Z2021,(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128)⟩,⟨⟨Z638,Z4104,Z638,Z638⟩,(R u18 Z1306 18),Z2236,Z3521⟩,⟨Z792,Z1533,Z2453,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3832,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 (R u1 Z838 1) 18),(R (R Z1630 u31 31) u64 64),(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z322,Z3951,Z322,Z322⟩,Z1063,(R Z1903 u97 97),Z2897⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4035,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1215,Z2059,Z3323⟩,⟨⟨Z681,Z4129,Z681,Z681⟩,(R (R Z1393 u95 95) u123 123),Z2329,Z3613⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3881,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z912 82),(R u98 Z1736 98),(R u124 (R u115 Z2678 115) 124)⟩,⟨⟨Z361,(R Z3970 u107 107),Z361,Z361⟩,(R u18 Z1095 18),(R u98 Z1942 98),Z2947⟩,⟨⟨Z555,Z4055,Z555,Z555⟩,Z1234,(R u34 Z2125 34),Z3397⟩,⟨⟨Z724,Z4159,Z724,Z724⟩,Z1481,Z2358,Z3661⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3913,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u115 Z963 115),(R u34 Z1803 34),Z2736⟩,⟨⟨Z402,Z3988,Z402,Z402⟩,(R (R Z1151 u31 31) u55 55),(R u111 Z1999 111),(R u124 Z3004 124)⟩,⟨⟨Z621,Z4075,Z621,Z621⟩,Z1282,(R u59 Z2178 59),Z3465⟩,⟨Z780,Z1512,Z2380,Z3737⟩⟩,⟨⟨⟨Z289,(R Z3931 u76 76),Z289,Z289⟩,(R u82 Z1012 82),Z1852,Z2788⟩,⟨⟨(R u65 Z440 65),Z4016,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1186,Z2029,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z647,Z4109,Z647,Z647⟩,(R u82 Z1331 82),(R (R Z2271 u76 76) u107 107),Z3540⟩,⟨Z796,Z1538,(R (R Z2460 u47 47) u64 64),Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3806,(R u65 Z24 65),(R u65 Z24 65)⟩,Z813,Z1545,(R u111 Z2466 111)⟩,⟨⟨Z300,(R Z3937 u76 76),Z300,Z300⟩,Z1032,Z1875,Z2799⟩,⟨⟨(R u65 Z449 65),Z4022,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1192,Z2043,Z3222⟩,⟨⟨Z654,(R Z4115 u107 107),Z654,Z654⟩,(R u59 Z1345 59),(R (R Z2297 u47 47) u61 61),Z3561⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3855,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 (R u65 Z866 65) 82),(R (R (R Z1655 u92 92) u95 95) u128 128),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z332,Z3957,Z332,Z332⟩,Z1072,(R u34 Z1911 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z518,Z4041,Z518,Z518⟩,Z1223,Z2076,Z3335⟩,⟨⟨Z698,Z4136,Z698,Z698⟩,Z1411,Z2335,Z3618⟩⟩,⟨⟨⟨Z194,Z3900,Z194,Z194⟩,Z934,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u124 Z2690 124)⟩,⟨⟨Z378,Z3976,Z378,Z378⟩,(R u82 Z1109 82),(R u98 Z1950 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z569,Z4061,Z569,Z569⟩,Z1259,(R u98 Z2145 98),Z3439⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1497 u95 95) u125 125),Z2364,Z3682⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3919 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z974 18),(R u98 Z1826 98),(R Z2751 u125 125)⟩,⟨⟨(R u1 Z408 1),(R Z3996 u107 107),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1158,Z2014,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z628,Z4083,Z628,Z628⟩,(R u18 Z1293 18),(R Z2192 u47 47),Z3493⟩,⟨Z785,Z1525,(R u127 (R u111 Z2424 111) 127),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3817,(R u65 Z29 65),(R u65 Z29 65)⟩,Z823,Z1551,Z2476⟩,⟨⟨Z314,Z3943,Z314,Z314⟩,Z1048,Z1888,Z2804⟩,⟨⟨Z460,Z4026,Z460,Z460⟩,Z1200,Z2052,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z663,(R Z4120 u107 107),Z663,Z663⟩,(R u59 Z1357 59),(R u111 Z2303 111),Z3581⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z901 82),(R u34 (R u1 Z1666 1) 34),(R u115 Z2630 115)⟩,⟨⟨Z340,Z3962,Z340,Z340⟩,(R u18 Z1077 18),(R u34 Z1922 34),Z2912⟩,⟨⟨Z524,Z4046,Z524,Z524⟩,Z1227,Z2096,Z3351⟩,⟨⟨Z717,Z4145,Z717,Z717⟩,Z1453,Z2342,Z3633⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3904,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u115 Z950 115),(R Z1769 u51 51),Z2710⟩,⟨⟨Z391,Z3981,Z391,Z391⟩,(R u82 Z1119 82),(R (R Z1979 u47 47) u55 55),(R Z2989 u60 60)⟩,⟨⟨Z584,Z4067,Z584,Z584⟩,Z1267,(R u98 Z2154 98),Z3452⟩,⟨(R u111 Z763 111),Z1502,Z2369,Z3697⟩⟩,⟨⟨⟨Z262,(R Z3923 u76 76),Z262,Z262⟩,(R u18 Z984 18),(R u98 Z1836 98),Z2756⟩,⟨⟨(R u1 Z417 1),Z4000,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1177 u95 95) u119 119),Z2018,(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128)⟩,⟨⟨Z633,Z4097,Z633,Z633⟩,(R u18 Z1302 18),Z2228,Z3500⟩,⟨Z789,Z1529,Z2446,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3829,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z829 u76 76),(R Z1627 u31 31),(R u115 Z2525 115)⟩,⟨⟨Z318,Z3947,Z318,Z318⟩,Z1057,(R Z1899 u97 97),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z491,Z4031,Z491,Z491⟩,Z1212,Z2056,Z3318⟩,⟨⟨Z668,Z4125,Z668,Z668⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u111 Z2313 111),Z3595⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,(R u82 Z907 82),(R u34 Z1720 34),(R (R (R u115 Z2646 115) u119 119) u123 123)⟩,⟨⟨Z348,Z3966,Z348,Z348⟩,(R u18 Z1088 18),(R u98 Z1936 98),(R u59 Z2927 59)⟩,⟨⟨Z531,Z4051,Z531,Z531⟩,Z1231,Z2117,Z3385⟩,⟨⟨Z721,Z4151,Z721,Z721⟩,(R (R Z1471 u31 31) u61 61),Z2355,Z3641⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3909,(R u1 Z213 1),(R u1 Z213 1)⟩,Z960,(R (R Z1794 u97 97) u107 107),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z399,Z3985,Z399,Z399⟩,Z1129,(R u111 Z1986 111),Z2997⟩,⟨⟨Z618,Z4071,Z618,Z618⟩,Z1274,(R u98 Z2161 98),Z3462⟩,⟨Z777,Z1507,Z2375,Z3724⟩⟩,⟨⟨⟨Z276,(R Z3928 u76 76),Z276,Z276⟩,(R u82 Z999 82),(R u98 Z1840 98),Z2782⟩,⟨⟨(R u1 Z426 1),Z4011,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1181 u95 95) u119 119),Z2025,(R (R u124 (R Z3123 u92 92) 124) u128 128)⟩,⟨⟨Z643,Z4105,Z643,Z643⟩,(R u82 Z1319 82),Z2241,Z3527⟩,⟨Z793,Z1534,(R (R Z2456 u47 47) u64 64),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3847,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 (R u1 Z840 1) 18),(R (R Z1631 u31 31) u64 64),(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z328,Z3952,Z328,Z328⟩,Z1064,(R Z1904 u97 97),Z2898⟩,⟨⟨Z512,Z4036,Z512,Z512⟩,Z1216,Z2063,Z3325⟩,⟨⟨Z691,Z4130,Z691,Z691⟩,Z1395,Z2330,Z3614⟩⟩,⟨⟨⟨Z173,(R Z3895 u76 76),Z173,Z173⟩,(R u82 Z914 82),(R u98 Z1737 98),(R u115 Z2679 115)⟩,⟨⟨Z362,Z3971,Z362,Z362⟩,Z1100,(R u98 Z1943 98),Z2948⟩,⟨⟨(R (R Z560 u76 76) u107 107),Z4056,(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,Z1235,(R u34 Z2131 34),Z3399⟩,⟨⟨Z735,Z4161,Z735,Z735⟩,Z1490,Z2359,Z3665⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3914,(R u65 Z227 65),(R u65 Z227 65)⟩,Z964,(R u34 Z1810 34),Z2745⟩,⟨⟨Z403,Z3991,Z403,Z403⟩,(R (R Z1153 u31 31) u55 55),(R u111 Z2002 111),(R u124 Z3007 124)⟩,⟨⟨Z622,Z4076,Z622,Z622⟩,Z1285,(R u59 Z2180 59),Z3467⟩,⟨Z781,Z1513,(R u127 (R u111 Z2411 111) 127),Z3738⟩⟩,⟨⟨⟨Z293,(R Z3932 u76 76),Z293,Z293⟩,(R Z1021 u92 92),Z1854,Z2789⟩,⟨⟨(R u65 Z441 65),Z4017,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1187,Z2031,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z650,Z4110,Z650,Z650⟩,(R u82 Z1332 82),Z2276,Z3542⟩,⟨Z797,Z1539,(R Z2461 u64 64),Z3800⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
