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
private def s2546962 : Store4 := (node (node (node (node (node (lf 90119) (lf 1360113478899417126) (lf 121510733455517) (lf 14630469656)) (node (lf 6493974569610265067656) (lf 35737953542169) (lf 1657386792527724592) (lf 12482723886)) (node (lf 120409073868947) (lf 696387) (lf 3473695) (lf 16912449614)) (node (lf 864779649745649808) (lf 123709085556881) (lf 3162467) (lf 864779649745649808))) (node (node (lf 11208351879) (lf 62126769446929) (lf 1585320401323098192) (lf 10469621788)) (node (lf 14161240211) (lf 35738222026805) (lf 16443662549) (lf 12214452278)) (node (lf 6936696433977169445004) (lf 5436416071) (lf 3457327) (lf 15033253984)) (node (lf 1417385) (lf 14832836821) (lf 3408241) (lf 1417385))) (node (node (lf 11476787339) (lf 133603213598867) (lf 133056209641634) (lf 10603839518)) (node (lf 47832447049751) (lf 103916399665309) (lf 1900760) (lf 12483076154)) (node (lf 87421510402190) (lf 99739700883462732043010058) (lf 3506497) (lf 138554706460786)) (node (lf 7046832169) (lf 53332287332377) (lf 3416479) (lf 7046832169))) (node (node (lf 43432789794827) (lf 1098981675319574676) (lf 1908937) (lf 12886237248)) (node (lf 50029859659787) (lf 1581121) (lf 3350935) (lf 639043)) (node (lf 53328528777233) (lf 44535523139599) (lf 3539279) (lf 53328528777233)) (node (lf 4094009387) (lf 53332555817037) (lf 119856431841296) (lf 4094009387)))) (node (node (node (lf 1138823) (lf 1360112928808026126) (lf 139103322218709) (lf 868376)) (node (lf 1204243) (lf 1414163272303001642) (lf 7852679219) (lf 704558)) (node (lf 8043618171440365453450) (lf 1679561) (lf 3195173) (lf 1876054)) (node (lf 352291) (lf 50033618231379) (lf 3178857) (lf 352291))) (node (node (lf 13745036271623) (lf 97318323159184) (lf 12986944727638820388896) (lf 10469810204)) (node (lf 46731190542357) (lf 33539064504349) (lf 16980549845) (lf 12214640694)) (node (lf 8117414157133615890572) (lf 7047159881) (lf 3326259) (lf 1876074)) (node (lf 1026919682631073954) (lf 5973401683) (lf 3539313) (lf 1026919682631073954))) (node (node (lf 1155085) (lf 3825639475) (lf 958565) (lf 10604027934)) (node (lf 100065692762246) (lf 139100906021021) (lf 1711436585662906428) (lf 133053390143546)) (node (lf 35736342749213) (lf 1679437) (lf 3195205) (lf 35736342749213)) (node (lf 15637815465) (lf 123159866671304) (lf 3383707) (lf 15637815465))) (node (node (lf 43433863536647) (lf 3825655831) (lf 1630362445917470762) (lf 1335382)) (node (lf 102815008792731) (lf 1441187618644951072) (lf 3293453) (lf 868419)) (node (lf 53330676293657) (lf 1504245711217672206) (lf 3391835) (lf 53330676293657)) (node (lf 7315365933) (lf 68725718605901) (lf 133050571571216) (lf 7315365933)))) (node (node (node (lf 1335435) (lf 35737416622121) (lf 139103322218653) (lf 86871887822876)) (node (lf 5570256915) (lf 103916399648923) (lf 134156727894226) (lf 1876014)) (node (lf 51131384569869) (lf 1876173) (lf 3326245) (lf 16912449622)) (node (lf 1400995) (lf 133055135768722) (lf 3359083) (lf 1400995))) (node (node (lf 1812062219) (lf 92487031301390908245950482) (lf 123709622460577) (lf 138548935098396)) (node (lf 17044108140563) (lf 68723839311925) (lf 942135) (lf 133053121708086)) (node (lf 1288047087694594070) (lf 15638143177) (lf 3473723) (lf 16242221170)) (node (lf 10846928731713944436742) (lf 5839151127) (lf 3211639) (lf 10846928731713944436742))) (node (node (lf 95118293049483) (lf 3825639445) (lf 2007269) (lf 133051511095326)) (node (lf 32437673631771) (lf 139101174472877) (lf 139104597278908) (lf 12885606464)) (node (lf 53328528793625) (lf 14027432139) (lf 3162443) (lf 53328528793625)) (node (lf 32438747488267) (lf 1558296054712582170) (lf 10939924496) (lf 32438747488267))) (node (node (lf 87420906365063) (lf 11437233557518980268054) (lf 68727060930667) (lf 1335402)) (node (lf 102814874558603) (lf 106115489988768) (lf 3522833) (lf 704590)) (node (lf 123705863954589) (lf 53331750412361) (lf 3244381) (lf 123705863954589)) (node (lf 11611234445) (lf 68725987057693) (lf 1335320) (lf 11611234445)))) (node (node (node (lf 4764852231) (lf 62126769446959) (lf 9298154428528259072156) (lf 100066027552796)) (node (lf 10403111059) (lf 103366643826842) (lf 2007157) (lf 16912449582)) (node (lf 88521223397525) (lf 47834058006599) (lf 3162411) (lf 14630649946)) (node (lf 10773348927599370633250) (lf 7852433429) (lf 3539307) (lf 10773348927599370633250))) (node (node (lf 9597722763) (lf 133603213615283) (lf 123709555343520) (lf 100066161770526)) (node (lf 47832447000599) (lf 106115557187765) (lf 16376463576) (lf 12482887738)) (node (lf 88521357615255) (lf 58829174317131) (lf 3350935) (lf 16241279082)) (node (lf 3288670247) (lf 53332287348821) (lf 3187075) (lf 3288670247))) (node (node (lf 25840603766799) (lf 16443154611) (lf 1859751) (lf 12214255651)) (node (lf 50031738724379) (lf 9298023808194401697948) (lf 3187075) (lf 12885770304)) (node (lf 18143888220177) (lf 15906513101) (lf 3359055) (lf 18143888220177)) (node (lf 90068884532266470469812234) (lf 120960977617050) (lf 105562780467216) (lf 90068884532266470469812234))) (node (node (lf 82209907429036952849072140) (lf 12282282134) (lf 139104127393965) (lf 16241680498)) (node (lf 120407194820755) (lf 680003) (lf 3490077) (lf 1876046)) (node (lf 106113677893777) (lf 62127843434513) (lf 3473761) (lf 106113677893777)) (node (lf 12684992653) (lf 123709890977997) (lf 12885426200) (lf 12684992653))))) (node (node (node (node (lf 155655) (lf 11142049619144025096206) (lf 139103053766861) (lf 15033171992)) (node (lf 7674566190327676371080) (lf 35737953443865) (lf 1657386792259289136) (lf 12885426222)) (node (lf 120409073868939) (lf 630857) (lf 3490079) (lf 14630469718)) (node (lf 1008894837821505680) (lf 123709085524113) (lf 3195235) (lf 1008894837821505680))) (node (node (lf 11208417415) (lf 106114751766673) (lf 1585320401323098144) (lf 10469687324)) (node (lf 14161436819) (lf 35738222026797) (lf 16443662517) (lf 12214517814)) (node (lf 8117288054694580748428) (lf 5973286983) (lf 3506479) (lf 15033303136)) (node (lf 1482921) (lf 16443449557) (lf 3457393) (lf 1482921))) (node (node (lf 11476885643) (lf 6863008549520194945170) (lf 827491) (lf 10603905054)) (node (lf 100615985488019) (lf 139100906021045) (lf 2072701) (lf 15369453626)) (node (lf 1318945) (lf 99740291233316286277107722) (lf 3522881) (lf 1318945)) (node (lf 7046897705) (lf 53332287234073) (lf 3473789) (lf 7046897705))) (node (node (lf 43433863536651) (lf 1499191) (lf 1908905) (lf 1335363)) (node (lf 50031738740763) (lf 1441187618913452080) (lf 3482023) (lf 704579)) (node (lf 53330676293661) (lf 1504246261309063238) (lf 3293521) (lf 53330676293661)) (node (lf 4094042157) (lf 68725987057755) (lf 123154966773776) (lf 4094042157)))) (node (node (node (lf 1204359) (lf 1450033) (lf 123709890928797) (lf 917528)) (node (lf 1812127763) (lf 1414163272303001626) (lf 64329148555315) (lf 14630469678)) (node (lf 1286173) (lf 1745097) (lf 3227941) (lf 868438)) (node (lf 417827) (lf 133605361361107) (lf 3211625) (lf 417827))) (node (node (lf 40133852274697) (lf 105564995944592) (lf 123709890961617) (lf 10469851164)) (node (lf 116558702747794) (lf 68723570860085) (lf 16980549813) (lf 15369420854)) (node (lf 1302559) (lf 14564270279) (lf 3522871) (lf 917605)) (node (lf 1368103) (lf 5973401671) (lf 3277173) (lf 1368103))) (node (node (lf 9887797121270329483274) (lf 4094074931) (lf 1876195) (lf 15369224222)) (node (lf 84628054252200188107210772) (lf 106115557138589) (lf 1711436585126035516) (lf 138550948364346)) (node (lf 53328528793629) (lf 6241787981) (lf 3227973) (lf 53328528793629)) (node (lf 15637749897) (lf 1794139) (lf 9663873040) (lf 15637749897))) (node (node (lf 43433863667727) (lf 3691405351) (lf 1630362445917274154) (lf 14630469667)) (node (lf 120407194837147) (lf 106115557105825) (lf 3293455) (lf 917571)) (node (lf 53330676293649) (lf 1712209) (lf 3473755) (lf 53330676293649)) (node (lf 7315234829) (lf 68725718605853) (lf 138548129792016) (lf 7315234829)))) (node (node (node (lf 1335443) (lf 26941189333009) (lf 139103053717661) (lf 10469269532)) (node (lf 5570453523) (lf 103916399583387) (lf 134156727894194) (lf 868398)) (node (lf 85835946946058649289785356) (lf 1876181) (lf 3162407) (lf 123159932829786)) (node (lf 1466531) (lf 6241853525) (lf 3391851) (lf 1466531))) (node (node (lf 2885804043) (lf 102816619602099) (lf 123709823844560) (lf 10603487262)) (node (lf 17044108140551) (lf 68723839311917) (lf 712759) (lf 138550679928886)) (node (lf 1288047087694594062) (lf 15638012041) (lf 3506491) (lf 16912449637)) (node (lf 100616656707719) (lf 5839052823) (lf 3252619) (lf 100616656707719))) (node (node (lf 112711552966797) (lf 7852204085) (lf 1908963) (lf 138549069316126)) (node (lf 50029859676187) (lf 139101174472861) (lf 139104060407996) (lf 119859653066816)) (node (lf 35736342749201) (lf 14832738507) (lf 3195211) (lf 35736342749201)) (node (lf 58827831894059) (lf 1558295504352788506) (lf 9664053264) (lf 58827831894059))) (node (node (lf 79174434898054) (lf 100617327796375) (lf 62129722712141) (lf 917539)) (node (lf 120407060603019) (lf 12953452704) (lf 3424537) (lf 14630469710)) (node (lf 106113677910161) (lf 62127843434569) (lf 3318163) (lf 106113677910161)) (node (lf 15906218155) (lf 68725718556701) (lf 376856) (lf 15906218155)))) (node (node (node (lf 2617434119) (lf 62125695688721) (lf 9298167940976408625308) (lf 102265050841116)) (node (lf 12013723795) (lf 103366643761306) (lf 68727329415253) (lf 102266795671606)) (node (lf 103914654638235) (lf 47834057990151) (lf 3244331) (lf 133055537627226)) (node (lf 1384611) (lf 14564368595) (lf 3342701) (lf 1384611))) (node (node (lf 10403029131) (lf 102816619585683) (lf 1013430876934635680) (lf 102265185058846)) (node (lf 47830836371475) (lf 106115557187757) (lf 1999080) (lf 12482953274)) (node (lf 87971601793174) (lf 58829979639883) (lf 3375425) (lf 16912449642)) (node (lf 3825541159) (lf 48934106603545) (lf 3219847) (lf 3825541159))) (node (node (lf 43432789811215) (lf 12685058197) (lf 127558517047462) (lf 12215148598)) (node (lf 32437673615379) (lf 9298023808194401632412) (lf 3195139) (lf 12885819456)) (node (lf 35736342732825) (lf 14027432077) (lf 3408207) (lf 35736342732825)) (node (lf 102815948431499) (lf 120960977551514) (lf 9664225296) (lf 102815948431499))) (node (node (lf 82209907429036952849072136) (lf 100617260679318) (lf 130307430383788) (lf 16912449571)) (node (lf 102815008776331) (lf 811075) (lf 3359007) (lf 868430)) (node (lf 123705863938193) (lf 62128917192777) (lf 3490145) (lf 123705863938193)) (node (lf 15906349229) (lf 139103322218715) (lf 548888) (lf 15906349229))))) (node (node (node (node (lf 548871) (lf 1360113478899417102) (lf 121510733389981) (lf 827416)) (node (lf 7674638247921714299016) (lf 1531963) (lf 1990771) (lf 548910)) (node (lf 6862900449933387776138) (lf 696393) (lf 3522847) (lf 15033172054)) (node (lf 1008911880453062800) (lf 114912656949392) (lf 3309923) (lf 1008911880453062800))) (node (node (lf 13355901063) (lf 106114751733905) (lf 1585320401323032608) (lf 119857237147676)) (node (lf 15944596496403) (lf 35738222026781) (lf 139104664576213) (lf 119858981978166)) (node (lf 8117414157133615939724) (lf 5973352521) (lf 3522863) (lf 133055940280416)) (node (lf 1482925) (lf 16443482325) (lf 3482023) (lf 1482925))) (node (node (lf 13624369291) (lf 8929061900174174208146) (lf 860261) (lf 119857371365406)) (node (lf 100615985488007) (lf 103916399599773) (lf 1711436585663037532) (lf 12483117114)) (node (lf 18144022470681) (lf 120410282221707) (lf 3547567) (lf 18144022470681)) (node (lf 11879653543) (lf 15101272277) (lf 3506557) (lf 11879653543))) (node (node (lf 25840603750407) (lf 3825655859) (lf 59930564976683) (lf 1335374)) (node (lf 87421711769747) (lf 1441187618913452064) (lf 3514795) (lf 14630469699)) (node (lf 35736342700049) (lf 1504246261309063182) (lf 3424599) (lf 35736342700049)) (node (lf 3288702989) (lf 53332555816989) (lf 9664544784) (lf 3288702989)))) (node (node (node (lf 1335431) (lf 35737416622125) (lf 139103322218701) (lf 16241279000)) (node (lf 3422740499) (lf 1414163272302936090) (lf 134706483716275) (lf 15033172014)) (node (lf 51129237069837) (lf 1876169) (lf 3260709) (lf 917590)) (node (lf 811043) (lf 133605361344659) (lf 3309929) (lf 811043))) (node (node (lf 109962438189190) (lf 105564995911824) (lf 123709890961569) (lf 10469900316)) (node (lf 116560313360530) (lf 68723570860077) (lf 9298262528114529304756) (lf 12214681654)) (node (lf 17044242358287) (lf 14564335817) (lf 3359035) (lf 1876080)) (node (lf 30239724216359) (lf 5973401623) (lf 3309941) (lf 30239724216359))) (node (node (lf 9887797121271134789642) (lf 7852171315) (lf 1908965) (lf 10604068894)) (node (lf 84628054252200188107210760) (lf 139101174472885) (lf 139104597410012) (lf 12885450816)) (node (lf 18144022437905) (lf 7315529805) (lf 3293509) (lf 18144022437905)) (node (lf 1400875) (lf 1558296054712647754) (lf 85771570872336) (lf 1400875))) (node (node (lf 81605370651179753903570950) (lf 3691405335) (lf 1630361895557480490) (lf 15033720928)) (node (lf 102814874558611) (lf 12953551024) (lf 3457297) (lf 16241279043)) (node (lf 88521357631633) (lf 53331750412365) (lf 3490139) (lf 88521357631633)) (node (lf 11879686315) (lf 68725987057749) (lf 10469212184) (lf 11879686315)))) (node (node (node (lf 89070240874630) (lf 62125695688745) (lf 139103053652125) (lf 10940022812)) (node (lf 10134659219) (lf 846779546229620890) (lf 134156727763122) (lf 917550)) (node (lf 85837127663781805736280084) (lf 125358554317000) (lf 3211559) (lf 14630559834)) (node (lf 1859747) (lf 5973385237) (lf 3457387) (lf 1859747))) (node (node (lf 5033287691) (lf 100617462112403) (lf 123709823844512) (lf 10940039198)) (node (lf 30238650343447) (lf 68723839311901) (lf 205616325509174) (lf 105565599039546)) (node (lf 1288047087694561294) (lf 8560262142083443769480) (lf 3522875) (lf 16913309820)) (node (lf 12282306727) (lf 12617969311018801217558) (lf 3342711) (lf 12282306727))) (node (node (lf 1171471) (lf 7852236853) (lf 15638225063) (lf 376867)) (node (lf 32437539397651) (lf 139100905971869) (lf 1139544861982818492) (lf 123158187999296)) (node (lf 53328528793617) (lf 15906480331) (lf 3244363) (lf 53328528793617)) (node (lf 58827831861259) (lf 120410684874907) (lf 100065222246416) (lf 58827831861259))) (node (node (lf 1187857) (lf 12282380454) (lf 68726792478765) (lf 1335408)) (node (lf 120409073885339) (lf 581699) (lf 3375389) (lf 15033172046)) (node (lf 123705863954577) (lf 62128917192783) (lf 3375457) (lf 123705863954577)) (node (lf 12685025453) (lf 105180088500219139439820828) (lf 12214255640) (lf 12685025453)))) (node (node (node (lf 10134560903) (lf 62126769446957) (lf 1843297) (lf 105563585773596)) (node (lf 14161207443) (lf 102816283967642) (lf 13724904574675183108148) (lf 105565330604086)) (node (lf 121506840682651) (lf 13423403142) (lf 3359023) (lf 138553095848026)) (node (lf 1417379) (lf 14832804051) (lf 3285391) (lf 1417379))) (node (node (lf 11476770955) (lf 133603213631667) (lf 1859683) (lf 105563719991326)) (node (lf 30238650327047) (lf 106115557187741) (lf 1999064) (lf 119859250413626)) (node (lf 87971601793166) (lf 58829174300683) (lf 3408193) (lf 16241279088)) (node (lf 7046766631) (lf 53332287348809) (lf 3375485) (lf 7046766631))) (node (node (lf 43433863553039) (lf 16443220149) (lf 1908841) (lf 12482723875)) (node (lf 50029859659795) (lf 9298010295745849426076) (lf 3293443) (lf 133053792796736)) (node (lf 53328528777241) (lf 15906611405) (lf 3457359) (lf 53328528777241)) (node (lf 94569476931722) (lf 120410617757850) (lf 9664315408) (lf 94569476931722))) (node (node (lf 82209907429036952849055752) (lf 35737953558569) (lf 1657386792527921232) (lf 16912769148)) (node (lf 120407194820747) (lf 598083) (lf 3408159) (lf 917582)) (node (lf 123708011454621) (lf 62128917192721) (lf 3514795) (lf 123708011454621)) (node (lf 15906218125) (lf 123709890977949) (lf 639000) (lf 15906218125))))) (node (node (node (node (lf 9518817198302440800262) (lf 1360113478899384334) (lf 139103053766813) (lf 1875992)) (node (lf 7674638256168252850316) (lf 33539064487963) (lf 7852679267) (lf 639022)) (node (lf 8043492070650799079562) (lf 11953940565911115726914) (lf 3178789) (lf 827478)) (node (lf 319523) (lf 1728595) (lf 3342691) (lf 319523))) (node (node (lf 1122313) (lf 105564995944616) (lf 1585320401054597152) (lf 123155772080156)) (node (lf 29139004497941) (lf 68723839311931) (lf 139104664576181) (lf 123157516910646)) (node (lf 8117414155484147122316) (lf 7047094345) (lf 3162419) (lf 138553498501216)) (node (lf 1876141) (lf 14832803989) (lf 3506545) (lf 1876141))) (node (node (lf 13624500363) (lf 1482805) (lf 893029) (lf 123155906297886)) (node (lf 86871553228934) (lf 139100906021037) (lf 1711436585663037500) (lf 12483166266)) (node (lf 18144022470673) (lf 13691871370) (lf 3178821) (lf 18144022470673)) (node (lf 11879653513) (lf 15101272265) (lf 3539325) (lf 11879653513))) (node (node (lf 43432789794823) (lf 3825655847) (lf 1630362445917470794) (lf 704547)) (node (lf 87421711769739) (lf 1441187618913386528) (lf 3547567) (lf 15033172035)) (node (lf 53328528744465) (lf 1504246261309030414) (lf 3359067) (lf 53328528744465)) (node (lf 7315267629) (lf 68725718605909) (lf 9664593936) (lf 7315267629)))) (node (node (node (lf 1204363) (lf 62125695688749) (lf 123709890863261) (lf 16912449560)) (node (lf 3422773267) (lf 1414162721943142426) (lf 134706483585203) (lf 827438)) (node (lf 51131384602653) (lf 1745101) (lf 3309861) (lf 16241279062)) (node (lf 1368227) (lf 119860996235410) (lf 3342697) (lf 1368227))) (node (node (lf 1138699) (lf 1466419) (lf 123709890896033) (lf 133051376877596)) (node (lf 1237015) (lf 68723570860061) (lf 942167) (lf 12214730806)) (node (lf 10551681742394114621454) (lf 15638077641) (lf 3391803) (lf 16241279077)) (node (lf 30239724199943) (lf 5839151175) (lf 3342709) (lf 30239724199943))) (node (node (lf 86321394720907) (lf 4094107701) (lf 1941733) (lf 10604118046)) (node (lf 1269787) (lf 106115557073053) (lf 139104597409980) (lf 12885540928)) (node (lf 35736342749209) (lf 5436448781) (lf 3342661) (lf 35736342749209)) (node (lf 58827831877675) (lf 1558296054712647706) (lf 86871082516496) (lf 58827831877675))) (node (node (lf 87420906365067) (lf 3691307031) (lf 1941613) (lf 1335397)) (node (lf 120407060603027) (lf 12953551008) (lf 3490065) (lf 16912449603)) (node (lf 106113677910173) (lf 62127843434573) (lf 3539291) (lf 106113677910173)) (node (lf 12684992683) (lf 68725987057741) (lf 10603446296) (lf 12684992683)))) (node (node (node (lf 2617368583) (lf 35737416622097) (lf 8265136760400524181660) (lf 10469359644)) (node (lf 10403094675) (lf 103366643826858) (lf 133605831098546) (lf 16241279022)) (node (lf 85837127663781805736280076) (lf 1630279) (lf 3309863) (lf 14630600794)) (node (lf 368681) (lf 7852499029) (lf 3506539) (lf 368681))) (node (node (lf 2885902347) (lf 133602945179827) (lf 123709823778976) (lf 10603577374)) (node (lf 47830836387863) (lf 95509714830349899516968988) (lf 16443580633) (lf 12482797626)) (node (lf 1288046537603203086) (lf 1663051) (lf 3277117) (lf 917610)) (node (lf 12282290311) (lf 1777753) (lf 3449251) (lf 12282290311))) (node (node (lf 43431850270727) (lf 12685058227) (lf 1908903) (lf 1335342)) (node (lf 32437539397643) (lf 139100905906333) (lf 3162371) (lf 15369502784)) (node (lf 53330676293663) (lf 14832771277) (lf 3342667) (lf 53330676293663)) (node (lf 90067113590792198824411146) (lf 120960977617098) (lf 102264245534736) (lf 90067113590792198824411146))) (node (node (lf 44532435656719) (lf 12282380438) (lf 110016824868412175078228012) (lf 16241279011)) (node (lf 102815008776339) (lf 614467) (lf 3391773) (lf 827470)) (node (lf 123708011454623) (lf 53331750412305) (lf 3408225) (lf 123708011454623)) (node (lf 15906250925) (lf 123709890978005) (lf 12482723864) (lf 15906250925)))) (node (node (node (lf 10134610055) (lf 62126769446953) (lf 53332555800657) (lf 10469531676)) (node (lf 12013756563) (lf 1548349) (lf 16980549875) (lf 12214362166)) (node (lf 121508719763613) (lf 1646665) (lf 3408175) (lf 15033213024)) (node (lf 1482915) (lf 16443416787) (lf 3375473) (lf 1482915))) (node (node (lf 10403045515) (lf 133602945163411) (lf 13060808269526108487714) (lf 10603749406)) (node (lf 47830836371463) (lf 139101174472891) (lf 16376463576) (lf 123157785346106)) (node (lf 87971601760398) (lf 58829979607051) (lf 3473729) (lf 16912449648)) (node (lf 3825606697) (lf 53332287348761) (lf 3391869) (lf 3825606697))) (node (node (lf 25840603750411) (lf 16443154581) (lf 1621353596925313064) (lf 12483584058)) (node (lf 32437673615371) (lf 9298023808193998979228) (lf 3326211) (lf 138551351017536)) (node (lf 35736342732817) (lf 44535523139655) (lf 3490127) (lf 35736342732817)) (node (lf 1417261) (lf 1810525) (lf 9664380944) (lf 1417261))) (node (node (lf 114910844559503) (lf 35737953558553) (lf 1657386792527921200) (lf 12214255662)) (node (lf 120409073901723) (lf 630851) (lf 3440927) (lf 16241279054)) (node (lf 123708011454609) (lf 101553310987325458780586000) (lf 3539297) (lf 123708011454609)) (node (lf 8707709976289488486540) (lf 139103053766869) (lf 704536) (lf 8707709976289488486540))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0e2f1821b0d19 0x1a0a23bc44708ed 0x17623a2c21b0442 0x1d1e3a285d30432) (w 0xc523a4c37506c5 0x172427d474b865a 0x4c43a6c53b09f7 0x1d462e4853a8e9f)) (q (w 0x150a3a9c0e30261 0x13942a0454389ce 0x1afa3aac50305d2 0x172428e475781c6) (w 0x1d6e0ab84268eb3 0x4d43aec4fb0ae9 0x14b62e4852c8ebf 0x1d2a28ec7510a39))) (q (q (w 0x17242cf476186a2 0x141627385048ec7 0x167a277c57d09dd 0x86417447658eb2) (w 0x1c641f2862c8ecf 0x14842d285008ed3 0x1db6152862c8ed7 0x4ca3b7c0b70c01)) (q (w 0x1dce0ab877181c6 0x18ec3bac1d30409 0x90400a47778c6e 0x16e429342418326) (w 0x149e0cc82310a0e 0x4ca3bcc2a705c5 0x2d409a477b8ed6 0x14b429d477d82a2)))) (q (q (q (w 0x1e060bb813e8eff 0x1b4c36a83fb0dbd 0x138c29082068f07 0x1e1e09a85010f0b) (w 0x10d421b839b0ec1 0x152a3b0c3db07b2 0xfd418385710b66 0x15c624f849487eb)) (q (w 0x1d36173874d0269 0x1e262df85c10aed 0x15ea3c5c6690029 0x1e3e2a0878d8afa) (w 0x16942ae4791884a 0x157e2be855e8abb 0x1d7421247938a46 0x16fc2e0853c8f2b))) (q (q (w 0x1e662e485668f2f 0x1394299479b8aea 0x1e7e2e0852e8f3b 0x1e742b647a189fa) (w 0x1e8e3cc85bc8f3b 0x523d2c67d0029 0x19b400a46618cc2 0x197e32f80148cdb)) (q (w 0xbbc17981f505b9 0xc1c270854e8f4f 0x102418a47a98a22 0x7dc17847ab881a) (w 0xb9a3d6c2d109a6 0x138c29047af8f1e 0x1ec63c2853e8a43 0x15923d9c22f0515))))) (q (q (q (q (w 0x139c2d445658b6e 0x12cc34e47b58906 0x12cc32147b78da2 0x196c00a47b98c72) (w 0x1eee27385248cb7 0xc523dec4b30d65 0x17042df44038806 0x139627285028b7f)) (q (w 0x140e38486690351 0x133a334c547060d 0x6a23dfc44f08a2 0x144233ec7350cfa) (w 0x153c270c19909c2 0x12f2128c30704a2 0x7b414b4511893e 0xa7239ac2bb05da))) (q (q (w 0x1f0607d813d0082 0x1b723e1c7590ae9 0x1c923e2c6d1095e 0x1a9a3e3c705095e) (w 0x127c24947c98966 0x1f363d882e68f97 0x15d43e7c5c90ab1 0x15a23e9c3670fa3)) (q (w 0x127c25c47d58b82 0x1f662ae85008faf 0x9d23edc13506ce 0xa9431847dd84ae) (w 0xa9436447df854e 0xad434c47e18c5e 0x1d5409a47e38c2e 0x195e32b80148eab)))) (q (q (q (w 0xa5a332c6650029 0x12ea3f2c2b90466 0x168a3f3c44d08a2 0xfac38947e989c6) (w 0x16423f5c6270e4e 0x74c14645c98b92 0x1ec417447ed855e 0x11fc3b185908fdf)) (q (w 0xd4c1a3459188d2 0x16f23f8c3d907ba 0x5a42ff47f38b92 0x1fde2dc84d68feb) (w 0x1fe60cc80070a0e 0xb9a3fdc27f0bfd 0x1a3fec2050a3a 0x168226bc4d909ae))) (q (q (w 0x126426344d98b7e 0x20062e0851e8fff 0x1dfc146452f8a5e 0x201616e82ec9007) (w 0x14d2403c0ff07b1 0x14b42de44e789ce 0x15663b185588a6b 0x138e2d184e30a7d)) (q (w 0x4ea1ffc3ff0805 0x16942ca4403813a 0x11aa2d1c5310b2b 0x168c146476383a6) (w 0x17042c945a388d6 0x202e1cf83909013 0x164a3b2c7650409 0x16e42a845939002)))))) (q (q (q (q (q (w 0x154618383410a8e 0x179a400c1770275 0x864406c695042e 0x20363a3880c901f) (w 0x1202408c4710995 0xfe418a481388e2 0x205e157861c902b 0x10da40cc3a30629)) (q (w 0xf1c18a481b82e2 0x207e0e986b4903b 0x8aa410c3f71029 0x12e2115c22d0342) (w 0x724260422d8932 0x14963da85249047 0xbca2f8c5f10029 0x1ed60d181a50452))) (q (q (w 0x21c112802d0105 0x1fdc2a3482580de 0xa43fbc307000e 0x33405480a50056) (w 0xbba054c1590196 0x1062065c24304ae 0x52066c2bf057a 0x1bc09e419b8336)) (q (w 0x20a611e827a904f 0x20ae21c83570869 0x20b609e80990f01 0xa6a417c23d0539) (w 0x1ea40cc48318576 0xbcc0fa82ee8f53 0x10dc19684349067 0x20cc0e48228906b)))) (q (q (q (w 0x188a41bc2f30976 0x17ca41cc70301b2 0x4f241dc67f04fe 0xc7241ec06f02ea) (w 0x1ebc211431d8656 0x1ebe1be84268657 0x9da41fc57d0b4d 0xe942484841847a)) (q (w 0x21161fd84d09087 0x211e33f80590ba9 0xd4e1ee835307b1 0x125a424c0b70261) (w 0x8d413b484b847a 0x21362e084fc846b 0x213e0bf8381086d 0x2124428c7a10519))) (q (q (w 0x7ec266485381a2 0xf5c022834690ab 0xad4172404587b2 0x216607f829890af) (w 0x15a242dc47108cd 0xf1440e4569909a 0xcec06983d0903b 0x96412e8296909b)) (q (w 0x217e3ae842690bb 0x34409848618266 0x172c0a385ec90c7 0x21961f183d0828f) (w 0x219e1e7879b0845 0x124a2bdc83f0af5 0x3ac09e483f847a 0x109c3e8836290d3))))) (q (q (q (q (w 0xd943ec813490d7 0x21be14f829a90db 0xbca438c85f0261 0xb4c1774873844a) (w 0x21de164861690eb 0x17ca2a7c54f060d 0xfac30b4879877e 0x1d763ae813090f7)) (q (w 0xa2a295c5450a55 0x15ec210487d855e 0xedc260487f88fa 0x220e1ba84809103) (w 0x151a442c3b70845 0x151e18385810b72 0x1302443c09d04ed 0x12cc33f488988c6))) (q (q (w 0x128c11b84929117 0x223e1cd84bc911b 0xe3a2a5c54b060d 0xa62448c4930146) (w 0x127c266489384ba 0x225e071828e912b 0x22660bb87e30d05 0x226e2198439081e)) (q (w 0xd5c21a81711131 0x5ec2e948999136 0x226e1b58379086e 0x227625182370929) (w 0x20aa2a6c54d060d 0x1f44212489f82ee 0x55402d83651143 0x21dc34048a386ee)))) (q (q (q (w 0x109a43bc0e301a6 0x15f42b647d38fa6 0x229608183dc8adb 0x159e17287510acd) (w 0x12943a8c4090999 0x10dc1d08438914f 0x22ae3d584cc9153 0x22b6341817f0ba5)) (q (w 0x9d2457c05b0265 0x912458c2770046 0x114425642458326 0x11060ca8440895b) (w 0x90a0eec19103b9 0x113c23d42438326 0x11ee170880c889f 0xd021a1c2f70685))) (q (q (w 0x6240ec434185ee 0x117e222845e83b3 0x8c224ec4490939 0x6240eb42318316) (w 0x6c60c381b083af 0x32a0c6c18d087d 0x62c29340cb8326 0x137626e8006887f)) (q (w 0x1a26fc4df000d 0x141c0cc400789b6 0x141e284819889b7 0x662284c50b0331) (w 0x143c0cc450b8a1a 0xc1e2a483068333 0x12d2286c5b10969 0x170427b44b58b6a))))))) (q (q (q (q (q (q (w 0x13ce2db84f289ef 0x13e2276c5a509d9 0x151427844f98afa 0x143e2dc858089e3) (w 0x1462289c5b90a25 0x16ec2c145198b72 0x15162dd85528a4f 0x141a003c5bb000d)) (q (w 0x16ec18345078b76 0x14262d98508860f 0x142a2a4c5b30a95 0x15cc274450b8b3a) (w 0x13ae2b984ea89d3 0x13722a5c5730ac5 0x15cc2a644dd8ae6 0x14a629c85288a9b))) (q (q (w 0x5226fc53909bd 0x67c00a418f831e 0x6560ca8014833f 0x520c8c1910029) (w 0x67400a41938326 0x14e63318014833b 0x522a9c66f0029 0x19e400a45638c6a)) (q (w 0x15f633a80148ae7 0x522c0c6150029 0x174400a45838ce2 0x3600681a8802b) (w 0x6a2008c0110351 0xbec0c640138026 0x112c220418d8886 0x11060a288528353)))) (q (q (q (w 0xa2a2cec7d50ab5 0x36443e45a58f3e 0x4400681928b63 0x16d615282e48b67) (w 0x7722dbc01f0191 0x7bc0ee45b98086 0x170614e85bb8532 0x12022e8c00f0142)) (q (w 0xa9c30ac2e709c6 0x198e0d582788c6b 0x1a1a337c34507b5 0x5ec2e9867180b6) (w 0x2dc09a88630c2e 0x169427e46758286 0x19e61ce88428b4b 0x2036249839f092d))) (q (q (w 0xda4421c7d90265 0x21f62b483d290a7 0x22ce26881fb089d 0x1fcc42d47518ea2) (w 0x2fc05d84de916b 0xacc27040bb826a 0x132c3d183d0817f 0x1e8e15783eb01b2)) (q (w 0x22de06280c30329 0x22e615384e305cd 0x1a4418a84a10979 0x22f61f5884c9177) (w 0x22ee348881d1175 0x22fe1bc87e90901 0x132c2e987470b86 0x130c44f889902ea))))) (q (q (q (q (w 0x5c443d85c39056 0xad4456487b9056 0x16f409984cb00b6 0x21342b787990a0a) (w 0x11c42e1863701a6 0x185c1ef882b0286 0x1d122e1c695081e 0x22f4240861702fa)) (q (w 0x156c3e787d50b3e 0x21ec31b805b06ca 0xe042e9869508e2 0x20ac2e1843306d6) (w 0x1a1c34988bb0676 0x21ee04e838e8b87 0x2b244cc43d10b5 0x48c092809504b6))) (q (q (w 0x137c2c340958276 0x184058825b831a 0x4cc098885b00ce 0x15bc2b585050b2a) (w 0xfac069884d028a 0x5ec21b484d8676 0x21b244fc40f0702 0x227c2e9805b029a)) (q (w 0x213430b840f1136 0x1a142f98689016e 0xcec34a84850caa 0x8f4445484d8d26) (w 0x222e02081dc90db 0x4f414c829d0576 0x125c2ca8898915b 0x3dc1e8838f0ad6)))) (q (q (q (w 0xf2c43688ad019e 0x11c43d1868107d6 0x20ba436c6890d26 0x11ac41d80cf039a) (w 0x1e642e4885707a2 0x132c2e385bd0a86 0x21b434182b502b6 0xfac187842d0be6)) (q (w 0x1a4c23887a30d02 0xad40ad86149077 0xdac1c086830e8e 0x11c4187843710da) (w 0xde430a486d8d26 0x174c3a382b51133 0x50c0bb81750d06 0x20ec43685f2915b))) (q (q (w 0x22b434a85c31176 0x1a4c19d869508e2 0x170e45d884d0c6e 0x126424084d9098d) (w 0xa7c17988370416 0x1ed63da80ad0252 0x1a0c3a381650c69 0x3a407286810f6a)) (q (w 0x5c434a85f3012a 0x227c21b835b0ba6 0x185c207889b02e2 0xc3c42686370b86) (w 0x1a4c34a84711176 0xe3c24845c38d0e 0x3432b47b58026 0x125241dc0110026)))))) (q (q (q (q (q (w 0x118c3da484d870e 0x127c16684bb08a6 0x44c052843e8f6b 0xcfc0eb804b0516) (w 0x185c0c6846708d2 0x5ec287851909d2 0x87414084db0332 0x12cc0df87470e8a)) (q (w 0x202429d82e705ca 0x13f427d84f70f3e 0x1a3c05b88770262 0x1a0c0a1829f0caa) (w 0x12041bc86868097 0x1d1c173853f0fd2 0x12c31b81750ba6 0x50c2f987b50d06))) (q (q (w 0x11e414f8695086e 0x2254268846f06b2 0x12143488689093e 0x1a4c1e58349061e) (w 0x22ec2e18699081a 0xde442183648097 0x44e0a680a580b6 0x8fc0ebc0c304ed)) (q (w 0x9d40db8656867f 0x1d1611e81030b87 0x1a023dac2bf09a5 0xb9430b82a701ea) (w 0x3ac31b484390ae 0x123c0e2827490db 0xbcc41988370452 0x115c2478274906f)))) (q (q (q (w 0x20dc21884c1097a 0xd441eb84b30cfe 0x1ffa218c3f9109e 0x117417684bb053e) (w 0x11c4240847d0416 0x1fa4343869506f2 0x4d427e85010b7e 0x18dc2f980b70ce2)) (q (w 0x10c421b814302ee 0x1a4c1fc884f0ba6 0x212443687e28863 0x17cc067816505ce) (w 0x12042d485430a0a 0xf6c34a847b08e2 0xdac1c083510ba6 0xd4634c83f90d26))) (q (q (w 0x131c0e783970f51 0xc64153828d0996 0x1a3c3a286870d02 0xa0c06786550d0a) (w 0x14ec1da88430502 0x13ec3cf85bf0aca 0x2dc42484fd09fe 0x22b434341cf819e)) (q (w 0x73a338c1710c2e 0xf5c1ed8387071a 0x131c24c8490839f 0x5ec42d87e3087a) (w 0x13f42e988090b7e 0xd4c0678849014a 0xd4e34c84710286 0x16ee11e85bb105d))))) (q (q (q (q (w 0x131c28783970cd1 0x63418c82a70996 0x16fc2b2885b076a 0x19d427e84ff1012) (w 0x11c41a486850d1e 0x16ec3404675816e 0xd4c1c383d50cea 0x73c19b83450d0e)) (q (w 0x12cc33f86710c6e 0x1a4c242869508e2 0x10dc0a186990692 0x17cc1fc8433076e) (w 0x1a64218868306a2 0x4142318010839f 0xb3415f81770976 0xd7c1bf41058236))) (q (q (w 0x11f40c6832108ce 0x136c22e854b0a1e 0xa0c10e84bb0332 0xed417282e70502) (w 0x20242b287e90a76 0x13fc28084fb00ea 0x2dc424818109fa 0x9e2190c1430256)) (q (w 0x3f409c8657036e 0x12cc33f83210c6e 0xedc2f981050d06 0x46c1c3838d019e) (w 0xf6c21b8433053e 0x11e4268869507ae 0x127c237835506b2 0xfe434481cf112a)))) (q (q (q (w 0x1a3c348804b0d16 0x1a4c242841d0caa 0xbc2025c8bb0692 0x1a22082c20b053e) (w 0xf3a08dc697095e 0x15641b141cf8ad2 0xb24268432188fa 0x1334237847c86a3)) (q (w 0xd7e038813e86a7 0xbcc17781f50451 0xf56238847c86ff 0x12a4218c8b30999) (w 0xcdc06783da8a1f 0x34c1f583ce8a97 0x17ce348883a8b77 0x105620984150629))) (q (q (w 0x1312338c16905c9 0x24412d467588e2 0xf3423380310032 0x17241b1836507a2) (w 0x10842ba87cf0f32 0x8942f940198676 0x1eb417782f3059a 0x58c0b086830ba6)) (q (w 0xd41a140918286 0x163a01ac36706c6 0x1e24211425b89c2 0xafc14d47458992) (w 0x1eb63ca81308f53 0x1f8e1ed80a10721 0x17423ffc09f04ed 0xd1c1ed45d18146)))))))) (q (q (q (q (q (q (q (w 0xe4400780a1068f 0x8f413a40a1808a 0x1f663ec8364906f 0xc520e7c1cf0261) (w 0x12ea200c4050802 0x156424044058932 0x1d1c31a483b86ca 0x18d60b7816d0d06)) (q (w 0xabc21287890995 0xee4210468387e2 0xd5c3a5478987da 0x1f8c1eb474b8742) (w 0x210e15382e48fc7 0xd4a436c2a705cd 0x12ea1a9c45d096e 0x22e424148778956))) (q (q (w 0xb5416b85f29137 0x22ce012831c915b 0x21fa45cc4a30979 0x1a5445dc37508e2) (w 0xa9c2b348c188ba 0xdd423880188acf 0x1a4c1db869507c6 0x46c3428655090a)) (q (w 0x185a00cc68d0d32 0xf7c1f284d1115a 0x1d241d783cc9187 0x10842ba87cf0f32) (w 0x1a5446188c586ea 0x1a2425d88c388c6 0x46c1db8019093e 0x66349833b0d1a)))) (q (q (q (w 0x11c446283ab0641 0xcec22e869506ea 0x1a6434484c107c6 0x11bc26748c58d26) (w 0x1a2443c88c2918f 0x64462849f0972 0x1a4c346811b0676 0x1274182845e8033)) (q (w 0x142c28385ab0b16 0x132c0e0825503c6 0x1fa42df8481098a 0x22ec21085790aee) (w 0xedc242837508e2 0x46c32a868f0d2a 0x70634686930d32 0x22541ba846f10fd))) (q (q (w 0x117419883ff0d2a 0x127c25d83b70d22 0x64345868d0382 0xcdc1eb41c18236) (w 0x12dc248843d10b6 0xc162a3818c84ab 0x11c4190885b0632 0x9541cd83c88643)) (q (w 0xcc423e859f0b92 0x1a2c0e083df08ba 0x1a341ba811b0032 0xf2212ac69308e2) (w 0x12ec25080450612 0x6434581c107be 0x18d225bc2550236 0x2b406381230286))))) (q (q (q (q (w 0xf6c023882f0d02 0x17cc32b80f300a2 0x9dc13a81b5036e 0xe3425d84a3091e) (w 0x12cc33f84b70736 0xf7c1f886170d12 0x46c00c868b0382 0x1a4c238868d06ea)) (q (w 0x1e342cb405184aa 0xc2418783c88247 0x1a64028869484ab 0x2443c6842680a3) (w 0xdd41a986170b4e 0xedc2318695115a 0x14424f84d10976 0x46c34681c107be))) (q (q (w 0x24643c88c080a3 0xc8419b83df07ad 0x1a14347809107de 0x167c2e4811b090a) (w 0x11f42d3878d0f12 0x1a541ba845d08e2 0xc8607985c28383 0xa7c19080ad024d)) (q (w 0x12f424c848f098e 0xf7c1f8861700a6 0x118c45c80910be6 0xc541c685a10b7e) (w 0x11f434884610716 0x1a541ba845d08e2 0xa62029c11b0382 0x14c2604091847a)))) (q (q (q (w 0x1a6434484b30cfe 0x1a2c02885110d26 0x66346811b0032 0x14625182390929) (w 0x12a029c8910921 0x49e08d801908c2 0x13020e0c2bb05d9 0x6402583c7024e)) (q (w 0x143c18a40198236 0x49e2bd84808097 0x87610e821f09c1 0x11fa124c249087d) (w 0x12ec176845d0416 0x15342d6849c8643 0x12de0b782f086a7 0x119a287c57b084d))) (q (q (w 0x75423643418682 0x151e23184ba83ab 0x1ebc2d6c57b0905 0x30c09d45c386fa) (w 0x185e3ce828c8be7 0x9d200cc0190d0d 0xe9418a4635845e 0x1a061e387aa8cab)) (q (w 0x133a343c439086e 0xe8c256468f83ee 0x1eba34ac4bb0d23 0x1d12093c37d024e) (w 0x109a34cc3f102c2 0x3641e745ad8b5a 0x1e2622e84828e8b 0x276011809d031d)))))) (q (q (q (q (q (w 0x7941a7839504a1 0x79608b8115037e 0x9461b383ab084d 0x17d21a7c5610afe) (w 0xfc4195439582ca 0xde4240479d856a 0x21fe021819090f3 0x22461f1879110d9)) (q (w 0x17d2456c15d0be9 0x138c40948bb82b6 0xb9412984c89183 0x200c43642538562) (w 0x38426e48c3854e 0x102c18a48c581ba 0xa0417248c9881e 0x8440cc48cb8542))) (q (q (w 0x4432d48cd841a 0x233e00686ab0026 0x23461d1839b0921 0xe3a469c0b70be9) (w 0xe8440a48d58736 0x235e0b8813c902b 0xe6c43d48d981d2 0x3ec07b865a90f7)) (q (w 0x1f463e8836491b7 0xbba467c6ab119d 0xb2c46748dd8596 0x25c09448df859e) (w 0x5cc1794097824a 0xa6c04f829691c3 0x239600780c891c7 0x4ca473c21b0409)))) (q (q (q (w 0x14d440848e981a6 0xf6229ac2af0fda 0x6ac10348eb87fe 0x26c00f819291db) (w 0x23c63dd820491df 0x1d92292c525040d 0xb9a3b2c81303a6 0x26c0c948f39006)) (q (w 0x1fe60f087f891eb 0x230611088c110d9 0x11aa297c52f0511 0x3f409e45938b26) (w 0x204c2bd842891ef 0x23e610d85d68853 0x18b228ec51d0401 0xa7c3fe48fb855e))) (q (q (w 0x314061878a91fb 0x239600488e491ff 0x22941c8839d07b5 0x240647f8140914b) (w 0x80414481ab0c69 0x240e3dd84e70c6b 0x9e413a80c511e9 0xc541c588ea91eb)) (q (w 0x241623c84d291d7 0x173a483c0e70279 0x1772484c05d00d6 0x2426484864100b2) (w 0x109a485c3790905 0x18823e8c3750fa2 0x243635c864101a2 0x1b1c32780d10c59))))) (q (q (q (q (w 0x24461f88422921f 0x244e35284b30e05 0xd923dec7bd0e21 0x1ac31e491586ea) (w 0x342b949178d9e 0x197a48cc7310022 0x197e3618011001a 0xd9248dc0ff0539)) (q (w 0x197a2cec3d10b3a 0x3ec14d465f8026 0x340088562923b 0x15641b2491f8c96) (w 0x247a2acc33b1026 0x198248fc64b0026 0x1b5c00680110026 0x3dc07d86608daf))) (q (q (w 0x248e04f827a9243 0x24961bb837d0df9 0x249e1f183e50c61 0xd8a2c3c5870319) (w 0xcec1b249298676 0x10dc1ad81289257 0x3fc14d4129881e 0x18941f8871c925b)) (q (w 0x10414d4927924e 0xa62497c0fb027a 0x133a477c13d11de 0x24bc4774931893e) (w 0x24be0ac85d491df 0x113a499c05d0ba9 0x1264426493586ba 0x3c20187f0909b)))) (q (q (q (w 0xc2418584188807 0x1fae49387ea8833 0x11a220cc4191069 0x11c43264927887a) (w 0x133c49a84d0926f 0xe041c18314926b 0x24ee40e84bc9273 0xbb249ec3750849)) (q (w 0x12bc328493f857e 0x25062678643093e 0x250e25582c3099d 0x19124a2c1690bdd) (w 0xcec1e849478676 0x252e16a84d09293 0x14b410280310519 0x11a2018c1d30eb2))) (q (q (w 0x5742f7446983a6 0x1184260494d8c22 0x25461ef84d2929f 0xb6616c81a505b5) (w 0x17ca16dc18f11e9 0x1952491c0c31246 0x10e44158435065e 0x123c05182448cab)) (q (w 0x1fa4485448f84b2 0xc2c18783849057 0x255619d873a92a7 0x255e2fe83bf0de1) (w 0x256639083bf0c11 0x256e30683bf0e49 0x9124aec011031d 0x91613c82750136))))))) (q (q (q (q (q (q (w 0x257e16782cb123d 0x12e205cc0b90bdd 0x1144189844d0792 0xf643f5430d861a) (w 0x140d8431387be 0x16242c58513060e 0x1622281bd08be 0xf6635783750d41)) (q (w 0x16261118225119d 0x17d22c5c3fd0ec1 0x1ac35048cf829a 0x234e46986a292c3) (w 0x18e24b1c375084d 0x4c2d948cf919e 0xd4e22483528b67 0x1e7232ac44d0ca9))) (q (q (w 0x3e4201479d82c6 0x5cc00488248807 0x25960f9844e904b 0x108a32fc6c30cbd) (w 0xb3417646c38f1a 0x1e8e19d87a292cf 0x1c4211ac0c30469 0x25a631187050d06)) (q (w 0x9e212bc25704ed 0x16fc408496b803e 0x3942f9496d8aee 0x25c60ae861c92df) (w 0x173a4b9c009018d 0x4a4bac64702fe 0x1ffc2f94235846a 0xffc33749778186)))) (q (q (q (w 0x15c03d48eb91d6 0x25e60b7887480af 0x124a12dc25b08bd 0x5bc46e449388b2) (w 0xb6e06282da92f7 0x1bd24bec25d0975 0x17ba4bfc5e306f2 0x96413b498182ce)) (q (w 0x30c3ff42598976 0x260e19d83d28fff 0x1f624c2c099020d 0x4be09787d98676) (w 0xa62199c3330059 0x16e414c49878132 0xae40d287e50b73 0x26260da88368fcb))) (q (q (w 0x3400880130329 0x8cc2d9498b8896 0x263e009818e931b 0xe7c25649918022) (w 0x17a41bc86fe873f 0x25b64b6893c9327 0x247a4cac0f507b5 0xbcc15d82b9044a)) (q (w 0x50c0b085cf05de 0x204a4cbc1630c7a 0x266640884d989b2 0x26324cdc7e91025) (w 0x267614e829b058a 0xa5616082330529 0x267e11182251319 0x9da4d0c23d052d))))) (q (q (q (q (w 0x268e11e88370046 0x8c0d9898d04ed 0x6ce1bc88128047 0x13024b5c02112d5) (w 0x12b2196c32f065a 0x9da256c23d0466 0x86c2e749a58132 0x9e40da898c934f)) (q (w 0x213426449a984ee 0x12bc32143cf879e 0x26ae34a84c0909b 0x1a5623186951111) (w 0x118c4cb88850981 0x193440885c50f1a 0xa7c323864f07e2 0xafc32982bd0c22))) (q (q (w 0x221615d82b9123e 0x20fa4cbc2c30531 0x4c2f8483f9126 0x181c00686070022) (w 0x224e1d981348c0f 0x160a42ac85509a1 0x1ca40098011001a 0x4c00681908e53)) (q (w 0x440068664935b 0x189237cc6f90026 0x164c3ba49af81a2 0x1174202459383a6) (w 0x26c624f84ba880b 0x1c4a2d1c1d30b45 0x26ba4d9c6f50676 0x17437f49af81c6)))) (q (q (q (w 0x30405a85fe936b 0x1a6c0e986ac936f 0x5840ae85ca9373 0x36407186109377) (w 0x26fe069861a937b 0x17dc31d80b70d75 0x234e4db88d29383 0x26de0a681510bc5)) (q (w 0x270e102876b0ee1 0x24624e2c2cd05dd 0x1e4c1b249198026 0xcdc2354793840a) (w 0x2726257870a938f 0x12bc37849cb8e72 0x1d7a4e7c6ff139b 0xda24e8c93d00d6))) (q (q (w 0x5cc17849d380d6 0x275e00f813a93ab 0x180a4ecc21905cd 0x53c17249db829e) (w 0x6f422f49dd84fe 0x278603586f493bf 0x16ba4f1c06b0f0d 0x934118849d0a52)) (q (w 0x188c20384d08463 0x1c3a294c7110e06 0x12e2258c4b10966 0x1b6a226c451089a) (w 0x11a2228c80f0e8e 0x76c4d045af88e2 0x88c178480f8576 0x185e30b83d093cb)))))) (q (q (q (q (q (w 0xdac03b80870bbd 0x16409940778286 0x27a60bb813c93cf 0x2fa4f5c3ed0a99) (w 0x23bc09d40bf8562 0xce01981d891df 0x27b61f783ed0a9d 0xce1008033040d)) (q (w 0x8024f5c3ef13d5 0x70c12d452f8a5e 0x81400b81b093df 0xdec18249f18402) (w 0x204c1f783ed090e 0x16fc3f48811098e 0xc16173853d0a7e 0xdec23e8329084d))) (q (q (w 0xc16238830486f7 0x154223ec8d30c85 0xf8c1f783ed06ea 0x1e34408881306f6) (w 0x14fc2a085bf0fd2 0x121e23882e70a7a 0x17fa03bc05500ed 0x144c4f84551829e)) (q (w 0x263413a49f389b6 0x27de3fa870493eb 0x4ca4fcc0e30c85 0x209a4fdc64300d6) (w 0x152c23649fd81ce 0x152e29685c9051a 0xaf4074816f11dd 0x280606f84d693ff)))) (q (q (q (w 0x20e606788d71071 0x17fa501c2211215 0x281e2ef8a0582ca 0xe3a504c15b0bfd) (w 0xf3a1c7c497101a 0x140a1e7c5bf0faa 0x5f43b042cf859e 0x33c068862307fa)) (q (w 0x5e417947618e12 0xd4a505c5df101b 0x13241a683250732 0x108c2658425022a) (w 0xb2c167434d87e2 0x28363d08136859f 0x5342ff4a0f851a 0x38c3b087029423))) (q (q (w 0x284e0a182f28ec3 0xbb250ac9390871 0xf8c3d64a17859e 0x5142ff4a1981c6) (w 0x29c1a64a1b8c46 0x13e43c685bd022a 0x17fa053c5330a5a 0x25421a6c5df02ce)) (q (w 0x1e34240842508de 0x13e629f85410fd2 0x7fa4a8c49f09a1 0x99414540498092) (w 0x118c4d841ff85ca 0x287e1688502943b 0x86415383050b5d 0x28861358288860b))))) (q (q (q (q (w 0xc143854a238402 0x864436853b0b92 0x74c38543058e1a 0x1d642968a23144b) (w 0x19c42ff4a278a76 0x28a610c870c8ce3 0x288e3ac852d1445 0x1de413282670a5d)) (q (w 0x28a41538a230a76 0x1a8c35d870b03a6 0x14be36887110d12 0x1de6272877d0bfd) (w 0x1de429145338a66 0x9ac29982888ef3 0x1bc2299c7790412 0x1a24299877d80d6))) (q (q (w 0x2802299c6a30d76 0x28341474a0181b6 0x9ac0d684db1402 0x4da515c1af04de) (w 0x822143c28704da 0x1c1c3718a2b0ef2 0xab435186890cce 0x1a24299877d0556)) (q (w 0x1aec51286bb0e22 0x14ce32187050d12 0x14c413785210411 0xa3a3bcc28d141e) (w 0x148c3cf84e5050e 0xaac51582090a3e 0x1b8c3be8779055a 0x1d8435186670e0e)))) (q (q (q (w 0xfe440e42878c86 0x1a2451282868557 0x1aec29785330e22 0xab6408870c850f) (w 0x2662299c70307c6 0x1c2c38689250436 0x177c31182af07e2 0x288a3b0c17302de)) (q (w 0x14cc17985bd0416 0x7c20180c88a67 0x1c2c299813d0276 0x14ce3518761019e) (w 0x14cc3bcc29f05dd 0x1aec3b0870b03a6 0x1c1429782870d12 0xfc405345338e22))) (q (q (w 0x29c3f6870a814f 0x5bc31185ff055e 0x29e24286e30286 0xbcc02a820b0409) (w 0xfc4381862310d2 0x16f438582ad07c6 0xa34298852d0a42 0x1de43448a250d12)) (q (w 0x1a2435d8533014e 0x1c1429782870e22 0x10e2053c6a30962 0x82c1794533903a) (w 0x1c2c0e981770402 0x1aec14380a70a5e 0x86c40947618d12 0xdac1c0870d0bbe))))))))) (q (q (q (q (q (q (q (q (w 0xf7c21a8437103a 0x14b43f485bd055a 0x1de634487090a62 0x2074472838100e5) (w 0xab41ef8435086e 0x1d8400f851f0b7e 0x33c13589e91002 0x1c243bc828d0512)) (q (w 0x1c2c0e981770e22 0xa1c053852f0d46 0x2072156c6890d76 0x103e21b8439081e) (w 0x1d84067826b051d 0x1543dd84e713d2 0xdac40987650b52 0x188c105870d081e))) (q (q (w 0xab414f82af05e2 0x1a8c384870b03a6 0x5dc35d87110d12 0x29e14380a70a5e) (w 0xb8a143ca290401 0x74c5148a230a76 0xa1a132c2650e16 0x74c14485310a42)) (q (w 0xa1e35182650e16 0xa24296853b0ce1 0x994133870b03a6 0x1a2435186bb050e) (w 0x165a132c6d10e0a 0x17fc23481690d86 0x12e421e83b70e16 0x1054203846100a6)))) (q (q (q (w 0x254423783df0826 0x1c14384849f1262 0xa94311829f0962 0x1a8c35d86d104ca) (w 0x190a132c0a70d12 0x33c057812d0282 0xb3450f412d80aa 0x1082156c547050f)) (q (w 0xedc104842300ee 0x165c25c87bb0f1a 0x7dc0fe84610b32 0x11bc227831508d2) (w 0x24c41ef835d073a 0x125421e82ad09a2 0x74c24f87090f96 0x11bc49840778e16))) (q (q (w 0x127c21e82ad08d2 0xc3c33c804a83fb 0xffc26842ad8616 0x26c416684610617) (w 0xab405180530486 0x14c42ca81fd0922 0x127c384822f0512 0x1aec053870b03a6)) (q (w 0x139c51042ad8d12 0x1f2c03b81fd0b32 0x1a8c38581d3055a 0x1a24053870504ca) (w 0xab635184b10d76 0x17e032805f09b9 0x66402f88e10c85 0x83c10d82150bbe))))) (q (q (q (q (w 0x1b8c10482010416 0x19638686670e0e 0x12440d280a30485 0xd740fe844f0f96) (w 0x127c49889510e16 0xab414f86890d76 0x11f20fec265014e 0x82c10d85df13aa)) (q (w 0x117a096c12d040a 0x7a4240847f064e 0x9ac03b441383c6 0x192135c4b1045e) (w 0x9c4121824f0112 0x113c0d2852b00ee 0x4b4498895106ba 0x139c382826b051e))) (q (q (w 0x16643dd870b03a6 0x1c3435184b103fa 0x994156829f014e 0x1372032c6bb0d12) (w 0x14dc15b80d701aa 0x190a03bc1990a16 0x188c29480e3096e 0x6bc0d680770552)) (q (w 0x7dc135828f00ca 0x74c22784e703be 0x7f4385835d0b32 0x12c424f893112a2) (w 0x1aec33387070dc6 0x29c26186890d46 0xa7c13282e10e0a 0x167c4854065855a)))) (q (q (q (w 0x2544208862280ef 0x1a8a044c29f054a 0xb8a06bc6d10ff6 0x22406b86a3144e) (w 0x19451480a70d76 0x2b206bc6890da2 0xd6404b84d50956 0x20741e2812906b6)) (q (w 0x10440b8840f086a 0x1c2414f82a50c46 0x1a8c06b84b0812f 0x2544231828681af) (w 0x14444d8881d081a 0x35c03280a70e12 0x29e0d4845a80cb 0x19635180650961))) (q (q (w 0xf3a06bc76b0409 0x38c3d983e301c6 0xc4243846a8253 0x14ec2e481d308e2) (w 0xc6153821905ce 0x9e2049c0930461 0x74c144412d91da 0xa240478248835b)) (q (w 0xc1434441af851a 0x1c1435d87070dc6 0x1b443fa86d10e22 0xcc420a41fd8e0a) (w 0x90e28889b112a2 0x18d2124c3b71111 0xb9c29d87590a5a 0x24d2132c1d30432)))))) (q (q (q (q (q (w 0xdec4f7426b8956 0x14ec2cf82e908fe 0x9c629187590f1a 0xaa610081ab0489) (w 0xe4c3fb427184e2 0x109c047832908e6 0xa342418481127a 0x14b43f4878d0512)) (q (w 0x14fc2a0806300d2 0xdd417387fd0a76 0xa7c38686f10432 0x74c33387070dc6) (w 0x1c1438586bb0d12 0x12ac13842ad8da2 0x86426984d108de 0x21dc3dd82a884e3))) (q (q (w 0x105449e84610afe 0x188c121827107be 0xb9c15182a50542 0x1bc410c837509f2) (w 0x1a240e982ad0e1a 0x199c38487070e16 0x1b4438280650d76 0x1b4438287f503fa)) (q (w 0x90e035877083fb 0x1f8a138c3eb079d 0x134c254846f138e 0x1d8a154c3fb108a) (w 0x12ac12242ad8676 0x4f40ba85de856f 0x1ff4067805500ba 0x230a171c2a71186)))) (q (q (q (w 0x10d2171c2e313f2 0xe4e1c08305903a 0x8643788a2505c5 0x7f4381870d0d12) (w 0xb8e36886bb0e22 0x4d40d580af04f1 0x10dc1558438879f 0x20741fb84348557)) (q (w 0x5d415583811272 0x122411842ab8bbe 0x344431828b011a 0xfd42ef81750c86) (w 0xdac1938379086e 0x11fc1ef83970696 0x1fa440884c71026 0x14fc27d852d0b7e))) (q (q (w 0x1b8c436853b0a7a 0x107403282630e0e 0x11c437883cb054e 0x1b440fe82e30e16) (w 0x23638687110d76 0x1a22171c393086d 0x1b44046834b8432 0x20e4146408d8e1a)) (q (w 0xfde1c187aa8727 0x1ac29683930c85 0xb9c3fe853b00aa 0x190c03589c28727) (w 0x74c3788393012e 0x1b4435d86890e16 0x25e381808d03fa 0x1b441c9ca290d11))))) (q (q (q (q (w 0xaac3214097812e 0xaae384806b00ba 0xa7c04488090551 0xaac3ba87fd0a3e) (w 0x1a2438581d30de2 0x2340fe86d10d76 0x2263688393012e 0x281a046c5510c85)) (q (w 0x25e0a1870905c6 0x7f2154ca050da1 0x25e04486d1012e 0x188c2058939081d) (w 0x17fc0b2815b0bbe 0x50c0fe8709012e 0xb3a044c0890da2 0x22417782f3044a))) (q (q (w 0xbcc1128286812f 0x8120fec08905de 0x1d7c213428780ba 0xa740f782de8557) (w 0x1dac10442e38532 0xec43ae4393826a 0x73a205c8670846 0x73e20583a9075a)) (q (w 0x1f3c1d4c89306cd 0x102e2bf85750a0a 0x109c1d683ab0fb5 0xdd42f3440b8816) (w 0x20c220ac9250bba 0x12b2239c1c103da 0x12cc35743a5874a 0x12de25985f4890f)))) (q (q (q (w 0x12ec1d083310791 0x258431c43a1897a 0x2e646980b889ab 0x2dc27cc06b0269) (w 0x14ae00889ac8a53 0x11fa029c49f00a5 0x16e414b452f89c6 0x14de39889188a63)) (q (w 0x16e610b805d0ff9 0x9d231ac2191105 0x34008818f831e 0x1b3c02e85d88ce3) (w 0x18d42bd893c8cf3 0x1d7628288e88d87 0x18820e7c0e3039d 0x9123afc6f301b2))) (q (q (w 0x1e242604761836a 0x6560ca838e8ec7 0x26344cb476b9346 0x40433247798022) (w 0x16cc33846658206 0x63e0c9818e8ce3 0x278a3bec3e3039d 0x7fa3c4c26704d2)) (q (w 0x13f427d879f0a76 0xbd417b885283ff 0x1bec23886fc8f67 0xb5c16a865e8fb7) (w 0xb5e20384d285ab 0x4400680130af9 0x1fd625184ba8cbf 0x134a3fbc1d3112d))))))) (q (q (q (q (q (q (w 0x7b42954417882e 0x20c606881328ff7 0x1d742b748398296 0x18ac03588388adf) (w 0x1d7636286fb0c9a 0x20e616882cd1315 0x1e561f2879511d1 0xe3a433c9a70c9d)) (q (w 0x1dd437d48838b66 0x74c39b48978d72 0x1743b248c38d8e 0x23a637a85e312fe) (w 0x19c22b7c56f1179 0x1e8414446718026 0x69411448bd826a 0x1ac31d49198346))) (q (q (w 0x1d9432749258d72 0x1b1a4b0c63b0ca6 0x86c2ee48f991f2 0xaec4f249978dfa) (w 0xb4416686709333 0x26b64af82ee934f 0x270e30581690db5 0x271e0ab81510bf1)) (q (w 0x25420abc1571289 0x18324a2c49f0742 0x220a4f7c5ff095e 0x1942441c0131316) (w 0x251632184af128a 0x9124fcc14305dd 0x28160da84631362 0x269a4c2c98504ed)))) (q (q (q (w 0x251444282cd140a 0x5440a585ec928b 0x1cb432f494d929a 0x14a41ba885e8cbf) (w 0xdd406888608e5b 0x182c2fe85f700d6 0x192c4a249a78bda 0x281e0bc8414928b)) (q (w 0x1eec28283cf040d 0x287e11189d4879f 0x26ec2f681670b99 0x17f448688489377) (w 0x18841f887009443 0x289602c81349447 0x1cb439f83f10c59 0x269e21189a71446))) (q (q (w 0x289e30783bf0e21 0x22c613b88b1018d 0x190a512c0b71449 0x1bc24f3c5df13ce) (w 0x26aa514c5fd016e 0x28ae0e281c9106e 0x28b64ab8a230845 0x1d7632788110eb9)) (q (w 0x2032517c7e70ce1 0x68c5154a31844a 0x26060aa89809457 0x26042e781510b95) (w 0x28d63ee82449467 0x28de38087db0995 0x6c251cc0cf1091 0x28ee10282090372))))) (q (q (q (q (w 0x15a609985691291 0x48409283a70159 0x20cc16586f8815b 0x10541d3c17905de) (w 0x5e446e4a2d945a 0x193c4d384150cbe 0x281c4d34a3d884e 0xdd451e88330c9e)) (q (w 0x24224d3c427145a 0x288405b8135074e 0x1ddc32643a78c82 0x5e4503c9090eef) (w 0x257c17682ef0416 0x1eec1d385290c22 0x269c516c57f0a0a 0x1f9c2d949a787e2))) (q (q (w 0x25340a889ac947b 0x269e4d389ad8286 0x1d721d3c529074d 0x18ec516810b055e) (w 0x16fc2bf8505074e 0xe9e4d384230aee 0xe9a3aec1791065 0x1cb438043a7935a)) (q (w 0x194c419c1510e7e 0x105415543a7874e 0x28c440249a79212 0x6840d189a7044a) (w 0x130c1d380b702a2 0x16cc3e54805877e 0x21541668839134f 0x1cf24d6c49f12a2)))) (q (q (q (w 0xefc0a886ff0e5a 0x127c1d089ac8e5b 0x12bc20e87e70e5a 0x20ca1d3c3bf074e) (w 0x28743964833877e 0xe9c4198a2d895e 0x68c3b043a7900a 0x116444680128ec3)) (q (w 0x8f441b87351162 0x12bc39688058fce 0x28b434a472d874e 0xe9c39681a31312) (w 0xf2441c88d0874f 0x14441d0833112a2 0x60a198c49f1362 0xbb411181f705ae))) (q (q (w 0x7c41442d785de 0x20ce257873c8e5b 0x1d944b4820b142d 0x1c34035847106ea) (w 0x1c4435d86f10e16 0x116424b4839883a 0x86c505449784ea 0x11c43b289690416)) (q (w 0x1c3403583750e16 0x107438886bb0de2 0x1d92458c3a702a2 0x1641be88d18436) (w 0x25e0bc809692d3 0xbbc17682250305 0x20340d081a305ba 0x38c38e4a0b844a)))))) (q (q (q (q (q (w 0xb2c4ae4a178d96 0x1d763ae817905de 0x9d24aec21b0851 0x22c411e8805036a) (w 0xfc40688534900b 0x28fe12c89aa945b 0x1cea3e8c06b0fa1 0xaaa520c6cb03a6)) (q (w 0x1bc4155c06b06ea 0x8cc3f24a438e1a 0x26344cf81c08fcb 0x1f9422b89aa948b) (w 0x29260578a42948f 0x82c2ef85c30e19 0x26a422e8a450382 0x29243f38a3f04ee))) (q (q (w 0x5441d388051162 0x1f9c52282749493 0x292e0d18694948b 0x177a524c8051492) (w 0x82c4ab870d1056 0x263409a81c10a02 0x291c52282751212 0xedc260845d0fce)) (q (w 0x291c13c482b815e 0x22c440281511056 0x292412483a71492 0x44006898e8493) (w 0x26c42318330900b 0x1c0c19d87d08663 0x20ae386870b0de2 0x13743dd85171475)))) (q (q (q (w 0x1f44213833d0afe 0x2cc0e9806b06ea 0x1aec38586f10162 0x199c371870d1486) (w 0x2c61d3826302a2 0x24d2059c2d105ad 0x107419842d78d1e 0xada347c24909bb)) (q (w 0xedc26084bd08ae 0x2c634782490162 0x20ac05780b31351 0xafc3df841d1486) (w 0x267408e87b48167 0x26340c181ed03ee 0x130422b8275148a 0x1efc17682ef1112))) (q (q (w 0x107405983b7057e 0x92405883a702a2 0x219c40686108163 0x11c440986830416) (w 0x194c31d864d0c9e 0x2c4320864f06ea 0x257a059c5790fd2 0x193208ec2ef1462)) (q (w 0xdd4433890912c2 0x24f20c1c6410c9e 0x2c4320864f0166 0x4760bc811c8167) (w 0x2cc1f886110306 0x173a059c0b10ca6 0x2cc4a68981023a 0x213432840b38162))))) (q (q (q (q (w 0x10744a280b2823b 0x26443f40b38162 0x221414c829704ee 0x2cc08e823d1346) (w 0x116a058c0b1083a 0x2ce25d848d1166 0x2224231827904ea 0xb2c4a64183836a)) (q (w 0x5e42f642498c0e 0x182c4b48a2d0b96 0x102a15bc60905de 0x17f441c806b06ea) (w 0x22f21d3c0b10c16 0xadc2e5829f00b2 0x183c3048a0b03a6 0x9e4057841d0bee))) (q (q (w 0xe9c0da8275045e 0x282c12442b78162 0xbcc0fa841d0b96 0xadc0aa814305de) (w 0x7dc11441558162 0x246412e82ec8493 0x2c40aa85ee856f 0x2c44f7415589ba)) (q (w 0x86c2e1415582aa 0x218c3a98624874f 0x1f9439a860689bb 0x17fa2e1c23d0306) (w 0x170c30684af0162 0x272058c0b102aa 0x1cd43f284970022 0x6d411e82770fce)))) (q (q (q (w 0x1dec102409d906e 0x5bc0c1837e82ab 0x101434c44978162 0x18ac157821b0906) (w 0x1b1439d87370bca 0x18b402e88d0880b 0x10541f88a230b9a 0x240c40988fa8b87)) (q (w 0x84c21f468f83a6 0x93404785e708ea 0xa3440884cb0892 0xbb414f84c9035a) (w 0x74c2e1868f0416 0x139c20a848504c6 0x1b1c1f8895c8427 0x105410985d70c36))) (q (q (w 0x1cfc02e88e68427 0x84c2f58a410e02 0x1eec3f485bf080a 0x109c2bf85790aee) (w 0xefc3864213882a 0x82c24184758c16 0x16fc264829f05da 0x10942bc85770fd2)) (q (w 0x9e424781390626 0x220422e845704ea 0x1264058841d144e 0x105410983b7097a) (w 0x60c1bf84971376 0x17941be84048307 0x256438542138e6e 0x17dc1df86ba8627)))))))) (q (q (q (q (q (q (q (w 0x123e2388682880b 0x125e2f683bf0c45 0xbcc1bf81c50489 0x60c058816f12f6) (w 0x1a0e25787408b87 0x1a3e4d582b70975 0x1a662e683a70c59 0x6b440884890e79)) (q (w 0x1fa42df82130992 0x15fc2bc857709ce 0x84e1f882af0846 0x12262f583a70e7d) (w 0x84c2eb83a70d8d 0x177a109c6990912 0x10941be85cb077e 0xabc26485c50f1a))) (q (q (w 0x289c23a849707e2 0xedc25e8499080a 0x26ec347845d0426 0x63a0c1c1830b86) (w 0x4ec09f80e712d6 0x23da109c33f05b6 0x6dc47a42db80de 0x3141af4489831e)) (q (w 0xd7c4fe818e86bf 0x2c40c1817312de 0x97422b84ba892f 0x88c16e87dd0b87) (w 0x125c0b982ef05e6 0x17a20c1c1830162 0x72c19942dd936a 0x2e613180b88397)))) (q (q (q (w 0x222164c2c905a9 0x5b44fe4097812e 0x26e04d898685ab 0x1d42199c233107d) (w 0x111412d44098812 0x65e0cb841284b7 0x20b2209c16f10d1 0x1294204449782ee)) (q (w 0x17160d18a048813 0x27d20a5c14b0f29 0x1c32347ca4b148e 0x11cc34746999066) (w 0x10740c1809d061a 0x3140618190813b 0xe7418783468d1f 0x12221a3c7f10722))) (q (q (w 0x2741cec0f701f6 0x122204ec0b10306 0xf7420b41838022 0xc2447a804712ca) (w 0x130440584a90792 0x8ec0e281c90976 0x1ea414c84730a56 0x24fc0b782bf0f7e)) (q (w 0x107449f8919073a 0xbbc0588173013a 0x175a1cec09d057e 0x60a20bc6c7024e) (w 0x11941014183846a 0x1f3c35c805d06ca 0xdf42bf85750f76 0x1b1c2eb84170f5e))))) (q (q (q (q (w 0x272416e42038d8a 0x1eec100820703a6 0x8d620a84270afe 0x105e26084a90791) (w 0x6ac0b982350405 0xb44176820b048a 0x1f9c1ce87610306 0x177a101c09d0162)) (q (w 0xdf411ac5e9095e 0x8043ac859f0906 0x220422e831303a6 0x82c101840508ea) (w 0x6ac0c182d105da 0x5cc3f3841d048a 0x2c404e839d0ec2 0xb3448c82ec8407))) (q (q (w 0x2c40b982030627 0x7140c14203813a 0xbcc16682d1048a 0x80a0c1c7e705de) (w 0x2c41ce81830286 0xc5c19a40b1813a 0x7b60f681dc8307 0x80e1a185450a29)) (q (w 0x27420e83310161 0x2c62388720813b 0x74c461821b0bc9 0xcd64bb84888663) (w 0x287a1cec76106fd 0xfc03944058576 0x1d460a685cc8d77 0x14da0a3c1470bdd)))) (q (q (q (w 0x1d423b0c2bb0572 0x1f1a3a8c147028a 0x28ac338477b813a 0x19c60fa87e70572) (w 0x1e560d181c91355 0x1aee3c086bb1001 0x64a3b2c3790ec9 0x34c09741938476)) (q (w 0x243c45785e6825f 0x11bc02447af8c9e 0x5dc0bf87ae8093 0x86c3b247af8286) (w 0xabc068828a8ecb 0x18340a2862e8f7f 0x1afc47487208fa3 0x145400181b0901b))) (q (q (w 0xe0c58507087e 0xc221844708d1 0x8240f1824b0372 0x74c3ba87f7051a) (w 0x14043cf88090a42 0x173a0c5c0e309fa 0x1d440a3861102b2 0x6e65108640828f)) (q (w 0x78e49e879b1291 0x10fe4de89af0c89 0x1dd2221c17d0f5d 0x62c121446980ba) (w 0xb444f2475180d6 0x271c0ab863c8f37 0x1fde0b385d88f5f 0x24a2415c16d0be5)))))) (q (q (q (q (q (w 0xb1c3bc482d86ea 0x76c3bc48338536 0x73447e47799066 0x642419c29d0532) (w 0x20e614d82990476 0x20fe07d80f10c21 0x160607b80e90b01 0x17e228ec51d05cd)) (q (w 0x260c36747f78fee 0x2292434c6d90da6 0x24b441c8047001e 0x5ac0b485ca9073) (w 0x21fe1a283d682d7 0x1f8e18783550fc5 0xf6a337c0fd0cdd 0x1ec21a2c3450206))) (q (q (w 0x1123d8c7670432 0x86423f487f90fe 0x1e1610d8784914b 0x1d9205cc0b908f9) (w 0x57c2e5447d80ba 0xc3c1c5804482bf 0x56c0b285cc808b 0x57e0af85ec8ecb)) (q (w 0x2042457c8e50281 0x13cc05448b1856a 0x18643f6869a8153 0x22c438844f38d5a) (w 0x22f6311870b0e1a 0x1e02468c8c90869 0x1a6a473c4970192 0x57a460c5d51182)))) (q (q (q (w 0x14d4357415f8eca 0x14d635986ad0c32 0x1d9619d81d30f25 0x1b3c36f84710f45) (w 0x1b6c30e86d30db2 0x180c4db864691d3 0x41440848f79466 0x17e40a2863c820b)) (q (w 0x53c2f648fb8c3a 0x364157861691fb 0xdd421449038676 0x16fc08288128853) (w 0x4162bc85770fd2 0x2d64ee80b50e9d 0x5ac30181650bc5 0x1d3e0b4866c82d7))) (q (q (w 0x6429d84fb0485 0xa2c3bf88429253 0x25160a785ca8eff 0x4a24a6c3830871) (w 0x255e27e81298f3e 0x6249bc9370c9d 0x208c179495d80d6 0x23f60a488fc9047)) (q (w 0x1c62058c0b10e45 0x216a4afc6f306ea 0x90c32349618676 0xa942dc49658e26) (w 0x364152861692d3 0x1b544ed86469303 0x1fdc36a47af8f5e 0x5fc4a647f782d6))))) (q (q (q (q (w 0x1db63b686da929b 0x18424c1c3751385 0x23ec47e85ef02b6 0x1e5e3cb89d891f7) (w 0x17c2120c2410b81 0x1fcc40845f185aa 0x23f605887268fe7 0x8123cbc7971021)) (q (w 0x5d421c49879212 0x251c326498f8706 0x262e4c589a6928f 0x269e04880431341) (w 0x2e646980b90c71 0x185a11bc2371479 0x12cc350461781b2 0x26be19d86ac9353))) (q (q (w 0x26d60988753137d 0x96a4dbc05b0269 0x120c24089bb83d2 0x26fe2328738937b) (w 0x26da4e1c2b50991 0xf0c2a749c78a0a 0x14ec43643c18782 0x86c00c43c389f6)) (q (w 0x28d447686969393 0x12c435882ed0ec2 0x276e4ec80188ec3 0x11941da83890685) (w 0x117c2a7847f0776 0xd9c1b4837306de 0x144c0d880010636 0x138426d85570b1e)))) (q (q (q (w 0x14842ae820503c2 0x6ec12785650fd2 0x1d343aa84ff0a02 0x1ac05b852913c6) (w 0x1cbc30683438432 0x1cf425886770dda 0xed638786510dfe 0x19441da814f0c19)) (q (w 0xeee05789b6876b 0x1da1dac3b50031 0x1d8425d875908ba 0x1d44e48919056e) (w 0x278a03bc1a30e7a 0x6ac12b80af0fa2 0xbcc46e87dd0416 0x1dc2f4817f05de))) (q (q (w 0x1ac436e869700d6 0x194437f83b50962 0xbcc0fa853680ef 0x117e0bf887305de) (w 0xe74289c2bf0ce1 0xeec13c439d85d6 0x14942d481ab0a0a 0x134a1ddc06b1216)) (q (w 0x4bc38d85578fc6 0x5f4317842d0e72 0x20744d5806b05de 0x130438780b70e62) (w 0x27240a683bb08ba 0x1dc22f85e91326 0x183439e86ff0d2e 0x12c435883b50dba))))))) (q (q (q (q (q (q (w 0xafc51a412f8ca2 0x2dc4f181ab025e 0xeec22e89ab0e1e 0x17a44c989c9029a) (w 0x183434b807708be 0x12c435883b50dba 0x1de37f86510e7a 0x5d4097c6550979)) (q (w 0xb7429243b580ee 0x88413c81ab0d2e 0x264c2f484b10d62 0x1b740bb812e8777) (w 0x130422e83b50776 0x1aea097c0770e7a 0xeec13c86dd036e 0x1ac403b873d08ba))) (q (q (w 0xfc19a43b58962 0xcd60bb88010f02 0x11e43e6829f09a5 0x1a4429b82dd0f56) (w 0x12ec0d581b50d2e 0x1cc440e83c704f2 0x1cf411083b504b2 0x1dc19a86dd02ca)) (q (w 0x18342f484b10d62 0x26fc1b24259825e 0xed637f82dd040a 0xad449181ab0f99) (w 0x8643a0815b0ae6 0x1a1c317805500de 0xe0444f813f0d2e 0x1b7412c817506be)))) (q (q (q (w 0x4bc40e860d066a 0x1cf425886b10e62 0x74c39c412f80ee 0x276429d852d051a) (w 0x56c36487e10d2e 0x20f431780cf01f6 0x30c2b9873d05aa 0x12c4358860d018a)) (q (w 0xed4240425980ee 0x14fc3ac87cf0fd2 0x17a411089930a76 0xe414a80ac866b) (w 0x20fc46c81710082 0x21b415a86c90c5e 0x31406185730256 0xd642694295853e))) (q (q (w 0x254c19683150f56 0xc7422d43b58d0e 0x9cc18ec4631112 0x4e43f088330ef2) (w 0x1d040d483b502e2 0xcd44ec829f052a 0x30c2b9873105ba 0x59439e8221018a)) (q (w 0x4bc30682590bd2 0x6403b84b10d62 0x24ec1c088248273 0x97416682598832) (w 0x20f422f82db0076 0xbbc179839d05aa 0x15cc09c86dd02ee 0x1cc409780c50186))))) (q (q (q (q (w 0x1de03b84b10d62 0x1b72097c1ab0a39 0x12c4358809d0432 0x26ea09cc0770e4a) (w 0x1dc4ad42958386 0x6219ac70f05bb 0x12c435886dd013a 0x4d21c0c0770e4a)) (q (w 0xe7602c80d781ae 0xed6004800f018d 0x1c941ddc1690c19 0x27ca22fc38100ee) (w 0x11e6127828303d2 0x1fa417482e70c6a 0x15fc2bc85430f76 0x1cf409c8375084e))) (q (q (w 0x1834387895b0dfe 0x12c433b872f039a 0x1a5c1c080770e4a 0x11e4173452588be) (w 0x11e62a187bb05d2 0x109c29bc3750dfd 0x145a2b2c0770e4a 0x5c4f8806d09d6)) (q (w 0x80410281270c6a 0xba414187bb08f2 0x24743f040178a86 0x1f2036c29f0702) (w 0x96c181802b009a 0xe82015c3a706fa 0x2b4092812104be 0xac2f4816d009e)))) (q (q (q (w 0x13a4036810b01ce 0xa7c00b81e10332 0xba4173824f0506 0x15e42a184f10fd2) (w 0x1cbc09c85650afe 0x1a5c1c087250cee 0xbc306852508be 0x256c06180c50ae6)) (q (w 0x1ac432880770e1e 0x1bfa00bc73d0962 0xb7434b80af0556 0x1dc392845f002e) (w 0x1fe200bc70f0e7a 0x22c01b801b0376 0x4d40998207040a 0x6e12785050f76))) (q (q (w 0xae0e9886d08ed 0x11c43a08417099d 0x4e403b82850066 0x1b24331846f0d2e) (w 0xc0c28c859b0056 0x26f426d84e1063e 0x70c14f81e913e6 0xba41738481049e)) (q (w 0x15e42a187bb0fd2 0x16b4213845d0afe 0x12c435886770e5e 0x5c1c080770e4a) (w 0x5e34b873d0272 0x5a015c1c304b5 0x1cf403b87250a6e 0x6c1734017866a)))))) (q (q (q (q (q (w 0x4b200dc54305d2 0xeec00b402f8f76 0xce03b87250702 0x13621a898f1191) (w 0xf6a027c2b513b1 0xf8c1e6406d81fe 0x8ec04c829c80ef 0x22e0da831c80fb)) (q (w 0x6204cc14f0c1d 0xfec05040ad840e 0x5d449c84368143 0x4960a785288243) (w 0x49e208817b0869 0x10d2096c9c70ac1 0x1dc209cc41102e2 0xd920e1c0e310fa))) (q (q (w 0xf7c2ae843306d6 0xcec09985690a02 0x7a607d877883c3 0x96e26e89b50d79) (w 0x120205ac14f0169 0xb1c482425f8442 0xb761d881308507 0x1302181c6830e21)) (q (w 0xe0613c83359166 0x17fa1d3c1590bfd 0xec604b862302ba 0x20f401d82db04b1) (w 0x25dc3d3878b04ba 0xec4382835f05de 0x25c0fe8a1b0c86 0x25e0a1870900ca)))) (q (q (q (w 0x25c0fec2b905dd 0x21cc28142598286 0x50c04b899904b2 0x25c50486d0812f) (w 0x227c40e804c84b3 0x96431181430e12 0x27dc04b86d1011a 0x1c12026c0970da2)) (q (w 0x2362046c04d069a 0x4fa04bc0e913ae 0x19447f813f92d6 0x5343118643012e) (w 0x50c00485ff02b2 0x25e046804d0bbe 0x130421589530129 0x241c01f8039081e))) (q (q (w 0x564311896f0f16 0x1342ef87090bfe 0xbcc0e48097011a 0x284432140398286) (w 0xe602685df0072 0xb3c01fc3a70c45 0xbbc02685df0072 0xaf401f40398286)) (q (w 0x177c01c806513f2 0x1342ef82a9009a 0xfe19d88a28073 0x13638584b30d59) (w 0x1eec17482670401 0x9bc3f7408d8a86 0x1c441638930812f 0x1d5212cc46f08e2))))) (q (q (q (q (w 0x25e0358789012e 0x89e0d181a5044d 0x1a8c01c80970de1 0x77444588ae812f) (w 0x177c12c887884cf 0x5d4386804d04ce 0x12c414d86f111de 0x1c42133c0650d46)) (q (w 0x204c1ef846f112a 0x1bc41ba893d0c6a 0x12c401c870d009a 0x99c154c7050d46) (w 0x734046857f0b52 0x19435180390536 0xaa2046c0970c86 0x15043c6853f0fd2))) (q (q (w 0x99e01c829f05ce 0x10dc34383df1179 0xde42ef8175081e 0xaa6386870906d6) (w 0x1c4444a86810fad 0x120c409846f08ba 0x1c3402682a90902 0x16fc3f482670de2)) (q (w 0xa7c173853d0a7e 0x1a8c25887090072 0x24ea133c0970c86 0x1c244a8849f081a) (w 0xad41f587968553 0x13415487bd057b 0x1a8c25880390e1a 0x3fc48980e90c46)))) (q (w 0x190c0328267011a 0x78c37842a9812e 0xf9401c870d009a 0x188c48982a90e0a) (w 0x23406780e901fe 0x19404b864304ce 0x11b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,282280554095039643588122443815),(2,3874194599633979097127),(3,14499438098204019736582),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(11,16241279008),(12,46),(13,71946493676246668789299004826024402958),(17,8412557571358731853959),(21,3874140545991747928098),(23,15975704609030874193934),(24,20771479611373918284407259527203119136),(25,1982578),(26,827043686533867342118183862342),(28,704545),(31,32342344757422828875407377),(34,133605428519125),(36,6936768500368373817357),(37,1139536064815923400),(38,1491050),(39,96718677764131256539545629),(40,133604757168309),(41,1139544311555899604),(43,673463562802440916150167601159),(47,122406174417886809864421391),(50,12483739734),(54,990912328102273183),(59,12765709902292852555850),(62,842273747041968275),(68,12886425686),(69,124257096245382),(70,819702415543894063),(72,1094478076094898330),(73,4317051569790614159411),(74,66498742218955219549765772),(76,1134975280180633631),(77,103366643605651),(78,106115153797167),(80,9335142496116613480652),(82,34155069322960886986653713),(83,133056477839526),(84,4694442991860514126867617576783566700420407306),(86,166029477330958),(88,123153691811936),(89,8966162574245417500823),(90,2398346975798534291481),(92,12215107607),(93,8296213655892576140887563882840074),(95,123617277192009961460531234),(101,7121280982050149761170),(102,66801195268999683409158331),(107,14508844018487257410486286),(130,874044004309795995606527475792),(137,34155069322960336895287313),(141,1982510),(142,16241639454),(144,8412728728488221335697),(145,2974049),(146,86441406191734919298015257),(147,1139534415279661201),(148,1032515439619671655611281924127),(150,12359674331350228451345),(151,50475051315882719361450016),(156,1139534415279677597),(159,824246703410561159),(163,86871888756769),(165,3579078221848289452046),(170,14508844018487257410519054),(171,86867928686625),(175,85771571175457),(181,123154966519841),(193,8560262142083443261511),(197,5821333838919109726230351664373774),(198,23757471843),(199,100615112966278),(200,94018043199622),(201,842273747645841542),(202,8966099502407942750342),(203,1657522582549143597),(204,14905419600110310195234),(205,92918531571846),(206,95117554827398),(207,99515601338502),(212,1982691),(214,11585037196439035723823),(215,52174511276858908223245567086349860904),(216,1324087979945549830),(217,111225787599529898527817745),(220,86445059002895914815307808),(224,106115422879917),(225,27506087995559712257204238),(229,15637487750),(231,29319845736439718850330655),(234,13355924648406880313355),(235,100617260621971),(236,10994736881380184383498),(238,11544125578),(240,4564076983260720467581598351704078),(242,212523165492200682788326650029407069528578917757329434),(244,76472970648196653763518603),(246,11879669898),(254,106115422920864),(255,86742825904327642453377050),(257,10884056434532260864010),(265,8965941866526252703882),(270,123616834470152191827386402),(275,12886384817),(277,12886352016),(278,15571026037),(280,4317051569788667977746),(282,16241524752),(283,1094475326778867880),(288,1094477524124123270),(289,86441553765684210439553055),(290,1089973376687440038),(292,130304007536784),(296,871610736541905742518072639502),(297,114859759342597481028821024),(298,15034163405),(299,103916131229846),(300,73449143403057154993512534),(301,86446239720617418101612566),(303,13577312604387119996945),(306,453120210480749292626196684832),(309,139100838863020),(312,1032515441575152628214060523546),(321,1139531665762640045),(323,11142189231282564972561),(330,32947102725046836117536802),(341,279803768576604364068803043350),(342,109411771653779054783848495),(347,134703127896208),(350,309519165923762277076183547933),(356,1139514620849135674),(362,87421711687819),(363,139104597016753),(364,1135012671898730652),(366,10551929468961325047834),(369,76169411027718040785748122),(385,16913416316),(386,1026944424864219296),(387,14499591248083033849922),(389,9335151504965135564988),(390,1876192),(393,139101174407312),(398,124256156696710),(400,13577902622674797863020),(405,29319845722916825407553568),(406,1712329),(408,6862837346205176291371),(409,8966135536155247419546),(410,15570886807),(415,133602944999571),(416,7343049349592778218679346689310730),(417,1260128231120705510829534254738980593509589017),(418,990912328303599755),(419,1089991516682862730),(421,62128178864177),(423,130567567578587403869487118),(424,1139544860908806301),(425,35365286459720864111280180),(431,824246703410520199),(445,111234162421339913628229664),(447,106114147680400),(448,127556704985254),(455,1094498968896159890),(457,14206428078128464511811598),(458,819690869933482001),(462,14508844018487257410486289),(463,1135041812513841332),(464,16376398045),(466,9298262516566905512115),(468,827030387648830269847115128846),(474,10604437643),(480,123314123386405014953541657),(481,10588994084000791658528),(487,130872971697813208642609166),(490,13577366650333239771216),(492,100062068351030),(506,2028478672963555933725056765018140),(507,9335079445721964486801),(511,1139536064883155144),(512,1026942225773822109),(513,120407261962387),(514,869297544030838929),(516,1139544311488749772),(517,29319661219454985995280398),(519,1026944424058552477),(521,986394431937814670),(522,9664471121),(524,9298172442926029996188),(532,2535581007247682056356713220931616),(536,139104597278924),(543,981871590654828571),(544,26296350451642499535708185),(545,86446498006576148759052367),(550,1876184),(551,15906472108),(552,105562780344367),(564,91277847339953085911261201),(569,106115422855322),(570,7516987481),(573,9664208945),(574,37783101309046414865981457),(579,12214730839),(580,100615985447050),(583,309519165923789306921090285597),(585,134156727500967),(587,1013416029701955726),(590,1675403390463148084),(598,9298262511619103187123),(600,1982519),(602,224308023181366),(603,12214525976),(618,819741997224288271),(619,14351864145614343323654),(620,14056981996249687916592),(621,14315123789751604543522),(623,15089733908562725388294),(624,15089887040847405711394),(625,3023169),(626,3514655),(627,3547451),(630,3481873),(631,3514641),(633,777482566437148365988521435162),(635,3416349),(636,10551893420373096783894),(637,3383583),(641,98967590600790),(642,3547423),(643,14499591230488700059682),(644,14647165183078376472610),(645,14794739135668052885538),(646,215511930159158),(647,1661881594719895584),(648,16980533464),(649,869298644482187441),(654,19647258394225192691089440),(656,3481903),(659,3219811),(660,86441406191725022686732313),(661,1026919682631098536),(662,3383611),(663,1445717610041507888),(664,103366643826860),(665,1026944424058912928),(666,623976791680422638778923212826),(668,80273610948675),(673,3547457),(674,3219787),(675,1999017),(676,14647165200672710262850),(677,1022604971449958754996294475818),(678,14942313105852063088706),(679,15052993570294320398402),(680,47283362340895),(681,80273610948709),(683,9335142493367834353852),(684,309519165923762285324668370958),(686,3481935),(687,3514703),(689,711649014735487006),(691,12802603372845937917984),(694,3514715),(695,309517351944682983435171766286),(696,139104530088114),(701,3023201),(702,80273610948720),(704,6899798441129537486876),(705,80273610948714),(707,27381350499),(708,7121262966551994310710),(709,8412728727934975844506),(712,34156139382775536758947882),(713,32644945066125572801159182),(714,3481963),(718,27808651518889292021841934),(721,32644945066126123295170586),(722,1292566082363998234),(727,109412398870107956040917039),(728,11585118278274758623261),(729,1026919683100868776),(730,11806208973589243494429),(731,100065692762255),(732,23878683284360327426474001),(733,12765709898993713274909),(735,3416445),(736,102816283836554),(737,12685058215),(738,139100704661673),(740,3383659),(744,14161502355),(760,5866771760855215292440),(761,824246703410593939),(771,98967590600728),(778,34156139261156903793066016),(779,27808651491857247890653213),(794,111225344855148633803726895),(811,80273610948654),(813,819735405792378934),(815,98967590600816),(816,864771402066083904),(818,986391133134307406),(820,14315123807345938333762),(822,1008886590141939808),(823,990912328303370379),(824,9298028311794096201905),(826,14020088509751939129436),(828,864770297587687439),(830,1135006073687965820),(835,1139536065151500448),(839,824252750724522122),(842,138554706919593),(844,1982576),(865,279807093454708262015361998880),(875,864790096045736000),(892,98967590600782),(916,98967590600810),(918,8965959893569615552647),(922,106115422896301),(929,1008885488952279089),(930,12765561280206010277917),(931,105562780868657),(932,12322934001327489499206),(933,125359158403281),(934,19647258394216945615552526),(935,67705232969259177191153689),(936,2312459641490674747247342876098591),(937,10551947470165694996502),(939,8264979067335235330075),(940,3383599),(941,12986944725439260139551),(942,564558994783788007437322297478),(943,981870485908709403),(945,1657443417712099376),(946,264946674421302480245042307086),(947,11806425149669892284448),(948,981870488190722141),(949,73450287164278607306702986),(950,864776897878794299),(951,981834202628743191),(952,10551947470165694996494),(953,86441775180659589822799886),(954,11142315338119512449038),(955,11142671176915900153870),(957,1089994268079480879),(958,37782510941182860168790047),(959,309504657079788838461712367642),(961,8154325639884241059904),(962,15680241395252085268494),(963,14508844000472858901004302),(964,23878388113937700028153887),(965,80273610948694),(966,3514721),(967,2892097),(968,1445708812874547232),(969,24181431311148993462222862),(970,138554706895017),(971,309519165923766780676683456544),(972,3383643),(973,1139516820207960209),(974,4612122915974116933661),(975,3416379),(976,2580767),(977,37782916841612276182507549),(978,1134987379708313724),(980,1139516821147566234),(981,1139536065151606984),(982,29319845686869884500394006),(983,123158188507169),(984,34154552733070276633559054),(985,2914887322415409610766),(986,1139540462862344379),(987,12886392896),(988,12215107614),(989,3547439),(990,16912924796),(991,11585118260681968443421),(992,842270997591875723),(993,2892079),(994,16241918016),(995,16242180192),(996,123157516910679),(997,139104530219186),(998,19647258394225192422604814),(999,3383631),(1001,29319698112943135964528654),(1002,3416411),(1003,139104530268376),(1004,10588913033502559690766),(1005,8389501006),(1006,103916131229862),(1007,1134992872366907451),(1010,106115422937269),(1011,229),(1012,3481969),(1013,1135030266030686301),(1014,94905289007684416478355482),(1016,120410617364618),(1017,13392899209596144156732),(1018,16309354677),(1019,123158188392481),(1021,1026919682966642856),(1022,19647258394225192691040270),(1023,100615985520787),(1024,1013416029702013078),(1025,1445688469694529562),(1026,1026919682631073959),(1027,990912328639144095),(1028,3416427),(1029,134706416476306),(1030,554653357963687748722053480495),(1031,8965986917367544127627),(1032,14020088508102268911676),(1033,13577366650333239574576),(1034,8412728729038447386824),(1035,7084252354570109820987),(1036,1103507267595632840),(1037,1013430876397363357),(1038,125359426838732),(1039,7084387452663326171179),(1040,1026944424931451080),(1041,118760209195168),(1043,720663361889640587),(1044,1094477526070509718),(1045,6752224489640446550161),(1046,100949475383920686996774982),(1047,1094477526070542490),(1048,10551803340134145040398),(1050,123709823721632),(1051,133603213631654),(1052,599229174639565999459586490502),(1053,34156139261164601313984526),(1054,1013397337668722827),(1056,133603213631638),(1057,11806479192865622130720),(1058,1139544861244612796),(1059,819734300642762767),(1060,10551929440923711389721),(1061,1094498968359362743),(1062,10604142622),(1063,1013430876196315281),(1064,1292566082363932698),(1065,23879015370781403396653070),(1066,139104597278893),(1067,11806479192865420607517),(1068,986391685037965471),(1069,13356005721448725102666),(1070,134702725243050),(1071,1292586425275514912),(1072,29319698112917294823981070),(1073,10551803340134145040406),(1074,12765709902292852490266),(1075,711647909250457630),(1076,12766128789284396204058),(1077,29319698112943136233275424),(1078,11806479192865622065184),(1079,102815746965565),(1080,29319698112917294823981078),(1081,106114214789265),(1082,139101174235293),(1083,16980443317),(1085,119861331779735),(1087,120960977617035),(1088,1900633),(1089,8966144560396730990760),(1090,8265010643666361106462),(1091,116010759110803),(1092,1769641),(1093,11544125583),(1094,133605830877365),(1095,16376307923),(1096,309514329630138468605683433504),(1097,10551929462364255281166),(1098,139104530301148),(1099,11142671132935435182094),(1100,279807092790503867725377699857),(1101,309519165813032273038830600224),(1102,133604757135541),(1103,123708816728209),(1104,1508759207657734176),(1106,13577312604388730609711),(1107,1139544312227045589),(1108,123709354016928),(1109,9335151509363786260680),(1110,819708462119526429),(1111,819742553691766923),(1112,114852565058373786924490781),(1114,14056981996249688064074),(1115,1022417731398590602),(1116,16309223605),(1117,819690869933482013),(1118,14020660488893438279745),(1119,15680241428789941633041),(1120,30908242657111673064529238687224348704),(1121,102262097961003),(1122,122407096840658888262115334),(1123,139104597016685),(1124,1026944424931295389),(1125,11806208973589042167833),(1126,122105197422654854925770786),(1127,819741997224173585),(1128,8412728726288392781981),(1129,12214067223),(1130,119861331779730),(1131,1013397337870123150),(1132,1013412731167154318),(1133,6899902026121131114550),(1135,7121294492848293650486),(1136,106114684543121),(1137,103366643761299),(1138,12215050379),(1139,8301904127963610333318),(1140,9298140903431966556219),(1141,76473524235186243129000075),(1142,1360178899908419598),(1144,1950085030084952078),(1145,19647258443765338347929626),(1146,100616455315594),(1147,123155906691105),(1148,837748699420827695),(1149,105563720744993),(1150,138553498378336),(1152,6752224487990373728342),(1153,309517351981630540618521722909),(1156,86871082655759),(1157,13577312602188029493265),(1158,837756402579128347),(1159,837756402579406875),(1160,12987070831177165439005),(1161,14631223386),(1162,12322934001327489499150),(1163,864777994169081871),(1165,986391134678106271),(1167,810742502202261534),(1168,7084391984856363483200),(1170,837756396002205711),(1171,1630427866926506026),(1172,11843219566322291834911),(1173,12322906976431257542670),(1174,986391685037899935),(1175,6715263390865646919705),(1176,139104530301116),(1177,6715263404610951700495),(1178,139104597016748),(1179,86869808095262),(1180,1026944424327389329),(1182,12987016787981905813536),(1183,139101174456496),(1184,1139540460714573854),(1185,139104060137653),(1186,648554082684100624),(1187,981871585487577118),(1188,12765628834750780792858),(1189,1139544860908757149),(1190,1013428676904624273),(1191,1769673),(1192,139104530170044),(1193,14295900304),(1194,1134975281925840971),(1195,710651029405472784137509625887),(1196,123152416579671),(1198,5301854223),(1199,119853277724753),(1200,109412398870107956041179215),(1201,12987016787981637378080),(1202,5801323809674264364125649811922976),(1203,139101174407344),(1204,195614173428586314130256011281),(1206,309519165923789313519502458912),(1207,824246703410618515),(1208,7084252339176946802713),(1209,86871553228939),(1210,7121168378859754864656),(1211,100616052662419),(1212,139101174227101),(1213,106115020087453),(1214,15570804917),(1215,1008885488952279121),(1216,27808651491859996669722653),(1217,864744460205547553),(1218,65893209479055873278173322),(1219,11142545068429752524842),(1220,133603213631657),(1221,9335147001362890719400),(1222,8412557571359201657000),(1223,1013428676904345745),(1224,8412526040113757872262),(1226,990912328102273181),(1227,79170072092719),(1229,15680295474736128458800),(1230,68915671624569631903293594),(1231,68915893003520062491336849),(1232,1094478076094898346),(1233,133603213631623),(1234,100617260589203),(1235,1094478076094898315),(1236,12214526030),(1237,138554707345588),(1238,9335147001365575245992),(1239,819705165262708790),(1240,16980533480),(1241,1008926170479853643),(1243,10551893412126692392977),(1244,837769589873303595),(1248,102265185058839),(1249,14020088509750529499165),(1250,139101174407328),(1252,7583703057),(1253,1982570),(1254,942158),(1255,1982542),(1256,279803768724178316658479456278),(1257,12322780866295170981919),(1258,869298093987979409),(1260,11806425149670160719904),(1261,1441214007528095776),(1263,197919140020263),(1264,1008859096243494927),(1265,23878056036510077672480790),(1267,86444025922138906705526810),(1268,1013416029702013070),(1269,122408351372412926619615298),(1270,123315045737123898500644930),(1276,12953550881),(1277,86444025660926280027340826),(1279,106115422740637),(1280,117570471193471488694116358),(1281,13577312602188029632529),(1283,91280762281347831826866206),(1286,1418650926796947470),(1287,18136064199188363872485390),(1289,12953452577),(1290,8412728726289198088337),(1291,9298140900131283918875),(1292,309514329630138465305336471574),(1294,16980533417),(1298,86441406047601588206510097),(1299,138546787393625),(1300,5234745367),(1303,100617394946216),(1304,106114214764689),(1306,1089975026156232870),(1307,1711506403040542780),(1308,10552235715935009497113),(1310,98968060395688),(1311,1135040162575081622),(1312,1135009369000632363)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96438889430a05 0x6204bc46f08e2 0xc5c22d408d811a 0x15742338369087a) (w 0x13f428081ab1012 0x78e05c84f913c6 0x1c34238812b0072 0x1bc403589b10f7a)) (q (w 0x96635184b10032 0x177c31180a909fd 0x2e4427899509f2 0x20741e388150bfe) (w 0xe437186670e0e 0x1bc41db812b0e12 0x143c24040a980ca 0x2a4382826786ea))) (q (q (w 0xcec19e83390e06 0x1bc43c48259066e 0xedc3de870d08e2 0x6401c88891362) (w 0x1a8c258808d0da2 0xe404b82668153 0x14041bc899a84b3 0x213c27c87bd0bbe)) (q (w 0xf1c40a80b9135a 0x1c3412c8705103a 0x23436887090072 0x12c437883b70256) (w 0x96600c80650d46 0x1bc4035833b03c5 0x964489870d012e 0x4ac03280190072)))) (q (q (q (w 0x78e35184b10152 0xdac1ba84330e09 0x1fa4262848107be 0x13e427e85010b7e) (w 0xe438680970de2 0x12e43de84990172 0x4ac05481e30fae 0x19435184b10032)) (q (w 0x78e1f884288153 0x177c263837909b1 0xbcc1778225053e 0x11c40f1870502ee) (w 0x12ec1db87bd0932 0x1c3401c88891362 0x190c37889ff0c46 0x12c404686d10152))) (q (q (w 0x1c0a0f1c0650d46 0xd940e6833b125a 0x1eec3e78259840a 0xde424085a90b3e) (w 0xaec20285df00ba 0x1bc40f18503012e 0x6405486430e1a 0x19435184b10fea)) (q (w 0x962054c08d0da2 0x96600c81e380ba 0x99e15c82bb0a05 0x9642ef817305dd) (w 0x464055425984ce 0xbbc2e8839b0532 0x128c11c88b904c2 0xde40f1405180a2))))) (q (q (q (q (w 0x2ae01c85df13ce 0xe4055840513f5 0xd8412c86428157 0x734102846b00d6) (w 0x25c05580cf0536 0x99c02885030032 0x14143e785c90de2 0x11fc2d4859f0f76)) (q (w 0x1174231870d012e 0x19435184b10152 0x146385808d0da2 0x221438280b90555) (w 0xbb40bf888102e6 0x1bc436885df05e6 0x6438682190436 0x14410580650072))) (q (q (w 0x99c176408d88c6 0x6438682190da2 0x194028820b011a 0x1961be842480a3) (w 0x22f2046c3e507a1 0x25e311871107e2 0x142054c1a504d5 0xcc447c40ab895e)) (q (w 0x14208cc2070412 0xef42a741e38966 0xefc21342398772 0x23606c808c84b3) (w 0x16d2130c3c7129d 0xb1c32f42678292 0x12bc386426b8586 0x1cec1f5862a8533)))) (q (q (q (w 0xb3e10c82008553 0xb6e177867105e5 0x283218bc7a10f7d 0x1ba2198c7bf01a2) (w 0xce617b82fb08ce 0x1fc21a6c4e30c69 0xe6e00781010ba2 0xa6c0f681c103b9)) (q (w 0xd361a689d8874f 0x1e1a1d8c1711069 0x11444c343bb80b2 0x11fc14c8016879b) (w 0x267c17940178b52 0x10160a188f70f5e 0xca1d2c3a50741 0x4c408e4417895e))) (q (q (w 0x12bc04b442989f6 0x10a42de80330f8a 0x25e1a380cf01ea 0xe461cf888f0721) (w 0x1014057809d012d 0x8f411d80c50fce 0x155c02540978326 0x11841a383ff0522)) (q (w 0x1f9c04b81a908b6 0x94139823b047a 0x86440940978326 0x8f404b87c68523) (w 0x12bc36840978032 0x157419d8914868f 0x105c280870d0e16 0x4744e7806b09f2)))))) (q (q (q (q (q (w 0x1c641a186d2873f 0x180432286f30e06 0xe7c38a86e50cd6 0x25c3f3840504c6) (w 0x8f40578193018a 0x25e00c823d0f8e 0x70449f86951479 0x621cfc233047a)) (q (w 0x25e04b823d0ef6 0xf5c1aa81f7089d 0x44c380440589a6 0x44e39f860f0bd6) (w 0x8d405287db002d 0x4c428281130d32 0x20841eb8337023a 0x342398461019e))) (q (q (w 0x26ac1c8879508ba 0x8ec11980c5015e 0x267c105823d0326 0x144c17781430fce) (w 0x101200bc097073e 0x5c42283fb1016 0x144c11e80970476 0x41c1d34017873e)) (q (w 0x144c177817d002e 0x64c062823b073e 0x5ec1824017812e 0x272a052c8c9113e) (w 0x13e4378410788e2 0x1f1420b86890aa2 0x11fa089c5a90a0a 0x105c1a54107820e)))) (q (q (q (w 0x41e08981070f8a 0x772089c23d0d31 0xc0a11ac08503e2 0x5c0578113020e) (w 0x8cc11e89ab08ba 0x8f40c980c5023a 0x1eac141804a802f 0x29c2318461001a)) (q (w 0x41e20682828097 0x8cc11e804b002d 0x25c3f3802504e6 0x3c44ce40178326) (w 0x12e23a8722804b 0x1c4431182b50f2d 0x25e386870b0da2 0x3ec11984730b65))) (q (q (w 0x5c004808b002e 0x25a045c23d0352 0x46c3f584170072 0x7a42d981db004a) (w 0x22c0d48009063a 0x8f41198273002e 0xe040534025861a 0x29e11e8416812f)) (q (w 0x1f3c1b2805d0d11 0xcec50183790b3e 0x1b4437887030bbe 0x1174053870b0e1a) (w 0x20f43f3808b012e 0x3ec139823d004a 0x20841d24025802e 0x26ac1c88461100e))))) (q (q (q (q (w 0x8ec3f3831d03d2 0x6a400482730466 0x9600b8025047a 0x8ec0128973002d) (w 0x1cfc10c86de802f 0x10544bf8722804b 0x25e00b82788117 0x29e336809d0cad)) (q (w 0x2382078c3ab06cd 0x23dc1dd41138446 0x46e09585e30e86 0x28520c9c9090f0d) (w 0xb742dd41a9889a 0x76e3cc84fb01a6 0x14f42df84cb126e 0x2612119c3eb0a76))) (q (q (w 0x2444d0823d0086 0x21b414f861b0087 0x9ce316821913b2 0x91c0e688cd025d) (w 0x20bc02f829f0fba 0x37411e809105c6 0x212412d8135019e 0x2dc139853b09f6)) (q (w 0x184c30f86290c22 0x23ec30c85ed0c3a 0x130c1e584170966 0x18f415a823280bf) (w 0x193a097c53b03b6 0x276c339423393b6 0x112424e85ab0a16 0x94c26581eb0732)))) (q (q (q (w 0x16f408b81151386 0x8cc06981db09ea 0xb9c0df83eb095e 0x1b6a069c857056a) (w 0x132c08ac6d908e2 0x10c35a411787d6 0x16f408b829f055e 0x34c34e863d03b6)) (q (w 0x105c259810b025e 0x1d4436740438796 0x62c09940d38032 0x12cc069411781c6) (w 0xe3a069c6d9095e 0x268407681cd124e 0x4be20b823d0122 0x62e29882c10dad))) (q (q (w 0x16642828a390bf1 0x62c1628091025e 0x34c35a823d1312 0x1a7431e81150db2) (w 0xf2c20b84b30c3a 0x3b43b540d38086 0xf2c1628091134e 0x62076c417047a)) (q (w 0x17e02180ed00be 0x18e2076c37906cd 0x1a8208ac4b311a6 0xc9c015412f92ba) (w 0x11c4148818b88fe 0x146c0d8800103b2 0x6ec28385090a2a 0x276406b87870562))))))) (q (q (q (q (q (q (w 0x14043f482190ece 0x609a84fb0a76 0x1abc08a812f0032 0x17c31c86590d52) (w 0x17e06984b303be 0x2e400082b30e99 0x1aa432c86390432 0x12cc00c86af0966)) (q (w 0x4259812e8003 0xe3a000c4b30c72 0x45611e884b110e 0x14ac10c82c10c59) (w 0xa7c0d581b50a3a 0xed4414412f839a 0x642e0882f025e 0x4be20b823d0a62))) (q (q (w 0x95c44e887b097d 0x6d422a888310ba 0x14c40978293106e 0x4542258417047a) (w 0xf2c02f8001082e 0x17da000c0d30086 0x197431d86b90686 0x1b1c00c86c10d6e)) (q (w 0x606980010966 0x17e17782bf05b5 0xbcc47081770e85 0xbcc0fa899081a7) (w 0x8dc51a412f90e6 0x5cc112822305de 0x8da0ddc27511c2 0xbbc1798a3503ea)))) (q (q (q (w 0xb5a0ecc27510e6 0xc5c43141db893e 0x17ac1ce865283d7 0x27043c342339482) (w 0x1662eb863b00b2 0x17342f68a250c45 0x5f443a42378c22 0x1e6c4e28a3c848f)) (q (w 0xdfa12bc17f10e6 0x16212dc2f3038a 0x74c37d405991f2 0x2434484815504e7) (w 0x50c0be81770c82 0x265c04e86f50d72 0x2cc13c42838032 0x96c51a81c91046))) (q (q (w 0x2ce14182ef06fe 0x243448485a51061 0x5dc14f86210c82 0xbcc176814302fa) (w 0x1bd411780b30d72 0x1902059c019013a 0x50c0c9c1770326 0x9d405781ab04b6)) (q (w 0x1bd44cb80b304ee 0x273a059c019013a 0x1be44be8455111a 0xbcc0ec887303ea) (w 0x1bd4059817f05de 0xbba059c019013a 0x96e3f389c5025e 0x88e168822305d9))))) (q (q (q (q (w 0x50c37a89970325 0x8bc05781ea8327 0xbba141c27504f2 0x20c411b42938fba) (w 0x81c29184e5046f 0x4d411b89c08563 0x6404e86f4846f 0x64c51486408583)) (q (w 0x25e04b82748327 0x64a16bc457147d 0x5dc0bf8019083a 0x25c0d582c100be) (w 0x8439640b38166 0x1f40f7809a8327 0x268404d81908583 0x1f416081dc8137))) (q (q (w 0x199203ec841001e 0x13f413886f31346 0x1c0432081490262 0x33c14f86cf0c42) (w 0xb1c11e82c505c6 0x64605780b3034a 0x3ec07f80c50329 0xb1c16282e30322)) (q (w 0x1f411e80b3034a 0x97424987dc8323 0x6444c486f8832b 0x64611e8841032a) (w 0x6444d389a30135 0x3ec2c041919082 0x77624f8490832b 0x19ba138c30f0811)))) (q (q (q (w 0x39441542c187f2 0x26e4d3809a81cb 0x76216dc3eb1205 0x3ec41c41d980be) (w 0x34e10580d285bb 0x116a0a3c1470561 0x118c0da8279066a 0x96e12d81d88563)) (q (w 0x28ba181c5930c75 0x1742f343058b8a 0x2bc42082d6861b 0x50c2218135012e) (w 0x2cc0bf85e700b6 0x24c218bc1770c9e 0x88c12282ed0492 0x25c0d281a105a2))) (q (q (w 0x28bc2e182928343 0x91617982ef03ea 0x9d425d848d0561 0x9140e287950392) (w 0x230c14641c985e6 0xabc27e879f0032 0x1b1c221873f121e 0x5f40bb80b30c5a)) (q (w 0x11f400c42458392 0x5dc329864d0527 0xac605982450392 0x6ac28087850031) (w 0x2cc02d82831062 0xc74149862a863b 0xa4e059817d0286 0x272405b82330031)))))) (q (q (q (q (q (w 0x50c149860f0e22 0x724158817f02ee 0x266c3624233848a 0x50c00c82370a02) (w 0x1b2c1bc817d02fe 0x18ec02d82451392 0x8cc05981c902ee 0x140429081188467)) (q (w 0x6ac00c89091062 0x175c2f589750506 0x50c20e82330b9a 0x7240be817f02ee) (w 0x28bc40789aa8233 0xe6c3f2801508ae 0x2cc2f2856f0bc2 0x17ac04b81b7036a))) (q (q (w 0x17344ba85d31212 0x5fc0bb8143083a 0x5608c81c902fa 0xadc2568735145d) (w 0x6d425d84c10746 0x242c18b4233812e 0x148c3ac84e50b3e 0x117400a81ab040e)) (q (w 0x25c00c89090466 0x7240bb817f0232 0xae451740158166 0x520e0c1c105da) (w 0x25c0da81c10416 0x115c26040158232 0x924269842d0233 0x17c15f81c502fe)))) (q (q (q (w 0x25020e4c015012e 0x16448481470492 0x50c0bb817f05d6 0x542e2820b048e) (w 0xdfa02cc1c90032 0x6ac0db805904b6 0x16600a81c90b8a 0x9d40d082570451)) (q (w 0x540e485c500b2 0x24fc168830480b3 0x1640a3c2ed12ce 0x231c1904015802a) (w 0xc2c4b285010fd2 0xc4c230814302e6 0x12ac43b89c5059a 0x1afc39180b30fce))) (q (q (w 0x16600a8019013a 0x28bc16881db0f8d 0x171400c809d00b2 0x1dea02cc147002a) (w 0x1f943fd82bf1342 0x25c0e287e7002a 0x1a2a0d0c059028e 0x174c3498637007e)) (q (w 0x7a408181a10d1a 0x1ed41ef82230166 0x1fec3d48a2f03ee 0x7143f380150fca) (w 0x29c02c8147012e 0x1f943fd88e3036e 0x25c0e287e7002a 0xfe02c82bf028e))))) (q (q (q (q (w 0x11f42f1817903b1 0x1ac19886270e42 0x8bc35f80af0c8e 0x9d404b827911ea) (w 0x27439387230166 0x16601f80150032 0x6404e823f0f8d 0xb2c09740a7802a)) (q (w 0x50c0a282ef0c4e 0x74c390412f8fce 0xe4c10581c10d7e 0x1ac08d812f13c6) (w 0x2bc06186030c8e 0x6dc33680a704ee 0x1c8c02c81ab036a 0x540598019013a))) (q (q (w 0x29e1ba848e80b3 0x5e44ba81eb0c4d 0x7640dd822f015e 0x1afc03a827504f2) (w 0x1d604b81d90286 0x1d408dc7431019 0x6404e87230e4e 0x1d604b803f002a)) (q (w 0x274393811b0e45 0x46e00a803f0032 0x3541f9848b0461 0x6b42d78811098e) (w 0x1e7c40485bf0fda 0x1ac32340d5855e 0x147c100820901a6 0x2c439081d301aa)))) (q (q (q (w 0x1afc08d875d0c4e 0x3c00487e704c6 0x2cc0da81ab00b2 0x6404e87270e46) (w 0x34e01f801500ea 0x2cc4f180af05ad 0x6402f81430356 0x144c4d3820b007e)) (q (w 0x16403a81b50382 0x17441d40d581a6 0xb742f1897f1366 0x1c8c00480b302e6) (w 0x1c8439380b100be 0x5401f8019013a 0x70428989a70416 0x34c02c8075036a))) (q (q (w 0xfc06a8646807f 0x5600a8019013a 0x1dca01fc3bf10d5 0x1b2a02cc2a712ae) (w 0x194c39d871d0ea2 0xcec0e1405f8e02 0x194c38e86cb0e76 0x255438e40758e02)) (q (w 0x24242288154813b 0x25440fd88948163 0x34e4f086468167 0x356327806b0df9) (w 0x1f7c30d82b50d95 0x4be253894a8237 0x1420a3c16d06bd 0x62044c089002a)))))))) (q (q (q (q (q (q (q (w 0x260c21041558432 0xdd4367416d8846 0xdd436341798db6 0x109c1b889ec8343) (w 0x79c26d41bb8846 0xb940df84cb04a6 0xc940f241c185ce 0x71607a858a8387)) (q (w 0x29620783830149 0x104409388351031 0x184447d8042824f 0x1eac46486450ca6) (w 0x1ee400a82611042 0x142021c64b0c86 0x9c0c141c9882e 0x280c03d80ed08ba))) (q (q (w 0xde43f484ed0aba 0x543dc40278442 0x60e257808880f7 0x76631082a50d9d) (w 0x52632781490c59 0x253a0edc37904bd 0x25740f041e5903a 0x1c0c01c870b103a)) (q (w 0x4764e7811d082e 0x10d40ba832d0709 0x69c08e881d0866 0x7cc14d80cf020e) (w 0x12a405082c709a6 0x1202050c855020e 0xcec41d411d8432 0x1eac08381e483c3)))) (q (q (q (w 0x24c2050c0a1034e 0xb1c05089a103e6 0x176422881b28143 0x7c44d041078db6) (w 0x70c21141a783f2 0x15d417382e5084a 0x13f427d84f70a76 0x43403c41b3854a)) (q (w 0xdf4277878d00ca 0xa94401826680cb 0x70e3c789da821b 0x17b430181630bf1) (w 0x7ae0ad862683cb 0xe820f8c8c91035 0x7ce24f8511103a 0x8d20fcc0e307a5))) (q (q (w 0xc0c32641ed83da 0xa7c4d3811a83f7 0x1d9c3c789628403 0x88e13181e28443) (w 0x8a61bc805d1255 0x1dfa0ffc2a703fd 0x7fc3a9826d04d2 0xc43304231854e)) (q (w 0x15f42a985390b06 0x5c44b742338f4a 0xa60148056846b 0x15e21a884f1039) (w 0xf6a11bc14d136d 0x854001424587f6 0xa3c3ba82090496 0x13f4280879f0a42))))) (q (q (q (q (w 0x4de0e98137141e 0x145406f80db000d 0x85410781b1026e 0x1e0e980d70726) (w 0x1dd206dc0d90c39 0x10d206fc67908a2 0x12dc2ff41378822 0xd7c4b785f0841f)) (q (w 0x7940ab8143041e 0x55e0b5860305c2 0x722094c1290065 0x7dc498416b802a) (w 0x72615f816b127e 0x72415f849f1269 0x7c039416b82d6 0x5440089e911ca))) (q (q (w 0x1f2c22989b08393 0x5341ce41e58066 0xfdc02b41f78436 0x27a2107c17f0d0e) (w 0xca084c4970212 0x26bc2ce42158ae2 0x1624499424786f2 0x322124c0150d42)) (q (w 0x4ec09e80710736 0x92e00a80ff0392 0x32406683110025 0x1fc03884371152) (w 0x72409d813d044a 0x78a009c2bb002a 0xfac12340c9802a 0x1a942c485d50492)))) (q (q (q (w 0x32435986af0d42 0x92c00980cf0032 0x4e00a81fd05de 0x1ad2064c1570bf1) (w 0x16c3ec40cd91d2 0x54055405b846e 0x8964a285ce8393 0x8940b281530bdd)) (q (w 0x89618686fc82a7 0xca11bc2230d5d 0x125401942478946 0x92e24f80328493) (w 0xca12bc4a50065 0xe34019425b8716 0x8f611e803284bf 0xca130c4a10065))) (q (q (w 0x2254019423f847e 0x9b6414803284cf 0xca13ac89d0065 0x9c40194283914e) (w 0xa4e19f803284e3 0xca14dc8b90065 0x23ac01942af8f96 0xad64d180328563)) (q (w 0xca15bc9a10065 0x24c401942b9906e 0xafe4d880328577 0xca163c3330065) (w 0x144401942cd92a2 0x84e109803285a3 0xb7216bc4930065 0x11401942dd890a)))))) (q (q (q (q (q (w 0xb864d38032808b 0xca120c2410065 0x14c01942eb905e 0x7760ee803280a7) (w 0xca048c0910065 0x210401941918322 0x26e04d803285db 0xca03ec07d0065)) (q (w 0x2cc01941938326 0xbbe4c580328167 0xca097c12f0065 0x16401941a7834e) (w 0x806100803280b3 0xca0f9c1f30065 0x28740194115822a 0x2b63a380ac8067))) (q (q (w 0x1872181c76d0d8d 0xc1636c86cf05b6 0x55a0c5c18b0901 0xdd4435415782d2) (w 0x1abc41686a0861b 0x24bc2fa43118d5a 0xc5e45d869c8627 0xc7618a835b0129)) (q (w 0x1a7451888df13a9 0xc860a881690c72 0xc9629483bf10bd 0xb4c178897b0b11) (w 0x18e434e85d50c32 0x5440b4816702ba 0x83c2ea42f18286 0x18640ad81590d3a)))) (q (q (q (w 0x17d417886a70822 0x83c35342f18d56 0x18640ad815d0d3a 0x9c2198c5f50d56) (w 0x5a435381210156 0xbc435589790d3a 0x1342199c3310bea 0x1a7444f82d3024e)) (q (w 0x18e40a8814f0d4e 0x1aac2fa83310666 0x1752093c2f10286 0xb4e4bc8127119e) (w 0x175416983950d39 0x5642fa42d3824e 0x49c2ea82d30c32 0x18e40a285f4824f))) (q (q (w 0xb4e45686a6828b 0x17d40ae80570d4d 0xc4c30c81430d56 0xb4c30c415d8c32) (w 0xbc606c853485a7 0xf7c009867f0d36 0x49c0ae83f90d4a 0xbcc30c82d30286)) (q (w 0x2408440138286 0xe0c03f88e71042 0x284c2c4853303fa 0x5740a186ab0026) (w 0x51430c831305a6 0x4e30c83170c32 0x1fe03780710cb5 0x4c0a186ab0149))))) (q (q (q (q (w 0x19fc23e86ac8213 0x1a840a2c0e90d36 0x103c1e288c9063a 0x53431c86af078e) (w 0x50c35581090baa 0x17d400981270d66 0x49e19688d08213 0x49c21d894f1191)) (q (w 0x50c00981090d56 0x19d4197822c8213 0x16841ef88c90b7e 0x49e1b58813086a) (w 0x59c2ea85890641 0x42435381690d3a 0x18e2084c0130bea 0x5a40a8869d12f6))) (q (q (w 0x4242fa80130d4e 0x4c4bd810882bb 0x59405285d482cf 0x50c35581670d3a) (w 0x5760ae85f50026 0x27e20b2c0eb0b15 0x18e40a7869d0596 0x4c08485f502ba)) (q (w 0x1aac0bd80a48027 0x53e0b881648213 0x99c35981450129 0xd641ad86a10d5e) (w 0x175440e83c50e96 0x1aac0b8840f0212 0x49c10d867e828b 0x1acc08485d50d5a)))) (q (q (q (w 0x5c420786af0272 0x49e05581450d56 0x1ab209cc33707b5 0x1964354867f000e) (w 0x3b418d80130d3e 0x2e44db85010aba 0x1754055801300a2 0x49c31c8109108e)) (q (w 0x1e34d86af0d42 0xde405c805b0d59 0x49c31c86af0d42 0x71435281090baa) (w 0x16e2fa80070d56 0xcdc1b280b90259 0x92c1a8412d932a 0x1aca0a2c0ab000e))) (q (q (w 0x4b435281450002 0x5f400382850026 0x1a841bc8639108e 0x14408485d50d5e) (w 0x9a096c05b024e 0x1404464842d085e 0x211c05c89b7025a 0x5f434e86af0d42)) (q (w 0x1aac08485d500b6 0x9e09386390026 0xe202dc0db0da5 0x5a40f540db895e) (w 0x4244b886d48213 0xd1c13641098192 0x863db801f0042 0x1edc490834705d5))))))) (q (q (q (q (q (q (w 0x8601086610082 0x1064ec82190a5d 0x49e08d88170dbd 0x1ad2096c3df1279) (w 0x1b7a08dc1270236 0x1b6436d86b5091e 0xc52093c61d0daa 0x1f9c3d541458fce)) (q (w 0x5963f383fe82bb 0x420b3c7e71039 0x1f9c00640118fce 0x5f63f388aa801b) (w 0x1a1a0e2c7e70801 0x1f9c49c41eb8fce 0xb2e3f3898c845b 0x8a158c7e70561))) (q (q (w 0x1f9c20740238fce 0xbce3f3882085a7 0xc2a189c7e71191 0x1f9c090430b8fce) (w 0x7a63f381e88243 0x201218ac7e70ff5 0x1f9c17743178fce 0x2963f380a485df)) (q (w 0x7c20f9c7e703e5 0x1f9c02b41f18fce 0x83e3f3820e80af 0x53a18dc7e70639) (w 0xd740f9414f8fce 0xb9218ec2cd0576 0x8c04b4321817e 0x1b8a197c1a50047)))) (q (q (q (w 0x21bc4ec43318966 0x74c35b87a90d9a 0x1bbc067846d039a 0x139429d885b0266) (w 0x147c29187591012 0x1a7a199c2fb05ee 0x6ac057826f04f2 0xcd4437874c866b)) (q (w 0x1b8219ac7a90d9a 0x81c19a80cf0f66 0x8140e687750d6e 0x9bc00243358666) (w 0x14142cf813508fe 0x11c442d85990b92 0xccc10383350dde 0xbf417f82fb05ee))) (q (q (w 0xbdc0fc426f8602 0xbdc03b41f985f2 0x58c450407785f2 0x1b9c30f874906ea) (w 0xbd41ef83fb080e 0x235c30f416385ee 0x216a199c0cf01b2 0x1bbc10086eb0fe6)) (q (w 0xbdc1ef83fb07fa 0x1a7c00a86cd05f6 0x23ca100c6e90662 0x1adc30f81d3054a) (w 0x3f408180f311f6 0x1a7c00a86cd019e 0x23c2079c6e90662 0xd8c2ed856100ba))))) (q (q (q (q (w 0x10cc370836b045a 0x1bac10c82f705ea 0xcc434f80150d9a 0x11c17586b703a6) (w 0x1bac10c80f307b6 0x1b34100887f04b6 0x1a14198869f002a 0x50c43640f38dd2)) (q (w 0x150c16884350dde 0xbdc0e9846d0b32 0x1a7c00a86cd05f6 0x9ba100c6850662) (w 0x3d431f88fb00d6 0x8f407ac5c101fe 0x86410086b70322 0xcc434f80150d9a))) (q (q (w 0x1bac07986e90d0a 0x1bac45a88b081e7 0xfec1fe86ef0c3e 0x1b3417d82f707be) (w 0x1ba4198869f002a 0x8f41a280f48403 0x1b3410c86e90322 0x1a14198869f002a)) (q (w 0x11c413386ee81eb 0xb3c002859108de 0x74c23685990f76 0xbdc10c80f50d6e) (w 0xc0417e82ff05f6 0xcc434f80150d9a 0x59c37586e90d0a 0x99a079c20101e6)))) (q (q (q (w 0x119c377846f02c6 0x5436682fb10b6 0x156c40483310d3e 0xbdc07986e70e92) (w 0x1bac37086e905ea 0xdd40ab803e81e7 0x1b3417b82f50dce 0x1bac198869f002a)) (q (w 0x116415c403f8bf6 0xcc434f80f3022a 0x11bc15d86ee81eb 0xbdc374833910b6) (w 0x1a120b1c6eb05f6 0x7e42b5855d13a6 0x3d435b80f30dca 0x80617b82f50dc2))) (q (q (w 0xfe370803f0dc5 0x1adc07983330dc9 0xfc100863f01ea 0x29416c816284df) (w 0xde42ed817503d6 0x15742ca836306d6 0xfc13783d30ad6 0xbdc17a82010c7e)) (q (w 0xcc434f801505f2 0x1b8407986e501ea 0x14485403f8dd6 0x20f405685db08f6) (w 0x4ec4b780c50a72 0xc0417e82ff02e2 0x15843dd80150d9a 0x187c06787cf0b3e)))))) (q (q (q (q (q (w 0x18fc17c83d301b2 0xda42ad87d503f2 0x1bac370803f00aa 0x3cc37282f705ea) (w 0xcc434f80f50d6e 0xc341db82d0815b 0x1b9c03b86ef02ae 0xda42ad87d5015a)) (q (w 0x1bac370803f00aa 0xbdc17a80f30dca 0xcc434f80150d9a 0xfc25786e2807f) (w 0x1840708132807f 0x51c16a866080c3 0x99c36f407781ca 0xaea056c1d3060a))) (q (q (w 0x2b41ef8617053e 0xc1436f861d0676 0x48406f40ad83a6 0x92412182570c7a) (w 0x1b541c383df021e 0x23443483d1045e 0x1414273856d051e 0x168c2cc85970f76)) (q (w 0xcec056846f055a 0x1b7c1e5805b0c3a 0x50202dc1d3060a 0x2144098408d80e2) (w 0x17640a6863c815b 0x94206fc1530bf2 0x9a405640e18ac2 0x193c06788c3021a)))) (q (q (q (w 0x404181862d0d8e 0x3bc07c86db0292 0x1abc04f89a4815b 0x1c3204fc019015a) (w 0x5411b40ad8966 0x97c3f8409f813e 0x27e14c809f001e 0xb9c17281bf035d)) (q (w 0x5b2077c54309ce 0x210a079c7230096 0xa4a07ac3e30f22 0x2b4357870d095e) (w 0x3e646185b8815b 0x2ea080c03f09bd 0xfc2a440bb807e 0x43e01f854c821b))) (q (q (w 0xc1a0a4c03f0cd1 0xfc26b414d807e 0x55e01f835282a7 0x23120b1c03f07e9) (w 0xfc4f541bf807e 0x7e601f89ec83d7 0x2802018c03f0061 0xfc00d4201807e)) (q (w 0x8be01f83c08037 0x6ea11bc03f0471 0xfc0d941bb807e 0x1de00a8076807f) (w 0xb82065c0150195 0x54419241b385ba 0x1960b0806482a3 0x1b12058c12b0161))))) (q (q (q (q (w 0x1ad436386cb0f2e 0x1ef446086ae82c3 0x14425987b7009a 0x27450b88528473) (w 0x92610b8286813b 0x26600a80990dbd 0x13ec29d802505cd 0x33c13b80af0262)) (q (w 0x8f40d282c505c6 0xa7c00c80150dbe 0x19f412e82d6834b 0x69411e82b9036a) (w 0xad404d8276834b 0x6960d28251847a 0x73400c80250a39 0x1e9414f80fb053a))) (q (q (w 0xae415a82510356 0x8f40d286530526 0x1e92012c0150dbe 0x8f414982b50f82) (w 0x9404c86530286 0x26609285f6804b 0x18ea0d2c0af0e99 0x7ea04cc6b90132)) (q (w 0x7520fdc947126e 0xdc14541d5867a 0x207c36c40378512 0x93c194802a84a3) (w 0x15d417382e912c6 0x79c265402b8a76 0x94c05f81990e9a 0x13f42df84fb0a76)))) (q (q (q (w 0xde43b241e7826a 0x17640ac861c84af 0x56c303415982be 0x56e0cf819d0336) (w 0x20c04381c70059 0x13600a804c810f 0x6ea0cdc2a305cd 0x14ec2ba88cb09c2)) (q (w 0x1d3427d820d0422 0xa9c05b806b0a52 0x1d41d7809c833b 0x1cac0ce40758256) (w 0x2dc15586c70ce6 0x6763ab8712813b 0x82204fc09f0af9 0x1aba0cfc189030e))) (q (q (w 0x1a6c30c86ad014e 0xecc3e940a78d42 0x83407741c7875a 0x30606080888413) (w 0xae1ba802b0905 0xac10e82370969 0x14ec4ed82a30542 0x140427d83e10fd2)) (q (w 0x98c3a987ad10e2 0x11fa10ec37501c6 0x109212ec445088e 0x6ea137c36d07de) (w 0xa0427081bb845e 0x167c015422f84de 0x79a015c53b0336 0xee420f8237021e))))))))) (q (q (q (q (q (q (q (q (w 0x2f409a410f875a 0x61c1678672817b 0x66e1f28980830f 0x4ca0f3c3550861) (w 0x67c00d403f807e 0x24a44ed41338f76 0x1c4c3938723054e 0xba211bc6bf0dea)) (q (w 0x1df4044421f843e 0x6860d086b884ef 0x2cc097803305dd 0x73c1ef87690067) (w 0x4bc17742818112 0xf7c1f280b30c42 0xdd4044812f839e 0x151c4af81a10502))) (q (q (w 0x1d4439041cf8496 0x98c35f86f50e26 0x10941ef82cc850f 0x4cc30d857f0592) (w 0x1b1c49282190296 0x52e09586c10d7a 0x3c2140c2810e31 0x140443080890aba)) (q (w 0x38c00c824300d6 0x3c61258547025e 0x1ac27d81c709f1 0x3c433586f30056) (w 0x52c14082190112 0x151c00c8287039e 0x12cc04440f18496 0x180a0a5c3d9025f)))) (q (q (q (w 0x1a9c18e829f016a 0x4bc34d40b5833a 0xecc3e78310839f 0x1d6c43884b30aea) (w 0x38c04482d1076e 0x2d40a58913039e 0x35402c40b581e2 0x166095873f0032)) (q (w 0xa9c4ed81290a79 0x68402c83750e02 0x258436240f192be 0x149c2ba818d0b92) (w 0xf8c000850d084a 0x4ac36586b90d8e 0x554448412984c6 0x2244ae81c68297))) (q (q (w 0x1c04399867b043a 0x16609480590296 0xc8c19483d50069 0x4c201ac545029a) (w 0xeb403381490402 0xd428680e1077a 0x1d6c212826f07da 0x13ec3e787e90f1a)) (q (w 0x14ec29f85410a86 0x1c7438c82a713b6 0x1af433587150de6 0x98c11b80f100b2) (w 0x219201ac183016a 0x1d4c1b082690ace 0xdd439f81ff0ee6 0x3043a9405981c6))))) (q (q (q (q (w 0x16438080e303fe 0x1661ec895f0342 0x702071c27d043d 0x54c2c68199032e) (w 0x37606e8253037e 0x1eb2033c0670179 0x38c03380dd0182 0x14143f485bf00c2)) (q (w 0x15fc2bc85770a86 0x1b1c34d83e3084a 0x1b0432e86cb0d72 0x19e13b86b280c3) (w 0x1ef407a82691431 0x2d402c806100ce 0x16601a81831226 0x67439382310d4d))) (q (q (w 0xd402c86bf0e26 0x16a201ac183016a 0x6e10c82910036 0x15fc49282190265) (w 0xb441db89630032 0x16635c86c10256 0x1b2c00c89250035 0x6840c186c500b2)) (q (w 0x4ac360865d0d8e 0x243c01f862c8037 0x24f408d81c2807f 0x16a202cc3df038a) (w 0x226c24187330266 0xfa030c06b0432 0x19cc09583df038a 0x1141e4403f8e56)))) (q (q (q (w 0xafa033c2d102ca 0xfa033c06708c2 0x274305403f80b2 0x15fc0708371021e) (w 0x1ff4108820d01de 0x1cac39f88c3054e 0xd2400c806b0ce6 0x1114099834e80b3)) (q (w 0x1861ba821900c2 0xfc022814500b2 0x224131801900d6 0xd400d818300ce) (w 0x9bc0878422807f 0x834077857f01c2 0x230c15387fd0422 0x1ac339872b0e7e))) (q (q (w 0xdd40e389d080b3 0x6ba02cc06b00b2 0x75417280bb0f42 0x3bc2a585990a76) (w 0x1614108820d031a 0x7e415381eb0ffa 0x1cac39b873f1186 0x1641ef806b0ce6)) (q (w 0xc7c00c806b00c2 0x2241318067007e 0xfe01a801b0306 0xf7c20381d90655) (w 0x21dc22e804080b3 0x99c37c829f08de 0x86402c80b3059a 0xb442a383b70032)))))) (q (q (q (q (q (w 0xdc1a040598496 0x16142aa824d031a 0xfb40f5810d02ae 0x28dc263837b07de) (w 0x17242df87e90f1a 0x14f429f85410a5a 0xa9c3ed89db0a76 0x1bdc37e80590e02)) (q (w 0x6c0c1803f0df6 0xc2a00dc0350796 0x1ff415f829f08c2 0x64069821903a6) (w 0x1efa01bc7210496 0xdbc0ab8163049a 0x6201fc39706e6 0x2044263803f0522))) (q (q (w 0x14fc29685bf0fd2 0xa9c4ed853b0a7a 0x1c8c01b872711fa 0x1afc1e5812b0e42) (w 0x6c0c186f50e3e 0x135400c401b806a 0xf6404480358816 0x224259812b0d42)) (q (w 0x253417940378036 0x13ca01fc17f086a 0x20c427e879f01a2 0x1a6c30c812b09aa) (w 0x2e40fb85f480c3 0x83c2ea86af1372 0x12cc00380610d66 0x4ac00a80190112)))) (q (q (q (w 0xd400a83d8800f 0x4bc35386a10112 0x1e0958015000e 0xbca01ac1010b0d) (w 0xfe01f8057078e 0x15e21b88350709 0xe600984b30071 0x32a003c015000e)) (q (w 0x18615781dd0146 0x12ea033c2f10c31 0x186030824b08a6 0x1fc04ec47d0ba9) (w 0x1a8420184130cfe 0x41449e407f802a 0x29c03f86a507c6 0x1abc1ec80610d66))) (q (q (w 0x18e435086a70d36 0x60c0268015000e 0x16c438b407f8446 0x281a051c73b0c56) (w 0x4f2053c01910ce 0x2d60a1813b0b6e 0x2ee09780150d59 0x1e449e81110519)) (q (w 0x1e7c277878d00ca 0x86c3ba851f0a46 0x644dc805d0d5e 0x2ec34d816f0c32) (w 0x5cc2ea86a106ee 0x1c31c801300fe 0x19600a812f0d4e 0x5401f809d0031))))) (q (q (q (q (w 0x1fc3d186a480ff 0x18435984710d42 0x5dc35786ad0392 0x1a6c01386390c32) (w 0x5400380650446 0x50c09b88fa800f 0x37c44f88fa80c3 0x292030c06102ce)) (q (w 0x29406f406582f6 0x23ea03fc14311f6 0x6240c3409d814a 0x11c4159818a8177) (w 0x1e340968266817b 0x27641a6854108de 0xf7c23786c28183 0x30414f82cd0576))) (q (q (w 0x32e0b882d28183 0x1741bc846506c9 0x11a2068c24903b6 0x30432040d38436) (w 0x37631e86470c9e 0x38639d80d10bd5 0x38e09a87710edd 0x942078c8310bd9)) (q (w 0xb5431340f5800e 0x15fa080c7f70cda 0x8242bf40ef81de 0x2f612780bc820b) (w 0x43611f825f0429 0xf9c28e83270009 0xa440e9804107d2 0x189431584711022)))) (q (q (q (w 0x24a020c2190c62 0xaa43a284c90712 0x1a9a049c7170146 0x1c34e8639006e) (w 0x102c04440378446 0x1b3c36a8179122e 0x6401b80070036 0xc406e86528037)) (q (w 0x18f432786470c9a 0x6400d863b0c92 0x1ae200dc0070306 0x764479403784e6) (w 0x1c35c875f006e 0x114433c87648147 0x1c0202dc05b00ee 0x1bec05180310066))) (q (q (w 0xce10c86b90dee 0x1ad206ec06f0281 0x1c34e86cf00b6 0x7cc218405b8446) (w 0x43e12582d104aa 0x34c2ec8077024e 0x17e412c857f0f76 0x1b3c34e81790db2)) (q (w 0x6c11180070d6a 0x34e04480190306 0x30435980310d59 0x88c34d86a90d42) (w 0x44600c80d30306 0x92c02c83a10065 0x1bdc37d80310e02 0x34c0c180070d72))))))) (q (q (q (q (q (q (w 0x9642fb40338032 0x1b1414885a70f1a 0x16606083750d96 0x1f3c3dd80bb0055) (w 0xb3a015c2190ac2 0x1eec0d5886d1482 0x258c2bf82790a86 0x25643028030824f)) (q (w 0x46a018c3bf144e 0x276443680e105aa 0x15e42a187bb0fd2 0x8cc01889630afe) (w 0x86400380c50186 0x6c02c802b0182 0x22406981110066 0xc2015c1830032))) (q (q (w 0x34c01980590182 0x49c0c180190112 0xcc06080590056 0x22406982190222) (w 0x372015c1830032 0xbc1a7403181fa 0x1c0458451044a 0x22411186af0dfa)) (q (w 0x1222017c02b0032 0xac35780ad0062 0xc6017801b0446 0x18b40a382d50af9) (w 0x1cdc461833b0336 0x1b6c01780310e32 0x1bf405686c7000e 0x6c111802b0d5e)))) (q (q (q (w 0x77c077402f8032 0x21dc1ef865f01e6 0x151c12a84610862 0x1cac12582d10562) (w 0x1bf436380070db6 0x3f40c180191186 0x1abc01780c50afa 0xac00d80ad0446)) (q (w 0x1e7408289108063 0x1db431680310e7e 0x1b1c00386db0e56 0x60c11188c30096) (w 0x922018c0190056 0x22c2f382590f86 0xcec0cd40338dfa 0xb5431680310e32))) (q (q (w 0x182c39b88c30066 0x22401780c50afa 0x1b1c05686fd0032 0x1c01586af0db6) (w 0x1c9a00dc01b0446 0x99414f82a7063a 0x1b5439180190e42 0x60c00d86a70d7e)) (q (w 0xc6a00dc223000e 0x15c1d88437061e 0xae0b883fd01d6 0xbe2eb80d10d89) (w 0x13ec32682430e2d 0x2764479853b03a6 0x167c3b140318432 0x3d4220861c8067))))) (q (q (q (q (w 0x1c35a863d0bf2 0x14a403580f08097 0x204c1b5843280af 0x15c32680430ca6) (w 0x13ec3f481b90132 0x8644ec853b0a7e 0x1c168811b0096 0x6c00c81830112)) (q (w 0xa7c166811a8087 0x23c01a4059800e 0x74c0d688f30a96 0x1ddc326806300d2) (w 0x6e404c80bb00ae 0x14ec27d87590a5a 0x164025821913b2 0x19402183c705e6))) (q (q (w 0x60c00d80190112 0x33c3c18138806b 0xde4058847d0f26 0x1b3c2ec80f50db2) (w 0x6c20e86b50c7a 0x242400384510796 0x29c1d488968097 0xcc27d87590f9e)) (q (w 0x242400384510112 0x602019c019006a 0xdac21c843307fa 0xd400d80070066) (w 0x177405b839c8067 0x34201bc0370bfa 0x14042b085a90a42 0x2642eb86c50266)))) (q (q (q (w 0x15e01b89090d82 0x172c099856101d9 0x18e44985290c0a 0x21b414f82cd01c1) (w 0x14842ae853b13b6 0x18c28084fb0fd2 0x18e484803700ae 0x1d9c46583190529)) (q (w 0xd9c08e84830ffa 0x74c2af853b0b3e 0x1934291875906f2 0x19042f787770b9e) (w 0xbcc031863b0c66 0x24240258033078e 0x224003803508a2 0xce00d80190306))) (q (q (w 0x245c36981170db1 0x88c00386b50c7a 0x46c0ae8058806b 0x10fc018404b800e) (w 0x276429d84fb0132 0x10c1e380a30096 0xd410c808900ca 0x640c1801b0066)) (q (w 0x15c1e180e28063 0x1902021c9090432 0xb4402f804303f6 0xd410c80890446) (w 0xc448481830066 0x95c32640578032 0x18ec32086450b9e 0x57403a40599212)))))) (q (q (q (q (q (w 0x16401b80630086 0xc44848057078e 0x22401980350432 0xc600d80190306) (w 0x19400183030359 0xf34465820d0422 0x148429d80d70726 0x13ec46187370f3e)) (q (w 0x2dc09284fd0a02 0x6c044860b095e 0x1c36d872b0446 0x35432786fd0d8e) (w 0x10d2001c0310032 0xc60ba898f05e6 0xf141e382f30241 0x98425e40318062))) (q (q (w 0x60c00181750352 0x19c35240338036 0x994049873a806b 0x16fc3f48041006a) (w 0x14f429f852d0f32 0x58406689d90a76 0x48402583df02ba 0xcc1e283c70112)) (q (w 0x1c03280190062 0x60c001801b0446 0x17541bc82388067 0xcc11180070d42) (w 0x1b6423e86de806b 0x1c35a86cf0bb2 0xbe01786b8806f 0x76c03c81cd0091)))) (q (q (q (w 0x1ca41bc805d0b72 0xbc13285e50df6 0x1d643e787e909da 0xdc4ec853b0a7e) (w 0xb6401a88890536 0x11440a782d10236 0xc00d80190456 0xd601980070306)) (q (w 0x1a842ea89b90b71 0xcc11180070d3a 0xd41e3804b0032 0x6c0c18003029e) (w 0x12608684888087 0x7440de82030361 0x280c01487cd06ca 0x18241bc805d0b72))) (q (q (w 0xbc13285e50df6 0x1d643e787e909da 0xdc4ec853b0a7e 0xd2416080430092) (w 0xd41e381670096 0xf2c0a7801908a2 0xc00d8223000e 0x25a2014c0330306)) (q (w 0x1a842ea86191372 0x1c34e869b004e 0xcb418940358446 0xc0b882d3086a) (w 0x24c04440438036 0xbc07082650082 0x1f3c3cc85bf0fd2 0x14f429f87590a5a))))) (q (q (q (q (w 0x46c05189d90a76 0x88c16880370086 0x6401a800708a2 0x6c01981830052) (w 0x1b641bc805a806f 0x1c36785d90da6 0x151c3ee82ee8087 0x57405982cd08b2)) (q (w 0x992024c0530496 0x1ae437d8701054e 0xc6c07382128097 0xd40b8831303e2) (w 0x994049804080a7 0x16fc3f4802f01c2 0x1d6429687cf0f32 0x276429d853d0a7e))) (q (q (w 0x12402580530236 0xf141e380890086 0xa400c8035006e 0x88c00381830066) (w 0x122014c0030036 0x11bc1ef8283106a 0xb6c2d186170e7e 0x1cdc00c81d30676)) (q (w 0x1c6404480d9095e 0x19401883030c5a 0x6c363800702ea 0x88c01486af0dfa) (w 0xc0c07c402f8006 0x1c36d801b0056 0xbc2f380030dfa 0xc0a019c0190052)))) (q (q (q (w 0x1d942dc836b0196 0xcc38c87371186 0x179c00c8451044a 0x1b6c36386fd005e) (w 0x6c00380030052 0x27400387af0007 0x6e0018143000e 0x6c001800701bd)) (q (w 0x1dc0b481008037 0x324084810b01ca 0x1c3fb814306be 0x20a014c2230026) (w 0x12f40e583c5045a 0x1064043402f8976 0xbc130824b045a 0x63c03788270076))) (q (q (w 0xd7c052803112ee 0x88c009814301b6 0xbe001801b0052 0x39c0c780c5027d) (w 0xe14189835b012a 0xb4c4a98235065a 0x88c009801b0052 0x6e001802f0286)) (q (w 0x6c0af81590bf1 0xe0018007005e 0x1d3a003c26f0375 0x1fdc064835f05aa) (w 0xa14001401b8286 0xbe16180028053 0xa019c1030005 0x3ec001403581fe)))))))) (q (q (q (q (q (q (w 0xee0748002806f 0xa020c0f70005 0xa740014043852e 0x12e11e80028093) (w 0xa029c23b0005 0x236c001405784da 0x16e46c800280b3 0xa02fc92d0005)) (q (w 0xb2c00140639242 0x19e15b800280cb 0xa034c2b90005 0x6540014075858e) (w 0x1e6171800280ef 0xa041c9ff0005 0x90400140878b82 0x22e17580028113))) (q (q (w 0xa036c06d0005 0x14c4001408f83d2 0x24604880028127 0x204ac39b0005) (w 0x64400140018052 0x25e04b80028053 0xa00bc0170005 0x26c001409985da)) (q (w 0x27642c80028137 0xa03ec07d0005 0x28400140a38326 0x2960d380028143) (w 0xa053c1150005 0x7f400140ad82d6 0x2ce48d80028163 0xa05bc1b30005)))) (q (q (q (w 0x8400140bb856a 0x30619780028043 0xa011c0230005 0x9400140c984d6) (w 0x6e00d81088007 0x960bc81510bf1 0xd1a065c1b5012d 0x46404b40cd802a)) (q (w 0x15fa068c963076e 0x1c1438380d10266 0x273410c806b095e 0xa6400c80ab019a) (w 0x1f3405e87b081a7 0x69413d40bd8432 0x1be418b821900d6 0x24c14f802f0dae))) (q (q (w 0x19600a80a100ca 0x131a049c0cd0155 0x142c7849b017e 0xdcc1b789df037a) (w 0x11c414880bd114a 0x97438587110cce 0x12bc1e785a90b8e 0x98c03580930432)) (q (w 0x2ac06980cb00ca 0x197a002c9cd0032 0x24e05080c90152 0x25a002c0050531) (w 0x3442bf87bb11da 0x1442640978432 0x247c01780a8800b 0x734021402f8142))))) (q (q (q (q (w 0x5c3a680d7053e 0x8bc1904017815e 0x15d4003820d0422 0x11c02440078a76) (w 0x12021c7f107ba 0x1ffc244400581b6 0x1c1404b80551202 0x23c378870d0da2)) (q (w 0x14400280190196 0x177c02e80968093 0x1bc438686d10e0a 0x1be03788ae80ab) (w 0x1c0a024c4af0091 0x18541f1829f016e 0x86438584710d86 0x1bc4386878b06ea))) (q (q (w 0x12bc1a387050e22 0x25c02981d6812f 0x314046805480a7 0x124002801900a6) (w 0x12024c4af0156 0x12401b80410912 0x1e2a024c0050156 0x36c0244053895e)) (q (w 0xa7c0e6805e8093 0x150c3dd89d9040a 0x17cc00d802080ab 0x4f200dc143027a) (w 0x724024405f80e2 0x5d403981408093 0x14065808e80e3 0x16a402a870280e7)))) (q (q (q (w 0x1741bc81db0ab2 0x1c2c38885df08e2 0xd1c25786f10e1a 0x64002808d88a2) (w 0x2ac029883d00e6 0x1c2029c0050092 0x14c00785f30186 0x3e02480050156)) (q (w 0x232029c17500bd 0x2ac02980230142 0x640028049001e 0x18a007c1c901b6) (w 0x10401b807702b6 0x10401b84888093 0x160558005001e 0x2c408988730019))) (q (q (w 0x13e40578098801b 0x3e00280290032 0x9636a80250d9d 0x1a8435383d90815) (w 0x6402884b309aa 0x2762020c7b90f5e 0x103416686af053e 0x1400c82d102ce)) (q (w 0x1ef402786ae80a7 0x186427d853b00a6 0x12cc26a8027026a 0x6402880b90f6e) (w 0x1063dc80390082 0x9600c80250da1 0x86410381ab00d1 0x792027c0050032)))))) (q (q (q (q (w 0x1402080538096 0x1c00b809880bf 0xc30587230e56 0x94027819f00be) (w 0x3c280852109f6 0x1ebc002802900d6 0x258a003c0190082 0x24dc32786350af6)) (q (w 0x18f43238643077e 0x17c00180070bde 0x10401480190f5e 0x14840274007800a) (w 0x64007806b0a02 0x19200bc0050052 0x31c04c402580c2 0x116022822c809f))) (q (q (w 0x7d4265808507be 0x11202fc005053e 0xc540f68081085e 0x29400e805f00ce) (w 0x6dc01180c100ae 0x41c02780090146 0x42df87e90da6 0xa400784fd0a02)) (q (w 0xc238807d0da2 0x1c31e80cb004a 0x1b6c00280410032 0x3e003807f0db2) (w 0x12c04c83b5010d 0x2ec04f401d800a 0xc00087190066 0x1438680cb0126)))) (q (q (q (w 0x74003807f002e 0x158a007c041001e 0x432280330176 0x1f4065802f0006) (w 0x74003807f000a 0x600786430082 0x1bc05a800b0111 0x1408487f70076)) (q (w 0xde40f086d2800f 0x11442ec867900da 0x5f4090846f06aa 0xb441e3816702ba) (w 0x1b64367824b04e2 0x2e00c80050db6 0x12c059868f0131 0x14087400f800a))) (q (q (w 0x25b41ef806c802f 0x3c00d829f008e 0x12c01a80b3013a 0x48c0b6401b800a) (w 0x1b4c21e83e312c2 0x5c001801b014e 0x400286db0db2 0x1b441df87b70d9e)) (w 0x1d2001c5f90daa 0x27403c897d08a6 0xdc04b006a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1573022),(1,15033958464),(2,115),(3,1008911881862373409),(5,1139534413669064768),(6,869282699684225159),(7,120408805466250),(8,98967590600843),(9,12214255649),(10,1581239),(11,2072800),(12,46),(13,76170407174417667230761074),(16,864778549428609088),(19,123707273224246),(21,1013430323353198736),(24,123709756268689),(26,14698143899),(27,10671579275),(28,1490977),(29,10671595675),(31,1013430325634924689),(33,120410617561242),(36,864778550032515105),(37,12282388594),(38,1581162),(40,1491030),(41,16980041842),(42,8782825624177350876732100889018382),(44,819742553758810166),(45,123705729720462),(52,12282282098),(54,120960977551519),(61,12953305118),(62,12282126450),(65,12953313437),(68,84671657459826),(69,100616723710066),(72,103366375194738),(74,1794195),(76,12282151026),(77,846777345394131058),(78,120409141166239),(83,124259445170290),(86,2072769),(89,120408470012063),(90,819742553691799585),(92,12215107607),(101,1499305),(144,1013430876665798801),(168,29319661219454987001913369),(174,139103322218696),(175,85771571175457),(190,1139544861982859464),(241,1490999),(243,1139544862049927371),(272,279803768576604373966018437152),(273,55),(275,12886384817),(276,100949475383917387656323089),(290,1139534415481356442),(291,16443154546),(293,16980549746),(300,12986944724889504055321),(301,120410819158130),(312,139103322153074),(314,115461003321458),(328,111225787599529898595065903),(350,309519165923762277076183547933),(358,139102986403954),(360,16980312178),(431,824246703410520199),(492,100062068351030),(552,105562780344367),(579,12214730839),(603,12214525976),(618,819741997224288271),(636,10551893420373096783894),(654,19647258394225192691089440),(686,3481935),(695,309517351944682983435171766286),(735,3416445),(987,12886392896),(996,123157516910679),(1006,103916131229862),(1012,3481969),(1024,1013416029702013078),(1032,14020088508102268911676),(1033,13577366650333239574576),(1054,1013397337668722827),(1093,11544125583),(1100,279807092790503867725377699857),(1115,1022417731398590602),(1119,15680241428789941633041),(1130,119861331779730),(1138,12215050379),(1188,12765628834750780792858),(1236,12214526030),(1258,869298093987979409),(1268,1013416029702013070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x76053845900d1 0x2c010805b0036 0x1edc001800500fa 0x204c35940038002) (w 0x15e413f87e90d5a 0x8641df82590442 0x1f244d484b706ea 0x1440038017090e)) (q (w 0x1e00c80030002 0xfec12281e70999 0x1aca005c0050496 0xde400585a90522) (w 0x1ab401a86af00aa 0xc42ea805d042e 0xc0f180190d42 0xd404a80b5000e))) (q (q (w 0x22642ea400b8002 0xb34090846f053e 0xb441e3815d02fa 0x4c002824b04e2) (w 0x6e00c86af0432 0x1a9400d82bd0d65 0x1ab401386190d5e 0xc0f180130d42)) (q (w 0x4003800b0032 0x89c0168084800f 0xb7c18483570346 0x47c0c280170836) (w 0x10c036813d04b6 0x7bc023888b007a 0x3c059809d0012 0x1c0258001006a)))) (q (q (q (w 0x1404c4009800a 0x235425f400b800e 0x4422a824704ea 0x7bc05380cb00d2) (w 0x26c45b80370116 0x29c00580c50186 0x2400280070002 0x1402980068013)) (q (w 0x14740d587dc8017 0xa7c015845105be 0x27441e81cd03de 0x12c01a800f0166) (w 0x2c00e8019000a 0x1c0018001000a 0x7bc44540098012 0x140458091027a))) (q (q (w 0x1241af815e8017 0x240a1800b0076 0x60008003000e 0x5fc01f4003815a) (w 0x2603d8000800f 0x641ba815100a1 0x140410d88be8017 0x2e400384f90baa)) (q (w 0x9c30c856f0d4a 0x1abc238800b0d4e 0x1a842fa86b30d5a 0x54004822309aa) (w 0xe00080190006 0x222003c1730019 0x20044f488e5003e 0x160008015000a))))) (q (q (q (w 0x82c10d89d50ba9 0x20441ec8481053e 0x64357804d08e2 0x186435386b307e2) (w 0x1fa42df80150106 0xfc421185790aee 0x2b402886b3077e 0x88c30c85f50d4e)) (q (w 0x400a80030106 0x157411485d48013 0xfac4a4856b000e 0x33c01a80590d4a) (w 0x1a8405680050d66 0x186400c86af0d5a 0x5400180830446 0x5401c80090002))) (w 0x2 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u55 := (R u119 Z2806 119)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u115 Z2837 115) 119) 127)
  have u117 := (R u127 (R u119 (R u115 Z2843 115) 119) 127)
  have u103 := (R u127 (R u119 (R u115 Z2849 115) 119) 127)
  have u87 := (R u127 (R u119 (R u115 Z2850 115) 119) 127)
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1151 u31 31) u55 55),Z2362,(R Z3930 u76 76)⟩,⟨Z400,Z1406,(R (R Z2883 u55 55) u64 64),(R Z4018 u87 87)⟩,⟨Z663,(R u34 Z1716 34),Z3464,(R Z4113 u103 103)⟩,⟨(R Z824 u76 76),Z2052,Z3765,(R Z824 u76 76)⟩⟩,⟨⟨(R u65 Z126 65),Z1202,(R (R Z2456 u47 47) u64 64),(R Z3949 u103 103)⟩,⟨(R u65 Z450 65),Z1501,(R u124 Z2994 124),(R Z4038 u103 103)⟩,⟨Z718,(R u34 Z1800 34),Z3540,(R Z4136 u117 117)⟩,⟨(R u82 Z906 82),(R u98 Z2154 98),Z3827,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1280,(R (R Z2539 u97 97) u117 117),(R Z3969 u103 103)⟩,⟨Z531,Z1532,(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),Z4057⟩,⟨(R (R Z776 u95 95) u111 111),Z1874,Z3618,Z4166⟩,⟨(R u18 Z983 18),Z2236,Z3875,(R u18 Z983 18)⟩⟩,⟨⟨Z315,(R Z1337 u92 92),(R u124 (R u115 Z2681 115) 124),Z3988⟩,⟨Z633,Z1606,Z3328,(R Z4079 u103 103)⟩,⟨Z792,Z1962,Z3688,Z792⟩,⟨(R u18 Z1081 18),Z2331,Z3908,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z1155 u31 31) u55 55),Z2367,(R (R Z3935 u76 76) u117 117)⟩,⟨Z406,(R (R Z1469 u31 31) u61 61),(R u59 Z2916 59),(R (R Z4023 u87 87) u107 107)⟩,⟨Z669,(R u98 Z1735 98),Z3489,(R Z4117 u107 107)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2065,Z3793,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨Z146,(R (R Z1231 u87 87) u120 120),(R Z2461 u64 64),Z3953⟩,⟨Z472,Z1506,(R u124 Z3003 124),Z4042⟩,⟨Z723,(R u34 Z1813 34),Z3561,(R Z4144 u117 117)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u59 Z2173 59),Z3832,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z247,(R u18 Z1290 18),(R u34 (R u18 Z2561 18) 34),Z3973⟩,⟨(R (R Z562 u76 76) u107 107),Z1536,(R (R Z3200 u61 61) u64 64),Z4062⟩,⟨Z780,Z1905,Z3633,Z780⟩,⟨(R u82 Z1009 82),(R (R Z2271 u76 76) u107 107),Z3881,(R u82 Z1009 82)⟩⟩,⟨⟨Z319,(R u59 Z1351 59),(R (R Z2722 u55 55) u61 61),(R Z3996 u107 107)⟩,⟨Z647,(R (R Z1631 u31 31) u64 64),Z3378,(R Z4093 u117 117)⟩,⟨Z796,(R (R Z1984 u47 47) u55 55),Z3735,Z796⟩,⟨(R u18 Z1094 18),Z2337,Z3915,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1187,Z2371,Z3940⟩,⟨(R u1 Z424 1),Z1479,(R (R Z2959 u123 123) u125 125),(R Z4027 u87 87)⟩,⟨Z691,(R u98 Z1740 98),Z3496,(R Z4123 u107 107)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2114 u97 97) u107 107),Z3801,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1259,Z2479,Z3960⟩,⟨Z513,Z1513,(R u63 (R u59 Z3031 59) 63),Z4047⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1839 98),Z3594,Z4148⟩,⟨(R Z941 u51 51),(R u59 Z2186 59),Z3852,(R Z941 u51 51)⟩⟩,⟨⟨Z281,(R u18 Z1302 18),(R u98 (R u82 Z2587 82) 98),Z3978⟩,⟨Z621,Z1541,(R (R Z3226 u125 125) u128 128),(R Z4068 u107 107)⟩,⟨Z784,(R u98 Z1932 98),Z3661,Z784⟩,⟨Z1037,(R (R Z2300 u47 47) u61 61),Z3899,Z1037⟩⟩,⟨⟨Z331,(R Z1362 u31 31),Z2755,(R Z4008 u117 117)⟩,⟨Z652,(R (R Z1656 u95 95) u128 128),Z3399,(R (R Z4103 u103 103) u107 107)⟩,⟨Z807,Z2016,Z3745,Z807⟩,⟨(R u82 Z1108 82),Z2345,(R Z3921 u76 76),(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1191,Z2380,Z3944⟩,⟨(R u65 Z443 65),(R (R Z1496 u95 95) u125 125),Z2965,(R Z4033 u87 87)⟩,⟨Z698,Z1751,Z3517,(R Z4129 u120 120)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2137 34),Z3809,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z221 65),Z1268,(R (R Z2486 u111 111) u128 128),Z3964⟩,⟨Z522,Z1527,(R (R u124 (R Z3118 u123 123) 124) u128 128),(R Z4053 u103 103)⟩,⟨Z751,Z1855,Z3613,(R Z4159 u117 117)⟩,⟨(R u18 Z971 18),Z2224,Z3866,(R u18 Z971 18)⟩⟩,⟨⟨Z308,(R u82 Z1323 82),(R u119 (R u115 Z2633 115) 119),Z3983⟩,⟨Z628,Z1549,Z3318,(R Z4074 u117 117)⟩,⟨Z788,(R u98 Z1943 98),Z3680,Z788⟩,⟨Z1048,(R (R Z2325 u111 111) u125 125),Z3903,Z1048⟩⟩,⟨⟨Z377,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2799,Z4012⟩,⟨Z657,(R u34 (R u1 Z1668 1) 34),Z3456,(R Z4107 u103 103)⟩,⟨Z817,Z2021,Z3761,Z817⟩,⟨(R u82 Z1119 82),Z2357,(R Z3925 u76 76),(R u82 Z1119 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1152 u55 55),Z2363,(R Z3931 u76 76)⟩,⟨Z401,Z1411,(R (R Z2884 u55 55) u64 64),(R Z4019 u87 87)⟩,⟨Z664,(R u34 Z1719 34),Z3465,(R Z4114 u107 107)⟩,⟨(R Z825 u76 76),Z2055,Z3767,(R Z825 u76 76)⟩⟩,⟨⟨(R u65 Z128 65),Z1222,(R (R Z2458 u47 47) u64 64),(R Z3950 u107 107)⟩,⟨(R u65 Z452 65),Z1502,(R u124 Z2995 124),(R Z4039 u107 107)⟩,⟨Z719,(R u34 Z1801 34),Z3542,(R Z4137 u120 120)⟩,⟨(R u82 Z907 82),(R u98 Z2157 98),Z3829,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1282,(R u34 (R u18 Z2551 18) 34),(R Z3970 u107 107)⟩,⟨Z550,Z1533,Z3177,Z4058⟩,⟨Z777,Z1877,Z3619,Z777⟩,⟨(R u18 Z985 18),Z2241,Z3877,(R u18 Z985 18)⟩⟩,⟨⟨Z316,Z1341,(R u124 (R u115 Z2682 115) 124),Z3991⟩,⟨Z634,(R (R Z1628 u31 31) u64 64),Z3335,(R Z4081 u107 107)⟩,⟨Z793,(R (R Z1979 u47 47) u55 55),Z3694,Z793⟩,⟨(R u18 Z1087 18),Z2332,Z3909,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1182,Z2368,(R (R Z3936 u76 76) u120 120)⟩,⟨(R u1 Z417 1),(R (R Z1470 u31 31) u61 61),Z2921,(R Z4024 u87 87)⟩,⟨Z671,(R u98 Z1736 98),Z3491,(R (R Z4119 u107 107) u117 117)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2096,Z3794,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z159,(R (R Z1232 u87 87) u120 120),Z2472,(R Z3956 u117 117)⟩,⟨(R (R Z507 u66 66) u76 76),Z1507,(R u124 Z3004 124),Z4043⟩,⟨Z724,(R u98 Z1827 98),Z3579,(R Z4145 u120 120)⟩,⟨Z917,(R u59 Z2178 59),Z3847,Z917⟩⟩,⟨⟨(R Z270 u2 2),(R u18 Z1293 18),(R u98 (R u82 Z2577 82) 98),Z3974⟩,⟨Z588,Z1538,(R (R Z3201 u61 61) u64 64),Z4064⟩,⟨Z781,(R u34 Z1916 34),Z3635,Z781⟩,⟨(R u82 Z1012 82),Z2276,(R Z3895 u76 76),(R u82 Z1012 82)⟩⟩,⟨⟨Z320,(R u59 Z1356 59),(R (R Z2724 u55 55) u61 61),Z3997⟩,⟨Z648,Z1646,Z3388,(R Z4095 u120 120)⟩,⟨Z797,Z2011,Z3738,Z797⟩,⟨(R u18 Z1095 18),Z2339,Z3917,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1188,Z2374,Z3941⟩,⟨(R u1 Z426 1),Z1481,(R (R Z2960 u123 123) u125 125),(R (R Z4029 u87 87) u117 117)⟩,⟨Z692,(R u98 Z1742 98),Z3498,Z4124⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2128 34),Z3803,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1262,(R (R Z2482 u111 111) u128 128),Z3961⟩,⟨Z517,Z1515,(R u63 (R u59 Z3037 59) 63),Z4049⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1841 98),Z3595,Z4151⟩,⟨Z951,(R u59 Z2190 59),Z3854,Z951⟩⟩,⟨⟨Z293,(R u18 Z1303 18),(R u119 (R u115 Z2621 115) 119),Z3980⟩,⟨Z622,Z1542,(R (R Z3227 u125 125) u128 128),Z4069⟩,⟨Z785,(R u98 Z1936 98),Z3663,Z785⟩,⟨Z1038,(R (R Z2302 u47 47) u61 61),(R Z3900 u87 87),Z1038⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z1381,Z2756,(R Z4009 u120 120)⟩,⟨Z653,(R (R (R Z1657 u92 92) u95 95) u128 128),Z3434,(R Z4104 u103 103)⟩,⟨Z811,Z2017,Z3756,Z811⟩,⟨(R u82 Z1109 82),Z2348,(R (R Z3922 u76 76) u87 87),(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1192,Z2381,Z3945⟩,⟨(R u65 Z446 65),(R (R Z1497 u95 95) u125 125),Z2971,Z4034⟩,⟨Z700,Z1764,Z3521,Z4130⟩,⟨(R u82 Z901 82),(R u98 Z2145 98),Z3817,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1273,(R Z2487 u128 128),Z3965⟩,⟨Z525,Z1528,(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),(R Z4054 u107 107)⟩,⟨(R (R Z773 u95 95) u111 111),Z1866,Z3614,(R Z4161 u117 117)⟩,⟨(R u18 Z972 18),Z2227,Z3868,(R u18 Z972 18)⟩⟩,⟨⟨Z309,(R u82 Z1331 82),(R (R u115 Z2644 115) u123 123),Z3984⟩,⟨Z630,Z1550,Z3319,(R Z4075 u120 120)⟩,⟨Z789,(R u98 Z1944 98),Z3682,Z789⟩,⟨Z1057,(R (R Z2326 u111 111) u125 125),Z3904,Z1057⟩⟩,⟨⟨Z378,(R (R Z1393 u95 95) u123 123),(R (R Z2802 u117 117) u120 120),Z4015⟩,⟨Z658,(R u34 (R u1 Z1669 1) 34),Z3460,(R (R Z4109 u103 103) u117 117)⟩,⟨Z818,Z2028,Z3762,Z818⟩,⟨(R u82 Z1120 82),Z2358,(R Z3926 u76 76),(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1153 u31 31) u55 55),Z2364,(R Z3932 u76 76)⟩,⟨Z402,Z1447,Z2912,(R Z4020 u87 87)⟩,⟨Z665,(R u34 Z1720 34),Z3467,(R Z4115 u107 107)⟩,⟨(R Z829 u76 76),(R (R Z2060 u103 103) u120 120),Z3773,(R Z829 u76 76)⟩⟩,⟨⟨(R u65 Z129 65),Z1225,(R (R Z2459 u47 47) u64 64),Z3951⟩,⟨Z460,Z1503,Z2997,Z4040⟩,⟨Z721,(R u34 Z1810 34),Z3543,Z4138⟩,⟨(R u82 Z910 82),(R u98 Z2160 98),Z3830,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1286,(R u34 (R u18 Z2557 18) 34),Z3971⟩,⟨Z555,Z1534,(R (R Z3198 u61 61) u64 64),(R Z4060 u117 117)⟩,⟨Z778,Z1887,Z3620,Z778⟩,⟨(R u82 Z997 82),(R u124 Z2261 124),Z3878,(R u82 Z997 82)⟩⟩,⟨⟨Z317,(R u59 Z1345 59),Z2710,(R Z3994 u103 103)⟩,⟨Z645,(R (R Z1629 u31 31) u64 64),Z3337,Z4083⟩,⟨Z794,(R (R Z1982 u47 47) u55 55),Z3719,Z794⟩,⟨(R u18 Z1088 18),Z2333,(R Z3913 u117 117),(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1184,Z2369,(R Z3937 u76 76)⟩,⟨(R u1 Z420 1),(R (R Z1471 u31 31) u61 61),Z2947,(R Z4025 u87 87)⟩,⟨Z680,(R u98 Z1737 98),Z3493,(R (R Z4120 u107 107) u120 120)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2109,Z3799,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R (R Z1233 u87 87) u120 120),Z2474,(R Z3957 u120 120)⟩,⟨(R (R Z509 u66 66) u76 76),Z1509,Z3016,(R Z4045 u117 117)⟩,⟨Z735,(R u98 Z1836 98),Z3589,(R Z4146 u120 120)⟩,⟨Z922,(R u59 Z2180 59),Z3848,Z922⟩⟩,⟨⟨(R Z272 u2 2),(R u18 Z1297 18),(R u98 (R u82 Z2583 82) 98),(R Z3976 u117 117)⟩,⟨Z590,Z1539,(R (R Z3224 u125 125) u128 128),Z4065⟩,⟨Z782,(R u34 Z1917 34),Z3639,Z782⟩,⟨Z1023,(R (R Z2297 u47 47) u61 61),Z3896,Z1023⟩⟩,⟨⟨Z322,(R u59 Z1357 59),(R (R Z2726 u55 55) u61 61),Z4000⟩,⟨Z650,(R (R (R Z1654 u92 92) u95 95) u128 128),Z3395,Z4097⟩,⟨Z805,Z2013,Z3739,Z805⟩,⟨(R u82 Z1103 82),Z2341,(R Z3918 u76 76),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1189,Z2375,Z3942⟩,⟨(R u65 Z434 65),(R Z1494 u95 95),(R (R Z2961 u123 123) u125 125),(R (R Z4030 u87 87) u120 120)⟩,⟨Z694,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3500,Z4125⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2132 34),Z3806,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1264,(R (R Z2484 u111 111) u128 128),Z3962⟩,⟨Z518,Z1516,(R (R u59 (R Z3042 u51 51) 59) u60 60),Z4050⟩,⟨(R (R Z749 u31 31) u47 47),Z1850,Z3596,Z4152⟩,⟨(R u115 Z952 115),(R Z2192 u47 47),Z3857,(R u115 Z952 115)⟩⟩,⟨⟨Z300,(R u18 Z1306 18),(R u115 Z2624 115),(R Z3981 u87 87)⟩,⟨Z624,Z1545,(R Z3229 u128 128),Z4070⟩,⟨Z786,(R u98 Z1937 98),Z3665,Z786⟩,⟨Z1043,Z2320,Z3901,Z1043⟩⟩,⟨⟨Z353,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2762,(R Z4010 u120 120)⟩,⟨Z654,(R u34 (R u1 Z1663 1) 34),Z3451,(R Z4105 u103 103)⟩,⟨Z812,Z2019,Z3758,Z812⟩,⟨(R u82 Z1113 82),Z2351,(R Z3923 u76 76),(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1197,Z2435,Z3946⟩,⟨(R u65 Z447 65),(R (R Z1499 u95 95) u125 125),(R Z2989 u60 60),Z4035⟩,⟨Z701,(R (R (R Z1794 u97 97) u103 103) u107 107),Z3536,Z4132⟩,⟨(R u82 Z902 82),(R u98 Z2148 98),Z3823,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1274,Z2488,Z3966⟩,⟨Z529,Z1529,(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),Z4055⟩,⟨(R (R Z774 u95 95) u111 111),Z1868,Z3615,(R Z4162 u120 120)⟩,⟨(R u18 Z974 18),Z2228,Z3873,(R u18 Z974 18)⟩⟩,⟨⟨Z310,(R u82 Z1332 82),Z2647,Z3985⟩,⟨Z631,Z1551,Z3325,Z4076⟩,⟨Z790,(R u98 Z1948 98),Z3684,Z790⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z2328 u111 111) u125 125),(R Z3906 u103 103),(R (R Z1072 u87 87) u117 117)⟩⟩,⟨⟨Z379,Z1399,(R (R Z2880 u55 55) u64 64),Z4016⟩,⟨Z659,(R u34 Z1714 34),Z3462,(R (R Z4110 u103 103) u120 120)⟩,⟨Z819,Z2031,Z3763,Z819⟩,⟨(R u82 Z1121 82),Z2359,(R (R Z3928 u76 76) u103 103),(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1154 u31 31) u55 55),Z2365,(R Z3933 u76 76)⟩,⟨Z403,Z1453,(R u59 Z2914 59),(R (R Z4022 u87 87) u103 103)⟩,⟨Z666,(R u34 (R Z1729 u2 2) 34),Z3488,(R Z4116 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2064,Z3774,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨Z141,(R (R Z1230 u87 87) u120 120),(R (R Z2460 u47 47) u64 64),Z3952⟩,⟨Z471,Z1504,Z2998,Z4041⟩,⟨Z722,(R u34 Z1811 34),Z3553,Z4140⟩,⟨(R u82 Z912 82),(R u98 Z2161 98),Z3831,(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1288,(R u34 (R u18 Z2560 18) 34),Z3972⟩,⟨(R (R Z560 u76 76) u107 107),Z1535,(R (R Z3199 u61 61) u64 64),(R Z4061 u120 120)⟩,⟨Z779,(R (R (R Z1901 u97 97) u103 103) u117 117),Z3632,Z779⟩,⟨(R u82 Z1008 82),(R u124 Z2266 124),Z3879,(R u82 Z1008 82)⟩⟩,⟨⟨Z318,(R u59 Z1350 59),(R (R Z2721 u55 55) u61 61),(R Z3995 u107 107)⟩,⟨Z646,(R (R Z1630 u31 31) u64 64),Z3339,Z4085⟩,⟨Z795,(R (R Z1983 u47 47) u55 55),Z3733,Z795⟩,⟨(R u18 Z1089 18),Z2335,(R Z3914 u120 120),(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1186,Z2370,(R Z3939 u76 76)⟩,⟨(R u1 Z423 1),(R (R Z1473 u31 31) u61 61),Z2948,(R Z4026 u87 87)⟩,⟨Z687,(R u98 Z1739 98),Z3495,(R Z4121 u107 107)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2112 u97 97) u107 107),Z3800,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z194,Z1235,Z2476,Z3958⟩,⟨Z512,Z1510,(R u63 (R u59 Z3030 59) 63),(R Z4046 u120 120)⟩,⟨(R Z746 u47 47),(R u98 Z1837 98),Z3591,Z4147⟩,⟨Z934,(R u59 Z2184 59),Z3849,Z934⟩⟩,⟨⟨Z275,(R u18 Z1299 18),(R u98 (R u82 Z2586 82) 98),(R Z3977 u120 120)⟩,⟨Z618,Z1540,(R (R Z3225 u125 125) u128 128),(R Z4067 u103 103)⟩,⟨Z783,(R u34 Z1918 34),Z3641,Z783⟩,⟨Z1032,(R (R Z2299 u47 47) u61 61),Z3897,Z1032⟩⟩,⟨⟨Z328,(R u59 Z1361 59),Z2753,Z4003⟩,⟨Z651,(R (R (R Z1655 u92 92) u95 95) u128 128),Z3397,Z4101⟩,⟨Z806,Z2014,Z3741,Z806⟩,⟨(R u82 Z1107 82),Z2343,(R Z3919 u76 76),(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1190,Z2377,(R Z3943 u87 87)⟩,⟨(R u65 Z437 65),(R (R Z1495 u95 95) u125 125),(R (R Z2964 u123 123) u125 125),(R Z4031 u87 87)⟩,⟨Z695,Z1746,Z3505,(R Z4128 u117 117)⟩,⟨(R u18 Z890 18),(R u34 Z2134 34),Z3808,(R u18 Z890 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1265,(R (R Z2485 u111 111) u128 128),(R Z3963 u87 87)⟩,⟨Z519,Z1526,(R u124 Z3111 124),Z4051⟩,⟨(R (R Z750 u31 31) u47 47),Z1852,Z3602,(R (R Z4158 u117 117) u120 120)⟩,⟨(R u115 Z963 115),Z2223,Z3861,(R u115 Z963 115)⟩⟩,⟨⟨Z307,(R u82 Z1319 82),(R u119 (R u115 Z2627 115) 119),(R Z3982 u87 87)⟩,⟨Z626,Z1546,Z3317,Z4072⟩,⟨Z787,(R u98 Z1942 98),Z3670,Z787⟩,⟨Z1044,(R (R Z2323 u111 111) u125 125),Z3902,Z1044⟩⟩,⟨⟨Z362,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2778,Z4011⟩,⟨Z656,(R u34 (R u1 Z1666 1) 34),Z3452,(R Z4106 u103 103)⟩,⟨Z813,Z2020,Z3759,Z813⟩,⟨(R u82 Z1115 82),Z2356,(R Z3924 u76 76),(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1200,Z2446,Z3947⟩,⟨(R u65 Z449 65),Z1500,(R u124 Z2992 124),Z4036⟩,⟨Z713,Z1799,Z3538,Z4133⟩,⟨(R u82 Z903 82),(R u98 Z2151 98),Z3826,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1277,(R Z2512 u51 51),Z3967⟩,⟨Z530,Z1530,(R u124 (R (R Z3121 u92 92) u123 123) 124),Z4056⟩,⟨(R (R Z775 u95 95) u111 111),Z1872,Z3617,(R Z4164 u120 120)⟩,⟨(R u18 Z981 18),Z2230,Z3874,(R u18 Z981 18)⟩⟩,⟨⟨Z314,(R u82 Z1334 82),(R (R Z2671 u51 51) u60 60),Z3986⟩,⟨Z632,Z1552,Z3327,Z4078⟩,⟨Z791,Z1959,Z3686,Z791⟩,⟨Z1076,Z2329,(R Z3907 u107 107),Z1076⟩⟩,⟨⟨Z389,Z1400,(R (R Z2881 u55 55) u64 64),(R Z4017 u87 87)⟩,⟨Z660,(R u34 Z1715 34),Z3463,(R Z4111 u103 103)⟩,⟨Z823,Z2033,Z3764,Z823⟩,⟨Z1126,Z2361,(R (R Z3929 u76 76) u107 107),Z1126⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
